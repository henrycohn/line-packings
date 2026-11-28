module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.Bounds

/-! # Gram checks for row 30328 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_13_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram335_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_13_gram336_run0 : Option (Grid 12) := box30328_13_gram336_run0Rows.map Grid.ofRows
private theorem box30328_13_gram336_run0_eq : (box30328_13_gram335_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_13_gram336_run0 := by decide +kernel

private theorem box30328_13_gram336_run : box30328_13_gram335_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_13_gram336_run0 :=
  box30328_13_gram336_run0_eq

private def box30328_13_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram336_run0 0 0 0 7 (136710626180799) false).map Grid.toRows)
private def box30328_13_gram336_left : Option (Grid 12) := box30328_13_gram336_leftRows.map Grid.ofRows
private theorem box30328_13_gram336_left_eq : splitChild? row30328Orientation.signs box30328_13_gram336_run0 0 0 0 7 (136710626180799) false = box30328_13_gram336_left := by decide +kernel

private def box30328_13_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram336_run0 0 0 0 7 (136710626180799) true).map Grid.toRows)
private def box30328_13_gram336_right : Option (Grid 12) := box30328_13_gram336_rightRows.map Grid.ofRows
private theorem box30328_13_gram336_right_eq : splitChild? row30328Orientation.signs box30328_13_gram336_run0 0 0 0 7 (136710626180799) true = box30328_13_gram336_right := by decide +kernel

private def box30328_13_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram336_left.bind (run row30328Orientation.signs 9 0x637272a03270a07272a0a07272a0a07272a0))).map Grid.toRows)
private def box30328_13_gram337_run0 : Option (Grid 12) := box30328_13_gram337_run0Rows.map Grid.ofRows
private theorem box30328_13_gram337_run0_eq : (box30328_13_gram336_left.bind (run row30328Orientation.signs 9 0x637272a03270a07272a0a07272a0a07272a0)) = box30328_13_gram337_run0 := by decide +kernel

private theorem box30328_13_gram337_run : box30328_13_gram336_left.bind (run row30328Orientation.signs 9 0x637272a03270a07272a0a07272a0a07272a0) = box30328_13_gram337_run0 :=
  box30328_13_gram337_run0_eq

private def box30328_13_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram337_run0 0 0 5 7 (-140561289538332) false).map Grid.toRows)
private def box30328_13_gram337_left : Option (Grid 12) := box30328_13_gram337_leftRows.map Grid.ofRows
private theorem box30328_13_gram337_left_eq : splitChild? row30328Orientation.signs box30328_13_gram337_run0 0 0 5 7 (-140561289538332) false = box30328_13_gram337_left := by decide +kernel

private def box30328_13_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram337_run0 0 0 5 7 (-140561289538332) true).map Grid.toRows)
private def box30328_13_gram337_right : Option (Grid 12) := box30328_13_gram337_rightRows.map Grid.ofRows
private theorem box30328_13_gram337_right_eq : splitChild? row30328Orientation.signs box30328_13_gram337_run0 0 0 5 7 (-140561289538332) true = box30328_13_gram337_right := by decide +kernel

private def box30328_13_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram337_left.bind (run row30328Orientation.signs 10 0x72a0a07272a0a07272a0a07272a0a1b5ba75a072))).map Grid.toRows)
private def box30328_13_gram338_run0 : Option (Grid 12) := box30328_13_gram338_run0Rows.map Grid.ofRows
private theorem box30328_13_gram338_run0_eq : (box30328_13_gram337_left.bind (run row30328Orientation.signs 10 0x72a0a07272a0a07272a0a07272a0a1b5ba75a072)) = box30328_13_gram338_run0 := by decide +kernel

private theorem box30328_13_gram338_run : box30328_13_gram337_left.bind (run row30328Orientation.signs 10 0x72a0a07272a0a07272a0a07272a0a1b5ba75a072) = box30328_13_gram338_run0 :=
  box30328_13_gram338_run0_eq

private def box30328_13_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram338_run0 0 0 0 5 (125100074796425) false).map Grid.toRows)
private def box30328_13_gram338_left : Option (Grid 12) := box30328_13_gram338_leftRows.map Grid.ofRows
private theorem box30328_13_gram338_left_eq : splitChild? row30328Orientation.signs box30328_13_gram338_run0 0 0 0 5 (125100074796425) false = box30328_13_gram338_left := by decide +kernel

private def box30328_13_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram338_run0 0 0 0 5 (125100074796425) true).map Grid.toRows)
private def box30328_13_gram338_right : Option (Grid 12) := box30328_13_gram338_rightRows.map Grid.ofRows
private theorem box30328_13_gram338_right_eq : splitChild? row30328Orientation.signs box30328_13_gram338_run0 0 0 0 5 (125100074796425) true = box30328_13_gram338_right := by decide +kernel

private def box30328_13_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram338_left.bind (run row30328Orientation.signs 5 0x71a5a1b7712031202150))).map Grid.toRows)
private def box30328_13_gram339_run0 : Option (Grid 12) := box30328_13_gram339_run0Rows.map Grid.ofRows
private theorem box30328_13_gram339_run0_eq : (box30328_13_gram338_left.bind (run row30328Orientation.signs 5 0x71a5a1b7712031202150)) = box30328_13_gram339_run0 := by decide +kernel

private theorem box30328_13_gram339_run : box30328_13_gram338_left.bind (run row30328Orientation.signs 5 0x71a5a1b7712031202150) = box30328_13_gram339_run0 :=
  box30328_13_gram339_run0_eq

private def box30328_13_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram339_run0 0 0 0 7 (125100074796425) false).map Grid.toRows)
private def box30328_13_gram339_left : Option (Grid 12) := box30328_13_gram339_leftRows.map Grid.ofRows
private theorem box30328_13_gram339_left_eq : splitChild? row30328Orientation.signs box30328_13_gram339_run0 0 0 0 7 (125100074796425) false = box30328_13_gram339_left := by decide +kernel

private def box30328_13_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram339_run0 0 0 0 7 (125100074796425) true).map Grid.toRows)
private def box30328_13_gram339_right : Option (Grid 12) := box30328_13_gram339_rightRows.map Grid.ofRows
private theorem box30328_13_gram339_right_eq : splitChild? row30328Orientation.signs box30328_13_gram339_run0 0 0 0 7 (125100074796425) true = box30328_13_gram339_right := by decide +kernel

private def box30328_13_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram339_left.bind (run row30328Orientation.signs 29 0x658386536372725165b0715071305320321063b853b7b07331708650b310b1a571a5a175b073b3a2a372a17231726072b052b271327071207210))).map Grid.toRows)
private def box30328_13_gram340_run0 : Option (Grid 12) := box30328_13_gram340_run0Rows.map Grid.ofRows
private theorem box30328_13_gram340_run0_eq : (box30328_13_gram339_left.bind (run row30328Orientation.signs 29 0x658386536372725165b0715071305320321063b853b7b07331708650b310b1a571a5a175b073b3a2a372a17231726072b052b271327071207210)) = box30328_13_gram340_run0 := by decide +kernel

private theorem box30328_13_gram340_run : box30328_13_gram339_left.bind (run row30328Orientation.signs 29 0x658386536372725165b0715071305320321063b853b7b07331708650b310b1a571a5a175b073b3a2a372a17231726072b052b271327071207210) = box30328_13_gram340_run0 :=
  box30328_13_gram340_run0_eq

def box30328_13_gram340 : Tree 12 := .close 29 0x658386536372725165b0715071305320321063b853b7b07331708650b310b1a571a5a175b073b3a2a372a17231726072b052b271327071207210
private theorem box30328_13_gram340_checked : box30328_13_gram340.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram339_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram340_run (by decide +kernel)

private def box30328_13_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram339_right.bind (run row30328Orientation.signs 32 0x8653635265325320321063b853b7b3a56583637031708650531063b853b731b7b3a5b1a571a5a1756572a372a172607272a086505320712053b7a0738073b3a26572a372a072607232707230))).map Grid.toRows)
private def box30328_13_gram341_run0 : Option (Grid 12) := box30328_13_gram341_run0Rows.map Grid.ofRows
private theorem box30328_13_gram341_run0_eq : (box30328_13_gram339_right.bind (run row30328Orientation.signs 32 0x8653635265325320321063b853b7b3a56583637031708650531063b853b731b7b3a5b1a571a5a1756572a372a172607272a086505320712053b7a0738073b3a26572a372a072607232707230)) = box30328_13_gram341_run0 := by decide +kernel

private def box30328_13_gram341_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram341_run0.bind (run row30328Orientation.signs 6 0x8653635265325320321063b8))).map Grid.toRows)
private def box30328_13_gram341_run32 : Option (Grid 12) := box30328_13_gram341_run32Rows.map Grid.ofRows
private theorem box30328_13_gram341_run32_eq : (box30328_13_gram341_run0.bind (run row30328Orientation.signs 6 0x8653635265325320321063b8)) = box30328_13_gram341_run32 := by decide +kernel

private theorem box30328_13_gram341_run : box30328_13_gram339_right.bind (run row30328Orientation.signs 38 0x8653635265325320321063b853b7b3a56583637031708650531063b853b731b7b3a5b1a571a5a1756572a372a172607272a086505320712053b7a0738073b3a26572a372a072607232707230) = box30328_13_gram341_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x8653635265325320321063b853b7b3a56583637031708650531063b853b731b7b3a5b1a571a5a1756572a372a172607272a086505320712053b7a0738073b3a26572a372a072607232707230 box30328_13_gram341_run0_eq (box30328_13_gram341_run32_eq)

def box30328_13_gram341 : Tree 12 := .close 38 0x8653635265325320321063b853b7b3a56583637031708650531063b853b731b7b3a5b1a571a5a1756572a372a172607272a086505320712053b7a0738073b3a26572a372a072607232707230
private theorem box30328_13_gram341_checked : box30328_13_gram341.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram339_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram341_run (by decide +kernel)

def box30328_13_gram339 : Tree 12 := .split 5 0x71a5a1b7712031202150 0 7 (125100074796425) box30328_13_gram340 box30328_13_gram341
private theorem box30328_13_gram339_checked : box30328_13_gram339.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram338_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram339_run box30328_13_gram339_left_eq box30328_13_gram339_right_eq box30328_13_gram340_checked box30328_13_gram341_checked

private def box30328_13_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram338_right.bind (run row30328Orientation.signs 10 0x72a0a0b571a5b05271203120b210b0a5b0522150))).map Grid.toRows)
private def box30328_13_gram342_run0 : Option (Grid 12) := box30328_13_gram342_run0Rows.map Grid.ofRows
private theorem box30328_13_gram342_run0_eq : (box30328_13_gram338_right.bind (run row30328Orientation.signs 10 0x72a0a0b571a5b05271203120b210b0a5b0522150)) = box30328_13_gram342_run0 := by decide +kernel

private theorem box30328_13_gram342_run : box30328_13_gram338_right.bind (run row30328Orientation.signs 10 0x72a0a0b571a5b05271203120b210b0a5b0522150) = box30328_13_gram342_run0 :=
  box30328_13_gram342_run0_eq

private def box30328_13_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram342_run0 0 0 0 7 (125100074796425) false).map Grid.toRows)
private def box30328_13_gram342_left : Option (Grid 12) := box30328_13_gram342_leftRows.map Grid.ofRows
private theorem box30328_13_gram342_left_eq : splitChild? row30328Orientation.signs box30328_13_gram342_run0 0 0 0 7 (125100074796425) false = box30328_13_gram342_left := by decide +kernel

private def box30328_13_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram342_run0 0 0 0 7 (125100074796425) true).map Grid.toRows)
private def box30328_13_gram342_right : Option (Grid 12) := box30328_13_gram342_rightRows.map Grid.ofRows
private theorem box30328_13_gram342_right_eq : splitChild? row30328Orientation.signs box30328_13_gram342_run0 0 0 0 7 (125100074796425) true = box30328_13_gram342_right := by decide +kernel

private def box30328_13_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram342_left.bind (run row30328Orientation.signs 32 0x7683867387538762865063b882b687b365a3867387538253805363a26572a37263726072b3525320b210321053b7b37031708230b310b0733172b3a03270721071a5a372a172a072b052b27172a032707120))).map Grid.toRows)
private def box30328_13_gram343_run0 : Option (Grid 12) := box30328_13_gram343_run0Rows.map Grid.ofRows
private theorem box30328_13_gram343_run0_eq : (box30328_13_gram342_left.bind (run row30328Orientation.signs 32 0x7683867387538762865063b882b687b365a3867387538253805363a26572a37263726072b3525320b210321053b7b37031708230b310b0733172b3a03270721071a5a372a172a072b052b27172a032707120)) = box30328_13_gram343_run0 := by decide +kernel

private def box30328_13_gram343_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram343_run0.bind (run row30328Orientation.signs 9 0x7683867387538762865063b882b687b365a3))).map Grid.toRows)
private def box30328_13_gram343_run32 : Option (Grid 12) := box30328_13_gram343_run32Rows.map Grid.ofRows
private theorem box30328_13_gram343_run32_eq : (box30328_13_gram343_run0.bind (run row30328Orientation.signs 9 0x7683867387538762865063b882b687b365a3)) = box30328_13_gram343_run32 := by decide +kernel

private theorem box30328_13_gram343_run : box30328_13_gram342_left.bind (run row30328Orientation.signs 41 0x7683867387538762865063b882b687b365a3867387538253805363a26572a37263726072b3525320b210321053b7b37031708230b310b0733172b3a03270721071a5a372a172a072b052b27172a032707120) = box30328_13_gram343_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x7683867387538762865063b882b687b365a3867387538253805363a26572a37263726072b3525320b210321053b7b37031708230b310b0733172b3a03270721071a5a372a172a072b052b27172a032707120 box30328_13_gram343_run0_eq (box30328_13_gram343_run32_eq)

def box30328_13_gram343 : Tree 12 := .close 41 0x7683867387538762865063b882b687b365a3867387538253805363a26572a37263726072b3525320b210321053b7b37031708230b310b0733172b3a03270721071a5a372a172a072b052b27172a032707120
private theorem box30328_13_gram343_checked : box30328_13_gram343.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram342_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram343_run (by decide +kernel)

private def box30328_13_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram342_right.bind (run row30328Orientation.signs 32 0x658385638653637265325310321063b853b7b3a072a03170865071a5a1723172a0726072b052b2a072a0712071a5b0a5a07380736572a372a172a07232707230))).map Grid.toRows)
private def box30328_13_gram344_run0 : Option (Grid 12) := box30328_13_gram344_run0Rows.map Grid.ofRows
private theorem box30328_13_gram344_run0_eq : (box30328_13_gram342_right.bind (run row30328Orientation.signs 32 0x658385638653637265325310321063b853b7b3a072a03170865071a5a1723172a0726072b052b2a072a0712071a5b0a5a07380736572a372a172a07232707230)) = box30328_13_gram344_run0 := by decide +kernel

private theorem box30328_13_gram344_run : box30328_13_gram342_right.bind (run row30328Orientation.signs 32 0x658385638653637265325310321063b853b7b3a072a03170865071a5a1723172a0726072b052b2a072a0712071a5b0a5a07380736572a372a172a07232707230) = box30328_13_gram344_run0 :=
  box30328_13_gram344_run0_eq

def box30328_13_gram344 : Tree 12 := .close 32 0x658385638653637265325310321063b853b7b3a072a03170865071a5a1723172a0726072b052b2a072a0712071a5b0a5a07380736572a372a172a07232707230
private theorem box30328_13_gram344_checked : box30328_13_gram344.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram342_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram344_run (by decide +kernel)

def box30328_13_gram342 : Tree 12 := .split 10 0x72a0a0b571a5b05271203120b210b0a5b0522150 0 7 (125100074796425) box30328_13_gram343 box30328_13_gram344
private theorem box30328_13_gram342_checked : box30328_13_gram342.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram338_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram342_run box30328_13_gram342_left_eq box30328_13_gram342_right_eq box30328_13_gram343_checked box30328_13_gram344_checked

def box30328_13_gram338 : Tree 12 := .split 10 0x72a0a07272a0a07272a0a07272a0a1b5ba75a072 0 5 (125100074796425) box30328_13_gram339 box30328_13_gram342
private theorem box30328_13_gram338_checked : box30328_13_gram338.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram337_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram338_run box30328_13_gram338_left_eq box30328_13_gram338_right_eq box30328_13_gram339_checked box30328_13_gram342_checked

private def box30328_13_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram337_right.bind (run row30328Orientation.signs 9 0x71a58073a8b7a1b7b3a7b0a787b5ba757120))).map Grid.toRows)
private def box30328_13_gram345_run0 : Option (Grid 12) := box30328_13_gram345_run0Rows.map Grid.ofRows
private theorem box30328_13_gram345_run0_eq : (box30328_13_gram337_right.bind (run row30328Orientation.signs 9 0x71a58073a8b7a1b7b3a7b0a787b5ba757120)) = box30328_13_gram345_run0 := by decide +kernel

private theorem box30328_13_gram345_run : box30328_13_gram337_right.bind (run row30328Orientation.signs 9 0x71a58073a8b7a1b7b3a7b0a787b5ba757120) = box30328_13_gram345_run0 :=
  box30328_13_gram345_run0_eq

private def box30328_13_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram345_run0 0 0 0 5 (125100074796425) false).map Grid.toRows)
private def box30328_13_gram345_left : Option (Grid 12) := box30328_13_gram345_leftRows.map Grid.ofRows
private theorem box30328_13_gram345_left_eq : splitChild? row30328Orientation.signs box30328_13_gram345_run0 0 0 0 5 (125100074796425) false = box30328_13_gram345_left := by decide +kernel

private def box30328_13_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram345_run0 0 0 0 5 (125100074796425) true).map Grid.toRows)
private def box30328_13_gram345_right : Option (Grid 12) := box30328_13_gram345_rightRows.map Grid.ofRows
private theorem box30328_13_gram345_right_eq : splitChild? row30328Orientation.signs box30328_13_gram345_run0 0 0 0 5 (125100074796425) true = box30328_13_gram345_right := by decide +kernel

private def box30328_13_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram345_left.bind (run row30328Orientation.signs 32 0x51707150753071305320321053b731b7b3a5a37232a05310721031b7b3a5b1a571a5a175a372a05172a032a05320a120a0b753a7a2b5a372b052327071203120b21072102150))).map Grid.toRows)
private def box30328_13_gram346_run0 : Option (Grid 12) := box30328_13_gram346_run0Rows.map Grid.ofRows
private theorem box30328_13_gram346_run0_eq : (box30328_13_gram345_left.bind (run row30328Orientation.signs 32 0x51707150753071305320321053b731b7b3a5a37232a05310721031b7b3a5b1a571a5a175a372a05172a032a05320a120a0b753a7a2b5a372b052327071203120b21072102150)) = box30328_13_gram346_run0 := by decide +kernel

private def box30328_13_gram346_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram346_run0.bind (run row30328Orientation.signs 3 0x517071507530))).map Grid.toRows)
private def box30328_13_gram346_run32 : Option (Grid 12) := box30328_13_gram346_run32Rows.map Grid.ofRows
private theorem box30328_13_gram346_run32_eq : (box30328_13_gram346_run0.bind (run row30328Orientation.signs 3 0x517071507530)) = box30328_13_gram346_run32 := by decide +kernel

private theorem box30328_13_gram346_run : box30328_13_gram345_left.bind (run row30328Orientation.signs 35 0x51707150753071305320321053b731b7b3a5a37232a05310721031b7b3a5b1a571a5a175a372a05172a032a05320a120a0b753a7a2b5a372b052327071203120b21072102150) = box30328_13_gram346_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x51707150753071305320321053b731b7b3a5a37232a05310721031b7b3a5b1a571a5a175a372a05172a032a05320a120a0b753a7a2b5a372b052327071203120b21072102150 box30328_13_gram346_run0_eq (box30328_13_gram346_run32_eq)

def box30328_13_gram346 : Tree 12 := .close 35 0x51707150753071305320321053b731b7b3a5a37232a05310721031b7b3a5b1a571a5a175a372a05172a032a05320a120a0b753a7a2b5a372b052327071203120b21072102150
private theorem box30328_13_gram346_checked : box30328_13_gram346.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram345_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram346_run (by decide +kernel)

private def box30328_13_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram345_right.bind (run row30328Orientation.signs 32 0x8563865363727632653265b072a05320321063b853b7a2b572b5b37586a0b3a031505310b210a3b753b7a0b7b073a853a672a37231726072b052a051a8b0b3a072a032a05310b210a3b753b7a1b7a0b7a2b5b3a571a5b073a3723172b052a051b3a072a071305310b2103210a1b7a0b7b073a3723172b052b3a07130b2103210b073a3723172b3a072a032a0a0b7b376a372b05272a063703270b2107210b0a771a56072a05172a0a1b7a0b7b05271203120b2102150))).map Grid.toRows)
private def box30328_13_gram347_run0 : Option (Grid 12) := box30328_13_gram347_run0Rows.map Grid.ofRows
private theorem box30328_13_gram347_run0_eq : (box30328_13_gram345_right.bind (run row30328Orientation.signs 32 0x8563865363727632653265b072a05320321063b853b7a2b572b5b37586a0b3a031505310b210a3b753b7a0b7b073a853a672a37231726072b052a051a8b0b3a072a032a05310b210a3b753b7a1b7a0b7a2b5b3a571a5b073a3723172b052a051b3a072a071305310b2103210a1b7a0b7b073a3723172b052b3a07130b2103210b073a3723172b3a072a032a0a0b7b376a372b05272a063703270b2107210b0a771a56072a05172a0a1b7a0b7b05271203120b2102150)) = box30328_13_gram347_run0 := by decide +kernel

private def box30328_13_gram347_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram347_run0.bind (run row30328Orientation.signs 32 0x8563865363727632653265b072a05320321063b853b7a2b572b5b37586a0b3a031505310b210a3b753b7a0b7b073a853a672a37231726072b052a051a8b0b3a072a032a05310b210a3b753b7a1b7a0b7a2b5b3a571a5b073a3723172b052a051b3a072a071305310b2103210a1b7a0b7b073a3723172))).map Grid.toRows)
private def box30328_13_gram347_run32 : Option (Grid 12) := box30328_13_gram347_run32Rows.map Grid.ofRows
private theorem box30328_13_gram347_run32_eq : (box30328_13_gram347_run0.bind (run row30328Orientation.signs 32 0x8563865363727632653265b072a05320321063b853b7a2b572b5b37586a0b3a031505310b210a3b753b7a0b7b073a853a672a37231726072b052a051a8b0b3a072a032a05310b210a3b753b7a1b7a0b7a2b5b3a571a5b073a3723172b052a051b3a072a071305310b2103210a1b7a0b7b073a3723172)) = box30328_13_gram347_run32 := by decide +kernel

private def box30328_13_gram347_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram347_run32.bind (run row30328Orientation.signs 27 0x8563865363727632653265b072a05320321063b853b7a2b572b5b37586a0b3a031505310b210a3b753b7a0b7b073a853a672a3723172))).map Grid.toRows)
private def box30328_13_gram347_run64 : Option (Grid 12) := box30328_13_gram347_run64Rows.map Grid.ofRows
private theorem box30328_13_gram347_run64_eq : (box30328_13_gram347_run32.bind (run row30328Orientation.signs 27 0x8563865363727632653265b072a05320321063b853b7a2b572b5b37586a0b3a031505310b210a3b753b7a0b7b073a853a672a3723172)) = box30328_13_gram347_run64 := by decide +kernel

private theorem box30328_13_gram347_run : box30328_13_gram345_right.bind (run row30328Orientation.signs 91 0x8563865363727632653265b072a05320321063b853b7a2b572b5b37586a0b3a031505310b210a3b753b7a0b7b073a853a672a37231726072b052a051a8b0b3a072a032a05310b210a3b753b7a1b7a0b7a2b5b3a571a5b073a3723172b052a051b3a072a071305310b2103210a1b7a0b7b073a3723172b052b3a07130b2103210b073a3723172b3a072a032a0a0b7b376a372b05272a063703270b2107210b0a771a56072a05172a0a1b7a0b7b05271203120b2102150) = box30328_13_gram347_run64 :=
  run_from_eq row30328Orientation.signs 32 59 0x8563865363727632653265b072a05320321063b853b7a2b572b5b37586a0b3a031505310b210a3b753b7a0b7b073a853a672a37231726072b052a051a8b0b3a072a032a05310b210a3b753b7a1b7a0b7a2b5b3a571a5b073a3723172b052a051b3a072a071305310b2103210a1b7a0b7b073a3723172b052b3a07130b2103210b073a3723172b3a072a032a0a0b7b376a372b05272a063703270b2107210b0a771a56072a05172a0a1b7a0b7b05271203120b2102150 box30328_13_gram347_run0_eq (run_from_eq row30328Orientation.signs 32 27 0x8563865363727632653265b072a05320321063b853b7a2b572b5b37586a0b3a031505310b210a3b753b7a0b7b073a853a672a37231726072b052a051a8b0b3a072a032a05310b210a3b753b7a1b7a0b7a2b5b3a571a5b073a3723172b052a051b3a072a071305310b2103210a1b7a0b7b073a3723172 box30328_13_gram347_run32_eq (box30328_13_gram347_run64_eq))

def box30328_13_gram347 : Tree 12 := .close 91 0x8563865363727632653265b072a05320321063b853b7a2b572b5b37586a0b3a031505310b210a3b753b7a0b7b073a853a672a37231726072b052a051a8b0b3a072a032a05310b210a3b753b7a1b7a0b7a2b5b3a571a5b073a3723172b052a051b3a072a071305310b2103210a1b7a0b7b073a3723172b052b3a07130b2103210b073a3723172b3a072a032a0a0b7b376a372b05272a063703270b2107210b0a771a56072a05172a0a1b7a0b7b05271203120b2102150
private theorem box30328_13_gram347_checked : box30328_13_gram347.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram345_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram347_run (by decide +kernel)

def box30328_13_gram345 : Tree 12 := .split 9 0x71a58073a8b7a1b7b3a7b0a787b5ba757120 0 5 (125100074796425) box30328_13_gram346 box30328_13_gram347
private theorem box30328_13_gram345_checked : box30328_13_gram345.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram337_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram345_run box30328_13_gram345_left_eq box30328_13_gram345_right_eq box30328_13_gram346_checked box30328_13_gram347_checked

def box30328_13_gram337 : Tree 12 := .split 9 0x637272a03270a07272a0a07272a0a07272a0 5 7 (-140561289538332) box30328_13_gram338 box30328_13_gram345
private theorem box30328_13_gram337_checked : box30328_13_gram337.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram336_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram337_run box30328_13_gram337_left_eq box30328_13_gram337_right_eq box30328_13_gram338_checked box30328_13_gram345_checked

private def box30328_13_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram336_right.bind (run row30328Orientation.signs 31 0x53a76572a372a072607272a03270a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07380736372327072507230))).map Grid.toRows)
private def box30328_13_gram348_run0 : Option (Grid 12) := box30328_13_gram348_run0Rows.map Grid.ofRows
private theorem box30328_13_gram348_run0_eq : (box30328_13_gram336_right.bind (run row30328Orientation.signs 31 0x53a76572a372a072607272a03270a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07380736372327072507230)) = box30328_13_gram348_run0 := by decide +kernel

private theorem box30328_13_gram348_run : box30328_13_gram336_right.bind (run row30328Orientation.signs 31 0x53a76572a372a072607272a03270a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07380736372327072507230) = box30328_13_gram348_run0 :=
  box30328_13_gram348_run0_eq

private def box30328_13_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram348_run0 0 0 5 7 (-140561289538332) false).map Grid.toRows)
private def box30328_13_gram348_left : Option (Grid 12) := box30328_13_gram348_leftRows.map Grid.ofRows
private theorem box30328_13_gram348_left_eq : splitChild? row30328Orientation.signs box30328_13_gram348_run0 0 0 5 7 (-140561289538332) false = box30328_13_gram348_left := by decide +kernel

private def box30328_13_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram348_run0 0 0 5 7 (-140561289538332) true).map Grid.toRows)
private def box30328_13_gram348_right : Option (Grid 12) := box30328_13_gram348_rightRows.map Grid.ofRows
private theorem box30328_13_gram348_right_eq : splitChild? row30328Orientation.signs box30328_13_gram348_run0 0 0 5 7 (-140561289538332) true = box30328_13_gram348_right := by decide +kernel

private def box30328_13_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram348_left.bind (run row30328Orientation.signs 28 0x706363b88653b3a063706520532063b853b76073b052b3a0b21063b8b073b052b3a0b2a063708650b073b3a2b0526052b2a7b2a5ba756572))).map Grid.toRows)
private def box30328_13_gram349_run0 : Option (Grid 12) := box30328_13_gram349_run0Rows.map Grid.ofRows
private theorem box30328_13_gram349_run0_eq : (box30328_13_gram348_left.bind (run row30328Orientation.signs 28 0x706363b88653b3a063706520532063b853b76073b052b3a0b21063b8b073b052b3a0b2a063708650b073b3a2b0526052b2a7b2a5ba756572)) = box30328_13_gram349_run0 := by decide +kernel

private theorem box30328_13_gram349_run : box30328_13_gram348_left.bind (run row30328Orientation.signs 28 0x706363b88653b3a063706520532063b853b76073b052b3a0b21063b8b073b052b3a0b2a063708650b073b3a2b0526052b2a7b2a5ba756572) = box30328_13_gram349_run0 :=
  box30328_13_gram349_run0_eq

def box30328_13_gram349 : Tree 12 := .close 28 0x706363b88653b3a063706520532063b853b76073b052b3a0b21063b8b073b052b3a0b2a063708650b073b3a2b0526052b2a7b2a5ba756572
private theorem box30328_13_gram349_checked : box30328_13_gram349.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram348_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram349_run (by decide +kernel)

private def box30328_13_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram348_right.bind (run row30328Orientation.signs 30 0x70627032327072607620607363b8b3a5a3723270865065205320807360736572607272a0637063b8b3a787b5b3a5ba75a372a07272a0327086505320))).map Grid.toRows)
private def box30328_13_gram350_run0 : Option (Grid 12) := box30328_13_gram350_run0Rows.map Grid.ofRows
private theorem box30328_13_gram350_run0_eq : (box30328_13_gram348_right.bind (run row30328Orientation.signs 30 0x70627032327072607620607363b8b3a5a3723270865065205320807360736572607272a0637063b8b3a787b5b3a5ba75a372a07272a0327086505320)) = box30328_13_gram350_run0 := by decide +kernel

private theorem box30328_13_gram350_run : box30328_13_gram348_right.bind (run row30328Orientation.signs 30 0x70627032327072607620607363b8b3a5a3723270865065205320807360736572607272a0637063b8b3a787b5b3a5ba75a372a07272a0327086505320) = box30328_13_gram350_run0 :=
  box30328_13_gram350_run0_eq

def box30328_13_gram350 : Tree 12 := .close 30 0x70627032327072607620607363b8b3a5a3723270865065205320807360736572607272a0637063b8b3a787b5b3a5ba75a372a07272a0327086505320
private theorem box30328_13_gram350_checked : box30328_13_gram350.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram348_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram350_run (by decide +kernel)

def box30328_13_gram348 : Tree 12 := .split 31 0x53a76572a372a072607272a03270a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07380736372327072507230 5 7 (-140561289538332) box30328_13_gram349 box30328_13_gram350
private theorem box30328_13_gram348_checked : box30328_13_gram348.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram336_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram348_run box30328_13_gram348_left_eq box30328_13_gram348_right_eq box30328_13_gram349_checked box30328_13_gram350_checked

def box30328_13_gram336 : Tree 12 := .split 1 0x2150 0 7 (136710626180799) box30328_13_gram337 box30328_13_gram348
theorem box30328_13_gram336_checked : box30328_13_gram336.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram335_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram336_run box30328_13_gram336_left_eq box30328_13_gram336_right_eq box30328_13_gram337_checked box30328_13_gram348_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
