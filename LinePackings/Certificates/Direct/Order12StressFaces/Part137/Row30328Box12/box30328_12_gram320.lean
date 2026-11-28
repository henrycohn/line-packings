module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.Bounds

/-! # Gram checks for row 30328 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_12_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram319_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_12_gram320_run0 : Option (Grid 12) := box30328_12_gram320_run0Rows.map Grid.ofRows
private theorem box30328_12_gram320_run0_eq : (box30328_12_gram319_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_12_gram320_run0 := by decide +kernel

private theorem box30328_12_gram320_run : box30328_12_gram319_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_12_gram320_run0 :=
  box30328_12_gram320_run0_eq

private def box30328_12_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram320_run0 0 0 0 7 (136392300865726) false).map Grid.toRows)
private def box30328_12_gram320_left : Option (Grid 12) := box30328_12_gram320_leftRows.map Grid.ofRows
private theorem box30328_12_gram320_left_eq : splitChild? row30328Orientation.signs box30328_12_gram320_run0 0 0 0 7 (136392300865726) false = box30328_12_gram320_left := by decide +kernel

private def box30328_12_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram320_run0 0 0 0 7 (136392300865726) true).map Grid.toRows)
private def box30328_12_gram320_right : Option (Grid 12) := box30328_12_gram320_rightRows.map Grid.ofRows
private theorem box30328_12_gram320_right_eq : splitChild? row30328Orientation.signs box30328_12_gram320_run0 0 0 0 7 (136392300865726) true = box30328_12_gram320_right := by decide +kernel

private theorem box30328_12_gram321_run : box30328_12_gram320_left.bind (run row30328Orientation.signs 0 0x0) = box30328_12_gram320_left :=
  run_from_zero row30328Orientation.signs 0 box30328_12_gram320_left

private def box30328_12_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram320_left 0 0 5 7 (-140054615874931) false).map Grid.toRows)
private def box30328_12_gram321_left : Option (Grid 12) := box30328_12_gram321_leftRows.map Grid.ofRows
private theorem box30328_12_gram321_left_eq : splitChild? row30328Orientation.signs box30328_12_gram320_left 0 0 5 7 (-140054615874931) false = box30328_12_gram321_left := by decide +kernel

private def box30328_12_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram320_left 0 0 5 7 (-140054615874931) true).map Grid.toRows)
private def box30328_12_gram321_right : Option (Grid 12) := box30328_12_gram321_rightRows.map Grid.ofRows
private theorem box30328_12_gram321_right_eq : splitChild? row30328Orientation.signs box30328_12_gram320_left 0 0 5 7 (-140054615874931) true = box30328_12_gram321_right := by decide +kernel

private def box30328_12_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram321_left.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_12_gram322_run0 : Option (Grid 12) := box30328_12_gram322_run0Rows.map Grid.ofRows
private theorem box30328_12_gram322_run0_eq : (box30328_12_gram321_left.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_12_gram322_run0 := by decide +kernel

private theorem box30328_12_gram322_run : box30328_12_gram321_left.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_12_gram322_run0 :=
  box30328_12_gram322_run0_eq

private def box30328_12_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram322_run0 0 0 0 5 (124759481587751) false).map Grid.toRows)
private def box30328_12_gram322_left : Option (Grid 12) := box30328_12_gram322_leftRows.map Grid.ofRows
private theorem box30328_12_gram322_left_eq : splitChild? row30328Orientation.signs box30328_12_gram322_run0 0 0 0 5 (124759481587751) false = box30328_12_gram322_left := by decide +kernel

private def box30328_12_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram322_run0 0 0 0 5 (124759481587751) true).map Grid.toRows)
private def box30328_12_gram322_right : Option (Grid 12) := box30328_12_gram322_rightRows.map Grid.ofRows
private theorem box30328_12_gram322_right_eq : splitChild? row30328Orientation.signs box30328_12_gram322_run0 0 0 0 5 (124759481587751) true = box30328_12_gram322_right := by decide +kernel

private def box30328_12_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram322_left.bind (run row30328Orientation.signs 16 0x72a0a07272a0a07272a0a07272a0a07272a071a5a051a1b771a5712031202150))).map Grid.toRows)
private def box30328_12_gram323_run0 : Option (Grid 12) := box30328_12_gram323_run0Rows.map Grid.ofRows
private theorem box30328_12_gram323_run0_eq : (box30328_12_gram322_left.bind (run row30328Orientation.signs 16 0x72a0a07272a0a07272a0a07272a0a07272a071a5a051a1b771a5712031202150)) = box30328_12_gram323_run0 := by decide +kernel

private theorem box30328_12_gram323_run : box30328_12_gram322_left.bind (run row30328Orientation.signs 16 0x72a0a07272a0a07272a0a07272a0a07272a071a5a051a1b771a5712031202150) = box30328_12_gram323_run0 :=
  box30328_12_gram323_run0_eq

private def box30328_12_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram323_run0 0 0 0 7 (124759481587751) false).map Grid.toRows)
private def box30328_12_gram323_left : Option (Grid 12) := box30328_12_gram323_leftRows.map Grid.ofRows
private theorem box30328_12_gram323_left_eq : splitChild? row30328Orientation.signs box30328_12_gram323_run0 0 0 0 7 (124759481587751) false = box30328_12_gram323_left := by decide +kernel

private def box30328_12_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram323_run0 0 0 0 7 (124759481587751) true).map Grid.toRows)
private def box30328_12_gram323_right : Option (Grid 12) := box30328_12_gram323_rightRows.map Grid.ofRows
private theorem box30328_12_gram323_right_eq : splitChild? row30328Orientation.signs box30328_12_gram323_run0 0 0 0 7 (124759481587751) true = box30328_12_gram323_right := by decide +kernel

private def box30328_12_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram323_left.bind (run row30328Orientation.signs 30 0x85636372653272515370715071305320321063b853b731708650b3107210b1a571a5b073b3a26572a3726372a17231726072b052b271327071207210))).map Grid.toRows)
private def box30328_12_gram324_run0 : Option (Grid 12) := box30328_12_gram324_run0Rows.map Grid.ofRows
private theorem box30328_12_gram324_run0_eq : (box30328_12_gram323_left.bind (run row30328Orientation.signs 30 0x85636372653272515370715071305320321063b853b731708650b3107210b1a571a5b073b3a26572a3726372a17231726072b052b271327071207210)) = box30328_12_gram324_run0 := by decide +kernel

private theorem box30328_12_gram324_run : box30328_12_gram323_left.bind (run row30328Orientation.signs 30 0x85636372653272515370715071305320321063b853b731708650b3107210b1a571a5b073b3a26572a3726372a17231726072b052b271327071207210) = box30328_12_gram324_run0 :=
  box30328_12_gram324_run0_eq

def box30328_12_gram324 : Tree 12 := .close 30 0x85636372653272515370715071305320321063b853b731708650b3107210b1a571a5b073b3a26572a3726372a17231726072b052b271327071207210
private theorem box30328_12_gram324_checked : box30328_12_gram324.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram323_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram324_run (by decide +kernel)

private def box30328_12_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram323_right.bind (run row30328Orientation.signs 32 0x87628732763272a08650321063b882b6a2538253805331708650b3105310b210321053b731b7b3a5b1a571a5a175b0736572a372a172a0726072b052b27172a03270823053207120721053b771a5a0738073b3a2a372a172a07232707230))).map Grid.toRows)
private def box30328_12_gram325_run0 : Option (Grid 12) := box30328_12_gram325_run0Rows.map Grid.ofRows
private theorem box30328_12_gram325_run0_eq : (box30328_12_gram323_right.bind (run row30328Orientation.signs 32 0x87628732763272a08650321063b882b6a2538253805331708650b3105310b210321053b731b7b3a5b1a571a5a175b0736572a372a172a0726072b052b27172a03270823053207120721053b771a5a0738073b3a2a372a172a07232707230)) = box30328_12_gram325_run0 := by decide +kernel

private def box30328_12_gram325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram325_run0.bind (run row30328Orientation.signs 15 0x87628732763272a08650321063b882b6a2538253805331708650b3105310))).map Grid.toRows)
private def box30328_12_gram325_run32 : Option (Grid 12) := box30328_12_gram325_run32Rows.map Grid.ofRows
private theorem box30328_12_gram325_run32_eq : (box30328_12_gram325_run0.bind (run row30328Orientation.signs 15 0x87628732763272a08650321063b882b6a2538253805331708650b3105310)) = box30328_12_gram325_run32 := by decide +kernel

private theorem box30328_12_gram325_run : box30328_12_gram323_right.bind (run row30328Orientation.signs 47 0x87628732763272a08650321063b882b6a2538253805331708650b3105310b210321053b731b7b3a5b1a571a5a175b0736572a372a172a0726072b052b27172a03270823053207120721053b771a5a0738073b3a2a372a172a07232707230) = box30328_12_gram325_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x87628732763272a08650321063b882b6a2538253805331708650b3105310b210321053b731b7b3a5b1a571a5a175b0736572a372a172a0726072b052b27172a03270823053207120721053b771a5a0738073b3a2a372a172a07232707230 box30328_12_gram325_run0_eq (box30328_12_gram325_run32_eq)

def box30328_12_gram325 : Tree 12 := .close 47 0x87628732763272a08650321063b882b6a2538253805331708650b3105310b210321053b731b7b3a5b1a571a5a175b0736572a372a172a0726072b052b27172a03270823053207120721053b771a5a0738073b3a2a372a172a07232707230
private theorem box30328_12_gram325_checked : box30328_12_gram325.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram323_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram325_run (by decide +kernel)

def box30328_12_gram323 : Tree 12 := .split 16 0x72a0a07272a0a07272a0a07272a0a07272a071a5a051a1b771a5712031202150 0 7 (124759481587751) box30328_12_gram324 box30328_12_gram325
private theorem box30328_12_gram323_checked : box30328_12_gram323.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram322_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram323_run box30328_12_gram323_left_eq box30328_12_gram323_right_eq box30328_12_gram324_checked box30328_12_gram325_checked

private def box30328_12_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram322_right.bind (run row30328Orientation.signs 10 0x72a0a0b571a5b05271203120b210b0a5b0522150))).map Grid.toRows)
private def box30328_12_gram326_run0 : Option (Grid 12) := box30328_12_gram326_run0Rows.map Grid.ofRows
private theorem box30328_12_gram326_run0_eq : (box30328_12_gram322_right.bind (run row30328Orientation.signs 10 0x72a0a0b571a5b05271203120b210b0a5b0522150)) = box30328_12_gram326_run0 := by decide +kernel

private theorem box30328_12_gram326_run : box30328_12_gram322_right.bind (run row30328Orientation.signs 10 0x72a0a0b571a5b05271203120b210b0a5b0522150) = box30328_12_gram326_run0 :=
  box30328_12_gram326_run0_eq

private def box30328_12_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram326_run0 0 0 0 7 (124759481587751) false).map Grid.toRows)
private def box30328_12_gram326_left : Option (Grid 12) := box30328_12_gram326_leftRows.map Grid.ofRows
private theorem box30328_12_gram326_left_eq : splitChild? row30328Orientation.signs box30328_12_gram326_run0 0 0 0 7 (124759481587751) false = box30328_12_gram326_left := by decide +kernel

private def box30328_12_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram326_run0 0 0 0 7 (124759481587751) true).map Grid.toRows)
private def box30328_12_gram326_right : Option (Grid 12) := box30328_12_gram326_rightRows.map Grid.ofRows
private theorem box30328_12_gram326_right_eq : splitChild? row30328Orientation.signs box30328_12_gram326_run0 0 0 0 7 (124759481587751) true = box30328_12_gram326_right := by decide +kernel

private def box30328_12_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram326_left.bind (run row30328Orientation.signs 32 0x8762873282b6867587a3a8538253a37265b065a072a053203210a8b753b7b073a253607272a031708230b3105310321053a7a3723172a072b052b271b071a0513270721071a5a17272a07120))).map Grid.toRows)
private def box30328_12_gram327_run0 : Option (Grid 12) := box30328_12_gram327_run0Rows.map Grid.ofRows
private theorem box30328_12_gram327_run0_eq : (box30328_12_gram326_left.bind (run row30328Orientation.signs 32 0x8762873282b6867587a3a8538253a37265b065a072a053203210a8b753b7b073a253607272a031708230b3105310321053a7a3723172a072b052b271b071a0513270721071a5a17272a07120)) = box30328_12_gram327_run0 := by decide +kernel

private def box30328_12_gram327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram327_run0.bind (run row30328Orientation.signs 6 0x8762873282b6867587a3a853))).map Grid.toRows)
private def box30328_12_gram327_run32 : Option (Grid 12) := box30328_12_gram327_run32Rows.map Grid.ofRows
private theorem box30328_12_gram327_run32_eq : (box30328_12_gram327_run0.bind (run row30328Orientation.signs 6 0x8762873282b6867587a3a853)) = box30328_12_gram327_run32 := by decide +kernel

private theorem box30328_12_gram327_run : box30328_12_gram326_left.bind (run row30328Orientation.signs 38 0x8762873282b6867587a3a8538253a37265b065a072a053203210a8b753b7b073a253607272a031708230b3105310321053a7a3723172a072b052b271b071a0513270721071a5a17272a07120) = box30328_12_gram327_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x8762873282b6867587a3a8538253a37265b065a072a053203210a8b753b7b073a253607272a031708230b3105310321053a7a3723172a072b052b271b071a0513270721071a5a17272a07120 box30328_12_gram327_run0_eq (box30328_12_gram327_run32_eq)

def box30328_12_gram327 : Tree 12 := .close 38 0x8762873282b6867587a3a8538253a37265b065a072a053203210a8b753b7b073a253607272a031708230b3105310321053a7a3723172a072b052b271b071a0513270721071a5a17272a07120
private theorem box30328_12_gram327_checked : box30328_12_gram327.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram326_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram327_run (by decide +kernel)

private def box30328_12_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram326_right.bind (run row30328Orientation.signs 32 0x658386536372653265b05310321063b853b7b073b05265a0b3a0b2a03170865071a5a372a1723172a072607272a0712071a5a07380736572a172a07232707230))).map Grid.toRows)
private def box30328_12_gram328_run0 : Option (Grid 12) := box30328_12_gram328_run0Rows.map Grid.ofRows
private theorem box30328_12_gram328_run0_eq : (box30328_12_gram326_right.bind (run row30328Orientation.signs 32 0x658386536372653265b05310321063b853b7b073b05265a0b3a0b2a03170865071a5a372a1723172a072607272a0712071a5a07380736572a172a07232707230)) = box30328_12_gram328_run0 := by decide +kernel

private theorem box30328_12_gram328_run : box30328_12_gram326_right.bind (run row30328Orientation.signs 32 0x658386536372653265b05310321063b853b7b073b05265a0b3a0b2a03170865071a5a372a1723172a072607272a0712071a5a07380736572a172a07232707230) = box30328_12_gram328_run0 :=
  box30328_12_gram328_run0_eq

def box30328_12_gram328 : Tree 12 := .close 32 0x658386536372653265b05310321063b853b7b073b05265a0b3a0b2a03170865071a5a372a1723172a072607272a0712071a5a07380736572a172a07232707230
private theorem box30328_12_gram328_checked : box30328_12_gram328.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram326_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram328_run (by decide +kernel)

def box30328_12_gram326 : Tree 12 := .split 10 0x72a0a0b571a5b05271203120b210b0a5b0522150 0 7 (124759481587751) box30328_12_gram327 box30328_12_gram328
private theorem box30328_12_gram326_checked : box30328_12_gram326.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram322_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram326_run box30328_12_gram326_left_eq box30328_12_gram326_right_eq box30328_12_gram327_checked box30328_12_gram328_checked

def box30328_12_gram322 : Tree 12 := .split 2 0xa1b5ba75 0 5 (124759481587751) box30328_12_gram323 box30328_12_gram326
private theorem box30328_12_gram322_checked : box30328_12_gram322.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram321_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram322_run box30328_12_gram322_left_eq box30328_12_gram322_right_eq box30328_12_gram323_checked box30328_12_gram326_checked

private def box30328_12_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram321_right.bind (run row30328Orientation.signs 7 0x71a5b210a1b7b3a7b0a7ba757120))).map Grid.toRows)
private def box30328_12_gram329_run0 : Option (Grid 12) := box30328_12_gram329_run0Rows.map Grid.ofRows
private theorem box30328_12_gram329_run0_eq : (box30328_12_gram321_right.bind (run row30328Orientation.signs 7 0x71a5b210a1b7b3a7b0a7ba757120)) = box30328_12_gram329_run0 := by decide +kernel

private theorem box30328_12_gram329_run : box30328_12_gram321_right.bind (run row30328Orientation.signs 7 0x71a5b210a1b7b3a7b0a7ba757120) = box30328_12_gram329_run0 :=
  box30328_12_gram329_run0_eq

private def box30328_12_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram329_run0 0 0 0 5 (124759481587751) false).map Grid.toRows)
private def box30328_12_gram329_left : Option (Grid 12) := box30328_12_gram329_leftRows.map Grid.ofRows
private theorem box30328_12_gram329_left_eq : splitChild? row30328Orientation.signs box30328_12_gram329_run0 0 0 0 5 (124759481587751) false = box30328_12_gram329_left := by decide +kernel

private def box30328_12_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram329_run0 0 0 0 5 (124759481587751) true).map Grid.toRows)
private def box30328_12_gram329_right : Option (Grid 12) := box30328_12_gram329_rightRows.map Grid.ofRows
private theorem box30328_12_gram329_right_eq : splitChild? row30328Orientation.signs box30328_12_gram329_run0 0 0 0 5 (124759481587751) true = box30328_12_gram329_right := by decide +kernel

private def box30328_12_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram329_left.bind (run row30328Orientation.signs 21 0x50717150713031b771a5b3a0a120a0b7b0a7a372b052a0513270a12071203120b2107210a0b7b0522150))).map Grid.toRows)
private def box30328_12_gram330_run0 : Option (Grid 12) := box30328_12_gram330_run0Rows.map Grid.ofRows
private theorem box30328_12_gram330_run0_eq : (box30328_12_gram329_left.bind (run row30328Orientation.signs 21 0x50717150713031b771a5b3a0a120a0b7b0a7a372b052a0513270a12071203120b2107210a0b7b0522150)) = box30328_12_gram330_run0 := by decide +kernel

private theorem box30328_12_gram330_run : box30328_12_gram329_left.bind (run row30328Orientation.signs 21 0x50717150713031b771a5b3a0a120a0b7b0a7a372b052a0513270a12071203120b2107210a0b7b0522150) = box30328_12_gram330_run0 :=
  box30328_12_gram330_run0_eq

def box30328_12_gram330 : Tree 12 := .close 21 0x50717150713031b771a5b3a0a120a0b7b0a7a372b052a0513270a12071203120b2107210a0b7b0522150
private theorem box30328_12_gram330_checked : box30328_12_gram330.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram329_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram330_run (by decide +kernel)

private def box30328_12_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram329_right.bind (run row30328Orientation.signs 32 0x6532321063b853b76587b3a58675875331505310a3b753b7b3a5a372317272a032a05310a0b7a3723172b05272a032a0b210b0a771a5a372a05172a03270a1b7a0b7b05272a071203120b210a0b7b0522150))).map Grid.toRows)
private def box30328_12_gram331_run0 : Option (Grid 12) := box30328_12_gram331_run0Rows.map Grid.ofRows
private theorem box30328_12_gram331_run0_eq : (box30328_12_gram329_right.bind (run row30328Orientation.signs 32 0x6532321063b853b76587b3a58675875331505310a3b753b7b3a5a372317272a032a05310a0b7a3723172b05272a032a0b210b0a771a5a372a05172a03270a1b7a0b7b05272a071203120b210a0b7b0522150)) = box30328_12_gram331_run0 := by decide +kernel

private def box30328_12_gram331_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram331_run0.bind (run row30328Orientation.signs 9 0x6532321063b853b76587b3a5867587533150))).map Grid.toRows)
private def box30328_12_gram331_run32 : Option (Grid 12) := box30328_12_gram331_run32Rows.map Grid.ofRows
private theorem box30328_12_gram331_run32_eq : (box30328_12_gram331_run0.bind (run row30328Orientation.signs 9 0x6532321063b853b76587b3a5867587533150)) = box30328_12_gram331_run32 := by decide +kernel

private theorem box30328_12_gram331_run : box30328_12_gram329_right.bind (run row30328Orientation.signs 41 0x6532321063b853b76587b3a58675875331505310a3b753b7b3a5a372317272a032a05310a0b7a3723172b05272a032a0b210b0a771a5a372a05172a03270a1b7a0b7b05272a071203120b210a0b7b0522150) = box30328_12_gram331_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x6532321063b853b76587b3a58675875331505310a3b753b7b3a5a372317272a032a05310a0b7a3723172b05272a032a0b210b0a771a5a372a05172a03270a1b7a0b7b05272a071203120b210a0b7b0522150 box30328_12_gram331_run0_eq (box30328_12_gram331_run32_eq)

def box30328_12_gram331 : Tree 12 := .close 41 0x6532321063b853b76587b3a58675875331505310a3b753b7b3a5a372317272a032a05310a0b7a3723172b05272a032a0b210b0a771a5a372a05172a03270a1b7a0b7b05272a071203120b210a0b7b0522150
private theorem box30328_12_gram331_checked : box30328_12_gram331.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram329_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram331_run (by decide +kernel)

def box30328_12_gram329 : Tree 12 := .split 7 0x71a5b210a1b7b3a7b0a7ba757120 0 5 (124759481587751) box30328_12_gram330 box30328_12_gram331
private theorem box30328_12_gram329_checked : box30328_12_gram329.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram321_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram329_run box30328_12_gram329_left_eq box30328_12_gram329_right_eq box30328_12_gram330_checked box30328_12_gram331_checked

def box30328_12_gram321 : Tree 12 := .split 0 0x0 5 7 (-140054615874931) box30328_12_gram322 box30328_12_gram329
private theorem box30328_12_gram321_checked : box30328_12_gram321.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram320_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram321_run box30328_12_gram321_left_eq box30328_12_gram321_right_eq box30328_12_gram322_checked box30328_12_gram329_checked

private def box30328_12_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram320_right.bind (run row30328Orientation.signs 30 0x53a76572a372a072607272a03270a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a06372a07272a0a073807332707230))).map Grid.toRows)
private def box30328_12_gram332_run0 : Option (Grid 12) := box30328_12_gram332_run0Rows.map Grid.ofRows
private theorem box30328_12_gram332_run0_eq : (box30328_12_gram320_right.bind (run row30328Orientation.signs 30 0x53a76572a372a072607272a03270a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a06372a07272a0a073807332707230)) = box30328_12_gram332_run0 := by decide +kernel

private theorem box30328_12_gram332_run : box30328_12_gram320_right.bind (run row30328Orientation.signs 30 0x53a76572a372a072607272a03270a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a06372a07272a0a073807332707230) = box30328_12_gram332_run0 :=
  box30328_12_gram332_run0_eq

private def box30328_12_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram332_run0 0 0 5 7 (-140054615874931) false).map Grid.toRows)
private def box30328_12_gram332_left : Option (Grid 12) := box30328_12_gram332_leftRows.map Grid.ofRows
private theorem box30328_12_gram332_left_eq : splitChild? row30328Orientation.signs box30328_12_gram332_run0 0 0 5 7 (-140054615874931) false = box30328_12_gram332_left := by decide +kernel

private def box30328_12_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram332_run0 0 0 5 7 (-140054615874931) true).map Grid.toRows)
private def box30328_12_gram332_right : Option (Grid 12) := box30328_12_gram332_rightRows.map Grid.ofRows
private theorem box30328_12_gram332_right_eq : splitChild? row30328Orientation.signs box30328_12_gram332_run0 0 0 5 7 (-140054615874931) true = box30328_12_gram332_right := by decide +kernel

private def box30328_12_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram332_left.bind (run row30328Orientation.signs 29 0x706363b886536052b3a063706520532053b76073657263b8a372a072b052b3a0b2a072a0637032708650b073b3a2b0526052b2a7b2a5ba756572))).map Grid.toRows)
private def box30328_12_gram333_run0 : Option (Grid 12) := box30328_12_gram333_run0Rows.map Grid.ofRows
private theorem box30328_12_gram333_run0_eq : (box30328_12_gram332_left.bind (run row30328Orientation.signs 29 0x706363b886536052b3a063706520532053b76073657263b8a372a072b052b3a0b2a072a0637032708650b073b3a2b0526052b2a7b2a5ba756572)) = box30328_12_gram333_run0 := by decide +kernel

private theorem box30328_12_gram333_run : box30328_12_gram332_left.bind (run row30328Orientation.signs 29 0x706363b886536052b3a063706520532053b76073657263b8a372a072b052b3a0b2a072a0637032708650b073b3a2b0526052b2a7b2a5ba756572) = box30328_12_gram333_run0 :=
  box30328_12_gram333_run0_eq

def box30328_12_gram333 : Tree 12 := .close 29 0x706363b886536052b3a063706520532053b76073657263b8a372a072b052b3a0b2a072a0637032708650b073b3a2b0526052b2a7b2a5ba756572
private theorem box30328_12_gram333_checked : box30328_12_gram333.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram332_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram333_run (by decide +kernel)

private def box30328_12_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram332_right.bind (run row30328Orientation.signs 32 0x652060b86587b0838073805287328250873082b680b68765b07360738653b0526370865082306520b21063b853b7b2a7b3a5b073807360738650532063b865a7b3a787b5b3a5ba75a372607272a06370327086505320))).map Grid.toRows)
private def box30328_12_gram334_run0 : Option (Grid 12) := box30328_12_gram334_run0Rows.map Grid.ofRows
private theorem box30328_12_gram334_run0_eq : (box30328_12_gram332_right.bind (run row30328Orientation.signs 32 0x652060b86587b0838073805287328250873082b680b68765b07360738653b0526370865082306520b21063b853b7b2a7b3a5b073807360738650532063b865a7b3a787b5b3a5ba75a372607272a06370327086505320)) = box30328_12_gram334_run0 := by decide +kernel

private def box30328_12_gram334_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram334_run0.bind (run row30328Orientation.signs 11 0x652060b86587b0838073805287328250873082b680b6))).map Grid.toRows)
private def box30328_12_gram334_run32 : Option (Grid 12) := box30328_12_gram334_run32Rows.map Grid.ofRows
private theorem box30328_12_gram334_run32_eq : (box30328_12_gram334_run0.bind (run row30328Orientation.signs 11 0x652060b86587b0838073805287328250873082b680b6)) = box30328_12_gram334_run32 := by decide +kernel

private theorem box30328_12_gram334_run : box30328_12_gram332_right.bind (run row30328Orientation.signs 43 0x652060b86587b0838073805287328250873082b680b68765b07360738653b0526370865082306520b21063b853b7b2a7b3a5b073807360738650532063b865a7b3a787b5b3a5ba75a372607272a06370327086505320) = box30328_12_gram334_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x652060b86587b0838073805287328250873082b680b68765b07360738653b0526370865082306520b21063b853b7b2a7b3a5b073807360738650532063b865a7b3a787b5b3a5ba75a372607272a06370327086505320 box30328_12_gram334_run0_eq (box30328_12_gram334_run32_eq)

def box30328_12_gram334 : Tree 12 := .close 43 0x652060b86587b0838073805287328250873082b680b68765b07360738653b0526370865082306520b21063b853b7b2a7b3a5b073807360738650532063b865a7b3a787b5b3a5ba75a372607272a06370327086505320
private theorem box30328_12_gram334_checked : box30328_12_gram334.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram332_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram334_run (by decide +kernel)

def box30328_12_gram332 : Tree 12 := .split 30 0x53a76572a372a072607272a03270a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a06372a07272a0a073807332707230 5 7 (-140054615874931) box30328_12_gram333 box30328_12_gram334
private theorem box30328_12_gram332_checked : box30328_12_gram332.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram320_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram332_run box30328_12_gram332_left_eq box30328_12_gram332_right_eq box30328_12_gram333_checked box30328_12_gram334_checked

def box30328_12_gram320 : Tree 12 := .split 1 0x2150 0 7 (136392300865726) box30328_12_gram321 box30328_12_gram332
theorem box30328_12_gram320_checked : box30328_12_gram320.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram319_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram320_run box30328_12_gram320_left_eq box30328_12_gram320_right_eq box30328_12_gram321_checked box30328_12_gram332_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
