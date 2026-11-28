module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

/-! # Gram checks for row 30328 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_17_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram125_right.bind (run row30328Orientation.signs 4 0xb052a05140512150))).map Grid.toRows)
private def box30328_17_gram139_run0 : Option (Grid 12) := box30328_17_gram139_run0Rows.map Grid.ofRows
private theorem box30328_17_gram139_run0_eq : (box30328_17_gram125_right.bind (run row30328Orientation.signs 4 0xb052a05140512150)) = box30328_17_gram139_run0 := by decide +kernel

private theorem box30328_17_gram139_run : box30328_17_gram125_right.bind (run row30328Orientation.signs 4 0xb052a05140512150) = box30328_17_gram139_run0 :=
  box30328_17_gram139_run0_eq

private def box30328_17_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram139_run0 0 0 5 7 (-185622415560506) false).map Grid.toRows)
private def box30328_17_gram139_left : Option (Grid 12) := box30328_17_gram139_leftRows.map Grid.ofRows
private theorem box30328_17_gram139_left_eq : splitChild? row30328Orientation.signs box30328_17_gram139_run0 0 0 5 7 (-185622415560506) false = box30328_17_gram139_left := by decide +kernel

private def box30328_17_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram139_run0 0 0 5 7 (-185622415560506) true).map Grid.toRows)
private def box30328_17_gram139_right : Option (Grid 12) := box30328_17_gram139_rightRows.map Grid.ofRows
private theorem box30328_17_gram139_right_eq : splitChild? row30328Orientation.signs box30328_17_gram139_run0 0 0 5 7 (-185622415560506) true = box30328_17_gram139_right := by decide +kernel

private def box30328_17_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram139_left.bind (run row30328Orientation.signs 16 0xa3726372327072b571a5a051a1b0b2a072a0a0b5b052a051a1b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_17_gram140_run0 : Option (Grid 12) := box30328_17_gram140_run0Rows.map Grid.ofRows
private theorem box30328_17_gram140_run0_eq : (box30328_17_gram139_left.bind (run row30328Orientation.signs 16 0xa3726372327072b571a5a051a1b0b2a072a0a0b5b052a051a1b5b2a5b0a5ba75)) = box30328_17_gram140_run0 := by decide +kernel

private theorem box30328_17_gram140_run : box30328_17_gram139_left.bind (run row30328Orientation.signs 16 0xa3726372327072b571a5a051a1b0b2a072a0a0b5b052a051a1b5b2a5b0a5ba75) = box30328_17_gram140_run0 :=
  box30328_17_gram140_run0_eq

private def box30328_17_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram140_run0 0 0 0 5 (149506922515527) false).map Grid.toRows)
private def box30328_17_gram140_left : Option (Grid 12) := box30328_17_gram140_leftRows.map Grid.ofRows
private theorem box30328_17_gram140_left_eq : splitChild? row30328Orientation.signs box30328_17_gram140_run0 0 0 0 5 (149506922515527) false = box30328_17_gram140_left := by decide +kernel

private def box30328_17_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram140_run0 0 0 0 5 (149506922515527) true).map Grid.toRows)
private def box30328_17_gram140_right : Option (Grid 12) := box30328_17_gram140_rightRows.map Grid.ofRows
private theorem box30328_17_gram140_right_eq : splitChild? row30328Orientation.signs box30328_17_gram140_run0 0 0 0 5 (149506922515527) true = box30328_17_gram140_right := by decide +kernel

private def box30328_17_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram140_left.bind (run row30328Orientation.signs 19 0x92a6a6b031b7a8b5a0b5b0a5a672607271b0b3a072a0ba70a0b5b0a5a372b052a05132a02150))).map Grid.toRows)
private def box30328_17_gram141_run0 : Option (Grid 12) := box30328_17_gram141_run0Rows.map Grid.ofRows
private theorem box30328_17_gram141_run0_eq : (box30328_17_gram140_left.bind (run row30328Orientation.signs 19 0x92a6a6b031b7a8b5a0b5b0a5a672607271b0b3a072a0ba70a0b5b0a5a372b052a05132a02150)) = box30328_17_gram141_run0 := by decide +kernel

private theorem box30328_17_gram141_run : box30328_17_gram140_left.bind (run row30328Orientation.signs 19 0x92a6a6b031b7a8b5a0b5b0a5a672607271b0b3a072a0ba70a0b5b0a5a372b052a05132a02150) = box30328_17_gram141_run0 :=
  box30328_17_gram141_run0_eq

private def box30328_17_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram141_run0 0 0 0 7 (80379861973070) false).map Grid.toRows)
private def box30328_17_gram141_left : Option (Grid 12) := box30328_17_gram141_leftRows.map Grid.ofRows
private theorem box30328_17_gram141_left_eq : splitChild? row30328Orientation.signs box30328_17_gram141_run0 0 0 0 7 (80379861973070) false = box30328_17_gram141_left := by decide +kernel

private def box30328_17_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram141_run0 0 0 0 7 (80379861973070) true).map Grid.toRows)
private def box30328_17_gram141_right : Option (Grid 12) := box30328_17_gram141_rightRows.map Grid.ofRows
private theorem box30328_17_gram141_right_eq : splitChild? row30328Orientation.signs box30328_17_gram141_run0 0 0 0 7 (80379861973070) true = box30328_17_gram141_right := by decide +kernel

private def box30328_17_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram141_left.bind (run row30328Orientation.signs 32 0x61877196876581946194918497a2987291728172617287326532643187b076b097a072a0317061a963b843b882b680b692a6807387538653a25390a2a672a37263729172617260726052a6b076b065b0a1b071b0b2a072a0a250b1505310321053b792a6a0b5b0a597a2a6726072a6b072a0ba70b370a2703170))).map Grid.toRows)
private def box30328_17_gram142_run0 : Option (Grid 12) := box30328_17_gram142_run0Rows.map Grid.ofRows
private theorem box30328_17_gram142_run0_eq : (box30328_17_gram141_left.bind (run row30328Orientation.signs 32 0x61877196876581946194918497a2987291728172617287326532643187b076b097a072a0317061a963b843b882b680b692a6807387538653a25390a2a672a37263729172617260726052a6b076b065b0a1b071b0b2a072a0a250b1505310321053b792a6a0b5b0a597a2a6726072a6b072a0ba70b370a2703170)) = box30328_17_gram142_run0 := by decide +kernel

private def box30328_17_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram142_run0.bind (run row30328Orientation.signs 29 0x61877196876581946194918497a2987291728172617287326532643187b076b097a072a0317061a963b843b882b680b692a6807387538653a253))).map Grid.toRows)
private def box30328_17_gram142_run32 : Option (Grid 12) := box30328_17_gram142_run32Rows.map Grid.ofRows
private theorem box30328_17_gram142_run32_eq : (box30328_17_gram142_run0.bind (run row30328Orientation.signs 29 0x61877196876581946194918497a2987291728172617287326532643187b076b097a072a0317061a963b843b882b680b692a6807387538653a253)) = box30328_17_gram142_run32 := by decide +kernel

private theorem box30328_17_gram142_run : box30328_17_gram141_left.bind (run row30328Orientation.signs 61 0x61877196876581946194918497a2987291728172617287326532643187b076b097a072a0317061a963b843b882b680b692a6807387538653a25390a2a672a37263729172617260726052a6b076b065b0a1b071b0b2a072a0a250b1505310321053b792a6a0b5b0a597a2a6726072a6b072a0ba70b370a2703170) = box30328_17_gram142_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x61877196876581946194918497a2987291728172617287326532643187b076b097a072a0317061a963b843b882b680b692a6807387538653a25390a2a672a37263729172617260726052a6b076b065b0a1b071b0b2a072a0a250b1505310321053b792a6a0b5b0a597a2a6726072a6b072a0ba70b370a2703170 box30328_17_gram142_run0_eq (box30328_17_gram142_run32_eq)

def box30328_17_gram142 : Tree 12 := .close 61 0x61877196876581946194918497a2987291728172617287326532643187b076b097a072a0317061a963b843b882b680b692a6807387538653a25390a2a672a37263729172617260726052a6b076b065b0a1b071b0b2a072a0a250b1505310321053b792a6a0b5b0a597a2a6726072a6b072a0ba70b370a2703170
private theorem box30328_17_gram142_checked : box30328_17_gram142.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram141_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram142_run (by decide +kernel)

private def box30328_17_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram141_right.bind (run row30328Orientation.signs 32 0xa085a0848073a87280528532408187b072a0a480a870a850873081308276807386538052653287b0873063b882b680738653a25387628052653263b882b6867282b6825386a082738073a8538753a3725310321053b787b3b37063703170))).map Grid.toRows)
private def box30328_17_gram143_run0 : Option (Grid 12) := box30328_17_gram143_run0Rows.map Grid.ofRows
private theorem box30328_17_gram143_run0_eq : (box30328_17_gram141_right.bind (run row30328Orientation.signs 32 0xa085a0848073a87280528532408187b072a0a480a870a850873081308276807386538052653287b0873063b882b680738653a25387628052653263b882b6867282b6825386a082738073a8538753a3725310321053b787b3b37063703170)) = box30328_17_gram143_run0 := by decide +kernel

private def box30328_17_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram143_run0.bind (run row30328Orientation.signs 15 0xa085a0848073a87280528532408187b072a0a480a870a850873081308276))).map Grid.toRows)
private def box30328_17_gram143_run32 : Option (Grid 12) := box30328_17_gram143_run32Rows.map Grid.ofRows
private theorem box30328_17_gram143_run32_eq : (box30328_17_gram143_run0.bind (run row30328Orientation.signs 15 0xa085a0848073a87280528532408187b072a0a480a870a850873081308276)) = box30328_17_gram143_run32 := by decide +kernel

private theorem box30328_17_gram143_run : box30328_17_gram141_right.bind (run row30328Orientation.signs 47 0xa085a0848073a87280528532408187b072a0a480a870a850873081308276807386538052653287b0873063b882b680738653a25387628052653263b882b6867282b6825386a082738073a8538753a3725310321053b787b3b37063703170) = box30328_17_gram143_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0xa085a0848073a87280528532408187b072a0a480a870a850873081308276807386538052653287b0873063b882b680738653a25387628052653263b882b6867282b6825386a082738073a8538753a3725310321053b787b3b37063703170 box30328_17_gram143_run0_eq (box30328_17_gram143_run32_eq)

def box30328_17_gram143 : Tree 12 := .close 47 0xa085a0848073a87280528532408187b072a0a480a870a850873081308276807386538052653287b0873063b882b680738653a25387628052653263b882b6867282b6825386a082738073a8538753a3725310321053b787b3b37063703170
private theorem box30328_17_gram143_checked : box30328_17_gram143.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram141_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram143_run (by decide +kernel)

def box30328_17_gram141 : Tree 12 := .split 19 0x92a6a6b031b7a8b5a0b5b0a5a672607271b0b3a072a0ba70a0b5b0a5a372b052a05132a02150 0 7 (80379861973070) box30328_17_gram142 box30328_17_gram143
private theorem box30328_17_gram141_checked : box30328_17_gram141.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram140_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram141_run box30328_17_gram141_left_eq box30328_17_gram141_right_eq box30328_17_gram142_checked box30328_17_gram143_checked

private def box30328_17_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram140_right.bind (run row30328Orientation.signs 25 0x71b032a065b2a372b2a072a032a0a0b5b0a5a3726072b052a051a1b0b3a0b2a072a032a0a370a0b5b0a5b052b271a0512150))).map Grid.toRows)
private def box30328_17_gram144_run0 : Option (Grid 12) := box30328_17_gram144_run0Rows.map Grid.ofRows
private theorem box30328_17_gram144_run0_eq : (box30328_17_gram140_right.bind (run row30328Orientation.signs 25 0x71b032a065b2a372b2a072a032a0a0b5b0a5a3726072b052a051a1b0b3a0b2a072a032a0a370a0b5b0a5b052b271a0512150)) = box30328_17_gram144_run0 := by decide +kernel

private theorem box30328_17_gram144_run : box30328_17_gram140_right.bind (run row30328Orientation.signs 25 0x71b032a065b2a372b2a072a032a0a0b5b0a5a3726072b052a051a1b0b3a0b2a072a032a0a370a0b5b0a5b052b271a0512150) = box30328_17_gram144_run0 :=
  box30328_17_gram144_run0_eq

private def box30328_17_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram144_run0 0 0 0 7 (80379861973070) false).map Grid.toRows)
private def box30328_17_gram144_left : Option (Grid 12) := box30328_17_gram144_leftRows.map Grid.ofRows
private theorem box30328_17_gram144_left_eq : splitChild? row30328Orientation.signs box30328_17_gram144_run0 0 0 0 7 (80379861973070) false = box30328_17_gram144_left := by decide +kernel

private def box30328_17_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram144_run0 0 0 0 7 (80379861973070) true).map Grid.toRows)
private def box30328_17_gram144_right : Option (Grid 12) := box30328_17_gram144_rightRows.map Grid.ofRows
private theorem box30328_17_gram144_right_eq : splitChild? row30328Orientation.signs box30328_17_gram144_run0 0 0 0 7 (80379861973070) true = box30328_17_gram144_right := by decide +kernel

private def box30328_17_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram144_left.bind (run row30328Orientation.signs 32 0x61878194987286729172817261728762873271b097a072a032a082b68653825390a2a37263b892a6a0b5867382738753a253a672a372a051a6b065b0a1b061b072a0ba7063705310321053b731b7a0b5b0a587b36072b052b271a051a1b071b072a0ba70b37031703120))).map Grid.toRows)
private def box30328_17_gram145_run0 : Option (Grid 12) := box30328_17_gram145_run0Rows.map Grid.ofRows
private theorem box30328_17_gram145_run0_eq : (box30328_17_gram144_left.bind (run row30328Orientation.signs 32 0x61878194987286729172817261728762873271b097a072a032a082b68653825390a2a37263b892a6a0b5867382738753a253a672a372a051a6b065b0a1b061b072a0ba7063705310321053b731b7a0b5b0a587b36072b052b271a051a1b071b072a0ba70b37031703120)) = box30328_17_gram145_run0 := by decide +kernel

private def box30328_17_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram145_run0.bind (run row30328Orientation.signs 21 0x61878194987286729172817261728762873271b097a072a032a082b68653825390a2a37263b892a6a0b5))).map Grid.toRows)
private def box30328_17_gram145_run32 : Option (Grid 12) := box30328_17_gram145_run32Rows.map Grid.ofRows
private theorem box30328_17_gram145_run32_eq : (box30328_17_gram145_run0.bind (run row30328Orientation.signs 21 0x61878194987286729172817261728762873271b097a072a032a082b68653825390a2a37263b892a6a0b5)) = box30328_17_gram145_run32 := by decide +kernel

private theorem box30328_17_gram145_run : box30328_17_gram144_left.bind (run row30328Orientation.signs 53 0x61878194987286729172817261728762873271b097a072a032a082b68653825390a2a37263b892a6a0b5867382738753a253a672a372a051a6b065b0a1b061b072a0ba7063705310321053b731b7a0b5b0a587b36072b052b271a051a1b071b072a0ba70b37031703120) = box30328_17_gram145_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x61878194987286729172817261728762873271b097a072a032a082b68653825390a2a37263b892a6a0b5867382738753a253a672a372a051a6b065b0a1b061b072a0ba7063705310321053b731b7a0b5b0a587b36072b052b271a051a1b071b072a0ba70b37031703120 box30328_17_gram145_run0_eq (box30328_17_gram145_run32_eq)

def box30328_17_gram145 : Tree 12 := .close 53 0x61878194987286729172817261728762873271b097a072a032a082b68653825390a2a37263b892a6a0b5867382738753a253a672a372a051a6b065b0a1b061b072a0ba7063705310321053b731b7a0b5b0a587b36072b052b271a051a1b071b072a0ba70b37031703120
private theorem box30328_17_gram145_checked : box30328_17_gram145.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram144_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram145_run (by decide +kernel)

private def box30328_17_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram144_right.bind (run row30328Orientation.signs 22 0x8750873080738753805253b782b68653825365b063b88673827387536372607232a0b370a370637053707250))).map Grid.toRows)
private def box30328_17_gram146_run0 : Option (Grid 12) := box30328_17_gram146_run0Rows.map Grid.ofRows
private theorem box30328_17_gram146_run0_eq : (box30328_17_gram144_right.bind (run row30328Orientation.signs 22 0x8750873080738753805253b782b68653825365b063b88673827387536372607232a0b370a370637053707250)) = box30328_17_gram146_run0 := by decide +kernel

private theorem box30328_17_gram146_run : box30328_17_gram144_right.bind (run row30328Orientation.signs 22 0x8750873080738753805253b782b68653825365b063b88673827387536372607232a0b370a370637053707250) = box30328_17_gram146_run0 :=
  box30328_17_gram146_run0_eq

def box30328_17_gram146 : Tree 12 := .close 22 0x8750873080738753805253b782b68653825365b063b88673827387536372607232a0b370a370637053707250
private theorem box30328_17_gram146_checked : box30328_17_gram146.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram144_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram146_run (by decide +kernel)

def box30328_17_gram144 : Tree 12 := .split 25 0x71b032a065b2a372b2a072a032a0a0b5b0a5a3726072b052a051a1b0b3a0b2a072a032a0a370a0b5b0a5b052b271a0512150 0 7 (80379861973070) box30328_17_gram145 box30328_17_gram146
private theorem box30328_17_gram144_checked : box30328_17_gram144.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram140_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram144_run box30328_17_gram144_left_eq box30328_17_gram144_right_eq box30328_17_gram145_checked box30328_17_gram146_checked

def box30328_17_gram140 : Tree 12 := .split 16 0xa3726372327072b571a5a051a1b0b2a072a0a0b5b052a051a1b5b2a5b0a5ba75 0 5 (149506922515527) box30328_17_gram141 box30328_17_gram144
private theorem box30328_17_gram140_checked : box30328_17_gram140.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram139_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram140_run box30328_17_gram140_left_eq box30328_17_gram140_right_eq box30328_17_gram141_checked box30328_17_gram144_checked

private def box30328_17_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram139_right.bind (run row30328Orientation.signs 32 0xa8b753b792a6a372a0726072b052b071a051a6b0a1b071b0b2a032a0a672a37272a032a0ba70b370a372a072b052b071a05187b0a1b071b065a0b3a0b2a072a032a0a670317031b7a372a0726072b052b271b071a051a1b071b0b3a072a032a0a37072b571a5a072b052b271b071a051a1b071b072a0712072b571a5b0a5a072a051a1b0b2a072a0b0a5a072b052a05172a072b5a1b5a0b5b2a5ba75))).map Grid.toRows)
private def box30328_17_gram147_run0 : Option (Grid 12) := box30328_17_gram147_run0Rows.map Grid.ofRows
private theorem box30328_17_gram147_run0_eq : (box30328_17_gram139_right.bind (run row30328Orientation.signs 32 0xa8b753b792a6a372a0726072b052b071a051a6b0a1b071b0b2a032a0a672a37272a032a0ba70b370a372a072b052b071a05187b0a1b071b065a0b3a0b2a072a032a0a670317031b7a372a0726072b052b271b071a051a1b071b0b3a072a032a0a37072b571a5a072b052b271b071a051a1b071b072a0712072b571a5b0a5a072a051a1b0b2a072a0b0a5a072b052a05172a072b5a1b5a0b5b2a5ba75)) = box30328_17_gram147_run0 := by decide +kernel

private def box30328_17_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram147_run0.bind (run row30328Orientation.signs 32 0xa8b753b792a6a372a0726072b052b071a051a6b0a1b071b0b2a032a0a672a37272a032a0ba70b370a372a072b052b071a05187b0a1b071b065a0b3a0b2a072a032a0a670317031b7a372a0726072b052b271b071a051a1b071b0b3a0))).map Grid.toRows)
private def box30328_17_gram147_run32 : Option (Grid 12) := box30328_17_gram147_run32Rows.map Grid.ofRows
private theorem box30328_17_gram147_run32_eq : (box30328_17_gram147_run0.bind (run row30328Orientation.signs 32 0xa8b753b792a6a372a0726072b052b071a051a6b0a1b071b0b2a032a0a672a37272a032a0ba70b370a372a072b052b071a05187b0a1b071b065a0b3a0b2a072a032a0a670317031b7a372a0726072b052b271b071a051a1b071b0b3a0)) = box30328_17_gram147_run32 := by decide +kernel

private def box30328_17_gram147_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram147_run32.bind (run row30328Orientation.signs 14 0xa8b753b792a6a372a0726072b052b071a051a6b0a1b071b0b2a032a0))).map Grid.toRows)
private def box30328_17_gram147_run64 : Option (Grid 12) := box30328_17_gram147_run64Rows.map Grid.ofRows
private theorem box30328_17_gram147_run64_eq : (box30328_17_gram147_run32.bind (run row30328Orientation.signs 14 0xa8b753b792a6a372a0726072b052b071a051a6b0a1b071b0b2a032a0)) = box30328_17_gram147_run64 := by decide +kernel

private theorem box30328_17_gram147_run : box30328_17_gram139_right.bind (run row30328Orientation.signs 78 0xa8b753b792a6a372a0726072b052b071a051a6b0a1b071b0b2a032a0a672a37272a032a0ba70b370a372a072b052b071a05187b0a1b071b065a0b3a0b2a072a032a0a670317031b7a372a0726072b052b271b071a051a1b071b0b3a072a032a0a37072b571a5a072b052b271b071a051a1b071b072a0712072b571a5b0a5a072a051a1b0b2a072a0b0a5a072b052a05172a072b5a1b5a0b5b2a5ba75) = box30328_17_gram147_run64 :=
  run_from_eq row30328Orientation.signs 32 46 0xa8b753b792a6a372a0726072b052b071a051a6b0a1b071b0b2a032a0a672a37272a032a0ba70b370a372a072b052b071a05187b0a1b071b065a0b3a0b2a072a032a0a670317031b7a372a0726072b052b271b071a051a1b071b0b3a072a032a0a37072b571a5a072b052b271b071a051a1b071b072a0712072b571a5b0a5a072a051a1b0b2a072a0b0a5a072b052a05172a072b5a1b5a0b5b2a5ba75 box30328_17_gram147_run0_eq (run_from_eq row30328Orientation.signs 32 14 0xa8b753b792a6a372a0726072b052b071a051a6b0a1b071b0b2a032a0a672a37272a032a0ba70b370a372a072b052b071a05187b0a1b071b065a0b3a0b2a072a032a0a670317031b7a372a0726072b052b271b071a051a1b071b0b3a0 box30328_17_gram147_run32_eq (box30328_17_gram147_run64_eq))

private def box30328_17_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram147_run64 0 0 0 5 (149506922515527) false).map Grid.toRows)
private def box30328_17_gram147_left : Option (Grid 12) := box30328_17_gram147_leftRows.map Grid.ofRows
private theorem box30328_17_gram147_left_eq : splitChild? row30328Orientation.signs box30328_17_gram147_run64 0 0 0 5 (149506922515527) false = box30328_17_gram147_left := by decide +kernel

private def box30328_17_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram147_run64 0 0 0 5 (149506922515527) true).map Grid.toRows)
private def box30328_17_gram147_right : Option (Grid 12) := box30328_17_gram147_rightRows.map Grid.ofRows
private theorem box30328_17_gram147_right_eq : splitChild? row30328Orientation.signs box30328_17_gram147_run64 0 0 0 5 (149506922515527) true = box30328_17_gram147_right := by decide +kernel

private def box30328_17_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram147_left.bind (run row30328Orientation.signs 32 0x61878194865398726372917281726172873271b097a032a053b782b692a687658673827363a290a2a6726572a3726372a6b072a032a0ba70b370a270b1708765b052a05165b021505310))).map Grid.toRows)
private def box30328_17_gram148_run0 : Option (Grid 12) := box30328_17_gram148_run0Rows.map Grid.ofRows
private theorem box30328_17_gram148_run0_eq : (box30328_17_gram147_left.bind (run row30328Orientation.signs 32 0x61878194865398726372917281726172873271b097a032a053b782b692a687658673827363a290a2a6726572a3726372a6b072a032a0ba70b370a270b1708765b052a05165b021505310)) = box30328_17_gram148_run0 := by decide +kernel

private def box30328_17_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram148_run0.bind (run row30328Orientation.signs 5 0x61878194865398726372))).map Grid.toRows)
private def box30328_17_gram148_run32 : Option (Grid 12) := box30328_17_gram148_run32Rows.map Grid.ofRows
private theorem box30328_17_gram148_run32_eq : (box30328_17_gram148_run0.bind (run row30328Orientation.signs 5 0x61878194865398726372)) = box30328_17_gram148_run32 := by decide +kernel

private theorem box30328_17_gram148_run : box30328_17_gram147_left.bind (run row30328Orientation.signs 37 0x61878194865398726372917281726172873271b097a032a053b782b692a687658673827363a290a2a6726572a3726372a6b072a032a0ba70b370a270b1708765b052a05165b021505310) = box30328_17_gram148_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x61878194865398726372917281726172873271b097a032a053b782b692a687658673827363a290a2a6726572a3726372a6b072a032a0ba70b370a270b1708765b052a05165b021505310 box30328_17_gram148_run0_eq (box30328_17_gram148_run32_eq)

def box30328_17_gram148 : Tree 12 := .close 37 0x61878194865398726372917281726172873271b097a032a053b782b692a687658673827363a290a2a6726572a3726372a6b072a032a0ba70b370a270b1708765b052a05165b021505310
private theorem box30328_17_gram148_checked : box30328_17_gram148.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram147_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram148_run (by decide +kernel)

private def box30328_17_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram147_right.bind (run row30328Orientation.signs 32 0x2187728671868276768587658194658386538253538298726372917281726172876287328532653271b072a032a061a963b882b692a68653a253825397a2a6726572a3726372a1729172a072b052b271a051a6b065b071b086a072a032a0ba7063b853b792a6867382738073a8538753a25397a2a3726372a172b052b271a051a6b0a1b071b072a032a0ba70b37021505310))).map Grid.toRows)
private def box30328_17_gram149_run0 : Option (Grid 12) := box30328_17_gram149_run0Rows.map Grid.ofRows
private theorem box30328_17_gram149_run0_eq : (box30328_17_gram147_right.bind (run row30328Orientation.signs 32 0x2187728671868276768587658194658386538253538298726372917281726172876287328532653271b072a032a061a963b882b692a68653a253825397a2a6726572a3726372a1729172a072b052b271a051a6b065b071b086a072a032a0ba7063b853b792a6867382738073a8538753a25397a2a3726372a172b052b271a051a6b0a1b071b072a032a0ba70b37021505310)) = box30328_17_gram149_run0 := by decide +kernel

private def box30328_17_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram149_run0.bind (run row30328Orientation.signs 32 0x2187728671868276768587658194658386538253538298726372917281726172876287328532653271b072a032a061a963b882b692a68653a253825397a2a6726572a3726372a1729172a072b052b271a051))).map Grid.toRows)
private def box30328_17_gram149_run32 : Option (Grid 12) := box30328_17_gram149_run32Rows.map Grid.ofRows
private theorem box30328_17_gram149_run32_eq : (box30328_17_gram149_run0.bind (run row30328Orientation.signs 32 0x2187728671868276768587658194658386538253538298726372917281726172876287328532653271b072a032a061a963b882b692a68653a253825397a2a6726572a3726372a1729172a072b052b271a051)) = box30328_17_gram149_run32 := by decide +kernel

private def box30328_17_gram149_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram149_run32.bind (run row30328Orientation.signs 9 0x218772867186827676858765819465838653))).map Grid.toRows)
private def box30328_17_gram149_run64 : Option (Grid 12) := box30328_17_gram149_run64Rows.map Grid.ofRows
private theorem box30328_17_gram149_run64_eq : (box30328_17_gram149_run32.bind (run row30328Orientation.signs 9 0x218772867186827676858765819465838653)) = box30328_17_gram149_run64 := by decide +kernel

private theorem box30328_17_gram149_run : box30328_17_gram147_right.bind (run row30328Orientation.signs 73 0x2187728671868276768587658194658386538253538298726372917281726172876287328532653271b072a032a061a963b882b692a68653a253825397a2a6726572a3726372a1729172a072b052b271a051a6b065b071b086a072a032a0ba7063b853b792a6867382738073a8538753a25397a2a3726372a172b052b271a051a6b0a1b071b072a032a0ba70b37021505310) = box30328_17_gram149_run64 :=
  run_from_eq row30328Orientation.signs 32 41 0x2187728671868276768587658194658386538253538298726372917281726172876287328532653271b072a032a061a963b882b692a68653a253825397a2a6726572a3726372a1729172a072b052b271a051a6b065b071b086a072a032a0ba7063b853b792a6867382738073a8538753a25397a2a3726372a172b052b271a051a6b0a1b071b072a032a0ba70b37021505310 box30328_17_gram149_run0_eq (run_from_eq row30328Orientation.signs 32 9 0x2187728671868276768587658194658386538253538298726372917281726172876287328532653271b072a032a061a963b882b692a68653a253825397a2a6726572a3726372a1729172a072b052b271a051 box30328_17_gram149_run32_eq (box30328_17_gram149_run64_eq))

def box30328_17_gram149 : Tree 12 := .close 73 0x2187728671868276768587658194658386538253538298726372917281726172876287328532653271b072a032a061a963b882b692a68653a253825397a2a6726572a3726372a1729172a072b052b271a051a6b065b071b086a072a032a0ba7063b853b792a6867382738073a8538753a25397a2a3726372a172b052b271a051a6b0a1b071b072a032a0ba70b37021505310
private theorem box30328_17_gram149_checked : box30328_17_gram149.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram147_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram149_run (by decide +kernel)

def box30328_17_gram147 : Tree 12 := .split 78 0xa8b753b792a6a372a0726072b052b071a051a6b0a1b071b0b2a032a0a672a37272a032a0ba70b370a372a072b052b071a05187b0a1b071b065a0b3a0b2a072a032a0a670317031b7a372a0726072b052b271b071a051a1b071b0b3a072a032a0a37072b571a5a072b052b271b071a051a1b071b072a0712072b571a5b0a5a072a051a1b0b2a072a0b0a5a072b052a05172a072b5a1b5a0b5b2a5ba75 0 5 (149506922515527) box30328_17_gram148 box30328_17_gram149
private theorem box30328_17_gram147_checked : box30328_17_gram147.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram139_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram147_run box30328_17_gram147_left_eq box30328_17_gram147_right_eq box30328_17_gram148_checked box30328_17_gram149_checked

def box30328_17_gram139 : Tree 12 := .split 4 0xb052a05140512150 5 7 (-185622415560506) box30328_17_gram140 box30328_17_gram147
theorem box30328_17_gram139_checked : box30328_17_gram139.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram125_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram139_run box30328_17_gram139_left_eq box30328_17_gram139_right_eq box30328_17_gram140_checked box30328_17_gram147_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
