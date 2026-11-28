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
private def box30328_30_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram302_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_30_gram346_run0 : Option (Grid 12) := box30328_30_gram346_run0Rows.map Grid.ofRows
private theorem box30328_30_gram346_run0_eq : (box30328_30_gram302_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_30_gram346_run0 := by decide +kernel

private theorem box30328_30_gram346_run : box30328_30_gram302_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_30_gram346_run0 :=
  box30328_30_gram346_run0_eq

private def box30328_30_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram346_run0 0 0 0 5 (130922616308685) false).map Grid.toRows)
private def box30328_30_gram346_left : Option (Grid 12) := box30328_30_gram346_leftRows.map Grid.ofRows
private theorem box30328_30_gram346_left_eq : splitChild? row30328Orientation.signs box30328_30_gram346_run0 0 0 0 5 (130922616308685) false = box30328_30_gram346_left := by decide +kernel

private def box30328_30_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram346_run0 0 0 0 5 (130922616308685) true).map Grid.toRows)
private def box30328_30_gram346_right : Option (Grid 12) := box30328_30_gram346_rightRows.map Grid.ofRows
private theorem box30328_30_gram346_right_eq : splitChild? row30328Orientation.signs box30328_30_gram346_run0 0 0 0 5 (130922616308685) true = box30328_30_gram346_right := by decide +kernel

private def box30328_30_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram346_left.bind (run row30328Orientation.signs 28 0x31b7b3a0a37232a0a372a072b071a0513270a12071207210b0a772b571a5a172a072b052b271a051721072b571a5a172b271712072102150))).map Grid.toRows)
private def box30328_30_gram347_run0 : Option (Grid 12) := box30328_30_gram347_run0Rows.map Grid.ofRows
private theorem box30328_30_gram347_run0_eq : (box30328_30_gram346_left.bind (run row30328Orientation.signs 28 0x31b7b3a0a37232a0a372a072b071a0513270a12071207210b0a772b571a5a172a072b052b271a051721072b571a5a172b271712072102150)) = box30328_30_gram347_run0 := by decide +kernel

private theorem box30328_30_gram347_run : box30328_30_gram346_left.bind (run row30328Orientation.signs 28 0x31b7b3a0a37232a0a372a072b071a0513270a12071207210b0a772b571a5a172a072b052b271a051721072b571a5a172b271712072102150) = box30328_30_gram347_run0 :=
  box30328_30_gram347_run0_eq

private def box30328_30_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram347_run0 0 0 0 7 (86013174373092) false).map Grid.toRows)
private def box30328_30_gram347_left : Option (Grid 12) := box30328_30_gram347_leftRows.map Grid.ofRows
private theorem box30328_30_gram347_left_eq : splitChild? row30328Orientation.signs box30328_30_gram347_run0 0 0 0 7 (86013174373092) false = box30328_30_gram347_left := by decide +kernel

private def box30328_30_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram347_run0 0 0 0 7 (86013174373092) true).map Grid.toRows)
private def box30328_30_gram347_right : Option (Grid 12) := box30328_30_gram347_rightRows.map Grid.ofRows
private theorem box30328_30_gram347_right_eq : splitChild? row30328Orientation.signs box30328_30_gram347_run0 0 0 0 7 (86013174373092) true = box30328_30_gram347_right := by decide +kernel

private def box30328_30_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram347_left.bind (run row30328Orientation.signs 5 0x50a770a5a075a0727210))).map Grid.toRows)
private def box30328_30_gram348_run0 : Option (Grid 12) := box30328_30_gram348_run0Rows.map Grid.ofRows
private theorem box30328_30_gram348_run0_eq : (box30328_30_gram347_left.bind (run row30328Orientation.signs 5 0x50a770a5a075a0727210)) = box30328_30_gram348_run0 := by decide +kernel

private theorem box30328_30_gram348_run : box30328_30_gram347_left.bind (run row30328Orientation.signs 5 0x50a770a5a075a0727210) = box30328_30_gram348_run0 :=
  box30328_30_gram348_run0_eq

def box30328_30_gram348 : Tree 12 := .close 5 0x50a770a5a075a0727210
private theorem box30328_30_gram348_checked : box30328_30_gram348.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram347_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram348_run (by decide +kernel)

private def box30328_30_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram347_right.bind (run row30328Orientation.signs 4 0x321053b7b3703170))).map Grid.toRows)
private def box30328_30_gram349_run0 : Option (Grid 12) := box30328_30_gram349_run0Rows.map Grid.ofRows
private theorem box30328_30_gram349_run0_eq : (box30328_30_gram347_right.bind (run row30328Orientation.signs 4 0x321053b7b3703170)) = box30328_30_gram349_run0 := by decide +kernel

private theorem box30328_30_gram349_run : box30328_30_gram347_right.bind (run row30328Orientation.signs 4 0x321053b7b3703170) = box30328_30_gram349_run0 :=
  box30328_30_gram349_run0_eq

private def box30328_30_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram349_run0 0 0 5 7 (-179766600094222) false).map Grid.toRows)
private def box30328_30_gram349_left : Option (Grid 12) := box30328_30_gram349_leftRows.map Grid.ofRows
private theorem box30328_30_gram349_left_eq : splitChild? row30328Orientation.signs box30328_30_gram349_run0 0 0 5 7 (-179766600094222) false = box30328_30_gram349_left := by decide +kernel

private def box30328_30_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram349_run0 0 0 5 7 (-179766600094222) true).map Grid.toRows)
private def box30328_30_gram349_right : Option (Grid 12) := box30328_30_gram349_rightRows.map Grid.ofRows
private theorem box30328_30_gram349_right_eq : splitChild? row30328Orientation.signs box30328_30_gram349_run0 0 0 5 7 (-179766600094222) true = box30328_30_gram349_right := by decide +kernel

private def box30328_30_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram349_left.bind (run row30328Orientation.signs 32 0x32767685638572856375657353828672873276328532653263b8827686728762873282b686538253637265b05320321063b88673875363726072b07131707120721053b772b571a5827387536572))).map Grid.toRows)
private def box30328_30_gram350_run0 : Option (Grid 12) := box30328_30_gram350_run0Rows.map Grid.ofRows
private theorem box30328_30_gram350_run0_eq : (box30328_30_gram349_left.bind (run row30328Orientation.signs 32 0x32767685638572856375657353828672873276328532653263b8827686728762873282b686538253637265b05320321063b88673875363726072b07131707120721053b772b571a5827387536572)) = box30328_30_gram350_run0 := by decide +kernel

private def box30328_30_gram350_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram350_run0.bind (run row30328Orientation.signs 7 0x3276768563857285637565735382))).map Grid.toRows)
private def box30328_30_gram350_run32 : Option (Grid 12) := box30328_30_gram350_run32Rows.map Grid.ofRows
private theorem box30328_30_gram350_run32_eq : (box30328_30_gram350_run0.bind (run row30328Orientation.signs 7 0x3276768563857285637565735382)) = box30328_30_gram350_run32 := by decide +kernel

private theorem box30328_30_gram350_run : box30328_30_gram349_left.bind (run row30328Orientation.signs 39 0x32767685638572856375657353828672873276328532653263b8827686728762873282b686538253637265b05320321063b88673875363726072b07131707120721053b772b571a5827387536572) = box30328_30_gram350_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x32767685638572856375657353828672873276328532653263b8827686728762873282b686538253637265b05320321063b88673875363726072b07131707120721053b772b571a5827387536572 box30328_30_gram350_run0_eq (box30328_30_gram350_run32_eq)

def box30328_30_gram350 : Tree 12 := .close 39 0x32767685638572856375657353828672873276328532653263b8827686728762873282b686538253637265b05320321063b88673875363726072b07131707120721053b772b571a5827387536572
private theorem box30328_30_gram350_checked : box30328_30_gram350.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram349_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram350_run (by decide +kernel)

private def box30328_30_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram349_right.bind (run row30328Orientation.signs 4 0xb0a5ba75b075a075))).map Grid.toRows)
private def box30328_30_gram351_run0 : Option (Grid 12) := box30328_30_gram351_run0Rows.map Grid.ofRows
private theorem box30328_30_gram351_run0_eq : (box30328_30_gram349_right.bind (run row30328Orientation.signs 4 0xb0a5ba75b075a075)) = box30328_30_gram351_run0 := by decide +kernel

private theorem box30328_30_gram351_run : box30328_30_gram349_right.bind (run row30328Orientation.signs 4 0xb0a5ba75b075a075) = box30328_30_gram351_run0 :=
  box30328_30_gram351_run0_eq

def box30328_30_gram351 : Tree 12 := .close 4 0xb0a5ba75b075a075
private theorem box30328_30_gram351_checked : box30328_30_gram351.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram349_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram351_run (by decide +kernel)

def box30328_30_gram349 : Tree 12 := .split 4 0x321053b7b3703170 5 7 (-179766600094222) box30328_30_gram350 box30328_30_gram351
private theorem box30328_30_gram349_checked : box30328_30_gram349.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram347_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram349_run box30328_30_gram349_left_eq box30328_30_gram349_right_eq box30328_30_gram350_checked box30328_30_gram351_checked

def box30328_30_gram347 : Tree 12 := .split 28 0x31b7b3a0a37232a0a372a072b071a0513270a12071207210b0a772b571a5a172a072b052b271a051721072b571a5a172b271712072102150 0 7 (86013174373092) box30328_30_gram348 box30328_30_gram349
private theorem box30328_30_gram347_checked : box30328_30_gram347.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram346_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram347_run box30328_30_gram347_left_eq box30328_30_gram347_right_eq box30328_30_gram348_checked box30328_30_gram349_checked

private def box30328_30_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram346_right.bind (run row30328Orientation.signs 32 0xa37272a032a0a372a072b071a051327072b571a5a172b052b27171b072a0b052b271a051a1b071b072a072b5a0b571a5b0a5a172b052b271a051a1b071b072a0712031204210a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_30_gram352_run0 : Option (Grid 12) := box30328_30_gram352_run0Rows.map Grid.ofRows
private theorem box30328_30_gram352_run0_eq : (box30328_30_gram346_right.bind (run row30328Orientation.signs 32 0xa37272a032a0a372a072b071a051327072b571a5a172b052b27171b072a0b052b271a051a1b071b072a072b5a0b571a5b0a5a172b052b271a051a1b071b072a0712031204210a0b5b0a5b052a0512150)) = box30328_30_gram352_run0 := by decide +kernel

private def box30328_30_gram352_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram352_run0.bind (run row30328Orientation.signs 8 0xa37272a032a0a372a072b071a0513270))).map Grid.toRows)
private def box30328_30_gram352_run32 : Option (Grid 12) := box30328_30_gram352_run32Rows.map Grid.ofRows
private theorem box30328_30_gram352_run32_eq : (box30328_30_gram352_run0.bind (run row30328Orientation.signs 8 0xa37272a032a0a372a072b071a0513270)) = box30328_30_gram352_run32 := by decide +kernel

private theorem box30328_30_gram352_run : box30328_30_gram346_right.bind (run row30328Orientation.signs 40 0xa37272a032a0a372a072b071a051327072b571a5a172b052b27171b072a0b052b271a051a1b071b072a072b5a0b571a5b0a5a172b052b271a051a1b071b072a0712031204210a0b5b0a5b052a0512150) = box30328_30_gram352_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0xa37272a032a0a372a072b071a051327072b571a5a172b052b27171b072a0b052b271a051a1b071b072a072b5a0b571a5b0a5a172b052b271a051a1b071b072a0712031204210a0b5b0a5b052a0512150 box30328_30_gram352_run0_eq (box30328_30_gram352_run32_eq)

private def box30328_30_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram352_run32 0 0 0 7 (86013174373092) false).map Grid.toRows)
private def box30328_30_gram352_left : Option (Grid 12) := box30328_30_gram352_leftRows.map Grid.ofRows
private theorem box30328_30_gram352_left_eq : splitChild? row30328Orientation.signs box30328_30_gram352_run32 0 0 0 7 (86013174373092) false = box30328_30_gram352_left := by decide +kernel

private def box30328_30_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram352_run32 0 0 0 7 (86013174373092) true).map Grid.toRows)
private def box30328_30_gram352_right : Option (Grid 12) := box30328_30_gram352_rightRows.map Grid.ofRows
private theorem box30328_30_gram352_right_eq : splitChild? row30328Orientation.signs box30328_30_gram352_run32 0 0 0 7 (86013174373092) true = box30328_30_gram352_right := by decide +kernel

private def box30328_30_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram352_left.bind (run row30328Orientation.signs 32 0x20a5a28442a34263a253a48253824382a3726372a072a83276326471427176b072a07480a85064a982766385728580738653a2538253a4825382a37263726172a07280526052a83287328532653242714231a6b076b072a0a48063b865878276876574838073a853a253825353828672a372a07260728052605287326532a4324271403187b072a063b843b882b680b68653a2538253a372b4107410531063b831b786738273637265b071b072a0b37063703210a8b787658073a07260726052b07187b065b071b072a031703172a072607274b1b271b071b3a0ba70a2703270b17071207210))).map Grid.toRows)
private def box30328_30_gram353_run0 : Option (Grid 12) := box30328_30_gram353_run0Rows.map Grid.ofRows
private theorem box30328_30_gram353_run0_eq : (box30328_30_gram352_left.bind (run row30328Orientation.signs 32 0x20a5a28442a34263a253a48253824382a3726372a072a83276326471427176b072a07480a85064a982766385728580738653a2538253a4825382a37263726172a07280526052a83287328532653242714231a6b076b072a0a48063b865878276876574838073a853a253825353828672a372a07260728052605287326532a4324271403187b072a063b843b882b680b68653a2538253a372b4107410531063b831b786738273637265b071b072a0b37063703210a8b787658073a07260726052b07187b065b071b072a031703172a072607274b1b271b071b3a0ba70a2703270b17071207210)) = box30328_30_gram353_run0 := by decide +kernel

private def box30328_30_gram353_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram353_run0.bind (run row30328Orientation.signs 32 0x20a5a28442a34263a253a48253824382a3726372a072a83276326471427176b072a07480a85064a982766385728580738653a2538253a4825382a37263726172a07280526052a83287328532653242714231a6b076b072a0a48063b865878276876574838073a853a253825353828672a372a07260728052605287326532a4324271403187b072a063b843b882b680b68653a2538253a372b4107410531063b831b786738273))).map Grid.toRows)
private def box30328_30_gram353_run32 : Option (Grid 12) := box30328_30_gram353_run32Rows.map Grid.ofRows
private theorem box30328_30_gram353_run32_eq : (box30328_30_gram353_run0.bind (run row30328Orientation.signs 32 0x20a5a28442a34263a253a48253824382a3726372a072a83276326471427176b072a07480a85064a982766385728580738653a2538253a4825382a37263726172a07280526052a83287328532653242714231a6b076b072a0a48063b865878276876574838073a853a253825353828672a372a07260728052605287326532a4324271403187b072a063b843b882b680b68653a2538253a372b4107410531063b831b786738273)) = box30328_30_gram353_run32 := by decide +kernel

private def box30328_30_gram353_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram353_run32.bind (run row30328Orientation.signs 32 0x20a5a28442a34263a253a48253824382a3726372a072a83276326471427176b072a07480a85064a982766385728580738653a2538253a4825382a37263726172a07280526052a83287328532653242714231a6b076b072a0a48063b865878276876574838073))).map Grid.toRows)
private def box30328_30_gram353_run64 : Option (Grid 12) := box30328_30_gram353_run64Rows.map Grid.ofRows
private theorem box30328_30_gram353_run64_eq : (box30328_30_gram353_run32.bind (run row30328Orientation.signs 32 0x20a5a28442a34263a253a48253824382a3726372a072a83276326471427176b072a07480a85064a982766385728580738653a2538253a4825382a37263726172a07280526052a83287328532653242714231a6b076b072a0a48063b865878276876574838073)) = box30328_30_gram353_run64 := by decide +kernel

private def box30328_30_gram353_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram353_run64.bind (run row30328Orientation.signs 19 0x20a5a28442a34263a253a48253824382a3726372a072a83276326471427176b072a07480a850))).map Grid.toRows)
private def box30328_30_gram353_run96 : Option (Grid 12) := box30328_30_gram353_run96Rows.map Grid.ofRows
private theorem box30328_30_gram353_run96_eq : (box30328_30_gram353_run64.bind (run row30328Orientation.signs 19 0x20a5a28442a34263a253a48253824382a3726372a072a83276326471427176b072a07480a850)) = box30328_30_gram353_run96 := by decide +kernel

private theorem box30328_30_gram353_run : box30328_30_gram352_left.bind (run row30328Orientation.signs 115 0x20a5a28442a34263a253a48253824382a3726372a072a83276326471427176b072a07480a85064a982766385728580738653a2538253a4825382a37263726172a07280526052a83287328532653242714231a6b076b072a0a48063b865878276876574838073a853a253825353828672a372a07260728052605287326532a4324271403187b072a063b843b882b680b68653a2538253a372b4107410531063b831b786738273637265b071b072a0b37063703210a8b787658073a07260726052b07187b065b071b072a031703172a072607274b1b271b071b3a0ba70a2703270b17071207210) = box30328_30_gram353_run96 :=
  run_from_eq row30328Orientation.signs 32 83 0x20a5a28442a34263a253a48253824382a3726372a072a83276326471427176b072a07480a85064a982766385728580738653a2538253a4825382a37263726172a07280526052a83287328532653242714231a6b076b072a0a48063b865878276876574838073a853a253825353828672a372a07260728052605287326532a4324271403187b072a063b843b882b680b68653a2538253a372b4107410531063b831b786738273637265b071b072a0b37063703210a8b787658073a07260726052b07187b065b071b072a031703172a072607274b1b271b071b3a0ba70a2703270b17071207210 box30328_30_gram353_run0_eq (run_from_eq row30328Orientation.signs 32 51 0x20a5a28442a34263a253a48253824382a3726372a072a83276326471427176b072a07480a85064a982766385728580738653a2538253a4825382a37263726172a07280526052a83287328532653242714231a6b076b072a0a48063b865878276876574838073a853a253825353828672a372a07260728052605287326532a4324271403187b072a063b843b882b680b68653a2538253a372b4107410531063b831b786738273 box30328_30_gram353_run32_eq (run_from_eq row30328Orientation.signs 32 19 0x20a5a28442a34263a253a48253824382a3726372a072a83276326471427176b072a07480a85064a982766385728580738653a2538253a4825382a37263726172a07280526052a83287328532653242714231a6b076b072a0a48063b865878276876574838073 box30328_30_gram353_run64_eq (box30328_30_gram353_run96_eq)))

def box30328_30_gram353 : Tree 12 := .close 115 0x20a5a28442a34263a253a48253824382a3726372a072a83276326471427176b072a07480a85064a982766385728580738653a2538253a4825382a37263726172a07280526052a83287328532653242714231a6b076b072a0a48063b865878276876574838073a853a253825353828672a372a07260728052605287326532a4324271403187b072a063b843b882b680b68653a2538253a372b4107410531063b831b786738273637265b071b072a0b37063703210a8b787658073a07260726052b07187b065b071b072a031703172a072607274b1b271b071b3a0ba70a2703270b17071207210
private theorem box30328_30_gram353_checked : box30328_30_gram353.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram352_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram353_run (by decide +kernel)

private def box30328_30_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram352_right.bind (run row30328Orientation.signs 3 0xb3a0a3723270))).map Grid.toRows)
private def box30328_30_gram354_run0 : Option (Grid 12) := box30328_30_gram354_run0Rows.map Grid.ofRows
private theorem box30328_30_gram354_run0_eq : (box30328_30_gram352_right.bind (run row30328Orientation.signs 3 0xb3a0a3723270)) = box30328_30_gram354_run0 := by decide +kernel

private theorem box30328_30_gram354_run : box30328_30_gram352_right.bind (run row30328Orientation.signs 3 0xb3a0a3723270) = box30328_30_gram354_run0 :=
  box30328_30_gram354_run0_eq

private def box30328_30_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram354_run0 0 0 5 7 (-179766600094222) false).map Grid.toRows)
private def box30328_30_gram354_left : Option (Grid 12) := box30328_30_gram354_leftRows.map Grid.ofRows
private theorem box30328_30_gram354_left_eq : splitChild? row30328Orientation.signs box30328_30_gram354_run0 0 0 5 7 (-179766600094222) false = box30328_30_gram354_left := by decide +kernel

private def box30328_30_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram354_run0 0 0 5 7 (-179766600094222) true).map Grid.toRows)
private def box30328_30_gram354_right : Option (Grid 12) := box30328_30_gram354_rightRows.map Grid.ofRows
private theorem box30328_30_gram354_right_eq : splitChild? row30328Orientation.signs box30328_30_gram354_run0 0 0 5 7 (-179766600094222) true = box30328_30_gram354_right := by decide +kernel

private def box30328_30_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram354_left.bind (run row30328Orientation.signs 32 0x85208276768572858073726380528732853265878276876586728732653272a063b8658782768672873282b68653a253825365b086a063b886738073a8538753a672a3726372b07182305310321080738753317053b731b771b065a0b3706072b07171b0a8b572b5a0b571a5ba75))).map Grid.toRows)
private def box30328_30_gram355_run0 : Option (Grid 12) := box30328_30_gram355_run0Rows.map Grid.ofRows
private theorem box30328_30_gram355_run0_eq : (box30328_30_gram354_left.bind (run row30328Orientation.signs 32 0x85208276768572858073726380528732853265878276876586728732653272a063b8658782768672873282b68653a253825365b086a063b886738073a8538753a672a3726372b07182305310321080738753317053b731b771b065a0b3706072b07171b0a8b572b5a0b571a5ba75)) = box30328_30_gram355_run0 := by decide +kernel

private def box30328_30_gram355_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram355_run0.bind (run row30328Orientation.signs 23 0x85208276768572858073726380528732853265878276876586728732653272a063b8658782768672873282b68653))).map Grid.toRows)
private def box30328_30_gram355_run32 : Option (Grid 12) := box30328_30_gram355_run32Rows.map Grid.ofRows
private theorem box30328_30_gram355_run32_eq : (box30328_30_gram355_run0.bind (run row30328Orientation.signs 23 0x85208276768572858073726380528732853265878276876586728732653272a063b8658782768672873282b68653)) = box30328_30_gram355_run32 := by decide +kernel

private theorem box30328_30_gram355_run : box30328_30_gram354_left.bind (run row30328Orientation.signs 55 0x85208276768572858073726380528732853265878276876586728732653272a063b8658782768672873282b68653a253825365b086a063b886738073a8538753a672a3726372b07182305310321080738753317053b731b771b065a0b3706072b07171b0a8b572b5a0b571a5ba75) = box30328_30_gram355_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x85208276768572858073726380528732853265878276876586728732653272a063b8658782768672873282b68653a253825365b086a063b886738073a8538753a672a3726372b07182305310321080738753317053b731b771b065a0b3706072b07171b0a8b572b5a0b571a5ba75 box30328_30_gram355_run0_eq (box30328_30_gram355_run32_eq)

def box30328_30_gram355 : Tree 12 := .close 55 0x85208276768572858073726380528732853265878276876586728732653272a063b8658782768672873282b68653a253825365b086a063b886738073a8538753a672a3726372b07182305310321080738753317053b731b771b065a0b3706072b07171b0a8b572b5a0b571a5ba75
private theorem box30328_30_gram355_checked : box30328_30_gram355.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram354_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram355_run (by decide +kernel)

private def box30328_30_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram354_right.bind (run row30328Orientation.signs 32 0x708680767685867587656583807360735382637287626052873276328532653263b882b6658386538253657263b853b786738273875363a26372a6b065b072a0b37053103210a2b5b275a0726072b07131707120721031b772b571a5ba75b275))).map Grid.toRows)
private def box30328_30_gram356_run0 : Option (Grid 12) := box30328_30_gram356_run0Rows.map Grid.ofRows
private theorem box30328_30_gram356_run0_eq : (box30328_30_gram354_right.bind (run row30328Orientation.signs 32 0x708680767685867587656583807360735382637287626052873276328532653263b882b6658386538253657263b853b786738273875363a26372a6b065b072a0b37053103210a2b5b275a0726072b07131707120721031b772b571a5ba75b275)) = box30328_30_gram356_run0 := by decide +kernel

private def box30328_30_gram356_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram356_run0.bind (run row30328Orientation.signs 16 0x7086807676858675876565838073607353826372876260528732763285326532))).map Grid.toRows)
private def box30328_30_gram356_run32 : Option (Grid 12) := box30328_30_gram356_run32Rows.map Grid.ofRows
private theorem box30328_30_gram356_run32_eq : (box30328_30_gram356_run0.bind (run row30328Orientation.signs 16 0x7086807676858675876565838073607353826372876260528732763285326532)) = box30328_30_gram356_run32 := by decide +kernel

private theorem box30328_30_gram356_run : box30328_30_gram354_right.bind (run row30328Orientation.signs 48 0x708680767685867587656583807360735382637287626052873276328532653263b882b6658386538253657263b853b786738273875363a26372a6b065b072a0b37053103210a2b5b275a0726072b07131707120721031b772b571a5ba75b275) = box30328_30_gram356_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x708680767685867587656583807360735382637287626052873276328532653263b882b6658386538253657263b853b786738273875363a26372a6b065b072a0b37053103210a2b5b275a0726072b07131707120721031b772b571a5ba75b275 box30328_30_gram356_run0_eq (box30328_30_gram356_run32_eq)

def box30328_30_gram356 : Tree 12 := .close 48 0x708680767685867587656583807360735382637287626052873276328532653263b882b6658386538253657263b853b786738273875363a26372a6b065b072a0b37053103210a2b5b275a0726072b07131707120721031b772b571a5ba75b275
private theorem box30328_30_gram356_checked : box30328_30_gram356.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram354_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram356_run (by decide +kernel)

def box30328_30_gram354 : Tree 12 := .split 3 0xb3a0a3723270 5 7 (-179766600094222) box30328_30_gram355 box30328_30_gram356
private theorem box30328_30_gram354_checked : box30328_30_gram354.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram352_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram354_run box30328_30_gram354_left_eq box30328_30_gram354_right_eq box30328_30_gram355_checked box30328_30_gram356_checked

def box30328_30_gram352 : Tree 12 := .split 40 0xa37272a032a0a372a072b071a051327072b571a5a172b052b27171b072a0b052b271a051a1b071b072a072b5a0b571a5b0a5a172b052b271a051a1b071b072a0712031204210a0b5b0a5b052a0512150 0 7 (86013174373092) box30328_30_gram353 box30328_30_gram354
private theorem box30328_30_gram352_checked : box30328_30_gram352.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram346_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram352_run box30328_30_gram352_left_eq box30328_30_gram352_right_eq box30328_30_gram353_checked box30328_30_gram354_checked

def box30328_30_gram346 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (130922616308685) box30328_30_gram347 box30328_30_gram352
theorem box30328_30_gram346_checked : box30328_30_gram346.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram302_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram346_run box30328_30_gram346_left_eq box30328_30_gram346_right_eq box30328_30_gram347_checked box30328_30_gram352_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
