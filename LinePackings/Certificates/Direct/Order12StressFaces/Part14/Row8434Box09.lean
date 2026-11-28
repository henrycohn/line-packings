module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8434 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8434_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8434Pattern row8434Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box8434_9_start : Option (Grid 12) := box8434_9_startRows.map Grid.ofRows
private theorem box8434_9_start_eq : (some (angleStart row8434Pattern row8434Cuts (207112806300908, 207482242207841))) = box8434_9_start := by decide +kernel

private def box8434_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_9_start.bind (run row8434Orientation.signs 16 0x403121303210714343712130321054b9648787a6ba9575b49874b37481742130))).map Grid.toRows)
private def box8434_9_gram0_run0 : Option (Grid 12) := box8434_9_gram0_run0Rows.map Grid.ofRows
private theorem box8434_9_gram0_run0_eq : (box8434_9_start.bind (run row8434Orientation.signs 16 0x403121303210714343712130321054b9648787a6ba9575b49874b37481742130)) = box8434_9_gram0_run0 := by decide +kernel

private theorem box8434_9_gram0_run : box8434_9_start.bind (run row8434Orientation.signs 16 0x403121303210714343712130321054b9648787a6ba9575b49874b37481742130) = box8434_9_gram0_run0 :=
  box8434_9_gram0_run0_eq

private def box8434_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_9_gram0_run0 0 0 1 8 (136386411374966) false).map Grid.toRows)
private def box8434_9_gram0_left : Option (Grid 12) := box8434_9_gram0_leftRows.map Grid.ofRows
private theorem box8434_9_gram0_left_eq : splitChild? row8434Orientation.signs box8434_9_gram0_run0 0 0 1 8 (136386411374966) false = box8434_9_gram0_left := by decide +kernel

private def box8434_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_9_gram0_run0 0 0 1 8 (136386411374966) true).map Grid.toRows)
private def box8434_9_gram0_right : Option (Grid 12) := box8434_9_gram0_rightRows.map Grid.ofRows
private theorem box8434_9_gram0_right_eq : splitChild? row8434Orientation.signs box8434_9_gram0_run0 0 0 1 8 (136386411374966) true = box8434_9_gram0_right := by decide +kernel

private def box8434_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_9_gram0_left.bind (run row8434Orientation.signs 2 0xa1846184))).map Grid.toRows)
private def box8434_9_gram1_run0 : Option (Grid 12) := box8434_9_gram1_run0Rows.map Grid.ofRows
private theorem box8434_9_gram1_run0_eq : (box8434_9_gram0_left.bind (run row8434Orientation.signs 2 0xa1846184)) = box8434_9_gram1_run0 := by decide +kernel

private theorem box8434_9_gram1_run : box8434_9_gram0_left.bind (run row8434Orientation.signs 2 0xa1846184) = box8434_9_gram1_run0 :=
  box8434_9_gram1_run0_eq

private def box8434_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_9_gram1_run0 0 0 1 7 (65535246306253) false).map Grid.toRows)
private def box8434_9_gram1_left : Option (Grid 12) := box8434_9_gram1_leftRows.map Grid.ofRows
private theorem box8434_9_gram1_left_eq : splitChild? row8434Orientation.signs box8434_9_gram1_run0 0 0 1 7 (65535246306253) false = box8434_9_gram1_left := by decide +kernel

private def box8434_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_9_gram1_run0 0 0 1 7 (65535246306253) true).map Grid.toRows)
private def box8434_9_gram1_right : Option (Grid 12) := box8434_9_gram1_rightRows.map Grid.ofRows
private theorem box8434_9_gram1_right_eq : splitChild? row8434Orientation.signs box8434_9_gram1_run0 0 0 1 7 (65535246306253) true = box8434_9_gram1_right := by decide +kernel

private def box8434_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_9_gram1_left.bind (run row8434Orientation.signs 6 0xa041904191a4a17440717031))).map Grid.toRows)
private def box8434_9_gram2_run0 : Option (Grid 12) := box8434_9_gram2_run0Rows.map Grid.ofRows
private theorem box8434_9_gram2_run0_eq : (box8434_9_gram1_left.bind (run row8434Orientation.signs 6 0xa041904191a4a17440717031)) = box8434_9_gram2_run0 := by decide +kernel

private theorem box8434_9_gram2_run : box8434_9_gram1_left.bind (run row8434Orientation.signs 6 0xa041904191a4a17440717031) = box8434_9_gram2_run0 :=
  box8434_9_gram2_run0_eq

private def box8434_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_9_gram2_run0 0 0 1 8 (100838495958529) false).map Grid.toRows)
private def box8434_9_gram2_left : Option (Grid 12) := box8434_9_gram2_leftRows.map Grid.ofRows
private theorem box8434_9_gram2_left_eq : splitChild? row8434Orientation.signs box8434_9_gram2_run0 0 0 1 8 (100838495958529) false = box8434_9_gram2_left := by decide +kernel

private def box8434_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_9_gram2_run0 0 0 1 8 (100838495958529) true).map Grid.toRows)
private def box8434_9_gram2_right : Option (Grid 12) := box8434_9_gram2_rightRows.map Grid.ofRows
private theorem box8434_9_gram2_right_eq : splitChild? row8434Orientation.signs box8434_9_gram2_run0 0 0 1 8 (100838495958529) true = box8434_9_gram2_right := by decide +kernel

private def box8434_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_9_gram2_left.bind (run row8434Orientation.signs 7 0x7296769176a872a861a8a8949841))).map Grid.toRows)
private def box8434_9_gram3_run0 : Option (Grid 12) := box8434_9_gram3_run0Rows.map Grid.ofRows
private theorem box8434_9_gram3_run0_eq : (box8434_9_gram2_left.bind (run row8434Orientation.signs 7 0x7296769176a872a861a8a8949841)) = box8434_9_gram3_run0 := by decide +kernel

private theorem box8434_9_gram3_run : box8434_9_gram2_left.bind (run row8434Orientation.signs 7 0x7296769176a872a861a8a8949841) = box8434_9_gram3_run0 :=
  box8434_9_gram3_run0_eq

private def box8434_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_9_gram3_run0 0 0 1 7 (44426326584083) false).map Grid.toRows)
private def box8434_9_gram3_left : Option (Grid 12) := box8434_9_gram3_leftRows.map Grid.ofRows
private theorem box8434_9_gram3_left_eq : splitChild? row8434Orientation.signs box8434_9_gram3_run0 0 0 1 7 (44426326584083) false = box8434_9_gram3_left := by decide +kernel

private def box8434_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_9_gram3_run0 0 0 1 7 (44426326584083) true).map Grid.toRows)
private def box8434_9_gram3_right : Option (Grid 12) := box8434_9_gram3_rightRows.map Grid.ofRows
private theorem box8434_9_gram3_right_eq : splitChild? row8434Orientation.signs box8434_9_gram3_run0 0 0 1 7 (44426326584083) true = box8434_9_gram3_right := by decide +kernel

private def box8434_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_9_gram3_left.bind (run row8434Orientation.signs 16 0x21a521955192213032102198a286928682918296928651a49874a17482718741))).map Grid.toRows)
private def box8434_9_gram4_run0 : Option (Grid 12) := box8434_9_gram4_run0Rows.map Grid.ofRows
private theorem box8434_9_gram4_run0_eq : (box8434_9_gram3_left.bind (run row8434Orientation.signs 16 0x21a521955192213032102198a286928682918296928651a49874a17482718741)) = box8434_9_gram4_run0 := by decide +kernel

private theorem box8434_9_gram4_run : box8434_9_gram3_left.bind (run row8434Orientation.signs 16 0x21a521955192213032102198a286928682918296928651a49874a17482718741) = box8434_9_gram4_run0 :=
  box8434_9_gram4_run0_eq

def box8434_9_gram4 : Tree 12 := .close 16 0x21a521955192213032102198a286928682918296928651a49874a17482718741
private theorem box8434_9_gram4_checked : box8434_9_gram4.checkToFrom row8434Orientation.signs (fun _ => false) box8434_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box8434_9_gram4_run (by decide +kernel)

private def box8434_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_9_gram3_right.bind (run row8434Orientation.signs 8 0x90869874907480716071407187417031))).map Grid.toRows)
private def box8434_9_gram5_run0 : Option (Grid 12) := box8434_9_gram5_run0Rows.map Grid.ofRows
private theorem box8434_9_gram5_run0_eq : (box8434_9_gram3_right.bind (run row8434Orientation.signs 8 0x90869874907480716071407187417031)) = box8434_9_gram5_run0 := by decide +kernel

private theorem box8434_9_gram5_run : box8434_9_gram3_right.bind (run row8434Orientation.signs 8 0x90869874907480716071407187417031) = box8434_9_gram5_run0 :=
  box8434_9_gram5_run0_eq

def box8434_9_gram5 : Tree 12 := .close 8 0x90869874907480716071407187417031
private theorem box8434_9_gram5_checked : box8434_9_gram5.checkToFrom row8434Orientation.signs (fun _ => false) box8434_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box8434_9_gram5_run (by decide +kernel)

def box8434_9_gram3 : Tree 12 := .split 7 0x7296769176a872a861a8a8949841 1 7 (44426326584083) box8434_9_gram4 box8434_9_gram5
private theorem box8434_9_gram3_checked : box8434_9_gram3.checkToFrom row8434Orientation.signs (fun _ => false) box8434_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box8434_9_gram3_run box8434_9_gram3_left_eq box8434_9_gram3_right_eq box8434_9_gram4_checked box8434_9_gram5_checked

private def box8434_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_9_gram2_right.bind (run row8434Orientation.signs 5 0x769161a8a89498418031))).map Grid.toRows)
private def box8434_9_gram6_run0 : Option (Grid 12) := box8434_9_gram6_run0Rows.map Grid.ofRows
private theorem box8434_9_gram6_run0_eq : (box8434_9_gram2_right.bind (run row8434Orientation.signs 5 0x769161a8a89498418031)) = box8434_9_gram6_run0 := by decide +kernel

private theorem box8434_9_gram6_run : box8434_9_gram2_right.bind (run row8434Orientation.signs 5 0x769161a8a89498418031) = box8434_9_gram6_run0 :=
  box8434_9_gram6_run0_eq

private def box8434_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_9_gram6_run0 0 0 1 7 (44426326584083) false).map Grid.toRows)
private def box8434_9_gram6_left : Option (Grid 12) := box8434_9_gram6_leftRows.map Grid.ofRows
private theorem box8434_9_gram6_left_eq : splitChild? row8434Orientation.signs box8434_9_gram6_run0 0 0 1 7 (44426326584083) false = box8434_9_gram6_left := by decide +kernel

private def box8434_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_9_gram6_run0 0 0 1 7 (44426326584083) true).map Grid.toRows)
private def box8434_9_gram6_right : Option (Grid 12) := box8434_9_gram6_rightRows.map Grid.ofRows
private theorem box8434_9_gram6_right_eq : splitChild? row8434Orientation.signs box8434_9_gram6_run0 0 0 1 7 (44426326584083) true = box8434_9_gram6_right := by decide +kernel

private def box8434_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_9_gram6_left.bind (run row8434Orientation.signs 32 0x70b880b7809690b5b09590747054b07350626052659180716071407151a06170754054a7b39551a4a074507470545062769160714071617075405340652053b765a754a770545062769161707540652065a754a7b0a550745062769160716170754065a754a75074506276916591607154a06170754054a75062769165916071617075405062769165916071617061a8a894a0747691607140719841617061a891a451a4a8949874a17470437691937143716071407187417031))).map Grid.toRows)
private def box8434_9_gram7_run0 : Option (Grid 12) := box8434_9_gram7_run0Rows.map Grid.ofRows
private theorem box8434_9_gram7_run0_eq : (box8434_9_gram6_left.bind (run row8434Orientation.signs 32 0x70b880b7809690b5b09590747054b07350626052659180716071407151a06170754054a7b39551a4a074507470545062769160714071617075405340652053b765a754a770545062769161707540652065a754a7b0a550745062769160716170754065a754a75074506276916591607154a06170754054a75062769165916071617075405062769165916071617061a8a894a0747691607140719841617061a891a451a4a8949874a17470437691937143716071407187417031)) = box8434_9_gram7_run0 := by decide +kernel

private def box8434_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_9_gram7_run0.bind (run row8434Orientation.signs 32 0x70b880b7809690b5b09590747054b07350626052659180716071407151a06170754054a7b39551a4a074507470545062769160714071617075405340652053b765a754a770545062769161707540652065a754a7b0a550745062769160716170754065a754a75074506276916591607154a06170754054a75062))).map Grid.toRows)
private def box8434_9_gram7_run32 : Option (Grid 12) := box8434_9_gram7_run32Rows.map Grid.ofRows
private theorem box8434_9_gram7_run32_eq : (box8434_9_gram7_run0.bind (run row8434Orientation.signs 32 0x70b880b7809690b5b09590747054b07350626052659180716071407151a06170754054a7b39551a4a074507470545062769160714071617075405340652053b765a754a770545062769161707540652065a754a7b0a550745062769160716170754065a754a75074506276916591607154a06170754054a75062)) = box8434_9_gram7_run32 := by decide +kernel

private def box8434_9_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_9_gram7_run32.bind (run row8434Orientation.signs 29 0x70b880b7809690b5b09590747054b07350626052659180716071407151a06170754054a7b39551a4a07450747054506276916071407161707540))).map Grid.toRows)
private def box8434_9_gram7_run64 : Option (Grid 12) := box8434_9_gram7_run64Rows.map Grid.ofRows
private theorem box8434_9_gram7_run64_eq : (box8434_9_gram7_run32.bind (run row8434Orientation.signs 29 0x70b880b7809690b5b09590747054b07350626052659180716071407151a06170754054a7b39551a4a07450747054506276916071407161707540)) = box8434_9_gram7_run64 := by decide +kernel

private theorem box8434_9_gram7_run : box8434_9_gram6_left.bind (run row8434Orientation.signs 93 0x70b880b7809690b5b09590747054b07350626052659180716071407151a06170754054a7b39551a4a074507470545062769160714071617075405340652053b765a754a770545062769161707540652065a754a7b0a550745062769160716170754065a754a75074506276916591607154a06170754054a75062769165916071617075405062769165916071617061a8a894a0747691607140719841617061a891a451a4a8949874a17470437691937143716071407187417031) = box8434_9_gram7_run64 :=
  run_from_eq row8434Orientation.signs 32 61 0x70b880b7809690b5b09590747054b07350626052659180716071407151a06170754054a7b39551a4a074507470545062769160714071617075405340652053b765a754a770545062769161707540652065a754a7b0a550745062769160716170754065a754a75074506276916591607154a06170754054a75062769165916071617075405062769165916071617061a8a894a0747691607140719841617061a891a451a4a8949874a17470437691937143716071407187417031 box8434_9_gram7_run0_eq (run_from_eq row8434Orientation.signs 32 29 0x70b880b7809690b5b09590747054b07350626052659180716071407151a06170754054a7b39551a4a074507470545062769160714071617075405340652053b765a754a770545062769161707540652065a754a7b0a550745062769160716170754065a754a75074506276916591607154a06170754054a75062 box8434_9_gram7_run32_eq (box8434_9_gram7_run64_eq))

def box8434_9_gram7 : Tree 12 := .close 93 0x70b880b7809690b5b09590747054b07350626052659180716071407151a06170754054a7b39551a4a074507470545062769160714071617075405340652053b765a754a770545062769161707540652065a754a7b0a550745062769160716170754065a754a75074506276916591607154a06170754054a75062769165916071617075405062769165916071617061a8a894a0747691607140719841617061a891a451a4a8949874a17470437691937143716071407187417031
private theorem box8434_9_gram7_checked : box8434_9_gram7.checkToFrom row8434Orientation.signs (fun _ => false) box8434_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box8434_9_gram7_run (by decide +kernel)

private def box8434_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_9_gram6_right.bind (run row8434Orientation.signs 22 0x60526591607151a06170506250a1769165916071617061a891a451a4a8949874a174a0746071407187417031))).map Grid.toRows)
private def box8434_9_gram8_run0 : Option (Grid 12) := box8434_9_gram8_run0Rows.map Grid.ofRows
private theorem box8434_9_gram8_run0_eq : (box8434_9_gram6_right.bind (run row8434Orientation.signs 22 0x60526591607151a06170506250a1769165916071617061a891a451a4a8949874a174a0746071407187417031)) = box8434_9_gram8_run0 := by decide +kernel

private theorem box8434_9_gram8_run : box8434_9_gram6_right.bind (run row8434Orientation.signs 22 0x60526591607151a06170506250a1769165916071617061a891a451a4a8949874a174a0746071407187417031) = box8434_9_gram8_run0 :=
  box8434_9_gram8_run0_eq

def box8434_9_gram8 : Tree 12 := .close 22 0x60526591607151a06170506250a1769165916071617061a891a451a4a8949874a174a0746071407187417031
private theorem box8434_9_gram8_checked : box8434_9_gram8.checkToFrom row8434Orientation.signs (fun _ => false) box8434_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box8434_9_gram8_run (by decide +kernel)

def box8434_9_gram6 : Tree 12 := .split 5 0x769161a8a89498418031 1 7 (44426326584083) box8434_9_gram7 box8434_9_gram8
private theorem box8434_9_gram6_checked : box8434_9_gram6.checkToFrom row8434Orientation.signs (fun _ => false) box8434_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box8434_9_gram6_run box8434_9_gram6_left_eq box8434_9_gram6_right_eq box8434_9_gram7_checked box8434_9_gram8_checked

def box8434_9_gram2 : Tree 12 := .split 6 0xa041904191a4a17440717031 1 8 (100838495958529) box8434_9_gram3 box8434_9_gram6
private theorem box8434_9_gram2_checked : box8434_9_gram2.checkToFrom row8434Orientation.signs (fun _ => false) box8434_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box8434_9_gram2_run box8434_9_gram2_left_eq box8434_9_gram2_right_eq box8434_9_gram3_checked box8434_9_gram6_checked

private def box8434_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_9_gram1_right.bind (run row8434Orientation.signs 17 0x7143437191a4a8949874714398a1437187419041a17491748174a073714343717031))).map Grid.toRows)
private def box8434_9_gram9_run0 : Option (Grid 12) := box8434_9_gram9_run0Rows.map Grid.ofRows
private theorem box8434_9_gram9_run0_eq : (box8434_9_gram1_right.bind (run row8434Orientation.signs 17 0x7143437191a4a8949874714398a1437187419041a17491748174a073714343717031)) = box8434_9_gram9_run0 := by decide +kernel

private theorem box8434_9_gram9_run : box8434_9_gram1_right.bind (run row8434Orientation.signs 17 0x7143437191a4a8949874714398a1437187419041a17491748174a073714343717031) = box8434_9_gram9_run0 :=
  box8434_9_gram9_run0_eq

private def box8434_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_9_gram9_run0 0 0 1 8 (115108102501029) false).map Grid.toRows)
private def box8434_9_gram9_left : Option (Grid 12) := box8434_9_gram9_leftRows.map Grid.ofRows
private theorem box8434_9_gram9_left_eq : splitChild? row8434Orientation.signs box8434_9_gram9_run0 0 0 1 8 (115108102501029) false = box8434_9_gram9_left := by decide +kernel

private def box8434_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_9_gram9_run0 0 0 1 8 (115108102501029) true).map Grid.toRows)
private def box8434_9_gram9_right : Option (Grid 12) := box8434_9_gram9_rightRows.map Grid.ofRows
private theorem box8434_9_gram9_right_eq : splitChild? row8434Orientation.signs box8434_9_gram9_run0 0 0 1 8 (115108102501029) true = box8434_9_gram9_right := by decide +kernel

private def box8434_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_9_gram9_left.bind (run row8434Orientation.signs 24 0x9210219882969286908691a49874a1749074829190718071607140718741703176a861a8928691a4a184718498748741))).map Grid.toRows)
private def box8434_9_gram10_run0 : Option (Grid 12) := box8434_9_gram10_run0Rows.map Grid.ofRows
private theorem box8434_9_gram10_run0_eq : (box8434_9_gram9_left.bind (run row8434Orientation.signs 24 0x9210219882969286908691a49874a1749074829190718071607140718741703176a861a8928691a4a184718498748741)) = box8434_9_gram10_run0 := by decide +kernel

private theorem box8434_9_gram10_run : box8434_9_gram9_left.bind (run row8434Orientation.signs 24 0x9210219882969286908691a49874a1749074829190718071607140718741703176a861a8928691a4a184718498748741) = box8434_9_gram10_run0 :=
  box8434_9_gram10_run0_eq

def box8434_9_gram10 : Tree 12 := .close 24 0x9210219882969286908691a49874a1749074829190718071607140718741703176a861a8928691a4a184718498748741
private theorem box8434_9_gram10_checked : box8434_9_gram10.checkToFrom row8434Orientation.signs (fun _ => false) box8434_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box8434_9_gram10_run (by decide +kernel)

private def box8434_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_9_gram9_right.bind (run row8434Orientation.signs 2 0x769161a8))).map Grid.toRows)
private def box8434_9_gram11_run0 : Option (Grid 12) := box8434_9_gram11_run0Rows.map Grid.ofRows
private theorem box8434_9_gram11_run0_eq : (box8434_9_gram9_right.bind (run row8434Orientation.signs 2 0x769161a8)) = box8434_9_gram11_run0 := by decide +kernel

private theorem box8434_9_gram11_run : box8434_9_gram9_right.bind (run row8434Orientation.signs 2 0x769161a8) = box8434_9_gram11_run0 :=
  box8434_9_gram11_run0_eq

private def box8434_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_9_gram11_run0 0 0 1 7 (84729036164545) false).map Grid.toRows)
private def box8434_9_gram11_left : Option (Grid 12) := box8434_9_gram11_leftRows.map Grid.ofRows
private theorem box8434_9_gram11_left_eq : splitChild? row8434Orientation.signs box8434_9_gram11_run0 0 0 1 7 (84729036164545) false = box8434_9_gram11_left := by decide +kernel

private def box8434_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_9_gram11_run0 0 0 1 7 (84729036164545) true).map Grid.toRows)
private def box8434_9_gram11_right : Option (Grid 12) := box8434_9_gram11_rightRows.map Grid.ofRows
private theorem box8434_9_gram11_right_eq : splitChild? row8434Orientation.signs box8434_9_gram11_run0 0 0 1 7 (84729036164545) true = box8434_9_gram11_right := by decide +kernel

private def box8434_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_9_gram11_left.bind (run row8434Orientation.signs 19 0x605265915091607151a061a891a451a4a8949874a174a0745062769190716071407187417031))).map Grid.toRows)
private def box8434_9_gram12_run0 : Option (Grid 12) := box8434_9_gram12_run0Rows.map Grid.ofRows
private theorem box8434_9_gram12_run0_eq : (box8434_9_gram11_left.bind (run row8434Orientation.signs 19 0x605265915091607151a061a891a451a4a8949874a174a0745062769190716071407187417031)) = box8434_9_gram12_run0 := by decide +kernel

private theorem box8434_9_gram12_run : box8434_9_gram11_left.bind (run row8434Orientation.signs 19 0x605265915091607151a061a891a451a4a8949874a174a0745062769190716071407187417031) = box8434_9_gram12_run0 :=
  box8434_9_gram12_run0_eq

def box8434_9_gram12 : Tree 12 := .close 19 0x605265915091607151a061a891a451a4a8949874a174a0745062769190716071407187417031
private theorem box8434_9_gram12_checked : box8434_9_gram12.checkToFrom row8434Orientation.signs (fun _ => false) box8434_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box8434_9_gram12_run (by decide +kernel)

private def box8434_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_9_gram11_right.bind (run row8434Orientation.signs 22 0x605265916091509190716071703151a061a8a09791a451a4a8949874a174a074714343719071407187417031))).map Grid.toRows)
private def box8434_9_gram13_run0 : Option (Grid 12) := box8434_9_gram13_run0Rows.map Grid.ofRows
private theorem box8434_9_gram13_run0_eq : (box8434_9_gram11_right.bind (run row8434Orientation.signs 22 0x605265916091509190716071703151a061a8a09791a451a4a8949874a174a074714343719071407187417031)) = box8434_9_gram13_run0 := by decide +kernel

private theorem box8434_9_gram13_run : box8434_9_gram11_right.bind (run row8434Orientation.signs 22 0x605265916091509190716071703151a061a8a09791a451a4a8949874a174a074714343719071407187417031) = box8434_9_gram13_run0 :=
  box8434_9_gram13_run0_eq

def box8434_9_gram13 : Tree 12 := .close 22 0x605265916091509190716071703151a061a8a09791a451a4a8949874a174a074714343719071407187417031
private theorem box8434_9_gram13_checked : box8434_9_gram13.checkToFrom row8434Orientation.signs (fun _ => false) box8434_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box8434_9_gram13_run (by decide +kernel)

def box8434_9_gram11 : Tree 12 := .split 2 0x769161a8 1 7 (84729036164545) box8434_9_gram12 box8434_9_gram13
private theorem box8434_9_gram11_checked : box8434_9_gram11.checkToFrom row8434Orientation.signs (fun _ => false) box8434_9_gram9_right = true :=
  Tree.checkToFrom_split_eq box8434_9_gram11_run box8434_9_gram11_left_eq box8434_9_gram11_right_eq box8434_9_gram12_checked box8434_9_gram13_checked

def box8434_9_gram9 : Tree 12 := .split 17 0x7143437191a4a8949874714398a1437187419041a17491748174a073714343717031 1 8 (115108102501029) box8434_9_gram10 box8434_9_gram11
private theorem box8434_9_gram9_checked : box8434_9_gram9.checkToFrom row8434Orientation.signs (fun _ => false) box8434_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box8434_9_gram9_run box8434_9_gram9_left_eq box8434_9_gram9_right_eq box8434_9_gram10_checked box8434_9_gram11_checked

def box8434_9_gram1 : Tree 12 := .split 2 0xa1846184 1 7 (65535246306253) box8434_9_gram2 box8434_9_gram9
private theorem box8434_9_gram1_checked : box8434_9_gram1.checkToFrom row8434Orientation.signs (fun _ => false) box8434_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box8434_9_gram1_run box8434_9_gram1_left_eq box8434_9_gram1_right_eq box8434_9_gram2_checked box8434_9_gram9_checked

private def box8434_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_9_gram0_right.bind (run row8434Orientation.signs 2 0xb1846184))).map Grid.toRows)
private def box8434_9_gram14_run0 : Option (Grid 12) := box8434_9_gram14_run0Rows.map Grid.ofRows
private theorem box8434_9_gram14_run0_eq : (box8434_9_gram0_right.bind (run row8434Orientation.signs 2 0xb1846184)) = box8434_9_gram14_run0 := by decide +kernel

private theorem box8434_9_gram14_run : box8434_9_gram0_right.bind (run row8434Orientation.signs 2 0xb1846184) = box8434_9_gram14_run0 :=
  box8434_9_gram14_run0_eq

private def box8434_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_9_gram14_run0 0 0 1 7 (69109507392352) false).map Grid.toRows)
private def box8434_9_gram14_left : Option (Grid 12) := box8434_9_gram14_leftRows.map Grid.ofRows
private theorem box8434_9_gram14_left_eq : splitChild? row8434Orientation.signs box8434_9_gram14_run0 0 0 1 7 (69109507392352) false = box8434_9_gram14_left := by decide +kernel

private def box8434_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_9_gram14_run0 0 0 1 7 (69109507392352) true).map Grid.toRows)
private def box8434_9_gram14_right : Option (Grid 12) := box8434_9_gram14_rightRows.map Grid.ofRows
private theorem box8434_9_gram14_right_eq : splitChild? row8434Orientation.signs box8434_9_gram14_run0 0 0 1 7 (69109507392352) true = box8434_9_gram14_right := by decide +kernel

private def box8434_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_9_gram14_left.bind (run row8434Orientation.signs 10 0x90a44071a04161a991a451a4a174a074a1977031))).map Grid.toRows)
private def box8434_9_gram15_run0 : Option (Grid 12) := box8434_9_gram15_run0Rows.map Grid.ofRows
private theorem box8434_9_gram15_run0_eq : (box8434_9_gram14_left.bind (run row8434Orientation.signs 10 0x90a44071a04161a991a451a4a174a074a1977031)) = box8434_9_gram15_run0 := by decide +kernel

private theorem box8434_9_gram15_run : box8434_9_gram14_left.bind (run row8434Orientation.signs 10 0x90a44071a04161a991a451a4a174a074a1977031) = box8434_9_gram15_run0 :=
  box8434_9_gram15_run0_eq

private def box8434_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_9_gram15_run0 0 0 1 8 (171934326791403) false).map Grid.toRows)
private def box8434_9_gram15_left : Option (Grid 12) := box8434_9_gram15_leftRows.map Grid.ofRows
private theorem box8434_9_gram15_left_eq : splitChild? row8434Orientation.signs box8434_9_gram15_run0 0 0 1 8 (171934326791403) false = box8434_9_gram15_left := by decide +kernel

private def box8434_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_9_gram15_run0 0 0 1 8 (171934326791403) true).map Grid.toRows)
private def box8434_9_gram15_right : Option (Grid 12) := box8434_9_gram15_rightRows.map Grid.ofRows
private theorem box8434_9_gram15_right_eq : splitChild? row8434Orientation.signs box8434_9_gram15_run0 0 0 1 8 (171934326791403) true = box8434_9_gram15_right := by decide +kernel

private def box8434_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_9_gram15_left.bind (run row8434Orientation.signs 2 0x769161a8))).map Grid.toRows)
private def box8434_9_gram16_run0 : Option (Grid 12) := box8434_9_gram16_run0Rows.map Grid.ofRows
private theorem box8434_9_gram16_run0_eq : (box8434_9_gram15_left.bind (run row8434Orientation.signs 2 0x769161a8)) = box8434_9_gram16_run0 := by decide +kernel

private theorem box8434_9_gram16_run : box8434_9_gram15_left.bind (run row8434Orientation.signs 2 0x769161a8) = box8434_9_gram16_run0 :=
  box8434_9_gram16_run0_eq

private def box8434_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_9_gram16_run0 0 0 1 7 (46213457127133) false).map Grid.toRows)
private def box8434_9_gram16_left : Option (Grid 12) := box8434_9_gram16_leftRows.map Grid.ofRows
private theorem box8434_9_gram16_left_eq : splitChild? row8434Orientation.signs box8434_9_gram16_run0 0 0 1 7 (46213457127133) false = box8434_9_gram16_left := by decide +kernel

private def box8434_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_9_gram16_run0 0 0 1 7 (46213457127133) true).map Grid.toRows)
private def box8434_9_gram16_right : Option (Grid 12) := box8434_9_gram16_rightRows.map Grid.ofRows
private theorem box8434_9_gram16_right_eq : splitChild? row8434Orientation.signs box8434_9_gram16_run0 0 0 1 7 (46213457127133) true = box8434_9_gram16_right := by decide +kernel

private def box8434_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_9_gram16_left.bind (run row8434Orientation.signs 11 0xb174a0749074b48791a4a17470434371407187417031))).map Grid.toRows)
private def box8434_9_gram17_run0 : Option (Grid 12) := box8434_9_gram17_run0Rows.map Grid.ofRows
private theorem box8434_9_gram17_run0_eq : (box8434_9_gram16_left.bind (run row8434Orientation.signs 11 0xb174a0749074b48791a4a17470434371407187417031)) = box8434_9_gram17_run0 := by decide +kernel

private theorem box8434_9_gram17_run : box8434_9_gram16_left.bind (run row8434Orientation.signs 11 0xb174a0749074b48791a4a17470434371407187417031) = box8434_9_gram17_run0 :=
  box8434_9_gram17_run0_eq

private def box8434_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_9_gram17_run0 0 0 1 8 (154160369083184) false).map Grid.toRows)
private def box8434_9_gram17_left : Option (Grid 12) := box8434_9_gram17_leftRows.map Grid.ofRows
private theorem box8434_9_gram17_left_eq : splitChild? row8434Orientation.signs box8434_9_gram17_run0 0 0 1 8 (154160369083184) false = box8434_9_gram17_left := by decide +kernel

private def box8434_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_9_gram17_run0 0 0 1 8 (154160369083184) true).map Grid.toRows)
private def box8434_9_gram17_right : Option (Grid 12) := box8434_9_gram17_rightRows.map Grid.ofRows
private theorem box8434_9_gram17_right_eq : splitChild? row8434Orientation.signs box8434_9_gram17_run0 0 0 1 8 (154160369083184) true = box8434_9_gram17_right := by decide +kernel

private def box8434_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_9_gram17_left.bind (run row8434Orientation.signs 32 0xb0a5ba74a074506260526591b07160714071b48051b980b950b970b8b18790b5b0a55062605287b150a1ba916591b971b0716071b04151b9b187b1747691803161a8b48798748071a841984187418341))).map Grid.toRows)
private def box8434_9_gram18_run0 : Option (Grid 12) := box8434_9_gram18_run0Rows.map Grid.ofRows
private theorem box8434_9_gram18_run0_eq : (box8434_9_gram17_left.bind (run row8434Orientation.signs 32 0xb0a5ba74a074506260526591b07160714071b48051b980b950b970b8b18790b5b0a55062605287b150a1ba916591b971b0716071b04151b9b187b1747691803161a8b48798748071a841984187418341)) = box8434_9_gram18_run0 := by decide +kernel

private def box8434_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_9_gram18_run0.bind (run row8434Orientation.signs 8 0xb0a5ba74a074506260526591b0716071))).map Grid.toRows)
private def box8434_9_gram18_run32 : Option (Grid 12) := box8434_9_gram18_run32Rows.map Grid.ofRows
private theorem box8434_9_gram18_run32_eq : (box8434_9_gram18_run0.bind (run row8434Orientation.signs 8 0xb0a5ba74a074506260526591b0716071)) = box8434_9_gram18_run32 := by decide +kernel

private theorem box8434_9_gram18_run : box8434_9_gram17_left.bind (run row8434Orientation.signs 40 0xb0a5ba74a074506260526591b07160714071b48051b980b950b970b8b18790b5b0a55062605287b150a1ba916591b971b0716071b04151b9b187b1747691803161a8b48798748071a841984187418341) = box8434_9_gram18_run32 :=
  run_from_eq row8434Orientation.signs 32 8 0xb0a5ba74a074506260526591b07160714071b48051b980b950b970b8b18790b5b0a55062605287b150a1ba916591b971b0716071b04151b9b187b1747691803161a8b48798748071a841984187418341 box8434_9_gram18_run0_eq (box8434_9_gram18_run32_eq)

def box8434_9_gram18 : Tree 12 := .close 40 0xb0a5ba74a074506260526591b07160714071b48051b980b950b970b8b18790b5b0a55062605287b150a1ba916591b971b0716071b04151b9b187b1747691803161a8b48798748071a841984187418341
private theorem box8434_9_gram18_checked : box8434_9_gram18.checkToFrom row8434Orientation.signs (fun _ => false) box8434_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box8434_9_gram18_run (by decide +kernel)

private def box8434_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_9_gram17_right.bind (run row8434Orientation.signs 7 0xb187b184b471b198b18498418741))).map Grid.toRows)
private def box8434_9_gram19_run0 : Option (Grid 12) := box8434_9_gram19_run0Rows.map Grid.ofRows
private theorem box8434_9_gram19_run0_eq : (box8434_9_gram17_right.bind (run row8434Orientation.signs 7 0xb187b184b471b198b18498418741)) = box8434_9_gram19_run0 := by decide +kernel

private theorem box8434_9_gram19_run : box8434_9_gram17_right.bind (run row8434Orientation.signs 7 0xb187b184b471b198b18498418741) = box8434_9_gram19_run0 :=
  box8434_9_gram19_run0_eq

def box8434_9_gram19 : Tree 12 := .close 7 0xb187b184b471b198b18498418741
private theorem box8434_9_gram19_checked : box8434_9_gram19.checkToFrom row8434Orientation.signs (fun _ => false) box8434_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box8434_9_gram19_run (by decide +kernel)

def box8434_9_gram17 : Tree 12 := .split 11 0xb174a0749074b48791a4a17470434371407187417031 1 8 (154160369083184) box8434_9_gram18 box8434_9_gram19
private theorem box8434_9_gram17_checked : box8434_9_gram17.checkToFrom row8434Orientation.signs (fun _ => false) box8434_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box8434_9_gram17_run box8434_9_gram17_left_eq box8434_9_gram17_right_eq box8434_9_gram18_checked box8434_9_gram19_checked

private def box8434_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_9_gram16_right.bind (run row8434Orientation.signs 32 0x745054a75074506260526591607154a051a061707540506276916591607151a06170506276916071617061a876916071a841617061a891a4a174a0745074607140717031))).map Grid.toRows)
private def box8434_9_gram20_run0 : Option (Grid 12) := box8434_9_gram20_run0Rows.map Grid.ofRows
private theorem box8434_9_gram20_run0_eq : (box8434_9_gram16_right.bind (run row8434Orientation.signs 32 0x745054a75074506260526591607154a051a061707540506276916591607151a06170506276916071617061a876916071a841617061a891a4a174a0745074607140717031)) = box8434_9_gram20_run0 := by decide +kernel

private def box8434_9_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_9_gram20_run0.bind (run row8434Orientation.signs 2 0x745054a7))).map Grid.toRows)
private def box8434_9_gram20_run32 : Option (Grid 12) := box8434_9_gram20_run32Rows.map Grid.ofRows
private theorem box8434_9_gram20_run32_eq : (box8434_9_gram20_run0.bind (run row8434Orientation.signs 2 0x745054a7)) = box8434_9_gram20_run32 := by decide +kernel

private theorem box8434_9_gram20_run : box8434_9_gram16_right.bind (run row8434Orientation.signs 34 0x745054a75074506260526591607154a051a061707540506276916591607151a06170506276916071617061a876916071a841617061a891a4a174a0745074607140717031) = box8434_9_gram20_run32 :=
  run_from_eq row8434Orientation.signs 32 2 0x745054a75074506260526591607154a051a061707540506276916591607151a06170506276916071617061a876916071a841617061a891a4a174a0745074607140717031 box8434_9_gram20_run0_eq (box8434_9_gram20_run32_eq)

def box8434_9_gram20 : Tree 12 := .close 34 0x745054a75074506260526591607154a051a061707540506276916591607151a06170506276916071617061a876916071a841617061a891a4a174a0745074607140717031
private theorem box8434_9_gram20_checked : box8434_9_gram20.checkToFrom row8434Orientation.signs (fun _ => false) box8434_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box8434_9_gram20_run (by decide +kernel)

def box8434_9_gram16 : Tree 12 := .split 2 0x769161a8 1 7 (46213457127133) box8434_9_gram17 box8434_9_gram20
private theorem box8434_9_gram16_checked : box8434_9_gram16.checkToFrom row8434Orientation.signs (fun _ => false) box8434_9_gram15_left = true :=
  Tree.checkToFrom_split_eq box8434_9_gram16_run box8434_9_gram16_left_eq box8434_9_gram16_right_eq box8434_9_gram17_checked box8434_9_gram20_checked

private def box8434_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_9_gram15_right.bind (run row8434Orientation.signs 2 0x769161a8))).map Grid.toRows)
private def box8434_9_gram21_run0 : Option (Grid 12) := box8434_9_gram21_run0Rows.map Grid.ofRows
private theorem box8434_9_gram21_run0_eq : (box8434_9_gram15_right.bind (run row8434Orientation.signs 2 0x769161a8)) = box8434_9_gram21_run0 := by decide +kernel

private theorem box8434_9_gram21_run : box8434_9_gram15_right.bind (run row8434Orientation.signs 2 0x769161a8) = box8434_9_gram21_run0 :=
  box8434_9_gram21_run0_eq

private def box8434_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_9_gram21_run0 0 0 1 7 (46213457127133) false).map Grid.toRows)
private def box8434_9_gram21_left : Option (Grid 12) := box8434_9_gram21_leftRows.map Grid.ofRows
private theorem box8434_9_gram21_left_eq : splitChild? row8434Orientation.signs box8434_9_gram21_run0 0 0 1 7 (46213457127133) false = box8434_9_gram21_left := by decide +kernel

private def box8434_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_9_gram21_run0 0 0 1 7 (46213457127133) true).map Grid.toRows)
private def box8434_9_gram21_right : Option (Grid 12) := box8434_9_gram21_rightRows.map Grid.ofRows
private theorem box8434_9_gram21_right_eq : splitChild? row8434Orientation.signs box8434_9_gram21_run0 0 0 1 7 (46213457127133) true = box8434_9_gram21_right := by decide +kernel

private def box8434_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_9_gram21_left.bind (run row8434Orientation.signs 9 0xb18787b4b184b471b187b184b174b4878741))).map Grid.toRows)
private def box8434_9_gram22_run0 : Option (Grid 12) := box8434_9_gram22_run0Rows.map Grid.ofRows
private theorem box8434_9_gram22_run0_eq : (box8434_9_gram21_left.bind (run row8434Orientation.signs 9 0xb18787b4b184b471b187b184b174b4878741)) = box8434_9_gram22_run0 := by decide +kernel

private theorem box8434_9_gram22_run : box8434_9_gram21_left.bind (run row8434Orientation.signs 9 0xb18787b4b184b471b187b184b174b4878741) = box8434_9_gram22_run0 :=
  box8434_9_gram22_run0_eq

def box8434_9_gram22 : Tree 12 := .close 9 0xb18787b4b184b471b187b184b174b4878741
private theorem box8434_9_gram22_checked : box8434_9_gram22.checkToFrom row8434Orientation.signs (fun _ => false) box8434_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box8434_9_gram22_run (by decide +kernel)

private def box8434_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_9_gram21_right.bind (run row8434Orientation.signs 32 0x50b7b08770b5b095507454a350626052659151a075405340531050b9b0a56074507450627691659151b961a853b7b184b3746174b0746074b0437691a84161a8b487648791a4a374a1746174a0749074b0736471437190718071407187417031))).map Grid.toRows)
private def box8434_9_gram23_run0 : Option (Grid 12) := box8434_9_gram23_run0Rows.map Grid.ofRows
private theorem box8434_9_gram23_run0_eq : (box8434_9_gram21_right.bind (run row8434Orientation.signs 32 0x50b7b08770b5b095507454a350626052659151a075405340531050b9b0a56074507450627691659151b961a853b7b184b3746174b0746074b0437691a84161a8b487648791a4a374a1746174a0749074b0736471437190718071407187417031)) = box8434_9_gram23_run0 := by decide +kernel

private def box8434_9_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_9_gram23_run0.bind (run row8434Orientation.signs 16 0x50b7b08770b5b095507454a350626052659151a075405340531050b9b0a56074))).map Grid.toRows)
private def box8434_9_gram23_run32 : Option (Grid 12) := box8434_9_gram23_run32Rows.map Grid.ofRows
private theorem box8434_9_gram23_run32_eq : (box8434_9_gram23_run0.bind (run row8434Orientation.signs 16 0x50b7b08770b5b095507454a350626052659151a075405340531050b9b0a56074)) = box8434_9_gram23_run32 := by decide +kernel

private theorem box8434_9_gram23_run : box8434_9_gram21_right.bind (run row8434Orientation.signs 48 0x50b7b08770b5b095507454a350626052659151a075405340531050b9b0a56074507450627691659151b961a853b7b184b3746174b0746074b0437691a84161a8b487648791a4a374a1746174a0749074b0736471437190718071407187417031) = box8434_9_gram23_run32 :=
  run_from_eq row8434Orientation.signs 32 16 0x50b7b08770b5b095507454a350626052659151a075405340531050b9b0a56074507450627691659151b961a853b7b184b3746174b0746074b0437691a84161a8b487648791a4a374a1746174a0749074b0736471437190718071407187417031 box8434_9_gram23_run0_eq (box8434_9_gram23_run32_eq)

def box8434_9_gram23 : Tree 12 := .close 48 0x50b7b08770b5b095507454a350626052659151a075405340531050b9b0a56074507450627691659151b961a853b7b184b3746174b0746074b0437691a84161a8b487648791a4a374a1746174a0749074b0736471437190718071407187417031
private theorem box8434_9_gram23_checked : box8434_9_gram23.checkToFrom row8434Orientation.signs (fun _ => false) box8434_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box8434_9_gram23_run (by decide +kernel)

def box8434_9_gram21 : Tree 12 := .split 2 0x769161a8 1 7 (46213457127133) box8434_9_gram22 box8434_9_gram23
private theorem box8434_9_gram21_checked : box8434_9_gram21.checkToFrom row8434Orientation.signs (fun _ => false) box8434_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box8434_9_gram21_run box8434_9_gram21_left_eq box8434_9_gram21_right_eq box8434_9_gram22_checked box8434_9_gram23_checked

def box8434_9_gram15 : Tree 12 := .split 10 0x90a44071a04161a991a451a4a174a074a1977031 1 8 (171934326791403) box8434_9_gram16 box8434_9_gram21
private theorem box8434_9_gram15_checked : box8434_9_gram15.checkToFrom row8434Orientation.signs (fun _ => false) box8434_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box8434_9_gram15_run box8434_9_gram15_left_eq box8434_9_gram15_right_eq box8434_9_gram16_checked box8434_9_gram21_checked

private def box8434_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_9_gram14_right.bind (run row8434Orientation.signs 32 0x6397a097907450744071a0317031403153a9a397a09791a451a49374a1747143437190717143437151b991a4a174b073714343717143437171434371904170314031a19793a4b174917471434371))).map Grid.toRows)
private def box8434_9_gram24_run0 : Option (Grid 12) := box8434_9_gram24_run0Rows.map Grid.ofRows
private theorem box8434_9_gram24_run0_eq : (box8434_9_gram14_right.bind (run row8434Orientation.signs 32 0x6397a097907450744071a0317031403153a9a397a09791a451a49374a1747143437190717143437151b991a4a174b073714343717143437171434371904170314031a19793a4b174917471434371)) = box8434_9_gram24_run0 := by decide +kernel

private def box8434_9_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_9_gram24_run0.bind (run row8434Orientation.signs 7 0x6397a097907450744071a0317031))).map Grid.toRows)
private def box8434_9_gram24_run32 : Option (Grid 12) := box8434_9_gram24_run32Rows.map Grid.ofRows
private theorem box8434_9_gram24_run32_eq : (box8434_9_gram24_run0.bind (run row8434Orientation.signs 7 0x6397a097907450744071a0317031)) = box8434_9_gram24_run32 := by decide +kernel

private theorem box8434_9_gram24_run : box8434_9_gram14_right.bind (run row8434Orientation.signs 39 0x6397a097907450744071a0317031403153a9a397a09791a451a49374a1747143437190717143437151b991a4a174b073714343717143437171434371904170314031a19793a4b174917471434371) = box8434_9_gram24_run32 :=
  run_from_eq row8434Orientation.signs 32 7 0x6397a097907450744071a0317031403153a9a397a09791a451a49374a1747143437190717143437151b991a4a174b073714343717143437171434371904170314031a19793a4b174917471434371 box8434_9_gram24_run0_eq (box8434_9_gram24_run32_eq)

private def box8434_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_9_gram24_run32 0 0 1 8 (171934326791403) false).map Grid.toRows)
private def box8434_9_gram24_left : Option (Grid 12) := box8434_9_gram24_leftRows.map Grid.ofRows
private theorem box8434_9_gram24_left_eq : splitChild? row8434Orientation.signs box8434_9_gram24_run32 0 0 1 8 (171934326791403) false = box8434_9_gram24_left := by decide +kernel

private def box8434_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_9_gram24_run32 0 0 1 8 (171934326791403) true).map Grid.toRows)
private def box8434_9_gram24_right : Option (Grid 12) := box8434_9_gram24_rightRows.map Grid.ofRows
private theorem box8434_9_gram24_right_eq : splitChild? row8434Orientation.signs box8434_9_gram24_run32 0 0 1 8 (171934326791403) true = box8434_9_gram24_right := by decide +kernel

private def box8434_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_9_gram24_left.bind (run row8434Orientation.signs 2 0x769161a8))).map Grid.toRows)
private def box8434_9_gram25_run0 : Option (Grid 12) := box8434_9_gram25_run0Rows.map Grid.ofRows
private theorem box8434_9_gram25_run0_eq : (box8434_9_gram24_left.bind (run row8434Orientation.signs 2 0x769161a8)) = box8434_9_gram25_run0 := by decide +kernel

private theorem box8434_9_gram25_run : box8434_9_gram24_left.bind (run row8434Orientation.signs 2 0x769161a8) = box8434_9_gram25_run0 :=
  box8434_9_gram25_run0_eq

private def box8434_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_9_gram25_run0 0 0 1 8 (154160369083184) false).map Grid.toRows)
private def box8434_9_gram25_left : Option (Grid 12) := box8434_9_gram25_leftRows.map Grid.ofRows
private theorem box8434_9_gram25_left_eq : splitChild? row8434Orientation.signs box8434_9_gram25_run0 0 0 1 8 (154160369083184) false = box8434_9_gram25_left := by decide +kernel

private def box8434_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_9_gram25_run0 0 0 1 8 (154160369083184) true).map Grid.toRows)
private def box8434_9_gram25_right : Option (Grid 12) := box8434_9_gram25_rightRows.map Grid.ofRows
private theorem box8434_9_gram25_right_eq : splitChild? row8434Orientation.signs box8434_9_gram25_run0 0 0 1 8 (154160369083184) true = box8434_9_gram25_right := by decide +kernel

private def box8434_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_9_gram25_left.bind (run row8434Orientation.signs 13 0x5470754054a75062659151a0754050626591607161a8a89498a1))).map Grid.toRows)
private def box8434_9_gram26_run0 : Option (Grid 12) := box8434_9_gram26_run0Rows.map Grid.ofRows
private theorem box8434_9_gram26_run0_eq : (box8434_9_gram25_left.bind (run row8434Orientation.signs 13 0x5470754054a75062659151a0754050626591607161a8a89498a1)) = box8434_9_gram26_run0 := by decide +kernel

private theorem box8434_9_gram26_run : box8434_9_gram25_left.bind (run row8434Orientation.signs 13 0x5470754054a75062659151a0754050626591607161a8a89498a1) = box8434_9_gram26_run0 :=
  box8434_9_gram26_run0_eq

def box8434_9_gram26 : Tree 12 := .close 13 0x5470754054a75062659151a0754050626591607161a8a89498a1
private theorem box8434_9_gram26_checked : box8434_9_gram26.checkToFrom row8434Orientation.signs (fun _ => false) box8434_9_gram25_left = true :=
  Tree.checkToFrom_close_eq box8434_9_gram26_run (by decide +kernel)

private def box8434_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_9_gram25_right.bind (run row8434Orientation.signs 25 0x507454a35062659151a075405340531050745062659151a075405062659151a0506260717691659161a8a894987498a18741))).map Grid.toRows)
private def box8434_9_gram27_run0 : Option (Grid 12) := box8434_9_gram27_run0Rows.map Grid.ofRows
private theorem box8434_9_gram27_run0_eq : (box8434_9_gram25_right.bind (run row8434Orientation.signs 25 0x507454a35062659151a075405340531050745062659151a075405062659151a0506260717691659161a8a894987498a18741)) = box8434_9_gram27_run0 := by decide +kernel

private theorem box8434_9_gram27_run : box8434_9_gram25_right.bind (run row8434Orientation.signs 25 0x507454a35062659151a075405340531050745062659151a075405062659151a0506260717691659161a8a894987498a18741) = box8434_9_gram27_run0 :=
  box8434_9_gram27_run0_eq

def box8434_9_gram27 : Tree 12 := .close 25 0x507454a35062659151a075405340531050745062659151a075405062659151a0506260717691659161a8a894987498a18741
private theorem box8434_9_gram27_checked : box8434_9_gram27.checkToFrom row8434Orientation.signs (fun _ => false) box8434_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box8434_9_gram27_run (by decide +kernel)

def box8434_9_gram25 : Tree 12 := .split 2 0x769161a8 1 8 (154160369083184) box8434_9_gram26 box8434_9_gram27
private theorem box8434_9_gram25_checked : box8434_9_gram25.checkToFrom row8434Orientation.signs (fun _ => false) box8434_9_gram24_left = true :=
  Tree.checkToFrom_split_eq box8434_9_gram25_run box8434_9_gram25_left_eq box8434_9_gram25_right_eq box8434_9_gram26_checked box8434_9_gram27_checked

private theorem box8434_9_gram28_run : box8434_9_gram24_right.bind (run row8434Orientation.signs 0 0x0) = box8434_9_gram24_right :=
  run_from_zero row8434Orientation.signs 0 box8434_9_gram24_right

private def box8434_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_9_gram24_right 0 0 1 8 (189708284499622) false).map Grid.toRows)
private def box8434_9_gram28_left : Option (Grid 12) := box8434_9_gram28_leftRows.map Grid.ofRows
private theorem box8434_9_gram28_left_eq : splitChild? row8434Orientation.signs box8434_9_gram24_right 0 0 1 8 (189708284499622) false = box8434_9_gram28_left := by decide +kernel

private def box8434_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_9_gram24_right 0 0 1 8 (189708284499622) true).map Grid.toRows)
private def box8434_9_gram28_right : Option (Grid 12) := box8434_9_gram28_rightRows.map Grid.ofRows
private theorem box8434_9_gram28_right_eq : splitChild? row8434Orientation.signs box8434_9_gram24_right 0 0 1 8 (189708284499622) true = box8434_9_gram28_right := by decide +kernel

private def box8434_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_9_gram28_left.bind (run row8434Orientation.signs 2 0x98a18341))).map Grid.toRows)
private def box8434_9_gram29_run0 : Option (Grid 12) := box8434_9_gram29_run0Rows.map Grid.ofRows
private theorem box8434_9_gram29_run0_eq : (box8434_9_gram28_left.bind (run row8434Orientation.signs 2 0x98a18341)) = box8434_9_gram29_run0 := by decide +kernel

private theorem box8434_9_gram29_run : box8434_9_gram28_left.bind (run row8434Orientation.signs 2 0x98a18341) = box8434_9_gram29_run0 :=
  box8434_9_gram29_run0_eq

private def box8434_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_9_gram29_run0 0 0 1 7 (85946636903451) false).map Grid.toRows)
private def box8434_9_gram29_left : Option (Grid 12) := box8434_9_gram29_leftRows.map Grid.ofRows
private theorem box8434_9_gram29_left_eq : splitChild? row8434Orientation.signs box8434_9_gram29_run0 0 0 1 7 (85946636903451) false = box8434_9_gram29_left := by decide +kernel

private def box8434_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_9_gram29_run0 0 0 1 7 (85946636903451) true).map Grid.toRows)
private def box8434_9_gram29_right : Option (Grid 12) := box8434_9_gram29_rightRows.map Grid.ofRows
private theorem box8434_9_gram29_right_eq : splitChild? row8434Orientation.signs box8434_9_gram29_run0 0 0 1 7 (85946636903451) true = box8434_9_gram29_right := by decide +kernel

private def box8434_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_9_gram29_left.bind (run row8434Orientation.signs 23 0xb0959074b0435062659151a061a860a8b487b38791a451a4a8949874a174a0745074837143718071407187417031))).map Grid.toRows)
private def box8434_9_gram30_run0 : Option (Grid 12) := box8434_9_gram30_run0Rows.map Grid.ofRows
private theorem box8434_9_gram30_run0_eq : (box8434_9_gram29_left.bind (run row8434Orientation.signs 23 0xb0959074b0435062659151a061a860a8b487b38791a451a4a8949874a174a0745074837143718071407187417031)) = box8434_9_gram30_run0 := by decide +kernel

private theorem box8434_9_gram30_run : box8434_9_gram29_left.bind (run row8434Orientation.signs 23 0xb0959074b0435062659151a061a860a8b487b38791a451a4a8949874a174a0745074837143718071407187417031) = box8434_9_gram30_run0 :=
  box8434_9_gram30_run0_eq

def box8434_9_gram30 : Tree 12 := .close 23 0xb0959074b0435062659151a061a860a8b487b38791a451a4a8949874a174a0745074837143718071407187417031
private theorem box8434_9_gram30_checked : box8434_9_gram30.checkToFrom row8434Orientation.signs (fun _ => false) box8434_9_gram29_left = true :=
  Tree.checkToFrom_close_eq box8434_9_gram30_run (by decide +kernel)

private def box8434_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_9_gram29_right.bind (run row8434Orientation.signs 19 0x60526591609150919071703151a061a8a09791a451a4a174a843714383714371907187417031))).map Grid.toRows)
private def box8434_9_gram31_run0 : Option (Grid 12) := box8434_9_gram31_run0Rows.map Grid.ofRows
private theorem box8434_9_gram31_run0_eq : (box8434_9_gram29_right.bind (run row8434Orientation.signs 19 0x60526591609150919071703151a061a8a09791a451a4a174a843714383714371907187417031)) = box8434_9_gram31_run0 := by decide +kernel

private theorem box8434_9_gram31_run : box8434_9_gram29_right.bind (run row8434Orientation.signs 19 0x60526591609150919071703151a061a8a09791a451a4a174a843714383714371907187417031) = box8434_9_gram31_run0 :=
  box8434_9_gram31_run0_eq

def box8434_9_gram31 : Tree 12 := .close 19 0x60526591609150919071703151a061a8a09791a451a4a174a843714383714371907187417031
private theorem box8434_9_gram31_checked : box8434_9_gram31.checkToFrom row8434Orientation.signs (fun _ => false) box8434_9_gram29_right = true :=
  Tree.checkToFrom_close_eq box8434_9_gram31_run (by decide +kernel)

def box8434_9_gram29 : Tree 12 := .split 2 0x98a18341 1 7 (85946636903451) box8434_9_gram30 box8434_9_gram31
private theorem box8434_9_gram29_checked : box8434_9_gram29.checkToFrom row8434Orientation.signs (fun _ => false) box8434_9_gram28_left = true :=
  Tree.checkToFrom_split_eq box8434_9_gram29_run box8434_9_gram29_left_eq box8434_9_gram29_right_eq box8434_9_gram30_checked box8434_9_gram31_checked

private def box8434_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_9_gram28_right.bind (run row8434Orientation.signs 3 0x83a661a88341))).map Grid.toRows)
private def box8434_9_gram32_run0 : Option (Grid 12) := box8434_9_gram32_run0Rows.map Grid.ofRows
private theorem box8434_9_gram32_run0_eq : (box8434_9_gram28_right.bind (run row8434Orientation.signs 3 0x83a661a88341)) = box8434_9_gram32_run0 := by decide +kernel

private theorem box8434_9_gram32_run : box8434_9_gram28_right.bind (run row8434Orientation.signs 3 0x83a661a88341) = box8434_9_gram32_run0 :=
  box8434_9_gram32_run0_eq

private def box8434_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_9_gram32_run0 0 0 1 7 (85946636903451) false).map Grid.toRows)
private def box8434_9_gram32_left : Option (Grid 12) := box8434_9_gram32_leftRows.map Grid.ofRows
private theorem box8434_9_gram32_left_eq : splitChild? row8434Orientation.signs box8434_9_gram32_run0 0 0 1 7 (85946636903451) false = box8434_9_gram32_left := by decide +kernel

private def box8434_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_9_gram32_run0 0 0 1 7 (85946636903451) true).map Grid.toRows)
private def box8434_9_gram32_right : Option (Grid 12) := box8434_9_gram32_rightRows.map Grid.ofRows
private theorem box8434_9_gram32_right_eq : splitChild? row8434Orientation.signs box8434_9_gram32_run0 0 0 1 7 (85946636903451) true = box8434_9_gram32_right := by decide +kernel

private def box8434_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_9_gram32_left.bind (run row8434Orientation.signs 22 0xb087b095b0745074b04350627591659151a0b48791a451a4a174a07490746074507476918071407187417031))).map Grid.toRows)
private def box8434_9_gram33_run0 : Option (Grid 12) := box8434_9_gram33_run0Rows.map Grid.ofRows
private theorem box8434_9_gram33_run0_eq : (box8434_9_gram32_left.bind (run row8434Orientation.signs 22 0xb087b095b0745074b04350627591659151a0b48791a451a4a174a07490746074507476918071407187417031)) = box8434_9_gram33_run0 := by decide +kernel

private theorem box8434_9_gram33_run : box8434_9_gram32_left.bind (run row8434Orientation.signs 22 0xb087b095b0745074b04350627591659151a0b48791a451a4a174a07490746074507476918071407187417031) = box8434_9_gram33_run0 :=
  box8434_9_gram33_run0_eq

def box8434_9_gram33 : Tree 12 := .close 22 0xb087b095b0745074b04350627591659151a0b48791a451a4a174a07490746074507476918071407187417031
private theorem box8434_9_gram33_checked : box8434_9_gram33.checkToFrom row8434Orientation.signs (fun _ => false) box8434_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box8434_9_gram33_run (by decide +kernel)

private def box8434_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_9_gram32_right.bind (run row8434Orientation.signs 24 0xb095b074b483506283a16591b0916091437190717031403151a061a8a097b38791a4a174714383714371907187417031))).map Grid.toRows)
private def box8434_9_gram34_run0 : Option (Grid 12) := box8434_9_gram34_run0Rows.map Grid.ofRows
private theorem box8434_9_gram34_run0_eq : (box8434_9_gram32_right.bind (run row8434Orientation.signs 24 0xb095b074b483506283a16591b0916091437190717031403151a061a8a097b38791a4a174714383714371907187417031)) = box8434_9_gram34_run0 := by decide +kernel

private theorem box8434_9_gram34_run : box8434_9_gram32_right.bind (run row8434Orientation.signs 24 0xb095b074b483506283a16591b0916091437190717031403151a061a8a097b38791a4a174714383714371907187417031) = box8434_9_gram34_run0 :=
  box8434_9_gram34_run0_eq

def box8434_9_gram34 : Tree 12 := .close 24 0xb095b074b483506283a16591b0916091437190717031403151a061a8a097b38791a4a174714383714371907187417031
private theorem box8434_9_gram34_checked : box8434_9_gram34.checkToFrom row8434Orientation.signs (fun _ => false) box8434_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box8434_9_gram34_run (by decide +kernel)

def box8434_9_gram32 : Tree 12 := .split 3 0x83a661a88341 1 7 (85946636903451) box8434_9_gram33 box8434_9_gram34
private theorem box8434_9_gram32_checked : box8434_9_gram32.checkToFrom row8434Orientation.signs (fun _ => false) box8434_9_gram28_right = true :=
  Tree.checkToFrom_split_eq box8434_9_gram32_run box8434_9_gram32_left_eq box8434_9_gram32_right_eq box8434_9_gram33_checked box8434_9_gram34_checked

def box8434_9_gram28 : Tree 12 := .split 0 0x0 1 8 (189708284499622) box8434_9_gram29 box8434_9_gram32
private theorem box8434_9_gram28_checked : box8434_9_gram28.checkToFrom row8434Orientation.signs (fun _ => false) box8434_9_gram24_right = true :=
  Tree.checkToFrom_split_eq box8434_9_gram28_run box8434_9_gram28_left_eq box8434_9_gram28_right_eq box8434_9_gram29_checked box8434_9_gram32_checked

def box8434_9_gram24 : Tree 12 := .split 39 0x6397a097907450744071a0317031403153a9a397a09791a451a49374a1747143437190717143437151b991a4a174b073714343717143437171434371904170314031a19793a4b174917471434371 1 8 (171934326791403) box8434_9_gram25 box8434_9_gram28
private theorem box8434_9_gram24_checked : box8434_9_gram24.checkToFrom row8434Orientation.signs (fun _ => false) box8434_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box8434_9_gram24_run box8434_9_gram24_left_eq box8434_9_gram24_right_eq box8434_9_gram25_checked box8434_9_gram28_checked

def box8434_9_gram14 : Tree 12 := .split 2 0xb1846184 1 7 (69109507392352) box8434_9_gram15 box8434_9_gram24
private theorem box8434_9_gram14_checked : box8434_9_gram14.checkToFrom row8434Orientation.signs (fun _ => false) box8434_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box8434_9_gram14_run box8434_9_gram14_left_eq box8434_9_gram14_right_eq box8434_9_gram15_checked box8434_9_gram24_checked

def box8434_9_gram0 : Tree 12 := .split 16 0x403121303210714343712130321054b9648787a6ba9575b49874b37481742130 1 8 (136386411374966) box8434_9_gram1 box8434_9_gram14
private theorem box8434_9_gram0_checked : box8434_9_gram0.checkToFrom row8434Orientation.signs (fun _ => false) box8434_9_start = true :=
  Tree.checkToFrom_split_eq box8434_9_gram0_run box8434_9_gram0_left_eq box8434_9_gram0_right_eq box8434_9_gram1_checked box8434_9_gram14_checked

def box8434_9 : CoherenceTree 12 := .box box8434_9_gram0

theorem box8434_9_checked : box8434_9.withAngles row8434Pattern row8434Orientation.signs row8434Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8434Pattern) (s := row8434Orientation.signs) (cuts := row8434Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box8434_9_gram0)
    box8434_9_start_eq box8434_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
