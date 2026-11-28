module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box14.Bounds

/-! # Gram checks for row 11104 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11104_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram60_left.bind (run row11104Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11104_14_gram61_run0 : Option (Grid 12) := box11104_14_gram61_run0Rows.map Grid.ofRows
private theorem box11104_14_gram61_run0_eq : (box11104_14_gram60_left.bind (run row11104Orientation.signs 1 0x4031)) = box11104_14_gram61_run0 := by decide +kernel

private theorem box11104_14_gram61_run : box11104_14_gram60_left.bind (run row11104Orientation.signs 1 0x4031) = box11104_14_gram61_run0 :=
  box11104_14_gram61_run0_eq

private def box11104_14_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram61_run0 0 0 3 6 (80268637575026) false).map Grid.toRows)
private def box11104_14_gram61_left : Option (Grid 12) := box11104_14_gram61_leftRows.map Grid.ofRows
private theorem box11104_14_gram61_left_eq : splitChild? row11104Orientation.signs box11104_14_gram61_run0 0 0 3 6 (80268637575026) false = box11104_14_gram61_left := by decide +kernel

private def box11104_14_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram61_run0 0 0 3 6 (80268637575026) true).map Grid.toRows)
private def box11104_14_gram61_right : Option (Grid 12) := box11104_14_gram61_rightRows.map Grid.ofRows
private theorem box11104_14_gram61_right_eq : splitChild? row11104Orientation.signs box11104_14_gram61_run0 0 0 3 6 (80268637575026) true = box11104_14_gram61_right := by decide +kernel

private def box11104_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram61_left.bind (run row11104Orientation.signs 5 0x70636031936461436043))).map Grid.toRows)
private def box11104_14_gram62_run0 : Option (Grid 12) := box11104_14_gram62_run0Rows.map Grid.ofRows
private theorem box11104_14_gram62_run0_eq : (box11104_14_gram61_left.bind (run row11104Orientation.signs 5 0x70636031936461436043)) = box11104_14_gram62_run0 := by decide +kernel

private theorem box11104_14_gram62_run : box11104_14_gram61_left.bind (run row11104Orientation.signs 5 0x70636031936461436043) = box11104_14_gram62_run0 :=
  box11104_14_gram62_run0_eq

private def box11104_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram62_run0 0 0 3 4 (38377063079357) false).map Grid.toRows)
private def box11104_14_gram62_left : Option (Grid 12) := box11104_14_gram62_leftRows.map Grid.ofRows
private theorem box11104_14_gram62_left_eq : splitChild? row11104Orientation.signs box11104_14_gram62_run0 0 0 3 4 (38377063079357) false = box11104_14_gram62_left := by decide +kernel

private def box11104_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram62_run0 0 0 3 4 (38377063079357) true).map Grid.toRows)
private def box11104_14_gram62_right : Option (Grid 12) := box11104_14_gram62_rightRows.map Grid.ofRows
private theorem box11104_14_gram62_right_eq : splitChild? row11104Orientation.signs box11104_14_gram62_run0 0 0 3 4 (38377063079357) true = box11104_14_gram62_right := by decide +kernel

private def box11104_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram62_left.bind (run row11104Orientation.signs 24 0x75212140b483726351638043653290313260849375436031b39793649164746371636543914361439043604340317430))).map Grid.toRows)
private def box11104_14_gram63_run0 : Option (Grid 12) := box11104_14_gram63_run0Rows.map Grid.ofRows
private theorem box11104_14_gram63_run0_eq : (box11104_14_gram62_left.bind (run row11104Orientation.signs 24 0x75212140b483726351638043653290313260849375436031b39793649164746371636543914361439043604340317430)) = box11104_14_gram63_run0 := by decide +kernel

private theorem box11104_14_gram63_run : box11104_14_gram62_left.bind (run row11104Orientation.signs 24 0x75212140b483726351638043653290313260849375436031b39793649164746371636543914361439043604340317430) = box11104_14_gram63_run0 :=
  box11104_14_gram63_run0_eq

private def box11104_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram63_run0 0 0 3 6 (75119610043394) false).map Grid.toRows)
private def box11104_14_gram63_left : Option (Grid 12) := box11104_14_gram63_leftRows.map Grid.ofRows
private theorem box11104_14_gram63_left_eq : splitChild? row11104Orientation.signs box11104_14_gram63_run0 0 0 3 6 (75119610043394) false = box11104_14_gram63_left := by decide +kernel

private def box11104_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram63_run0 0 0 3 6 (75119610043394) true).map Grid.toRows)
private def box11104_14_gram63_right : Option (Grid 12) := box11104_14_gram63_rightRows.map Grid.ofRows
private theorem box11104_14_gram63_right_eq : splitChild? row11104Orientation.signs box11104_14_gram63_run0 0 0 3 6 (75119610043394) true = box11104_14_gram63_right := by decide +kernel

private def box11104_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram63_left.bind (run row11104Orientation.signs 32 0x1073706371b26052b142b271726172512130b285825432545463426351636543824354ba3254b483b183b573426351435043b342653254bab28582543254b573824354ba75b8b57387637563426386436532326075b8b197407684938193b483b573b56360318790b497b397b67497649364916487637563746371637063864361436043653260313260))).map Grid.toRows)
private def box11104_14_gram64_run0 : Option (Grid 12) := box11104_14_gram64_run0Rows.map Grid.ofRows
private theorem box11104_14_gram64_run0_eq : (box11104_14_gram63_left.bind (run row11104Orientation.signs 32 0x1073706371b26052b142b271726172512130b285825432545463426351636543824354ba3254b483b183b573426351435043b342653254bab28582543254b573824354ba75b8b57387637563426386436532326075b8b197407684938193b483b573b56360318790b497b397b67497649364916487637563746371637063864361436043653260313260)) = box11104_14_gram64_run0 := by decide +kernel

private def box11104_14_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram64_run0.bind (run row11104Orientation.signs 32 0x1073706371b26052b142b271726172512130b285825432545463426351636543824354ba3254b483b183b573426351435043b342653254bab28582543254b573824354ba75b8b5738763))).map Grid.toRows)
private def box11104_14_gram64_run32 : Option (Grid 12) := box11104_14_gram64_run32Rows.map Grid.ofRows
private theorem box11104_14_gram64_run32_eq : (box11104_14_gram64_run0.bind (run row11104Orientation.signs 32 0x1073706371b26052b142b271726172512130b285825432545463426351636543824354ba3254b483b183b573426351435043b342653254bab28582543254b573824354ba75b8b5738763)) = box11104_14_gram64_run32 := by decide +kernel

private def box11104_14_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram64_run32.bind (run row11104Orientation.signs 5 0x1073706371b26052b142))).map Grid.toRows)
private def box11104_14_gram64_run64 : Option (Grid 12) := box11104_14_gram64_run64Rows.map Grid.ofRows
private theorem box11104_14_gram64_run64_eq : (box11104_14_gram64_run32.bind (run row11104Orientation.signs 5 0x1073706371b26052b142)) = box11104_14_gram64_run64 := by decide +kernel

private theorem box11104_14_gram64_run : box11104_14_gram63_left.bind (run row11104Orientation.signs 69 0x1073706371b26052b142b271726172512130b285825432545463426351636543824354ba3254b483b183b573426351435043b342653254bab28582543254b573824354ba75b8b57387637563426386436532326075b8b197407684938193b483b573b56360318790b497b397b67497649364916487637563746371637063864361436043653260313260) = box11104_14_gram64_run64 :=
  run_from_eq row11104Orientation.signs 32 37 0x1073706371b26052b142b271726172512130b285825432545463426351636543824354ba3254b483b183b573426351435043b342653254bab28582543254b573824354ba75b8b57387637563426386436532326075b8b197407684938193b483b573b56360318790b497b397b67497649364916487637563746371637063864361436043653260313260 box11104_14_gram64_run0_eq (run_from_eq row11104Orientation.signs 32 5 0x1073706371b26052b142b271726172512130b285825432545463426351636543824354ba3254b483b183b573426351435043b342653254bab28582543254b573824354ba75b8b5738763 box11104_14_gram64_run32_eq (box11104_14_gram64_run64_eq))

def box11104_14_gram64 : Tree 12 := .close 69 0x1073706371b26052b142b271726172512130b285825432545463426351636543824354ba3254b483b183b573426351435043b342653254bab28582543254b573824354ba75b8b57387637563426386436532326075b8b197407684938193b483b573b56360318790b497b397b67497649364916487637563746371637063864361436043653260313260
private theorem box11104_14_gram64_checked : box11104_14_gram64.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram63_left = true :=
  Tree.checkToFrom_close_eq box11104_14_gram64_run (by decide +kernel)

private def box11104_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram63_right.bind (run row11104Orientation.signs 27 0x54bab57375b8b573876375637263864375b884938763b5636532603187903260b497b397b67497649364746370638643614360436031))).map Grid.toRows)
private def box11104_14_gram65_run0 : Option (Grid 12) := box11104_14_gram65_run0Rows.map Grid.ofRows
private theorem box11104_14_gram65_run0_eq : (box11104_14_gram63_right.bind (run row11104Orientation.signs 27 0x54bab57375b8b573876375637263864375b884938763b5636532603187903260b497b397b67497649364746370638643614360436031)) = box11104_14_gram65_run0 := by decide +kernel

private theorem box11104_14_gram65_run : box11104_14_gram63_right.bind (run row11104Orientation.signs 27 0x54bab57375b8b573876375637263864375b884938763b5636532603187903260b497b397b67497649364746370638643614360436031) = box11104_14_gram65_run0 :=
  box11104_14_gram65_run0_eq

private def box11104_14_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram65_run0 0 0 3 4 (33577712669033) false).map Grid.toRows)
private def box11104_14_gram65_left : Option (Grid 12) := box11104_14_gram65_leftRows.map Grid.ofRows
private theorem box11104_14_gram65_left_eq : splitChild? row11104Orientation.signs box11104_14_gram65_run0 0 0 3 4 (33577712669033) false = box11104_14_gram65_left := by decide +kernel

private def box11104_14_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram65_run0 0 0 3 4 (33577712669033) true).map Grid.toRows)
private def box11104_14_gram65_right : Option (Grid 12) := box11104_14_gram65_rightRows.map Grid.ofRows
private theorem box11104_14_gram65_right_eq : splitChild? row11104Orientation.signs box11104_14_gram65_run0 0 0 3 4 (33577712669033) true = box11104_14_gram65_right := by decide +kernel

private def box11104_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram65_left.bind (run row11104Orientation.signs 32 0x217575a4756354637263516351436532725121703260324054baa7b975b853b8b597b497b3979764936487637463716370634063864395436143514360434031))).map Grid.toRows)
private def box11104_14_gram66_run0 : Option (Grid 12) := box11104_14_gram66_run0Rows.map Grid.ofRows
private theorem box11104_14_gram66_run0_eq : (box11104_14_gram65_left.bind (run row11104Orientation.signs 32 0x217575a4756354637263516351436532725121703260324054baa7b975b853b8b597b497b3979764936487637463716370634063864395436143514360434031)) = box11104_14_gram66_run0 := by decide +kernel

private theorem box11104_14_gram66_run : box11104_14_gram65_left.bind (run row11104Orientation.signs 32 0x217575a4756354637263516351436532725121703260324054baa7b975b853b8b597b497b3979764936487637463716370634063864395436143514360434031) = box11104_14_gram66_run0 :=
  box11104_14_gram66_run0_eq

def box11104_14_gram66 : Tree 12 := .close 32 0x217575a4756354637263516351436532725121703260324054baa7b975b853b8b597b497b3979764936487637463716370634063864395436143514360434031
private theorem box11104_14_gram66_checked : box11104_14_gram66.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram65_left = true :=
  Tree.checkToFrom_close_eq box11104_14_gram66_run (by decide +kernel)

private def box11104_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram65_right.bind (run row11104Orientation.signs 19 0x72a4a754a25475635463726342636532324054baa7b953b8b497b39797649364746342634031))).map Grid.toRows)
private def box11104_14_gram67_run0 : Option (Grid 12) := box11104_14_gram67_run0Rows.map Grid.ofRows
private theorem box11104_14_gram67_run0_eq : (box11104_14_gram65_right.bind (run row11104Orientation.signs 19 0x72a4a754a25475635463726342636532324054baa7b953b8b497b39797649364746342634031)) = box11104_14_gram67_run0 := by decide +kernel

private theorem box11104_14_gram67_run : box11104_14_gram65_right.bind (run row11104Orientation.signs 19 0x72a4a754a25475635463726342636532324054baa7b953b8b497b39797649364746342634031) = box11104_14_gram67_run0 :=
  box11104_14_gram67_run0_eq

def box11104_14_gram67 : Tree 12 := .close 19 0x72a4a754a25475635463726342636532324054baa7b953b8b497b39797649364746342634031
private theorem box11104_14_gram67_checked : box11104_14_gram67.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram65_right = true :=
  Tree.checkToFrom_close_eq box11104_14_gram67_run (by decide +kernel)

def box11104_14_gram65 : Tree 12 := .split 27 0x54bab57375b8b573876375637263864375b884938763b5636532603187903260b497b397b67497649364746370638643614360436031 3 4 (33577712669033) box11104_14_gram66 box11104_14_gram67
private theorem box11104_14_gram65_checked : box11104_14_gram65.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram63_right = true :=
  Tree.checkToFrom_split_eq box11104_14_gram65_run box11104_14_gram65_left_eq box11104_14_gram65_right_eq box11104_14_gram66_checked box11104_14_gram67_checked

def box11104_14_gram63 : Tree 12 := .split 24 0x75212140b483726351638043653290313260849375436031b39793649164746371636543914361439043604340317430 3 6 (75119610043394) box11104_14_gram64 box11104_14_gram65
private theorem box11104_14_gram63_checked : box11104_14_gram63.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram62_left = true :=
  Tree.checkToFrom_split_eq box11104_14_gram63_run box11104_14_gram63_left_eq box11104_14_gram63_right_eq box11104_14_gram64_checked box11104_14_gram65_checked

private def box11104_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram62_right.bind (run row11104Orientation.signs 32 0x765353426532324054ba5376b4a542a575a4b5736573a243b342b48054ba5476b4a5b285a37575a4b57382438043b042a341849054bab297b28575a4b57375635463924382438043653232407520b497b097a37675a4a674b2748493b483b273546372634263904350436532b4903240a7b9b397b09797649364b073746354637063654390436043904140317430))).map Grid.toRows)
private def box11104_14_gram68_run0 : Option (Grid 12) := box11104_14_gram68_run0Rows.map Grid.ofRows
private theorem box11104_14_gram68_run0_eq : (box11104_14_gram62_right.bind (run row11104Orientation.signs 32 0x765353426532324054ba5376b4a542a575a4b5736573a243b342b48054ba5476b4a5b285a37575a4b57382438043b042a341849054bab297b28575a4b57375635463924382438043653232407520b497b097a37675a4a674b2748493b483b273546372634263904350436532b4903240a7b9b397b09797649364b073746354637063654390436043904140317430)) = box11104_14_gram68_run0 := by decide +kernel

private def box11104_14_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram68_run0.bind (run row11104Orientation.signs 32 0x765353426532324054ba5376b4a542a575a4b5736573a243b342b48054ba5476b4a5b285a37575a4b57382438043b042a341849054bab297b28575a4b57375635463924382438043653232407520))).map Grid.toRows)
private def box11104_14_gram68_run32 : Option (Grid 12) := box11104_14_gram68_run32Rows.map Grid.ofRows
private theorem box11104_14_gram68_run32_eq : (box11104_14_gram68_run0.bind (run row11104Orientation.signs 32 0x765353426532324054ba5376b4a542a575a4b5736573a243b342b48054ba5476b4a5b285a37575a4b57382438043b042a341849054bab297b28575a4b57375635463924382438043653232407520)) = box11104_14_gram68_run32 := by decide +kernel

private def box11104_14_gram68_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram68_run32.bind (run row11104Orientation.signs 7 0x765353426532324054ba5376b4a5))).map Grid.toRows)
private def box11104_14_gram68_run64 : Option (Grid 12) := box11104_14_gram68_run64Rows.map Grid.ofRows
private theorem box11104_14_gram68_run64_eq : (box11104_14_gram68_run32.bind (run row11104Orientation.signs 7 0x765353426532324054ba5376b4a5)) = box11104_14_gram68_run64 := by decide +kernel

private theorem box11104_14_gram68_run : box11104_14_gram62_right.bind (run row11104Orientation.signs 71 0x765353426532324054ba5376b4a542a575a4b5736573a243b342b48054ba5476b4a5b285a37575a4b57382438043b042a341849054bab297b28575a4b57375635463924382438043653232407520b497b097a37675a4a674b2748493b483b273546372634263904350436532b4903240a7b9b397b09797649364b073746354637063654390436043904140317430) = box11104_14_gram68_run64 :=
  run_from_eq row11104Orientation.signs 32 39 0x765353426532324054ba5376b4a542a575a4b5736573a243b342b48054ba5476b4a5b285a37575a4b57382438043b042a341849054bab297b28575a4b57375635463924382438043653232407520b497b097a37675a4a674b2748493b483b273546372634263904350436532b4903240a7b9b397b09797649364b073746354637063654390436043904140317430 box11104_14_gram68_run0_eq (run_from_eq row11104Orientation.signs 32 7 0x765353426532324054ba5376b4a542a575a4b5736573a243b342b48054ba5476b4a5b285a37575a4b57382438043b042a341849054bab297b28575a4b57375635463924382438043653232407520 box11104_14_gram68_run32_eq (box11104_14_gram68_run64_eq))

def box11104_14_gram68 : Tree 12 := .close 71 0x765353426532324054ba5376b4a542a575a4b5736573a243b342b48054ba5476b4a5b285a37575a4b57382438043b042a341849054bab297b28575a4b57375635463924382438043653232407520b497b097a37675a4a674b2748493b483b273546372634263904350436532b4903240a7b9b397b09797649364b073746354637063654390436043904140317430
private theorem box11104_14_gram68_checked : box11104_14_gram68.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram62_right = true :=
  Tree.checkToFrom_close_eq box11104_14_gram68_run (by decide +kernel)

def box11104_14_gram62 : Tree 12 := .split 5 0x70636031936461436043 3 4 (38377063079357) box11104_14_gram63 box11104_14_gram68
private theorem box11104_14_gram62_checked : box11104_14_gram62.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram61_left = true :=
  Tree.checkToFrom_split_eq box11104_14_gram62_run box11104_14_gram62_left_eq box11104_14_gram62_right_eq box11104_14_gram63_checked box11104_14_gram68_checked

private def box11104_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram61_right.bind (run row11104Orientation.signs 3 0x936487637163))).map Grid.toRows)
private def box11104_14_gram69_run0 : Option (Grid 12) := box11104_14_gram69_run0Rows.map Grid.ofRows
private theorem box11104_14_gram69_run0_eq : (box11104_14_gram61_right.bind (run row11104Orientation.signs 3 0x936487637163)) = box11104_14_gram69_run0 := by decide +kernel

private theorem box11104_14_gram69_run : box11104_14_gram61_right.bind (run row11104Orientation.signs 3 0x936487637163) = box11104_14_gram69_run0 :=
  box11104_14_gram69_run0_eq

private def box11104_14_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram69_run0 0 0 3 4 (38377063079357) false).map Grid.toRows)
private def box11104_14_gram69_left : Option (Grid 12) := box11104_14_gram69_leftRows.map Grid.ofRows
private theorem box11104_14_gram69_left_eq : splitChild? row11104Orientation.signs box11104_14_gram69_run0 0 0 3 4 (38377063079357) false = box11104_14_gram69_left := by decide +kernel

private def box11104_14_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram69_run0 0 0 3 4 (38377063079357) true).map Grid.toRows)
private def box11104_14_gram69_right : Option (Grid 12) := box11104_14_gram69_rightRows.map Grid.ofRows
private theorem box11104_14_gram69_right_eq : splitChild? row11104Orientation.signs box11104_14_gram69_run0 0 0 3 4 (38377063079357) true = box11104_14_gram69_right := by decide +kernel

private def box11104_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram69_left.bind (run row11104Orientation.signs 16 0xb183804360318493754391432140b39793647463654381436143604374314031))).map Grid.toRows)
private def box11104_14_gram70_run0 : Option (Grid 12) := box11104_14_gram70_run0Rows.map Grid.ofRows
private theorem box11104_14_gram70_run0_eq : (box11104_14_gram69_left.bind (run row11104Orientation.signs 16 0xb183804360318493754391432140b39793647463654381436143604374314031)) = box11104_14_gram70_run0 := by decide +kernel

private theorem box11104_14_gram70_run : box11104_14_gram69_left.bind (run row11104Orientation.signs 16 0xb183804360318493754391432140b39793647463654381436143604374314031) = box11104_14_gram70_run0 :=
  box11104_14_gram70_run0_eq

private def box11104_14_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram70_run0 0 0 3 6 (85417665106658) false).map Grid.toRows)
private def box11104_14_gram70_left : Option (Grid 12) := box11104_14_gram70_leftRows.map Grid.ofRows
private theorem box11104_14_gram70_left_eq : splitChild? row11104Orientation.signs box11104_14_gram70_run0 0 0 3 6 (85417665106658) false = box11104_14_gram70_left := by decide +kernel

private def box11104_14_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram70_run0 0 0 3 6 (85417665106658) true).map Grid.toRows)
private def box11104_14_gram70_right : Option (Grid 12) := box11104_14_gram70_rightRows.map Grid.ofRows
private theorem box11104_14_gram70_right_eq : splitChild? row11104Orientation.signs box11104_14_gram70_run0 0 0 3 6 (85417665106658) true = box11104_14_gram70_right := by decide +kernel

private def box11104_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram70_left.bind (run row11104Orientation.signs 24 0x75b8b57375b887637563864387903260849390439031603175212170b397976493647463726371635163706360433260))).map Grid.toRows)
private def box11104_14_gram71_run0 : Option (Grid 12) := box11104_14_gram71_run0Rows.map Grid.ofRows
private theorem box11104_14_gram71_run0_eq : (box11104_14_gram70_left.bind (run row11104Orientation.signs 24 0x75b8b57375b887637563864387903260849390439031603175212170b397976493647463726371635163706360433260)) = box11104_14_gram71_run0 := by decide +kernel

private theorem box11104_14_gram71_run : box11104_14_gram70_left.bind (run row11104Orientation.signs 24 0x75b8b57375b887637563864387903260849390439031603175212170b397976493647463726371635163706360433260) = box11104_14_gram71_run0 :=
  box11104_14_gram71_run0_eq

private def box11104_14_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram71_run0 0 0 3 4 (33577712669033) false).map Grid.toRows)
private def box11104_14_gram71_left : Option (Grid 12) := box11104_14_gram71_leftRows.map Grid.ofRows
private theorem box11104_14_gram71_left_eq : splitChild? row11104Orientation.signs box11104_14_gram71_run0 0 0 3 4 (33577712669033) false = box11104_14_gram71_left := by decide +kernel

private def box11104_14_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram71_run0 0 0 3 4 (33577712669033) true).map Grid.toRows)
private def box11104_14_gram71_right : Option (Grid 12) := box11104_14_gram71_rightRows.map Grid.ofRows
private theorem box11104_14_gram71_right_eq : splitChild? row11104Orientation.signs box11104_14_gram71_run0 0 0 3 4 (33577712669033) true = box11104_14_gram71_right := by decide +kernel

private def box11104_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram71_left.bind (run row11104Orientation.signs 32 0x21b7b285b1a48254a154b4837263426382435143b3422170326054bab197a197b28582548493b483b57375634263706382436532726160313260324054baa7b9b597b497b39797649364b483746371639543614360434031))).map Grid.toRows)
private def box11104_14_gram72_run0 : Option (Grid 12) := box11104_14_gram72_run0Rows.map Grid.ofRows
private theorem box11104_14_gram72_run0_eq : (box11104_14_gram71_left.bind (run row11104Orientation.signs 32 0x21b7b285b1a48254a154b4837263426382435143b3422170326054bab197a197b28582548493b483b57375634263706382436532726160313260324054baa7b9b597b497b39797649364b483746371639543614360434031)) = box11104_14_gram72_run0 := by decide +kernel

private def box11104_14_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram72_run0.bind (run row11104Orientation.signs 12 0x21b7b285b1a48254a154b4837263426382435143b3422170))).map Grid.toRows)
private def box11104_14_gram72_run32 : Option (Grid 12) := box11104_14_gram72_run32Rows.map Grid.ofRows
private theorem box11104_14_gram72_run32_eq : (box11104_14_gram72_run0.bind (run row11104Orientation.signs 12 0x21b7b285b1a48254a154b4837263426382435143b3422170)) = box11104_14_gram72_run32 := by decide +kernel

private theorem box11104_14_gram72_run : box11104_14_gram71_left.bind (run row11104Orientation.signs 44 0x21b7b285b1a48254a154b4837263426382435143b3422170326054bab197a197b28582548493b483b57375634263706382436532726160313260324054baa7b9b597b497b39797649364b483746371639543614360434031) = box11104_14_gram72_run32 :=
  run_from_eq row11104Orientation.signs 32 12 0x21b7b285b1a48254a154b4837263426382435143b3422170326054bab197a197b28582548493b483b57375634263706382436532726160313260324054baa7b9b597b497b39797649364b483746371639543614360434031 box11104_14_gram72_run0_eq (box11104_14_gram72_run32_eq)

def box11104_14_gram72 : Tree 12 := .close 44 0x21b7b285b1a48254a154b4837263426382435143b3422170326054bab197a197b28582548493b483b57375634263706382436532726160313260324054baa7b9b597b497b39797649364b483746371639543614360434031
private theorem box11104_14_gram72_checked : box11104_14_gram72.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram71_left = true :=
  Tree.checkToFrom_close_eq box11104_14_gram72_run (by decide +kernel)

private def box11104_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram71_right.bind (run row11104Orientation.signs 32 0x21b7b197b2858275826575a472548793657375635463726342638243914365323240214054baa7b975b8b597b49797649364b4838763756374634263716386439543654361434031))).map Grid.toRows)
private def box11104_14_gram73_run0 : Option (Grid 12) := box11104_14_gram73_run0Rows.map Grid.ofRows
private theorem box11104_14_gram73_run0_eq : (box11104_14_gram71_right.bind (run row11104Orientation.signs 32 0x21b7b197b2858275826575a472548793657375635463726342638243914365323240214054baa7b975b8b597b49797649364b4838763756374634263716386439543654361434031)) = box11104_14_gram73_run0 := by decide +kernel

private def box11104_14_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram73_run0.bind (run row11104Orientation.signs 4 0x21b7b197b2858275))).map Grid.toRows)
private def box11104_14_gram73_run32 : Option (Grid 12) := box11104_14_gram73_run32Rows.map Grid.ofRows
private theorem box11104_14_gram73_run32_eq : (box11104_14_gram73_run0.bind (run row11104Orientation.signs 4 0x21b7b197b2858275)) = box11104_14_gram73_run32 := by decide +kernel

private theorem box11104_14_gram73_run : box11104_14_gram71_right.bind (run row11104Orientation.signs 36 0x21b7b197b2858275826575a472548793657375635463726342638243914365323240214054baa7b975b8b597b49797649364b4838763756374634263716386439543654361434031) = box11104_14_gram73_run32 :=
  run_from_eq row11104Orientation.signs 32 4 0x21b7b197b2858275826575a472548793657375635463726342638243914365323240214054baa7b975b8b597b49797649364b4838763756374634263716386439543654361434031 box11104_14_gram73_run0_eq (box11104_14_gram73_run32_eq)

def box11104_14_gram73 : Tree 12 := .close 36 0x21b7b197b2858275826575a472548793657375635463726342638243914365323240214054baa7b975b8b597b49797649364b4838763756374634263716386439543654361434031
private theorem box11104_14_gram73_checked : box11104_14_gram73.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram71_right = true :=
  Tree.checkToFrom_close_eq box11104_14_gram73_run (by decide +kernel)

def box11104_14_gram71 : Tree 12 := .split 24 0x75b8b57375b887637563864387903260849390439031603175212170b397976493647463726371635163706360433260 3 4 (33577712669033) box11104_14_gram72 box11104_14_gram73
private theorem box11104_14_gram71_checked : box11104_14_gram71.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram70_left = true :=
  Tree.checkToFrom_split_eq box11104_14_gram71_run box11104_14_gram71_left_eq box11104_14_gram71_right_eq box11104_14_gram72_checked box11104_14_gram73_checked

private def box11104_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram70_right.bind (run row11104Orientation.signs 28 0x5062657375b8b59775b8b57387638643879075b8b593849370639543904390316031a7b99764876493648763756374638643654361436043))).map Grid.toRows)
private def box11104_14_gram74_run0 : Option (Grid 12) := box11104_14_gram74_run0Rows.map Grid.ofRows
private theorem box11104_14_gram74_run0_eq : (box11104_14_gram70_right.bind (run row11104Orientation.signs 28 0x5062657375b8b59775b8b57387638643879075b8b593849370639543904390316031a7b99764876493648763756374638643654361436043)) = box11104_14_gram74_run0 := by decide +kernel

private theorem box11104_14_gram74_run : box11104_14_gram70_right.bind (run row11104Orientation.signs 28 0x5062657375b8b59775b8b57387638643879075b8b593849370639543904390316031a7b99764876493648763756374638643654361436043) = box11104_14_gram74_run0 :=
  box11104_14_gram74_run0_eq

private def box11104_14_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram74_run0 0 0 3 4 (33577712669033) false).map Grid.toRows)
private def box11104_14_gram74_left : Option (Grid 12) := box11104_14_gram74_leftRows.map Grid.ofRows
private theorem box11104_14_gram74_left_eq : splitChild? row11104Orientation.signs box11104_14_gram74_run0 0 0 3 4 (33577712669033) false = box11104_14_gram74_left := by decide +kernel

private def box11104_14_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram74_run0 0 0 3 4 (33577712669033) true).map Grid.toRows)
private def box11104_14_gram74_right : Option (Grid 12) := box11104_14_gram74_rightRows.map Grid.ofRows
private theorem box11104_14_gram74_right_eq : splitChild? row11104Orientation.signs box11104_14_gram74_run0 0 0 3 4 (33577712669033) true = box11104_14_gram74_right := by decide +kernel

private def box11104_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram74_left.bind (run row11104Orientation.signs 32 0xb072b06270627052b671b2717261725151702170b097b1a6b685b2858265a164a15465737563726351637063a643824350435062605265327251a3415170217054ba75b853b8a397b5743254a1546573876375637263426351638643504350626532326054bab0a975b853b8879384936573876370638643b671b571726160315170324075b8b497b397b197a097a376a6749764936491648493b48387637563746371635163706386436543614360434031))).map Grid.toRows)
private def box11104_14_gram75_run0 : Option (Grid 12) := box11104_14_gram75_run0Rows.map Grid.ofRows
private theorem box11104_14_gram75_run0_eq : (box11104_14_gram74_left.bind (run row11104Orientation.signs 32 0xb072b06270627052b671b2717261725151702170b097b1a6b685b2858265a164a15465737563726351637063a643824350435062605265327251a3415170217054ba75b853b8a397b5743254a1546573876375637263426351638643504350626532326054bab0a975b853b8879384936573876370638643b671b571726160315170324075b8b497b397b197a097a376a6749764936491648493b48387637563746371635163706386436543614360434031)) = box11104_14_gram75_run0 := by decide +kernel

private def box11104_14_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram75_run0.bind (run row11104Orientation.signs 32 0xb072b06270627052b671b2717261725151702170b097b1a6b685b2858265a164a15465737563726351637063a643824350435062605265327251a3415170217054ba75b853b8a397b5743254a1546573876375637263426351638643504350626532326054bab0a975b853b8879384936573))).map Grid.toRows)
private def box11104_14_gram75_run32 : Option (Grid 12) := box11104_14_gram75_run32Rows.map Grid.ofRows
private theorem box11104_14_gram75_run32_eq : (box11104_14_gram75_run0.bind (run row11104Orientation.signs 32 0xb072b06270627052b671b2717261725151702170b097b1a6b685b2858265a164a15465737563726351637063a643824350435062605265327251a3415170217054ba75b853b8a397b5743254a1546573876375637263426351638643504350626532326054bab0a975b853b8879384936573)) = box11104_14_gram75_run32 := by decide +kernel

private def box11104_14_gram75_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram75_run32.bind (run row11104Orientation.signs 25 0xb072b06270627052b671b2717261725151702170b097b1a6b685b2858265a164a15465737563726351637063a64382435043))).map Grid.toRows)
private def box11104_14_gram75_run64 : Option (Grid 12) := box11104_14_gram75_run64Rows.map Grid.ofRows
private theorem box11104_14_gram75_run64_eq : (box11104_14_gram75_run32.bind (run row11104Orientation.signs 25 0xb072b06270627052b671b2717261725151702170b097b1a6b685b2858265a164a15465737563726351637063a64382435043)) = box11104_14_gram75_run64 := by decide +kernel

private theorem box11104_14_gram75_run : box11104_14_gram74_left.bind (run row11104Orientation.signs 89 0xb072b06270627052b671b2717261725151702170b097b1a6b685b2858265a164a15465737563726351637063a643824350435062605265327251a3415170217054ba75b853b8a397b5743254a1546573876375637263426351638643504350626532326054bab0a975b853b8879384936573876370638643b671b571726160315170324075b8b497b397b197a097a376a6749764936491648493b48387637563746371635163706386436543614360434031) = box11104_14_gram75_run64 :=
  run_from_eq row11104Orientation.signs 32 57 0xb072b06270627052b671b2717261725151702170b097b1a6b685b2858265a164a15465737563726351637063a643824350435062605265327251a3415170217054ba75b853b8a397b5743254a1546573876375637263426351638643504350626532326054bab0a975b853b8879384936573876370638643b671b571726160315170324075b8b497b397b197a097a376a6749764936491648493b48387637563746371635163706386436543614360434031 box11104_14_gram75_run0_eq (run_from_eq row11104Orientation.signs 32 25 0xb072b06270627052b671b2717261725151702170b097b1a6b685b2858265a164a15465737563726351637063a643824350435062605265327251a3415170217054ba75b853b8a397b5743254a1546573876375637263426351638643504350626532326054bab0a975b853b8879384936573 box11104_14_gram75_run32_eq (box11104_14_gram75_run64_eq))

def box11104_14_gram75 : Tree 12 := .close 89 0xb072b06270627052b671b2717261725151702170b097b1a6b685b2858265a164a15465737563726351637063a643824350435062605265327251a3415170217054ba75b853b8a397b5743254a1546573876375637263426351638643504350626532326054bab0a975b853b8879384936573876370638643b671b571726160315170324075b8b497b397b197a097a376a6749764936491648493b48387637563746371635163706386436543614360434031
private theorem box11104_14_gram75_checked : box11104_14_gram75.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram74_left = true :=
  Tree.checkToFrom_close_eq box11104_14_gram75_run (by decide +kernel)

private def box11104_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram74_right.bind (run row11104Orientation.signs 27 0x21b7b2858265b57365737563726386438243536265323240214075b8b197976484936573876375637463716386436543914361434031))).map Grid.toRows)
private def box11104_14_gram76_run0 : Option (Grid 12) := box11104_14_gram76_run0Rows.map Grid.ofRows
private theorem box11104_14_gram76_run0_eq : (box11104_14_gram74_right.bind (run row11104Orientation.signs 27 0x21b7b2858265b57365737563726386438243536265323240214075b8b197976484936573876375637463716386436543914361434031)) = box11104_14_gram76_run0 := by decide +kernel

private theorem box11104_14_gram76_run : box11104_14_gram74_right.bind (run row11104Orientation.signs 27 0x21b7b2858265b57365737563726386438243536265323240214075b8b197976484936573876375637463716386436543914361434031) = box11104_14_gram76_run0 :=
  box11104_14_gram76_run0_eq

def box11104_14_gram76 : Tree 12 := .close 27 0x21b7b2858265b57365737563726386438243536265323240214075b8b197976484936573876375637463716386436543914361434031
private theorem box11104_14_gram76_checked : box11104_14_gram76.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram74_right = true :=
  Tree.checkToFrom_close_eq box11104_14_gram76_run (by decide +kernel)

def box11104_14_gram74 : Tree 12 := .split 28 0x5062657375b8b59775b8b57387638643879075b8b593849370639543904390316031a7b99764876493648763756374638643654361436043 3 4 (33577712669033) box11104_14_gram75 box11104_14_gram76
private theorem box11104_14_gram74_checked : box11104_14_gram74.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram70_right = true :=
  Tree.checkToFrom_split_eq box11104_14_gram74_run box11104_14_gram74_left_eq box11104_14_gram74_right_eq box11104_14_gram75_checked box11104_14_gram76_checked

def box11104_14_gram70 : Tree 12 := .split 16 0xb183804360318493754391432140b39793647463654381436143604374314031 3 6 (85417665106658) box11104_14_gram71 box11104_14_gram74
private theorem box11104_14_gram70_checked : box11104_14_gram70.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram69_left = true :=
  Tree.checkToFrom_split_eq box11104_14_gram70_run box11104_14_gram70_left_eq box11104_14_gram70_right_eq box11104_14_gram71_checked box11104_14_gram74_checked

private def box11104_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram69_right.bind (run row11104Orientation.signs 32 0x75b8b57375b875638790b490b5407520b097b27497648493b483b2737463726342639043804350436532726132407430b397619493648493b0735463706365439143604390414031))).map Grid.toRows)
private def box11104_14_gram77_run0 : Option (Grid 12) := box11104_14_gram77_run0Rows.map Grid.ofRows
private theorem box11104_14_gram77_run0_eq : (box11104_14_gram69_right.bind (run row11104Orientation.signs 32 0x75b8b57375b875638790b490b5407520b097b27497648493b483b2737463726342639043804350436532726132407430b397619493648493b0735463706365439143604390414031)) = box11104_14_gram77_run0 := by decide +kernel

private def box11104_14_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram77_run0.bind (run row11104Orientation.signs 4 0x75b8b57375b87563))).map Grid.toRows)
private def box11104_14_gram77_run32 : Option (Grid 12) := box11104_14_gram77_run32Rows.map Grid.ofRows
private theorem box11104_14_gram77_run32_eq : (box11104_14_gram77_run0.bind (run row11104Orientation.signs 4 0x75b8b57375b87563)) = box11104_14_gram77_run32 := by decide +kernel

private theorem box11104_14_gram77_run : box11104_14_gram69_right.bind (run row11104Orientation.signs 36 0x75b8b57375b875638790b490b5407520b097b27497648493b483b2737463726342639043804350436532726132407430b397619493648493b0735463706365439143604390414031) = box11104_14_gram77_run32 :=
  run_from_eq row11104Orientation.signs 32 4 0x75b8b57375b875638790b490b5407520b097b27497648493b483b2737463726342639043804350436532726132407430b397619493648493b0735463706365439143604390414031 box11104_14_gram77_run0_eq (box11104_14_gram77_run32_eq)

private def box11104_14_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram77_run32 0 0 3 6 (85417665106658) false).map Grid.toRows)
private def box11104_14_gram77_left : Option (Grid 12) := box11104_14_gram77_leftRows.map Grid.ofRows
private theorem box11104_14_gram77_left_eq : splitChild? row11104Orientation.signs box11104_14_gram77_run32 0 0 3 6 (85417665106658) false = box11104_14_gram77_left := by decide +kernel

private def box11104_14_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram77_run32 0 0 3 6 (85417665106658) true).map Grid.toRows)
private def box11104_14_gram77_right : Option (Grid 12) := box11104_14_gram77_rightRows.map Grid.ofRows
private theorem box11104_14_gram77_right_eq : splitChild? row11104Orientation.signs box11104_14_gram77_run32 0 0 3 6 (85417665106658) true = box11104_14_gram77_right := by decide +kernel

private def box11104_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram77_left.bind (run row11104Orientation.signs 24 0x764374b2b472b297b28582548493b483b57372639243824354ba75b8b497b39797649364b57387637563746386436532))).map Grid.toRows)
private def box11104_14_gram78_run0 : Option (Grid 12) := box11104_14_gram78_run0Rows.map Grid.ofRows
private theorem box11104_14_gram78_run0_eq : (box11104_14_gram77_left.bind (run row11104Orientation.signs 24 0x764374b2b472b297b28582548493b483b57372639243824354ba75b8b497b39797649364b57387637563746386436532)) = box11104_14_gram78_run0 := by decide +kernel

private theorem box11104_14_gram78_run : box11104_14_gram77_left.bind (run row11104Orientation.signs 24 0x764374b2b472b297b28582548493b483b57372639243824354ba75b8b497b39797649364b57387637563746386436532) = box11104_14_gram78_run0 :=
  box11104_14_gram78_run0_eq

def box11104_14_gram78 : Tree 12 := .close 24 0x764374b2b472b297b28582548493b483b57372639243824354ba75b8b497b39797649364b57387637563746386436532
private theorem box11104_14_gram78_checked : box11104_14_gram78.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram77_left = true :=
  Tree.checkToFrom_close_eq box11104_14_gram78_run (by decide +kernel)

private def box11104_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram77_right.bind (run row11104Orientation.signs 13 0x75a4547254baa7b975b8b4979764b57387637563746372638643))).map Grid.toRows)
private def box11104_14_gram79_run0 : Option (Grid 12) := box11104_14_gram79_run0Rows.map Grid.ofRows
private theorem box11104_14_gram79_run0_eq : (box11104_14_gram77_right.bind (run row11104Orientation.signs 13 0x75a4547254baa7b975b8b4979764b57387637563746372638643)) = box11104_14_gram79_run0 := by decide +kernel

private theorem box11104_14_gram79_run : box11104_14_gram77_right.bind (run row11104Orientation.signs 13 0x75a4547254baa7b975b8b4979764b57387637563746372638643) = box11104_14_gram79_run0 :=
  box11104_14_gram79_run0_eq

def box11104_14_gram79 : Tree 12 := .close 13 0x75a4547254baa7b975b8b4979764b57387637563746372638643
private theorem box11104_14_gram79_checked : box11104_14_gram79.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram77_right = true :=
  Tree.checkToFrom_close_eq box11104_14_gram79_run (by decide +kernel)

def box11104_14_gram77 : Tree 12 := .split 36 0x75b8b57375b875638790b490b5407520b097b27497648493b483b2737463726342639043804350436532726132407430b397619493648493b0735463706365439143604390414031 3 6 (85417665106658) box11104_14_gram78 box11104_14_gram79
private theorem box11104_14_gram77_checked : box11104_14_gram77.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram69_right = true :=
  Tree.checkToFrom_split_eq box11104_14_gram77_run box11104_14_gram77_left_eq box11104_14_gram77_right_eq box11104_14_gram78_checked box11104_14_gram79_checked

def box11104_14_gram69 : Tree 12 := .split 3 0x936487637163 3 4 (38377063079357) box11104_14_gram70 box11104_14_gram77
private theorem box11104_14_gram69_checked : box11104_14_gram69.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram61_right = true :=
  Tree.checkToFrom_split_eq box11104_14_gram69_run box11104_14_gram69_left_eq box11104_14_gram69_right_eq box11104_14_gram70_checked box11104_14_gram77_checked

def box11104_14_gram61 : Tree 12 := .split 1 0x4031 3 6 (80268637575026) box11104_14_gram62 box11104_14_gram69
theorem box11104_14_gram61_checked : box11104_14_gram61.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram60_left = true :=
  Tree.checkToFrom_split_eq box11104_14_gram61_run box11104_14_gram61_left_eq box11104_14_gram61_right_eq box11104_14_gram62_checked box11104_14_gram69_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
