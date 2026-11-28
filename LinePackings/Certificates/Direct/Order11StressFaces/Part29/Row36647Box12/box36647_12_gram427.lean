module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

/-! # Gram checks for row 36647 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_12_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram383_right.bind (run row36647Orientation.signs 1 0xa964))).map Grid.toRows)
private def box36647_12_gram427_run0 : Option (Grid 11) := box36647_12_gram427_run0Rows.map Grid.ofRows
private theorem box36647_12_gram427_run0_eq : (box36647_12_gram383_right.bind (run row36647Orientation.signs 1 0xa964)) = box36647_12_gram427_run0 := by decide +kernel

private theorem box36647_12_gram427_run : box36647_12_gram383_right.bind (run row36647Orientation.signs 1 0xa964) = box36647_12_gram427_run0 :=
  box36647_12_gram427_run0_eq

private def box36647_12_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram427_run0 0 0 5 6 (125243122861795) false).map Grid.toRows)
private def box36647_12_gram427_left : Option (Grid 11) := box36647_12_gram427_leftRows.map Grid.ofRows
private theorem box36647_12_gram427_left_eq : splitChild? row36647Orientation.signs box36647_12_gram427_run0 0 0 5 6 (125243122861795) false = box36647_12_gram427_left := by decide +kernel

private def box36647_12_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram427_run0 0 0 5 6 (125243122861795) true).map Grid.toRows)
private def box36647_12_gram427_right : Option (Grid 11) := box36647_12_gram427_rightRows.map Grid.ofRows
private theorem box36647_12_gram427_right_eq : splitChild? row36647Orientation.signs box36647_12_gram427_run0 0 0 5 6 (125243122861795) true = box36647_12_gram427_right := by decide +kernel

private def box36647_12_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram427_left.bind (run row36647Orientation.signs 8 0x516461545462645261526542425121a6426561949154615242a6a2659564))).map Grid.toRows)
private def box36647_12_gram428_run0 : Option (Grid 11) := box36647_12_gram428_run0Rows.map Grid.ofRows
private theorem box36647_12_gram428_run0_eq : (box36647_12_gram427_left.bind (run row36647Orientation.signs 8 0x516461545462645261526542425121a6426561949154615242a6a2659564)) = box36647_12_gram428_run0 := by decide +kernel

private def box36647_12_gram428_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram428_run0.bind (run row36647Orientation.signs 7 0x5164615454626452615265424251))).map Grid.toRows)
private def box36647_12_gram428_run8 : Option (Grid 11) := box36647_12_gram428_run8Rows.map Grid.ofRows
private theorem box36647_12_gram428_run8_eq : (box36647_12_gram428_run0.bind (run row36647Orientation.signs 7 0x5164615454626452615265424251)) = box36647_12_gram428_run8 := by decide +kernel

private theorem box36647_12_gram428_run : box36647_12_gram427_left.bind (run row36647Orientation.signs 15 0x516461545462645261526542425121a6426561949154615242a6a2659564) = box36647_12_gram428_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x516461545462645261526542425121a6426561949154615242a6a2659564 box36647_12_gram428_run0_eq (box36647_12_gram428_run8_eq)

def box36647_12_gram428 : Tree 11 := .close 15 0x516461545462645261526542425121a6426561949154615242a6a2659564
private theorem box36647_12_gram428_checked : box36647_12_gram428.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram427_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram428_run (by decide +kernel)

private def box36647_12_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram427_right.bind (run row36647Orientation.signs 5 0x6152927621a5a2659564))).map Grid.toRows)
private def box36647_12_gram429_run0 : Option (Grid 11) := box36647_12_gram429_run0Rows.map Grid.ofRows
private theorem box36647_12_gram429_run0_eq : (box36647_12_gram427_right.bind (run row36647Orientation.signs 5 0x6152927621a5a2659564)) = box36647_12_gram429_run0 := by decide +kernel

private theorem box36647_12_gram429_run : box36647_12_gram427_right.bind (run row36647Orientation.signs 5 0x6152927621a5a2659564) = box36647_12_gram429_run0 :=
  box36647_12_gram429_run0_eq

private def box36647_12_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram429_run0 0 0 4 5 (63107408756382) false).map Grid.toRows)
private def box36647_12_gram429_left : Option (Grid 11) := box36647_12_gram429_leftRows.map Grid.ofRows
private theorem box36647_12_gram429_left_eq : splitChild? row36647Orientation.signs box36647_12_gram429_run0 0 0 4 5 (63107408756382) false = box36647_12_gram429_left := by decide +kernel

private def box36647_12_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram429_run0 0 0 4 5 (63107408756382) true).map Grid.toRows)
private def box36647_12_gram429_right : Option (Grid 11) := box36647_12_gram429_rightRows.map Grid.ofRows
private theorem box36647_12_gram429_right_eq : splitChild? row36647Orientation.signs box36647_12_gram429_run0 0 0 4 5 (63107408756382) true = box36647_12_gram429_right := by decide +kernel

private def box36647_12_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram429_left.bind (run row36647Orientation.signs 8 0x5264645265424265429692a1a9614251615221a6619491549564))).map Grid.toRows)
private def box36647_12_gram430_run0 : Option (Grid 11) := box36647_12_gram430_run0Rows.map Grid.ofRows
private theorem box36647_12_gram430_run0_eq : (box36647_12_gram429_left.bind (run row36647Orientation.signs 8 0x5264645265424265429692a1a9614251615221a6619491549564)) = box36647_12_gram430_run0 := by decide +kernel

private def box36647_12_gram430_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram430_run0.bind (run row36647Orientation.signs 5 0x52646452654242654296))).map Grid.toRows)
private def box36647_12_gram430_run8 : Option (Grid 11) := box36647_12_gram430_run8Rows.map Grid.ofRows
private theorem box36647_12_gram430_run8_eq : (box36647_12_gram430_run0.bind (run row36647Orientation.signs 5 0x52646452654242654296)) = box36647_12_gram430_run8 := by decide +kernel

private theorem box36647_12_gram430_run : box36647_12_gram429_left.bind (run row36647Orientation.signs 13 0x5264645265424265429692a1a9614251615221a6619491549564) = box36647_12_gram430_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x5264645265424265429692a1a9614251615221a6619491549564 box36647_12_gram430_run0_eq (box36647_12_gram430_run8_eq)

def box36647_12_gram430 : Tree 11 := .close 13 0x5264645265424265429692a1a9614251615221a6619491549564
private theorem box36647_12_gram430_checked : box36647_12_gram430.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram429_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram430_run (by decide +kernel)

private def box36647_12_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram429_right.bind (run row36647Orientation.signs 8 0x964292a1a9614296a16592a4619491649154a46264526152a465a265426595642154a4526452954265424265425121a9429692a1a96161949154615221a6619495649154))).map Grid.toRows)
private def box36647_12_gram431_run0 : Option (Grid 11) := box36647_12_gram431_run0Rows.map Grid.ofRows
private theorem box36647_12_gram431_run0_eq : (box36647_12_gram429_right.bind (run row36647Orientation.signs 8 0x964292a1a9614296a16592a4619491649154a46264526152a465a265426595642154a4526452954265424265425121a9429692a1a96161949154615221a6619495649154)) = box36647_12_gram431_run0 := by decide +kernel

private def box36647_12_gram431_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram431_run0.bind (run row36647Orientation.signs 8 0x964292a1a9614296a16592a4619491649154a46264526152a465a265426595642154a4526452954265424265425121a9429692a1))).map Grid.toRows)
private def box36647_12_gram431_run8 : Option (Grid 11) := box36647_12_gram431_run8Rows.map Grid.ofRows
private theorem box36647_12_gram431_run8_eq : (box36647_12_gram431_run0.bind (run row36647Orientation.signs 8 0x964292a1a9614296a16592a4619491649154a46264526152a465a265426595642154a4526452954265424265425121a9429692a1)) = box36647_12_gram431_run8 := by decide +kernel

private def box36647_12_gram431_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram431_run8.bind (run row36647Orientation.signs 8 0x964292a1a9614296a16592a4619491649154a46264526152a465a265426595642154a452))).map Grid.toRows)
private def box36647_12_gram431_run16 : Option (Grid 11) := box36647_12_gram431_run16Rows.map Grid.ofRows
private theorem box36647_12_gram431_run16_eq : (box36647_12_gram431_run8.bind (run row36647Orientation.signs 8 0x964292a1a9614296a16592a4619491649154a46264526152a465a265426595642154a452)) = box36647_12_gram431_run16 := by decide +kernel

private def box36647_12_gram431_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram431_run16.bind (run row36647Orientation.signs 8 0x964292a1a9614296a16592a4619491649154a462))).map Grid.toRows)
private def box36647_12_gram431_run24 : Option (Grid 11) := box36647_12_gram431_run24Rows.map Grid.ofRows
private theorem box36647_12_gram431_run24_eq : (box36647_12_gram431_run16.bind (run row36647Orientation.signs 8 0x964292a1a9614296a16592a4619491649154a462)) = box36647_12_gram431_run24 := by decide +kernel

private def box36647_12_gram431_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram431_run24.bind (run row36647Orientation.signs 2 0x964292a1))).map Grid.toRows)
private def box36647_12_gram431_run32 : Option (Grid 11) := box36647_12_gram431_run32Rows.map Grid.ofRows
private theorem box36647_12_gram431_run32_eq : (box36647_12_gram431_run24.bind (run row36647Orientation.signs 2 0x964292a1)) = box36647_12_gram431_run32 := by decide +kernel

private theorem box36647_12_gram431_run : box36647_12_gram429_right.bind (run row36647Orientation.signs 34 0x964292a1a9614296a16592a4619491649154a46264526152a465a265426595642154a4526452954265424265425121a9429692a1a96161949154615221a6619495649154) = box36647_12_gram431_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x964292a1a9614296a16592a4619491649154a46264526152a465a265426595642154a4526452954265424265425121a9429692a1a96161949154615221a6619495649154 box36647_12_gram431_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x964292a1a9614296a16592a4619491649154a46264526152a465a265426595642154a4526452954265424265425121a9429692a1 box36647_12_gram431_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x964292a1a9614296a16592a4619491649154a46264526152a465a265426595642154a452 box36647_12_gram431_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x964292a1a9614296a16592a4619491649154a462 box36647_12_gram431_run24_eq (box36647_12_gram431_run32_eq))))

def box36647_12_gram431 : Tree 11 := .close 34 0x964292a1a9614296a16592a4619491649154a46264526152a465a265426595642154a4526452954265424265425121a9429692a1a96161949154615221a6619495649154
private theorem box36647_12_gram431_checked : box36647_12_gram431.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram429_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram431_run (by decide +kernel)

def box36647_12_gram429 : Tree 11 := .split 5 0x6152927621a5a2659564 4 5 (63107408756382) box36647_12_gram430 box36647_12_gram431
private theorem box36647_12_gram429_checked : box36647_12_gram429.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram427_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram429_run box36647_12_gram429_left_eq box36647_12_gram429_right_eq box36647_12_gram430_checked box36647_12_gram431_checked

def box36647_12_gram427 : Tree 11 := .split 1 0xa964 5 6 (125243122861795) box36647_12_gram428 box36647_12_gram429
theorem box36647_12_gram427_checked : box36647_12_gram427.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram383_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram427_run box36647_12_gram427_left_eq box36647_12_gram427_right_eq box36647_12_gram428_checked box36647_12_gram429_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
