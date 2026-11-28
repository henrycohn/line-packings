module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

/-! # Gram checks for row 36647 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_11_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram471_right.bind (run row36647Orientation.signs 1 0xa964))).map Grid.toRows)
private def box36647_11_gram511_run0 : Option (Grid 11) := box36647_11_gram511_run0Rows.map Grid.ofRows
private theorem box36647_11_gram511_run0_eq : (box36647_11_gram471_right.bind (run row36647Orientation.signs 1 0xa964)) = box36647_11_gram511_run0 := by decide +kernel

private theorem box36647_11_gram511_run : box36647_11_gram471_right.bind (run row36647Orientation.signs 1 0xa964) = box36647_11_gram511_run0 :=
  box36647_11_gram511_run0_eq

private def box36647_11_gram511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram511_run0 0 0 5 6 (124518222493661) false).map Grid.toRows)
private def box36647_11_gram511_left : Option (Grid 11) := box36647_11_gram511_leftRows.map Grid.ofRows
private theorem box36647_11_gram511_left_eq : splitChild? row36647Orientation.signs box36647_11_gram511_run0 0 0 5 6 (124518222493661) false = box36647_11_gram511_left := by decide +kernel

private def box36647_11_gram511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram511_run0 0 0 5 6 (124518222493661) true).map Grid.toRows)
private def box36647_11_gram511_right : Option (Grid 11) := box36647_11_gram511_rightRows.map Grid.ofRows
private theorem box36647_11_gram511_right_eq : splitChild? row36647Orientation.signs box36647_11_gram511_run0 0 0 5 6 (124518222493661) true = box36647_11_gram511_right := by decide +kernel

private def box36647_11_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram511_left.bind (run row36647Orientation.signs 8 0x6542425121a6426561949154615242a6a2659564))).map Grid.toRows)
private def box36647_11_gram512_run0 : Option (Grid 11) := box36647_11_gram512_run0Rows.map Grid.ofRows
private theorem box36647_11_gram512_run0_eq : (box36647_11_gram511_left.bind (run row36647Orientation.signs 8 0x6542425121a6426561949154615242a6a2659564)) = box36647_11_gram512_run0 := by decide +kernel

private def box36647_11_gram512_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram512_run0.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_11_gram512_run8 : Option (Grid 11) := box36647_11_gram512_run8Rows.map Grid.ofRows
private theorem box36647_11_gram512_run8_eq : (box36647_11_gram512_run0.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_11_gram512_run8 := by decide +kernel

private theorem box36647_11_gram512_run : box36647_11_gram511_left.bind (run row36647Orientation.signs 10 0x6542425121a6426561949154615242a6a2659564) = box36647_11_gram512_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x6542425121a6426561949154615242a6a2659564 box36647_11_gram512_run0_eq (box36647_11_gram512_run8_eq)

def box36647_11_gram512 : Tree 11 := .close 10 0x6542425121a6426561949154615242a6a2659564
private theorem box36647_11_gram512_checked : box36647_11_gram512.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram511_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram512_run (by decide +kernel)

private def box36647_11_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram511_right.bind (run row36647Orientation.signs 5 0x615242a621a5a2659564))).map Grid.toRows)
private def box36647_11_gram513_run0 : Option (Grid 11) := box36647_11_gram513_run0Rows.map Grid.ofRows
private theorem box36647_11_gram513_run0_eq : (box36647_11_gram511_right.bind (run row36647Orientation.signs 5 0x615242a621a5a2659564)) = box36647_11_gram513_run0 := by decide +kernel

private theorem box36647_11_gram513_run : box36647_11_gram511_right.bind (run row36647Orientation.signs 5 0x615242a621a5a2659564) = box36647_11_gram513_run0 :=
  box36647_11_gram513_run0_eq

private def box36647_11_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram513_run0 0 0 4 5 (62136645636465) false).map Grid.toRows)
private def box36647_11_gram513_left : Option (Grid 11) := box36647_11_gram513_leftRows.map Grid.ofRows
private theorem box36647_11_gram513_left_eq : splitChild? row36647Orientation.signs box36647_11_gram513_run0 0 0 4 5 (62136645636465) false = box36647_11_gram513_left := by decide +kernel

private def box36647_11_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram513_run0 0 0 4 5 (62136645636465) true).map Grid.toRows)
private def box36647_11_gram513_right : Option (Grid 11) := box36647_11_gram513_rightRows.map Grid.ofRows
private theorem box36647_11_gram513_right_eq : splitChild? row36647Orientation.signs box36647_11_gram513_run0 0 0 4 5 (62136645636465) true = box36647_11_gram513_right := by decide +kernel

private def box36647_11_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram513_left.bind (run row36647Orientation.signs 8 0x6154546264526152654242652154654242a6a465a49292a1a9614251216561949154615221a6619495649154))).map Grid.toRows)
private def box36647_11_gram514_run0 : Option (Grid 11) := box36647_11_gram514_run0Rows.map Grid.ofRows
private theorem box36647_11_gram514_run0_eq : (box36647_11_gram513_left.bind (run row36647Orientation.signs 8 0x6154546264526152654242652154654242a6a465a49292a1a9614251216561949154615221a6619495649154)) = box36647_11_gram514_run0 := by decide +kernel

private def box36647_11_gram514_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram514_run0.bind (run row36647Orientation.signs 8 0x6154546264526152654242652154654242a6a465a49292a1a9614251))).map Grid.toRows)
private def box36647_11_gram514_run8 : Option (Grid 11) := box36647_11_gram514_run8Rows.map Grid.ofRows
private theorem box36647_11_gram514_run8_eq : (box36647_11_gram514_run0.bind (run row36647Orientation.signs 8 0x6154546264526152654242652154654242a6a465a49292a1a9614251)) = box36647_11_gram514_run8 := by decide +kernel

private def box36647_11_gram514_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram514_run8.bind (run row36647Orientation.signs 6 0x615454626452615265424265))).map Grid.toRows)
private def box36647_11_gram514_run16 : Option (Grid 11) := box36647_11_gram514_run16Rows.map Grid.ofRows
private theorem box36647_11_gram514_run16_eq : (box36647_11_gram514_run8.bind (run row36647Orientation.signs 6 0x615454626452615265424265)) = box36647_11_gram514_run16 := by decide +kernel

private theorem box36647_11_gram514_run : box36647_11_gram513_left.bind (run row36647Orientation.signs 22 0x6154546264526152654242652154654242a6a465a49292a1a9614251216561949154615221a6619495649154) = box36647_11_gram514_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x6154546264526152654242652154654242a6a465a49292a1a9614251216561949154615221a6619495649154 box36647_11_gram514_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x6154546264526152654242652154654242a6a465a49292a1a9614251 box36647_11_gram514_run8_eq (box36647_11_gram514_run16_eq))

def box36647_11_gram514 : Tree 11 := .close 22 0x6154546264526152654242652154654242a6a465a49292a1a9614251216561949154615221a6619495649154
private theorem box36647_11_gram514_checked : box36647_11_gram514.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram513_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram514_run (by decide +kernel)

private def box36647_11_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram513_right.bind (run row36647Orientation.signs 8 0x964292a1a96191649154956264526152654292a1a961426561949154215461529542425121a9429692a1a96161949154615221a6619495649154))).map Grid.toRows)
private def box36647_11_gram515_run0 : Option (Grid 11) := box36647_11_gram515_run0Rows.map Grid.ofRows
private theorem box36647_11_gram515_run0_eq : (box36647_11_gram513_right.bind (run row36647Orientation.signs 8 0x964292a1a96191649154956264526152654292a1a961426561949154215461529542425121a9429692a1a96161949154615221a6619495649154)) = box36647_11_gram515_run0 := by decide +kernel

private def box36647_11_gram515_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram515_run0.bind (run row36647Orientation.signs 8 0x964292a1a96191649154956264526152654292a1a961426561949154215461529542425121a9429692a1))).map Grid.toRows)
private def box36647_11_gram515_run8 : Option (Grid 11) := box36647_11_gram515_run8Rows.map Grid.ofRows
private theorem box36647_11_gram515_run8_eq : (box36647_11_gram515_run0.bind (run row36647Orientation.signs 8 0x964292a1a96191649154956264526152654292a1a961426561949154215461529542425121a9429692a1)) = box36647_11_gram515_run8 := by decide +kernel

private def box36647_11_gram515_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram515_run8.bind (run row36647Orientation.signs 8 0x964292a1a96191649154956264526152654292a1a96142656194))).map Grid.toRows)
private def box36647_11_gram515_run16 : Option (Grid 11) := box36647_11_gram515_run16Rows.map Grid.ofRows
private theorem box36647_11_gram515_run16_eq : (box36647_11_gram515_run8.bind (run row36647Orientation.signs 8 0x964292a1a96191649154956264526152654292a1a96142656194)) = box36647_11_gram515_run16 := by decide +kernel

private def box36647_11_gram515_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram515_run16.bind (run row36647Orientation.signs 5 0x964292a1a96191649154))).map Grid.toRows)
private def box36647_11_gram515_run24 : Option (Grid 11) := box36647_11_gram515_run24Rows.map Grid.ofRows
private theorem box36647_11_gram515_run24_eq : (box36647_11_gram515_run16.bind (run row36647Orientation.signs 5 0x964292a1a96191649154)) = box36647_11_gram515_run24 := by decide +kernel

private theorem box36647_11_gram515_run : box36647_11_gram513_right.bind (run row36647Orientation.signs 29 0x964292a1a96191649154956264526152654292a1a961426561949154215461529542425121a9429692a1a96161949154615221a6619495649154) = box36647_11_gram515_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x964292a1a96191649154956264526152654292a1a961426561949154215461529542425121a9429692a1a96161949154615221a6619495649154 box36647_11_gram515_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x964292a1a96191649154956264526152654292a1a961426561949154215461529542425121a9429692a1 box36647_11_gram515_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x964292a1a96191649154956264526152654292a1a96142656194 box36647_11_gram515_run16_eq (box36647_11_gram515_run24_eq)))

def box36647_11_gram515 : Tree 11 := .close 29 0x964292a1a96191649154956264526152654292a1a961426561949154215461529542425121a9429692a1a96161949154615221a6619495649154
private theorem box36647_11_gram515_checked : box36647_11_gram515.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram513_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram515_run (by decide +kernel)

def box36647_11_gram513 : Tree 11 := .split 5 0x615242a621a5a2659564 4 5 (62136645636465) box36647_11_gram514 box36647_11_gram515
private theorem box36647_11_gram513_checked : box36647_11_gram513.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram511_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram513_run box36647_11_gram513_left_eq box36647_11_gram513_right_eq box36647_11_gram514_checked box36647_11_gram515_checked

def box36647_11_gram511 : Tree 11 := .split 1 0xa964 5 6 (124518222493661) box36647_11_gram512 box36647_11_gram513
theorem box36647_11_gram511_checked : box36647_11_gram511.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram471_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram511_run box36647_11_gram511_left_eq box36647_11_gram511_right_eq box36647_11_gram512_checked box36647_11_gram513_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
