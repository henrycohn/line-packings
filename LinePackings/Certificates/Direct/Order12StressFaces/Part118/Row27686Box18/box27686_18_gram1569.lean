module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_18_gram1569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1568_left.bind (run row27686Orientation.signs 14 0x21303210827321303210a25121303210923082302130327187317531))).map Grid.toRows)
private def box27686_18_gram1569_run0 : Option (Grid 12) := box27686_18_gram1569_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1569_run0_eq : (box27686_18_gram1568_left.bind (run row27686Orientation.signs 14 0x21303210827321303210a25121303210923082302130327187317531)) = box27686_18_gram1569_run0 := by decide +kernel

private theorem box27686_18_gram1569_run : box27686_18_gram1568_left.bind (run row27686Orientation.signs 14 0x21303210827321303210a25121303210923082302130327187317531) = box27686_18_gram1569_run0 :=
  box27686_18_gram1569_run0_eq

private def box27686_18_gram1569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1569_run0 0 0 1 10 (92309950884086) false).map Grid.toRows)
private def box27686_18_gram1569_left : Option (Grid 12) := box27686_18_gram1569_leftRows.map Grid.ofRows
private theorem box27686_18_gram1569_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1569_run0 0 0 1 10 (92309950884086) false = box27686_18_gram1569_left := by decide +kernel

private def box27686_18_gram1569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1569_run0 0 0 1 10 (92309950884086) true).map Grid.toRows)
private def box27686_18_gram1569_right : Option (Grid 12) := box27686_18_gram1569_rightRows.map Grid.ofRows
private theorem box27686_18_gram1569_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1569_run0 0 0 1 10 (92309950884086) true = box27686_18_gram1569_right := by decide +kernel

private def box27686_18_gram1570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1569_left.bind (run row27686Orientation.signs 9 0x81a7718387a1873171a881a787a282a1a271))).map Grid.toRows)
private def box27686_18_gram1570_run0 : Option (Grid 12) := box27686_18_gram1570_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1570_run0_eq : (box27686_18_gram1569_left.bind (run row27686Orientation.signs 9 0x81a7718387a1873171a881a787a282a1a271)) = box27686_18_gram1570_run0 := by decide +kernel

private theorem box27686_18_gram1570_run : box27686_18_gram1569_left.bind (run row27686Orientation.signs 9 0x81a7718387a1873171a881a787a282a1a271) = box27686_18_gram1570_run0 :=
  box27686_18_gram1570_run0_eq

def box27686_18_gram1570 : Tree 12 := .close 9 0x81a7718387a1873171a881a787a282a1a271
private theorem box27686_18_gram1570_checked : box27686_18_gram1570.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1569_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1570_run (by decide +kernel)

private def box27686_18_gram1571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1569_right.bind (run row27686Orientation.signs 7 0xa051a321502175a152a1a471a271))).map Grid.toRows)
private def box27686_18_gram1571_run0 : Option (Grid 12) := box27686_18_gram1571_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1571_run0_eq : (box27686_18_gram1569_right.bind (run row27686Orientation.signs 7 0xa051a321502175a152a1a471a271)) = box27686_18_gram1571_run0 := by decide +kernel

private theorem box27686_18_gram1571_run : box27686_18_gram1569_right.bind (run row27686Orientation.signs 7 0xa051a321502175a152a1a471a271) = box27686_18_gram1571_run0 :=
  box27686_18_gram1571_run0_eq

private def box27686_18_gram1571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1571_run0 0 0 3 7 (134685250747916) false).map Grid.toRows)
private def box27686_18_gram1571_left : Option (Grid 12) := box27686_18_gram1571_leftRows.map Grid.ofRows
private theorem box27686_18_gram1571_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1571_run0 0 0 3 7 (134685250747916) false = box27686_18_gram1571_left := by decide +kernel

private def box27686_18_gram1571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1571_run0 0 0 3 7 (134685250747916) true).map Grid.toRows)
private def box27686_18_gram1571_right : Option (Grid 12) := box27686_18_gram1571_rightRows.map Grid.ofRows
private theorem box27686_18_gram1571_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1571_run0 0 0 3 7 (134685250747916) true = box27686_18_gram1571_right := by decide +kernel

private def box27686_18_gram1572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1571_left.bind (run row27686Orientation.signs 32 0x923192a0a980a480a94096b897838490984086208273917387a14081923184a08490a980978381738073408160218490984084a770836173807387a1632087a282a1602182a09173a07380737031))).map Grid.toRows)
private def box27686_18_gram1572_run0 : Option (Grid 12) := box27686_18_gram1572_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1572_run0_eq : (box27686_18_gram1571_left.bind (run row27686Orientation.signs 32 0x923192a0a980a480a94096b897838490984086208273917387a14081923184a08490a980978381738073408160218490984084a770836173807387a1632087a282a1602182a09173a07380737031)) = box27686_18_gram1572_run0 := by decide +kernel

private def box27686_18_gram1572_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1572_run0.bind (run row27686Orientation.signs 7 0x923192a0a980a480a94096b89783))).map Grid.toRows)
private def box27686_18_gram1572_run32 : Option (Grid 12) := box27686_18_gram1572_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1572_run32_eq : (box27686_18_gram1572_run0.bind (run row27686Orientation.signs 7 0x923192a0a980a480a94096b89783)) = box27686_18_gram1572_run32 := by decide +kernel

private theorem box27686_18_gram1572_run : box27686_18_gram1571_left.bind (run row27686Orientation.signs 39 0x923192a0a980a480a94096b897838490984086208273917387a14081923184a08490a980978381738073408160218490984084a770836173807387a1632087a282a1602182a09173a07380737031) = box27686_18_gram1572_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x923192a0a980a480a94096b897838490984086208273917387a14081923184a08490a980978381738073408160218490984084a770836173807387a1632087a282a1602182a09173a07380737031 box27686_18_gram1572_run0_eq (box27686_18_gram1572_run32_eq)

private def box27686_18_gram1572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1572_run32 0 0 1 7 (-68976312298250) false).map Grid.toRows)
private def box27686_18_gram1572_left : Option (Grid 12) := box27686_18_gram1572_leftRows.map Grid.ofRows
private theorem box27686_18_gram1572_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1572_run32 0 0 1 7 (-68976312298250) false = box27686_18_gram1572_left := by decide +kernel

private def box27686_18_gram1572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1572_run32 0 0 1 7 (-68976312298250) true).map Grid.toRows)
private def box27686_18_gram1572_right : Option (Grid 12) := box27686_18_gram1572_rightRows.map Grid.ofRows
private theorem box27686_18_gram1572_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1572_run32 0 0 1 7 (-68976312298250) true = box27686_18_gram1572_right := by decide +kernel

private def box27686_18_gram1573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1572_left.bind (run row27686Orientation.signs 4 0xa0848073a4717031))).map Grid.toRows)
private def box27686_18_gram1573_run0 : Option (Grid 12) := box27686_18_gram1573_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1573_run0_eq : (box27686_18_gram1572_left.bind (run row27686Orientation.signs 4 0xa0848073a4717031)) = box27686_18_gram1573_run0 := by decide +kernel

private theorem box27686_18_gram1573_run : box27686_18_gram1572_left.bind (run row27686Orientation.signs 4 0xa0848073a4717031) = box27686_18_gram1573_run0 :=
  box27686_18_gram1573_run0_eq

def box27686_18_gram1573 : Tree 12 := .close 4 0xa0848073a4717031
private theorem box27686_18_gram1573_checked : box27686_18_gram1573.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1572_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1573_run (by decide +kernel)

private def box27686_18_gram1574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1572_right.bind (run row27686Orientation.signs 32 0x98b69675978387a195418621762182a0984096b861758173a073807387a140819571547154317621a32184a084909840862084a78173a07380737692615275a182a152a1a471a3714371a2715271973187317031))).map Grid.toRows)
private def box27686_18_gram1574_run0 : Option (Grid 12) := box27686_18_gram1574_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1574_run0_eq : (box27686_18_gram1572_right.bind (run row27686Orientation.signs 32 0x98b69675978387a195418621762182a0984096b861758173a073807387a140819571547154317621a32184a084909840862084a78173a07380737692615275a182a152a1a471a3714371a2715271973187317031)) = box27686_18_gram1574_run0 := by decide +kernel

private def box27686_18_gram1574_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1574_run0.bind (run row27686Orientation.signs 10 0x98b69675978387a195418621762182a0984096b8))).map Grid.toRows)
private def box27686_18_gram1574_run32 : Option (Grid 12) := box27686_18_gram1574_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1574_run32_eq : (box27686_18_gram1574_run0.bind (run row27686Orientation.signs 10 0x98b69675978387a195418621762182a0984096b8)) = box27686_18_gram1574_run32 := by decide +kernel

private theorem box27686_18_gram1574_run : box27686_18_gram1572_right.bind (run row27686Orientation.signs 42 0x98b69675978387a195418621762182a0984096b861758173a073807387a140819571547154317621a32184a084909840862084a78173a07380737692615275a182a152a1a471a3714371a2715271973187317031) = box27686_18_gram1574_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x98b69675978387a195418621762182a0984096b861758173a073807387a140819571547154317621a32184a084909840862084a78173a07380737692615275a182a152a1a471a3714371a2715271973187317031 box27686_18_gram1574_run0_eq (box27686_18_gram1574_run32_eq)

def box27686_18_gram1574 : Tree 12 := .close 42 0x98b69675978387a195418621762182a0984096b861758173a073807387a140819571547154317621a32184a084909840862084a78173a07380737692615275a182a152a1a471a3714371a2715271973187317031
private theorem box27686_18_gram1574_checked : box27686_18_gram1574.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1572_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1574_run (by decide +kernel)

def box27686_18_gram1572 : Tree 12 := .split 39 0x923192a0a980a480a94096b897838490984086208273917387a14081923184a08490a980978381738073408160218490984084a770836173807387a1632087a282a1602182a09173a07380737031 1 7 (-68976312298250) box27686_18_gram1573 box27686_18_gram1574
private theorem box27686_18_gram1572_checked : box27686_18_gram1572.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1571_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1572_run box27686_18_gram1572_left_eq box27686_18_gram1572_right_eq box27686_18_gram1573_checked box27686_18_gram1574_checked

private def box27686_18_gram1575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1571_right.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_18_gram1575_run0 : Option (Grid 12) := box27686_18_gram1575_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1575_run0_eq : (box27686_18_gram1571_right.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_18_gram1575_run0 := by decide +kernel

private theorem box27686_18_gram1575_run : box27686_18_gram1571_right.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_18_gram1575_run0 :=
  box27686_18_gram1575_run0_eq

def box27686_18_gram1575 : Tree 12 := .close 2 0xa7517531
private theorem box27686_18_gram1575_checked : box27686_18_gram1575.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1571_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1575_run (by decide +kernel)

def box27686_18_gram1571 : Tree 12 := .split 7 0xa051a321502175a152a1a471a271 3 7 (134685250747916) box27686_18_gram1572 box27686_18_gram1575
private theorem box27686_18_gram1571_checked : box27686_18_gram1571.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1569_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1571_run box27686_18_gram1571_left_eq box27686_18_gram1571_right_eq box27686_18_gram1572_checked box27686_18_gram1575_checked

def box27686_18_gram1569 : Tree 12 := .split 14 0x21303210827321303210a25121303210923082302130327187317531 1 10 (92309950884086) box27686_18_gram1570 box27686_18_gram1571
theorem box27686_18_gram1569_checked : box27686_18_gram1569.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1568_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1569_run box27686_18_gram1569_left_eq box27686_18_gram1569_right_eq box27686_18_gram1570_checked box27686_18_gram1571_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
