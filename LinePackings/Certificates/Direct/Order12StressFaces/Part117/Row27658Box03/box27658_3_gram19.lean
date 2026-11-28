module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box03.Bounds

/-! # Gram checks for row 27658 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram18_left.bind (run row27658Orientation.signs 12 0xb193b083b384917343507310917486725471827180715071))).map Grid.toRows)
private def box27658_3_gram19_run0 : Option (Grid 12) := box27658_3_gram19_run0Rows.map Grid.ofRows
private theorem box27658_3_gram19_run0_eq : (box27658_3_gram18_left.bind (run row27658Orientation.signs 12 0xb193b083b384917343507310917486725471827180715071)) = box27658_3_gram19_run0 := by decide +kernel

private theorem box27658_3_gram19_run : box27658_3_gram18_left.bind (run row27658Orientation.signs 12 0xb193b083b384917343507310917486725471827180715071) = box27658_3_gram19_run0 :=
  box27658_3_gram19_run0_eq

private def box27658_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram19_run0 0 0 0 7 (82308947721640) false).map Grid.toRows)
private def box27658_3_gram19_left : Option (Grid 12) := box27658_3_gram19_leftRows.map Grid.ofRows
private theorem box27658_3_gram19_left_eq : splitChild? row27658Orientation.signs box27658_3_gram19_run0 0 0 0 7 (82308947721640) false = box27658_3_gram19_left := by decide +kernel

private def box27658_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram19_run0 0 0 0 7 (82308947721640) true).map Grid.toRows)
private def box27658_3_gram19_right : Option (Grid 12) := box27658_3_gram19_rightRows.map Grid.ofRows
private theorem box27658_3_gram19_right_eq : splitChild? row27658Orientation.signs box27658_3_gram19_run0 0 0 0 7 (82308947721640) true = box27658_3_gram19_right := by decide +kernel

private def box27658_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram19_left.bind (run row27658Orientation.signs 32 0x63977632639776329740b54065ba6397b0849073763240319740b54043106397b0849073763250414031974043106397907340319740431040514031217390738073617276325471437150713270974071307310))).map Grid.toRows)
private def box27658_3_gram20_run0 : Option (Grid 12) := box27658_3_gram20_run0Rows.map Grid.ofRows
private theorem box27658_3_gram20_run0_eq : (box27658_3_gram19_left.bind (run row27658Orientation.signs 32 0x63977632639776329740b54065ba6397b0849073763240319740b54043106397b0849073763250414031974043106397907340319740431040514031217390738073617276325471437150713270974071307310)) = box27658_3_gram20_run0 := by decide +kernel

private def box27658_3_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram20_run0.bind (run row27658Orientation.signs 10 0x63977632639776329740b54065ba6397b0849073))).map Grid.toRows)
private def box27658_3_gram20_run32 : Option (Grid 12) := box27658_3_gram20_run32Rows.map Grid.ofRows
private theorem box27658_3_gram20_run32_eq : (box27658_3_gram20_run0.bind (run row27658Orientation.signs 10 0x63977632639776329740b54065ba6397b0849073)) = box27658_3_gram20_run32 := by decide +kernel

private theorem box27658_3_gram20_run : box27658_3_gram19_left.bind (run row27658Orientation.signs 42 0x63977632639776329740b54065ba6397b0849073763240319740b54043106397b0849073763250414031974043106397907340319740431040514031217390738073617276325471437150713270974071307310) = box27658_3_gram20_run32 :=
  run_from_eq row27658Orientation.signs 32 10 0x63977632639776329740b54065ba6397b0849073763240319740b54043106397b0849073763250414031974043106397907340319740431040514031217390738073617276325471437150713270974071307310 box27658_3_gram20_run0_eq (box27658_3_gram20_run32_eq)

private def box27658_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram20_run32 0 0 0 7 (73123276640341) false).map Grid.toRows)
private def box27658_3_gram20_left : Option (Grid 12) := box27658_3_gram20_leftRows.map Grid.ofRows
private theorem box27658_3_gram20_left_eq : splitChild? row27658Orientation.signs box27658_3_gram20_run32 0 0 0 7 (73123276640341) false = box27658_3_gram20_left := by decide +kernel

private def box27658_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram20_run32 0 0 0 7 (73123276640341) true).map Grid.toRows)
private def box27658_3_gram20_right : Option (Grid 12) := box27658_3_gram20_rightRows.map Grid.ofRows
private theorem box27658_3_gram20_right_eq : splitChild? row27658Orientation.signs box27658_3_gram20_run32 0 0 0 7 (73123276640341) true = box27658_3_gram20_right := by decide +kernel

private def box27658_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram20_left.bind (run row27658Orientation.signs 32 0xb186b176b6a5617565a3b593b193b68395736573b352a35276326132b281a26153418621b79043709740b54095402130a3b9a3976397a9b6b6a5b2a5a265a165b384b08465738273527361739073807350737632613254714371507153414031b290437092703270974071307310))).map Grid.toRows)
private def box27658_3_gram21_run0 : Option (Grid 12) := box27658_3_gram21_run0Rows.map Grid.ofRows
private theorem box27658_3_gram21_run0_eq : (box27658_3_gram20_left.bind (run row27658Orientation.signs 32 0xb186b176b6a5617565a3b593b193b68395736573b352a35276326132b281a26153418621b79043709740b54095402130a3b9a3976397a9b6b6a5b2a5a265a165b384b08465738273527361739073807350737632613254714371507153414031b290437092703270974071307310)) = box27658_3_gram21_run0 := by decide +kernel

private def box27658_3_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram21_run0.bind (run row27658Orientation.signs 23 0xb186b176b6a5617565a3b593b193b68395736573b352a35276326132b281a26153418621b79043709740b5409540))).map Grid.toRows)
private def box27658_3_gram21_run32 : Option (Grid 12) := box27658_3_gram21_run32Rows.map Grid.ofRows
private theorem box27658_3_gram21_run32_eq : (box27658_3_gram21_run0.bind (run row27658Orientation.signs 23 0xb186b176b6a5617565a3b593b193b68395736573b352a35276326132b281a26153418621b79043709740b5409540)) = box27658_3_gram21_run32 := by decide +kernel

private theorem box27658_3_gram21_run : box27658_3_gram20_left.bind (run row27658Orientation.signs 55 0xb186b176b6a5617565a3b593b193b68395736573b352a35276326132b281a26153418621b79043709740b54095402130a3b9a3976397a9b6b6a5b2a5a265a165b384b08465738273527361739073807350737632613254714371507153414031b290437092703270974071307310) = box27658_3_gram21_run32 :=
  run_from_eq row27658Orientation.signs 32 23 0xb186b176b6a5617565a3b593b193b68395736573b352a35276326132b281a26153418621b79043709740b54095402130a3b9a3976397a9b6b6a5b2a5a265a165b384b08465738273527361739073807350737632613254714371507153414031b290437092703270974071307310 box27658_3_gram21_run0_eq (box27658_3_gram21_run32_eq)

def box27658_3_gram21 : Tree 12 := .close 55 0xb186b176b6a5617565a3b593b193b68395736573b352a35276326132b281a26153418621b79043709740b54095402130a3b9a3976397a9b6b6a5b2a5a265a165b384b08465738273527361739073807350737632613254714371507153414031b290437092703270974071307310
private theorem box27658_3_gram21_checked : box27658_3_gram21.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram20_left = true :=
  Tree.checkToFrom_close_eq box27658_3_gram21_run (by decide +kernel)

private def box27658_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram20_right.bind (run row27658Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27658_3_gram22_run0 : Option (Grid 12) := box27658_3_gram22_run0Rows.map Grid.ofRows
private theorem box27658_3_gram22_run0_eq : (box27658_3_gram20_right.bind (run row27658Orientation.signs 1 0x3071)) = box27658_3_gram22_run0 := by decide +kernel

private theorem box27658_3_gram22_run : box27658_3_gram20_right.bind (run row27658Orientation.signs 1 0x3071) = box27658_3_gram22_run0 :=
  box27658_3_gram22_run0_eq

def box27658_3_gram22 : Tree 12 := .close 1 0x3071
private theorem box27658_3_gram22_checked : box27658_3_gram22.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram20_right = true :=
  Tree.checkToFrom_close_eq box27658_3_gram22_run (by decide +kernel)

def box27658_3_gram20 : Tree 12 := .split 42 0x63977632639776329740b54065ba6397b0849073763240319740b54043106397b0849073763250414031974043106397907340319740431040514031217390738073617276325471437150713270974071307310 0 7 (73123276640341) box27658_3_gram21 box27658_3_gram22
private theorem box27658_3_gram20_checked : box27658_3_gram20.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram19_left = true :=
  Tree.checkToFrom_split_eq box27658_3_gram20_run box27658_3_gram20_left_eq box27658_3_gram20_right_eq box27658_3_gram21_checked box27658_3_gram22_checked

private def box27658_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram19_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_3_gram23_run0 : Option (Grid 12) := box27658_3_gram23_run0Rows.map Grid.ofRows
private theorem box27658_3_gram23_run0_eq : (box27658_3_gram19_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_3_gram23_run0 := by decide +kernel

private theorem box27658_3_gram23_run : box27658_3_gram19_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_3_gram23_run0 :=
  box27658_3_gram23_run0_eq

def box27658_3_gram23 : Tree 12 := .close 1 0x7210
private theorem box27658_3_gram23_checked : box27658_3_gram23.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box27658_3_gram23_run (by decide +kernel)

def box27658_3_gram19 : Tree 12 := .split 12 0xb193b083b384917343507310917486725471827180715071 0 7 (82308947721640) box27658_3_gram20 box27658_3_gram23
theorem box27658_3_gram19_checked : box27658_3_gram19.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram18_left = true :=
  Tree.checkToFrom_split_eq box27658_3_gram19_run box27658_3_gram19_left_eq box27658_3_gram19_right_eq box27658_3_gram20_checked box27658_3_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
