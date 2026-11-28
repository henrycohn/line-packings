module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box02.Bounds

/-! # Gram checks for row 27658 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram16_left.bind (run row27658Orientation.signs 21 0xb184b1938672b384b08391734350b3847632405132704350731091745471827132718071507170317310))).map Grid.toRows)
private def box27658_2_gram17_run0 : Option (Grid 12) := box27658_2_gram17_run0Rows.map Grid.ofRows
private theorem box27658_2_gram17_run0_eq : (box27658_2_gram16_left.bind (run row27658Orientation.signs 21 0xb184b1938672b384b08391734350b3847632405132704350731091745471827132718071507170317310)) = box27658_2_gram17_run0 := by decide +kernel

private theorem box27658_2_gram17_run : box27658_2_gram16_left.bind (run row27658Orientation.signs 21 0xb184b1938672b384b08391734350b3847632405132704350731091745471827132718071507170317310) = box27658_2_gram17_run0 :=
  box27658_2_gram17_run0_eq

private def box27658_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram17_run0 0 0 0 7 (82757015808758) false).map Grid.toRows)
private def box27658_2_gram17_left : Option (Grid 12) := box27658_2_gram17_leftRows.map Grid.ofRows
private theorem box27658_2_gram17_left_eq : splitChild? row27658Orientation.signs box27658_2_gram17_run0 0 0 0 7 (82757015808758) false = box27658_2_gram17_left := by decide +kernel

private def box27658_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram17_run0 0 0 0 7 (82757015808758) true).map Grid.toRows)
private def box27658_2_gram17_right : Option (Grid 12) := box27658_2_gram17_rightRows.map Grid.ofRows
private theorem box27658_2_gram17_right_eq : splitChild? row27658Orientation.signs box27658_2_gram17_run0 0 0 0 7 (82757015808758) true = box27658_2_gram17_right := by decide +kernel

private def box27658_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram17_left.bind (run row27658Orientation.signs 31 0x639776329740b54065ba6397b084907340319740b5404310b084907350414031974043104051403180736172763254714371507143703270713021307310))).map Grid.toRows)
private def box27658_2_gram18_run0 : Option (Grid 12) := box27658_2_gram18_run0Rows.map Grid.ofRows
private theorem box27658_2_gram18_run0_eq : (box27658_2_gram17_left.bind (run row27658Orientation.signs 31 0x639776329740b54065ba6397b084907340319740b5404310b084907350414031974043104051403180736172763254714371507143703270713021307310)) = box27658_2_gram18_run0 := by decide +kernel

private theorem box27658_2_gram18_run : box27658_2_gram17_left.bind (run row27658Orientation.signs 31 0x639776329740b54065ba6397b084907340319740b5404310b084907350414031974043104051403180736172763254714371507143703270713021307310) = box27658_2_gram18_run0 :=
  box27658_2_gram18_run0_eq

private def box27658_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram18_run0 0 0 0 7 (72898105483250) false).map Grid.toRows)
private def box27658_2_gram18_left : Option (Grid 12) := box27658_2_gram18_leftRows.map Grid.ofRows
private theorem box27658_2_gram18_left_eq : splitChild? row27658Orientation.signs box27658_2_gram18_run0 0 0 0 7 (72898105483250) false = box27658_2_gram18_left := by decide +kernel

private def box27658_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram18_run0 0 0 0 7 (72898105483250) true).map Grid.toRows)
private def box27658_2_gram18_right : Option (Grid 12) := box27658_2_gram18_rightRows.map Grid.ofRows
private theorem box27658_2_gram18_right_eq : splitChild? row27658Orientation.signs box27658_2_gram18_run0 0 0 0 7 (72898105483250) true = box27658_2_gram18_right := by decide +kernel

private def box27658_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram18_left.bind (run row27658Orientation.signs 32 0x81b6b1a6b6a561a5a17565a3b6836573a763b352a35276326132b261a261a35186215321b290b5402130a3b96397a9b6b296b6a5a165b384b08465738273527361738073507376326132547150715341437092703270974071307310))).map Grid.toRows)
private def box27658_2_gram19_run0 : Option (Grid 12) := box27658_2_gram19_run0Rows.map Grid.ofRows
private theorem box27658_2_gram19_run0_eq : (box27658_2_gram18_left.bind (run row27658Orientation.signs 32 0x81b6b1a6b6a561a5a17565a3b6836573a763b352a35276326132b261a261a35186215321b290b5402130a3b96397a9b6b296b6a5a165b384b08465738273527361738073507376326132547150715341437092703270974071307310)) = box27658_2_gram19_run0 := by decide +kernel

private def box27658_2_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram19_run0.bind (run row27658Orientation.signs 14 0x81b6b1a6b6a561a5a17565a3b6836573a763b352a35276326132b261))).map Grid.toRows)
private def box27658_2_gram19_run32 : Option (Grid 12) := box27658_2_gram19_run32Rows.map Grid.ofRows
private theorem box27658_2_gram19_run32_eq : (box27658_2_gram19_run0.bind (run row27658Orientation.signs 14 0x81b6b1a6b6a561a5a17565a3b6836573a763b352a35276326132b261)) = box27658_2_gram19_run32 := by decide +kernel

private theorem box27658_2_gram19_run : box27658_2_gram18_left.bind (run row27658Orientation.signs 46 0x81b6b1a6b6a561a5a17565a3b6836573a763b352a35276326132b261a261a35186215321b290b5402130a3b96397a9b6b296b6a5a165b384b08465738273527361738073507376326132547150715341437092703270974071307310) = box27658_2_gram19_run32 :=
  run_from_eq row27658Orientation.signs 32 14 0x81b6b1a6b6a561a5a17565a3b6836573a763b352a35276326132b261a261a35186215321b290b5402130a3b96397a9b6b296b6a5a165b384b08465738273527361738073507376326132547150715341437092703270974071307310 box27658_2_gram19_run0_eq (box27658_2_gram19_run32_eq)

def box27658_2_gram19 : Tree 12 := .close 46 0x81b6b1a6b6a561a5a17565a3b6836573a763b352a35276326132b261a261a35186215321b290b5402130a3b96397a9b6b296b6a5a165b384b08465738273527361738073507376326132547150715341437092703270974071307310
private theorem box27658_2_gram19_checked : box27658_2_gram19.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram18_left = true :=
  Tree.checkToFrom_close_eq box27658_2_gram19_run (by decide +kernel)

private def box27658_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram18_right.bind (run row27658Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27658_2_gram20_run0 : Option (Grid 12) := box27658_2_gram20_run0Rows.map Grid.ofRows
private theorem box27658_2_gram20_run0_eq : (box27658_2_gram18_right.bind (run row27658Orientation.signs 1 0x3071)) = box27658_2_gram20_run0 := by decide +kernel

private theorem box27658_2_gram20_run : box27658_2_gram18_right.bind (run row27658Orientation.signs 1 0x3071) = box27658_2_gram20_run0 :=
  box27658_2_gram20_run0_eq

def box27658_2_gram20 : Tree 12 := .close 1 0x3071
private theorem box27658_2_gram20_checked : box27658_2_gram20.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram18_right = true :=
  Tree.checkToFrom_close_eq box27658_2_gram20_run (by decide +kernel)

def box27658_2_gram18 : Tree 12 := .split 31 0x639776329740b54065ba6397b084907340319740b5404310b084907350414031974043104051403180736172763254714371507143703270713021307310 0 7 (72898105483250) box27658_2_gram19 box27658_2_gram20
private theorem box27658_2_gram18_checked : box27658_2_gram18.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram17_left = true :=
  Tree.checkToFrom_split_eq box27658_2_gram18_run box27658_2_gram18_left_eq box27658_2_gram18_right_eq box27658_2_gram19_checked box27658_2_gram20_checked

private def box27658_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram17_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_2_gram21_run0 : Option (Grid 12) := box27658_2_gram21_run0Rows.map Grid.ofRows
private theorem box27658_2_gram21_run0_eq : (box27658_2_gram17_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_2_gram21_run0 := by decide +kernel

private theorem box27658_2_gram21_run : box27658_2_gram17_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_2_gram21_run0 :=
  box27658_2_gram21_run0_eq

def box27658_2_gram21 : Tree 12 := .close 1 0x7210
private theorem box27658_2_gram21_checked : box27658_2_gram21.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box27658_2_gram21_run (by decide +kernel)

def box27658_2_gram17 : Tree 12 := .split 21 0xb184b1938672b384b08391734350b3847632405132704350731091745471827132718071507170317310 0 7 (82757015808758) box27658_2_gram18 box27658_2_gram21
theorem box27658_2_gram17_checked : box27658_2_gram17.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram16_left = true :=
  Tree.checkToFrom_split_eq box27658_2_gram17_run box27658_2_gram17_left_eq box27658_2_gram17_right_eq box27658_2_gram18_checked box27658_2_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
