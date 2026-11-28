module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box11.Bounds

/-! # Gram checks for row 27689 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram39_left.bind (run row27689Orientation.signs 4 0xb481b173b193b387))).map Grid.toRows)
private def box27689_11_gram40_run0 : Option (Grid 12) := box27689_11_gram40_run0Rows.map Grid.ofRows
private theorem box27689_11_gram40_run0_eq : (box27689_11_gram39_left.bind (run row27689Orientation.signs 4 0xb481b173b193b387)) = box27689_11_gram40_run0 := by decide +kernel

private theorem box27689_11_gram40_run : box27689_11_gram39_left.bind (run row27689Orientation.signs 4 0xb481b173b193b387) = box27689_11_gram40_run0 :=
  box27689_11_gram40_run0_eq

private def box27689_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram40_run0 0 0 1 7 (-47885108687235) false).map Grid.toRows)
private def box27689_11_gram40_left : Option (Grid 12) := box27689_11_gram40_leftRows.map Grid.ofRows
private theorem box27689_11_gram40_left_eq : splitChild? row27689Orientation.signs box27689_11_gram40_run0 0 0 1 7 (-47885108687235) false = box27689_11_gram40_left := by decide +kernel

private def box27689_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram40_run0 0 0 1 7 (-47885108687235) true).map Grid.toRows)
private def box27689_11_gram40_right : Option (Grid 12) := box27689_11_gram40_rightRows.map Grid.ofRows
private theorem box27689_11_gram40_right_eq : splitChild? row27689Orientation.signs box27689_11_gram40_run0 0 0 1 7 (-47885108687235) true = box27689_11_gram40_right := by decide +kernel

private def box27689_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram40_left.bind (run row27689Orientation.signs 4 0xa471a187a0877031))).map Grid.toRows)
private def box27689_11_gram41_run0 : Option (Grid 12) := box27689_11_gram41_run0Rows.map Grid.ofRows
private theorem box27689_11_gram41_run0_eq : (box27689_11_gram40_left.bind (run row27689Orientation.signs 4 0xa471a187a0877031)) = box27689_11_gram41_run0 := by decide +kernel

private theorem box27689_11_gram41_run : box27689_11_gram40_left.bind (run row27689Orientation.signs 4 0xa471a187a0877031) = box27689_11_gram41_run0 :=
  box27689_11_gram41_run0_eq

private def box27689_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram41_run0 0 0 3 7 (51948717060130) false).map Grid.toRows)
private def box27689_11_gram41_left : Option (Grid 12) := box27689_11_gram41_leftRows.map Grid.ofRows
private theorem box27689_11_gram41_left_eq : splitChild? row27689Orientation.signs box27689_11_gram41_run0 0 0 3 7 (51948717060130) false = box27689_11_gram41_left := by decide +kernel

private def box27689_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram41_run0 0 0 3 7 (51948717060130) true).map Grid.toRows)
private def box27689_11_gram41_right : Option (Grid 12) := box27689_11_gram41_rightRows.map Grid.ofRows
private theorem box27689_11_gram41_right_eq : splitChild? row27689Orientation.signs box27689_11_gram41_run0 0 0 3 7 (51948717060130) true = box27689_11_gram41_right := by decide +kernel

private def box27689_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram41_left.bind (run row27689Orientation.signs 3 0x43b943a7b387))).map Grid.toRows)
private def box27689_11_gram42_run0 : Option (Grid 12) := box27689_11_gram42_run0Rows.map Grid.ofRows
private theorem box27689_11_gram42_run0_eq : (box27689_11_gram41_left.bind (run row27689Orientation.signs 3 0x43b943a7b387)) = box27689_11_gram42_run0 := by decide +kernel

private theorem box27689_11_gram42_run : box27689_11_gram41_left.bind (run row27689Orientation.signs 3 0x43b943a7b387) = box27689_11_gram42_run0 :=
  box27689_11_gram42_run0_eq

private def box27689_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram42_run0 0 0 1 7 (-59079677828304) false).map Grid.toRows)
private def box27689_11_gram42_left : Option (Grid 12) := box27689_11_gram42_leftRows.map Grid.ofRows
private theorem box27689_11_gram42_left_eq : splitChild? row27689Orientation.signs box27689_11_gram42_run0 0 0 1 7 (-59079677828304) false = box27689_11_gram42_left := by decide +kernel

private def box27689_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram42_run0 0 0 1 7 (-59079677828304) true).map Grid.toRows)
private def box27689_11_gram42_right : Option (Grid 12) := box27689_11_gram42_rightRows.map Grid.ofRows
private theorem box27689_11_gram42_right_eq : splitChild? row27689Orientation.signs box27689_11_gram42_run0 0 0 1 7 (-59079677828304) true = box27689_11_gram42_right := by decide +kernel

private def box27689_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram42_left.bind (run row27689Orientation.signs 26 0xa3b875a3b193b083b394b490b083a3b8b394ba73705150415031b4905471914075a3b08390435371403175a38073914343717031))).map Grid.toRows)
private def box27689_11_gram43_run0 : Option (Grid 12) := box27689_11_gram43_run0Rows.map Grid.ofRows
private theorem box27689_11_gram43_run0_eq : (box27689_11_gram42_left.bind (run row27689Orientation.signs 26 0xa3b875a3b193b083b394b490b083a3b8b394ba73705150415031b4905471914075a3b08390435371403175a38073914343717031)) = box27689_11_gram43_run0 := by decide +kernel

private theorem box27689_11_gram43_run : box27689_11_gram42_left.bind (run row27689Orientation.signs 26 0xa3b875a3b193b083b394b490b083a3b8b394ba73705150415031b4905471914075a3b08390435371403175a38073914343717031) = box27689_11_gram43_run0 :=
  box27689_11_gram43_run0_eq

private def box27689_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram43_run0 0 0 3 7 (40786402991446) false).map Grid.toRows)
private def box27689_11_gram43_left : Option (Grid 12) := box27689_11_gram43_leftRows.map Grid.ofRows
private theorem box27689_11_gram43_left_eq : splitChild? row27689Orientation.signs box27689_11_gram43_run0 0 0 3 7 (40786402991446) false = box27689_11_gram43_left := by decide +kernel

private def box27689_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram43_run0 0 0 3 7 (40786402991446) true).map Grid.toRows)
private def box27689_11_gram43_right : Option (Grid 12) := box27689_11_gram43_rightRows.map Grid.ofRows
private theorem box27689_11_gram43_right_eq : splitChild? row27689Orientation.signs box27689_11_gram43_run0 0 0 3 7 (40786402991446) true = box27689_11_gram43_right := by decide +kernel

private def box27689_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram43_left.bind (run row27689Orientation.signs 3 0x43b9b3874371))).map Grid.toRows)
private def box27689_11_gram44_run0 : Option (Grid 12) := box27689_11_gram44_run0Rows.map Grid.ofRows
private theorem box27689_11_gram44_run0_eq : (box27689_11_gram43_left.bind (run row27689Orientation.signs 3 0x43b9b3874371)) = box27689_11_gram44_run0 := by decide +kernel

private theorem box27689_11_gram44_run : box27689_11_gram43_left.bind (run row27689Orientation.signs 3 0x43b9b3874371) = box27689_11_gram44_run0 :=
  box27689_11_gram44_run0_eq

def box27689_11_gram44 : Tree 12 := .close 3 0x43b9b3874371
private theorem box27689_11_gram44_checked : box27689_11_gram44.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram43_left = true :=
  Tree.checkToFrom_close_eq box27689_11_gram44_run (by decide +kernel)

private def box27689_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram43_right.bind (run row27689Orientation.signs 32 0x32b73275b265b39475a3527353a2b562a352b781b571b49052b6b265b17475a3b083b273a27352739043b57153714031b490327043b9b387a38752b6b175b39475a3b083b2738173b0738073b57153717031b4903270))).map Grid.toRows)
private def box27689_11_gram45_run0 : Option (Grid 12) := box27689_11_gram45_run0Rows.map Grid.ofRows
private theorem box27689_11_gram45_run0_eq : (box27689_11_gram43_right.bind (run row27689Orientation.signs 32 0x32b73275b265b39475a3527353a2b562a352b781b571b49052b6b265b17475a3b083b273a27352739043b57153714031b490327043b9b387a38752b6b175b39475a3b083b2738173b0738073b57153717031b4903270)) = box27689_11_gram45_run0 := by decide +kernel

private def box27689_11_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram45_run0.bind (run row27689Orientation.signs 11 0x32b73275b265b39475a3527353a2b562a352b781b571))).map Grid.toRows)
private def box27689_11_gram45_run32 : Option (Grid 12) := box27689_11_gram45_run32Rows.map Grid.ofRows
private theorem box27689_11_gram45_run32_eq : (box27689_11_gram45_run0.bind (run row27689Orientation.signs 11 0x32b73275b265b39475a3527353a2b562a352b781b571)) = box27689_11_gram45_run32 := by decide +kernel

private theorem box27689_11_gram45_run : box27689_11_gram43_right.bind (run row27689Orientation.signs 43 0x32b73275b265b39475a3527353a2b562a352b781b571b49052b6b265b17475a3b083b273a27352739043b57153714031b490327043b9b387a38752b6b175b39475a3b083b2738173b0738073b57153717031b4903270) = box27689_11_gram45_run32 :=
  run_from_eq row27689Orientation.signs 32 11 0x32b73275b265b39475a3527353a2b562a352b781b571b49052b6b265b17475a3b083b273a27352739043b57153714031b490327043b9b387a38752b6b175b39475a3b083b2738173b0738073b57153717031b4903270 box27689_11_gram45_run0_eq (box27689_11_gram45_run32_eq)

def box27689_11_gram45 : Tree 12 := .close 43 0x32b73275b265b39475a3527353a2b562a352b781b571b49052b6b265b17475a3b083b273a27352739043b57153714031b490327043b9b387a38752b6b175b39475a3b083b2738173b0738073b57153717031b4903270
private theorem box27689_11_gram45_checked : box27689_11_gram45.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram43_right = true :=
  Tree.checkToFrom_close_eq box27689_11_gram45_run (by decide +kernel)

def box27689_11_gram43 : Tree 12 := .split 26 0xa3b875a3b193b083b394b490b083a3b8b394ba73705150415031b4905471914075a3b08390435371403175a38073914343717031 3 7 (40786402991446) box27689_11_gram44 box27689_11_gram45
private theorem box27689_11_gram43_checked : box27689_11_gram43.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram42_left = true :=
  Tree.checkToFrom_split_eq box27689_11_gram43_run box27689_11_gram43_left_eq box27689_11_gram43_right_eq box27689_11_gram44_checked box27689_11_gram45_checked

private def box27689_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram42_right.bind (run row27689Orientation.signs 11 0xa3b875a3b083ba73b394b4904031b083807343717031))).map Grid.toRows)
private def box27689_11_gram46_run0 : Option (Grid 12) := box27689_11_gram46_run0Rows.map Grid.ofRows
private theorem box27689_11_gram46_run0_eq : (box27689_11_gram42_right.bind (run row27689Orientation.signs 11 0xa3b875a3b083ba73b394b4904031b083807343717031)) = box27689_11_gram46_run0 := by decide +kernel

private theorem box27689_11_gram46_run : box27689_11_gram42_right.bind (run row27689Orientation.signs 11 0xa3b875a3b083ba73b394b4904031b083807343717031) = box27689_11_gram46_run0 :=
  box27689_11_gram46_run0_eq

private def box27689_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram46_run0 0 0 3 7 (40786402991446) false).map Grid.toRows)
private def box27689_11_gram46_left : Option (Grid 12) := box27689_11_gram46_leftRows.map Grid.ofRows
private theorem box27689_11_gram46_left_eq : splitChild? row27689Orientation.signs box27689_11_gram46_run0 0 0 3 7 (40786402991446) false = box27689_11_gram46_left := by decide +kernel

private def box27689_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram46_run0 0 0 3 7 (40786402991446) true).map Grid.toRows)
private def box27689_11_gram46_right : Option (Grid 12) := box27689_11_gram46_rightRows.map Grid.ofRows
private theorem box27689_11_gram46_right_eq : splitChild? row27689Orientation.signs box27689_11_gram46_run0 0 0 3 7 (40786402991446) true = box27689_11_gram46_right := by decide +kernel

private def box27689_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram46_left.bind (run row27689Orientation.signs 5 0x7143734143b9b3874371))).map Grid.toRows)
private def box27689_11_gram47_run0 : Option (Grid 12) := box27689_11_gram47_run0Rows.map Grid.ofRows
private theorem box27689_11_gram47_run0_eq : (box27689_11_gram46_left.bind (run row27689Orientation.signs 5 0x7143734143b9b3874371)) = box27689_11_gram47_run0 := by decide +kernel

private theorem box27689_11_gram47_run : box27689_11_gram46_left.bind (run row27689Orientation.signs 5 0x7143734143b9b3874371) = box27689_11_gram47_run0 :=
  box27689_11_gram47_run0_eq

def box27689_11_gram47 : Tree 12 := .close 5 0x7143734143b9b3874371
private theorem box27689_11_gram47_checked : box27689_11_gram47.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram46_left = true :=
  Tree.checkToFrom_close_eq box27689_11_gram47_run (by decide +kernel)

private def box27689_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram46_right.bind (run row27689Orientation.signs 31 0x7532537152b6327575a3b573b27352737532537132a052b6b39475a3b573b273a273a0735371b490327043b9b387a387b39475a3b083807353717031b490))).map Grid.toRows)
private def box27689_11_gram48_run0 : Option (Grid 12) := box27689_11_gram48_run0Rows.map Grid.ofRows
private theorem box27689_11_gram48_run0_eq : (box27689_11_gram46_right.bind (run row27689Orientation.signs 31 0x7532537152b6327575a3b573b27352737532537132a052b6b39475a3b573b273a273a0735371b490327043b9b387a387b39475a3b083807353717031b490)) = box27689_11_gram48_run0 := by decide +kernel

private theorem box27689_11_gram48_run : box27689_11_gram46_right.bind (run row27689Orientation.signs 31 0x7532537152b6327575a3b573b27352737532537132a052b6b39475a3b573b273a273a0735371b490327043b9b387a387b39475a3b083807353717031b490) = box27689_11_gram48_run0 :=
  box27689_11_gram48_run0_eq

def box27689_11_gram48 : Tree 12 := .close 31 0x7532537152b6327575a3b573b27352737532537132a052b6b39475a3b573b273a273a0735371b490327043b9b387a387b39475a3b083807353717031b490
private theorem box27689_11_gram48_checked : box27689_11_gram48.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram46_right = true :=
  Tree.checkToFrom_close_eq box27689_11_gram48_run (by decide +kernel)

def box27689_11_gram46 : Tree 12 := .split 11 0xa3b875a3b083ba73b394b4904031b083807343717031 3 7 (40786402991446) box27689_11_gram47 box27689_11_gram48
private theorem box27689_11_gram46_checked : box27689_11_gram46.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram42_right = true :=
  Tree.checkToFrom_split_eq box27689_11_gram46_run box27689_11_gram46_left_eq box27689_11_gram46_right_eq box27689_11_gram47_checked box27689_11_gram48_checked

def box27689_11_gram42 : Tree 12 := .split 3 0x43b943a7b387 1 7 (-59079677828304) box27689_11_gram43 box27689_11_gram46
private theorem box27689_11_gram42_checked : box27689_11_gram42.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram41_left = true :=
  Tree.checkToFrom_split_eq box27689_11_gram42_run box27689_11_gram42_left_eq box27689_11_gram42_right_eq box27689_11_gram43_checked box27689_11_gram46_checked

private def box27689_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram41_right.bind (run row27689Orientation.signs 2 0x43a7a387))).map Grid.toRows)
private def box27689_11_gram49_run0 : Option (Grid 12) := box27689_11_gram49_run0Rows.map Grid.ofRows
private theorem box27689_11_gram49_run0_eq : (box27689_11_gram41_right.bind (run row27689Orientation.signs 2 0x43a7a387)) = box27689_11_gram49_run0 := by decide +kernel

private theorem box27689_11_gram49_run : box27689_11_gram41_right.bind (run row27689Orientation.signs 2 0x43a7a387) = box27689_11_gram49_run0 :=
  box27689_11_gram49_run0_eq

private def box27689_11_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram49_run0 0 0 1 7 (-59079677828304) false).map Grid.toRows)
private def box27689_11_gram49_left : Option (Grid 12) := box27689_11_gram49_leftRows.map Grid.ofRows
private theorem box27689_11_gram49_left_eq : splitChild? row27689Orientation.signs box27689_11_gram49_run0 0 0 1 7 (-59079677828304) false = box27689_11_gram49_left := by decide +kernel

private def box27689_11_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram49_run0 0 0 1 7 (-59079677828304) true).map Grid.toRows)
private def box27689_11_gram49_right : Option (Grid 12) := box27689_11_gram49_rightRows.map Grid.ofRows
private theorem box27689_11_gram49_right_eq : splitChild? row27689Orientation.signs box27689_11_gram49_run0 0 0 1 7 (-59079677828304) true = box27689_11_gram49_right := by decide +kernel

private theorem box27689_11_gram50_run : box27689_11_gram49_left.bind (run row27689Orientation.signs 0 0x0) = box27689_11_gram49_left :=
  run_from_zero row27689Orientation.signs 0 box27689_11_gram49_left

private def box27689_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram49_left 0 0 3 7 (63111031128814) false).map Grid.toRows)
private def box27689_11_gram50_left : Option (Grid 12) := box27689_11_gram50_leftRows.map Grid.ofRows
private theorem box27689_11_gram50_left_eq : splitChild? row27689Orientation.signs box27689_11_gram49_left 0 0 3 7 (63111031128814) false = box27689_11_gram50_left := by decide +kernel

private def box27689_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram49_left 0 0 3 7 (63111031128814) true).map Grid.toRows)
private def box27689_11_gram50_right : Option (Grid 12) := box27689_11_gram50_rightRows.map Grid.ofRows
private theorem box27689_11_gram50_right_eq : splitChild? row27689Orientation.signs box27689_11_gram49_left 0 0 3 7 (63111031128814) true = box27689_11_gram50_right := by decide +kernel

private def box27689_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram50_left.bind (run row27689Orientation.signs 8 0x637240313270b387a38775a343717031))).map Grid.toRows)
private def box27689_11_gram51_run0 : Option (Grid 12) := box27689_11_gram51_run0Rows.map Grid.ofRows
private theorem box27689_11_gram51_run0_eq : (box27689_11_gram50_left.bind (run row27689Orientation.signs 8 0x637240313270b387a38775a343717031)) = box27689_11_gram51_run0 := by decide +kernel

private theorem box27689_11_gram51_run : box27689_11_gram50_left.bind (run row27689Orientation.signs 8 0x637240313270b387a38775a343717031) = box27689_11_gram51_run0 :=
  box27689_11_gram51_run0_eq

private def box27689_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram51_run0 0 0 1 7 (-64676962398838) false).map Grid.toRows)
private def box27689_11_gram51_left : Option (Grid 12) := box27689_11_gram51_leftRows.map Grid.ofRows
private theorem box27689_11_gram51_left_eq : splitChild? row27689Orientation.signs box27689_11_gram51_run0 0 0 1 7 (-64676962398838) false = box27689_11_gram51_left := by decide +kernel

private def box27689_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram51_run0 0 0 1 7 (-64676962398838) true).map Grid.toRows)
private def box27689_11_gram51_right : Option (Grid 12) := box27689_11_gram51_rightRows.map Grid.ofRows
private theorem box27689_11_gram51_right_eq : splitChild? row27689Orientation.signs box27689_11_gram51_run0 0 0 1 7 (-64676962398838) true = box27689_11_gram51_right := by decide +kernel

private def box27689_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram51_left.bind (run row27689Orientation.signs 32 0xb76575a353a2b5627652a35276327532b57163b952b69685b26586b4b394b174b273527363526481b5719571b4909840974096b784a752b66485b394b17475a39873b273a27352739043b5718571a4715471537197414031b4903270a187b17575a3b193b08381738073914390438671537143717031))).map Grid.toRows)
private def box27689_11_gram52_run0 : Option (Grid 12) := box27689_11_gram52_run0Rows.map Grid.ofRows
private theorem box27689_11_gram52_run0_eq : (box27689_11_gram51_left.bind (run row27689Orientation.signs 32 0xb76575a353a2b5627652a35276327532b57163b952b69685b26586b4b394b174b273527363526481b5719571b4909840974096b784a752b66485b394b17475a39873b273a27352739043b5718571a4715471537197414031b4903270a187b17575a3b193b08381738073914390438671537143717031)) = box27689_11_gram52_run0 := by decide +kernel

private def box27689_11_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram52_run0.bind (run row27689Orientation.signs 27 0xb76575a353a2b5627652a35276327532b57163b952b69685b26586b4b394b174b273527363526481b5719571b4909840974096b784a7))).map Grid.toRows)
private def box27689_11_gram52_run32 : Option (Grid 12) := box27689_11_gram52_run32Rows.map Grid.ofRows
private theorem box27689_11_gram52_run32_eq : (box27689_11_gram52_run0.bind (run row27689Orientation.signs 27 0xb76575a353a2b5627652a35276327532b57163b952b69685b26586b4b394b174b273527363526481b5719571b4909840974096b784a7)) = box27689_11_gram52_run32 := by decide +kernel

private theorem box27689_11_gram52_run : box27689_11_gram51_left.bind (run row27689Orientation.signs 59 0xb76575a353a2b5627652a35276327532b57163b952b69685b26586b4b394b174b273527363526481b5719571b4909840974096b784a752b66485b394b17475a39873b273a27352739043b5718571a4715471537197414031b4903270a187b17575a3b193b08381738073914390438671537143717031) = box27689_11_gram52_run32 :=
  run_from_eq row27689Orientation.signs 32 27 0xb76575a353a2b5627652a35276327532b57163b952b69685b26586b4b394b174b273527363526481b5719571b4909840974096b784a752b66485b394b17475a39873b273a27352739043b5718571a4715471537197414031b4903270a187b17575a3b193b08381738073914390438671537143717031 box27689_11_gram52_run0_eq (box27689_11_gram52_run32_eq)

def box27689_11_gram52 : Tree 12 := .close 59 0xb76575a353a2b5627652a35276327532b57163b952b69685b26586b4b394b174b273527363526481b5719571b4909840974096b784a752b66485b394b17475a39873b273a27352739043b5718571a4715471537197414031b4903270a187b17575a3b193b08381738073914390438671537143717031
private theorem box27689_11_gram52_checked : box27689_11_gram52.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram51_left = true :=
  Tree.checkToFrom_close_eq box27689_11_gram52_run (by decide +kernel)

private def box27689_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram51_right.bind (run row27689Orientation.signs 32 0x7251752121b752b621a5b26575a3b193b273527353a2b56252b6b265b39475a3b273a27352732173b5715371b4903270b17575a3b193b083a173807391439043537143717031))).map Grid.toRows)
private def box27689_11_gram53_run0 : Option (Grid 12) := box27689_11_gram53_run0Rows.map Grid.ofRows
private theorem box27689_11_gram53_run0_eq : (box27689_11_gram51_right.bind (run row27689Orientation.signs 32 0x7251752121b752b621a5b26575a3b193b273527353a2b56252b6b265b39475a3b273a27352732173b5715371b4903270b17575a3b193b083a173807391439043537143717031)) = box27689_11_gram53_run0 := by decide +kernel

private def box27689_11_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram53_run0.bind (run row27689Orientation.signs 3 0x7251752121b7))).map Grid.toRows)
private def box27689_11_gram53_run32 : Option (Grid 12) := box27689_11_gram53_run32Rows.map Grid.ofRows
private theorem box27689_11_gram53_run32_eq : (box27689_11_gram53_run0.bind (run row27689Orientation.signs 3 0x7251752121b7)) = box27689_11_gram53_run32 := by decide +kernel

private theorem box27689_11_gram53_run : box27689_11_gram51_right.bind (run row27689Orientation.signs 35 0x7251752121b752b621a5b26575a3b193b273527353a2b56252b6b265b39475a3b273a27352732173b5715371b4903270b17575a3b193b083a173807391439043537143717031) = box27689_11_gram53_run32 :=
  run_from_eq row27689Orientation.signs 32 3 0x7251752121b752b621a5b26575a3b193b273527353a2b56252b6b265b39475a3b273a27352732173b5715371b4903270b17575a3b193b083a173807391439043537143717031 box27689_11_gram53_run0_eq (box27689_11_gram53_run32_eq)

def box27689_11_gram53 : Tree 12 := .close 35 0x7251752121b752b621a5b26575a3b193b273527353a2b56252b6b265b39475a3b273a27352732173b5715371b4903270b17575a3b193b083a173807391439043537143717031
private theorem box27689_11_gram53_checked : box27689_11_gram53.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram51_right = true :=
  Tree.checkToFrom_close_eq box27689_11_gram53_run (by decide +kernel)

def box27689_11_gram51 : Tree 12 := .split 8 0x637240313270b387a38775a343717031 1 7 (-64676962398838) box27689_11_gram52 box27689_11_gram53
private theorem box27689_11_gram51_checked : box27689_11_gram51.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram50_left = true :=
  Tree.checkToFrom_split_eq box27689_11_gram51_run box27689_11_gram51_left_eq box27689_11_gram51_right_eq box27689_11_gram52_checked box27689_11_gram53_checked

private def box27689_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram50_right.bind (run row27689Orientation.signs 8 0x527375a3537175a363723270a3877031))).map Grid.toRows)
private def box27689_11_gram54_run0 : Option (Grid 12) := box27689_11_gram54_run0Rows.map Grid.ofRows
private theorem box27689_11_gram54_run0_eq : (box27689_11_gram50_right.bind (run row27689Orientation.signs 8 0x527375a3537175a363723270a3877031)) = box27689_11_gram54_run0 := by decide +kernel

private theorem box27689_11_gram54_run : box27689_11_gram50_right.bind (run row27689Orientation.signs 8 0x527375a3537175a363723270a3877031) = box27689_11_gram54_run0 :=
  box27689_11_gram54_run0_eq

private def box27689_11_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram54_run0 0 0 1 7 (-64676962398838) false).map Grid.toRows)
private def box27689_11_gram54_left : Option (Grid 12) := box27689_11_gram54_leftRows.map Grid.ofRows
private theorem box27689_11_gram54_left_eq : splitChild? row27689Orientation.signs box27689_11_gram54_run0 0 0 1 7 (-64676962398838) false = box27689_11_gram54_left := by decide +kernel

private def box27689_11_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram54_run0 0 0 1 7 (-64676962398838) true).map Grid.toRows)
private def box27689_11_gram54_right : Option (Grid 12) := box27689_11_gram54_rightRows.map Grid.ofRows
private theorem box27689_11_gram54_right_eq : splitChild? row27689Orientation.signs box27689_11_gram54_run0 0 0 1 7 (-64676962398838) true = box27689_11_gram54_right := by decide +kernel

private def box27689_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram54_left.bind (run row27689Orientation.signs 28 0xb072b76276b1b781b281b261b176617576216175827321737621327061a575a3b193b083a173817321738073a65391436352537143717031))).map Grid.toRows)
private def box27689_11_gram55_run0 : Option (Grid 12) := box27689_11_gram55_run0Rows.map Grid.ofRows
private theorem box27689_11_gram55_run0_eq : (box27689_11_gram54_left.bind (run row27689Orientation.signs 28 0xb072b76276b1b781b281b261b176617576216175827321737621327061a575a3b193b083a173817321738073a65391436352537143717031)) = box27689_11_gram55_run0 := by decide +kernel

private theorem box27689_11_gram55_run : box27689_11_gram54_left.bind (run row27689Orientation.signs 28 0xb072b76276b1b781b281b261b176617576216175827321737621327061a575a3b193b083a173817321738073a65391436352537143717031) = box27689_11_gram55_run0 :=
  box27689_11_gram55_run0_eq

def box27689_11_gram55 : Tree 12 := .close 28 0xb072b76276b1b781b281b261b176617576216175827321737621327061a575a3b193b083a173817321738073a65391436352537143717031
private theorem box27689_11_gram55_checked : box27689_11_gram55.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram54_left = true :=
  Tree.checkToFrom_close_eq box27689_11_gram55_run (by decide +kernel)

private def box27689_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram54_right.bind (run row27689Orientation.signs 27 0xb072b76276b1b781b281b261b176617576216175827321737632327061a575a3b193b083a17381738073914363526371537143717031))).map Grid.toRows)
private def box27689_11_gram56_run0 : Option (Grid 12) := box27689_11_gram56_run0Rows.map Grid.ofRows
private theorem box27689_11_gram56_run0_eq : (box27689_11_gram54_right.bind (run row27689Orientation.signs 27 0xb072b76276b1b781b281b261b176617576216175827321737632327061a575a3b193b083a17381738073914363526371537143717031)) = box27689_11_gram56_run0 := by decide +kernel

private theorem box27689_11_gram56_run : box27689_11_gram54_right.bind (run row27689Orientation.signs 27 0xb072b76276b1b781b281b261b176617576216175827321737632327061a575a3b193b083a17381738073914363526371537143717031) = box27689_11_gram56_run0 :=
  box27689_11_gram56_run0_eq

def box27689_11_gram56 : Tree 12 := .close 27 0xb072b76276b1b781b281b261b176617576216175827321737632327061a575a3b193b083a17381738073914363526371537143717031
private theorem box27689_11_gram56_checked : box27689_11_gram56.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram54_right = true :=
  Tree.checkToFrom_close_eq box27689_11_gram56_run (by decide +kernel)

def box27689_11_gram54 : Tree 12 := .split 8 0x527375a3537175a363723270a3877031 1 7 (-64676962398838) box27689_11_gram55 box27689_11_gram56
private theorem box27689_11_gram54_checked : box27689_11_gram54.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram50_right = true :=
  Tree.checkToFrom_split_eq box27689_11_gram54_run box27689_11_gram54_left_eq box27689_11_gram54_right_eq box27689_11_gram55_checked box27689_11_gram56_checked

def box27689_11_gram50 : Tree 12 := .split 0 0x0 3 7 (63111031128814) box27689_11_gram51 box27689_11_gram54
private theorem box27689_11_gram50_checked : box27689_11_gram50.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram49_left = true :=
  Tree.checkToFrom_split_eq box27689_11_gram50_run box27689_11_gram50_left_eq box27689_11_gram50_right_eq box27689_11_gram51_checked box27689_11_gram54_checked

private def box27689_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram49_right.bind (run row27689Orientation.signs 1 0x75a3))).map Grid.toRows)
private def box27689_11_gram57_run0 : Option (Grid 12) := box27689_11_gram57_run0Rows.map Grid.ofRows
private theorem box27689_11_gram57_run0_eq : (box27689_11_gram49_right.bind (run row27689Orientation.signs 1 0x75a3)) = box27689_11_gram57_run0 := by decide +kernel

private theorem box27689_11_gram57_run : box27689_11_gram49_right.bind (run row27689Orientation.signs 1 0x75a3) = box27689_11_gram57_run0 :=
  box27689_11_gram57_run0_eq

private def box27689_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram57_run0 0 0 3 7 (63111031128814) false).map Grid.toRows)
private def box27689_11_gram57_left : Option (Grid 12) := box27689_11_gram57_leftRows.map Grid.ofRows
private theorem box27689_11_gram57_left_eq : splitChild? row27689Orientation.signs box27689_11_gram57_run0 0 0 3 7 (63111031128814) false = box27689_11_gram57_left := by decide +kernel

private def box27689_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram57_run0 0 0 3 7 (63111031128814) true).map Grid.toRows)
private def box27689_11_gram57_right : Option (Grid 12) := box27689_11_gram57_rightRows.map Grid.ofRows
private theorem box27689_11_gram57_right_eq : splitChild? row27689Orientation.signs box27689_11_gram57_run0 0 0 3 7 (63111031128814) true = box27689_11_gram57_right := by decide +kernel

private def box27689_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram57_left.bind (run row27689Orientation.signs 32 0x7152753221b752b6b265b174b573b273b372b56232a0b49052b6b265b273a2735273b072b56232a052b6b26575a3b083b573b273a273527321738073b56253717051503132a052b6b26575a3b573b273a2735273537132a052b675a3b573b273a273a0735073537140313270b387a38775a3537143717031))).map Grid.toRows)
private def box27689_11_gram58_run0 : Option (Grid 12) := box27689_11_gram58_run0Rows.map Grid.ofRows
private theorem box27689_11_gram58_run0_eq : (box27689_11_gram57_left.bind (run row27689Orientation.signs 32 0x7152753221b752b6b265b174b573b273b372b56232a0b49052b6b265b273a2735273b072b56232a052b6b26575a3b083b573b273a273527321738073b56253717051503132a052b6b26575a3b573b273a2735273537132a052b675a3b573b273a273a0735073537140313270b387a38775a3537143717031)) = box27689_11_gram58_run0 := by decide +kernel

private def box27689_11_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram58_run0.bind (run row27689Orientation.signs 28 0x7152753221b752b6b265b174b573b273b372b56232a0b49052b6b265b273a2735273b072b56232a052b6b26575a3b083b573b273a2735273))).map Grid.toRows)
private def box27689_11_gram58_run32 : Option (Grid 12) := box27689_11_gram58_run32Rows.map Grid.ofRows
private theorem box27689_11_gram58_run32_eq : (box27689_11_gram58_run0.bind (run row27689Orientation.signs 28 0x7152753221b752b6b265b174b573b273b372b56232a0b49052b6b265b273a2735273b072b56232a052b6b26575a3b083b573b273a2735273)) = box27689_11_gram58_run32 := by decide +kernel

private theorem box27689_11_gram58_run : box27689_11_gram57_left.bind (run row27689Orientation.signs 60 0x7152753221b752b6b265b174b573b273b372b56232a0b49052b6b265b273a2735273b072b56232a052b6b26575a3b083b573b273a273527321738073b56253717051503132a052b6b26575a3b573b273a2735273537132a052b675a3b573b273a273a0735073537140313270b387a38775a3537143717031) = box27689_11_gram58_run32 :=
  run_from_eq row27689Orientation.signs 32 28 0x7152753221b752b6b265b174b573b273b372b56232a0b49052b6b265b273a2735273b072b56232a052b6b26575a3b083b573b273a273527321738073b56253717051503132a052b6b26575a3b573b273a2735273537132a052b675a3b573b273a273a0735073537140313270b387a38775a3537143717031 box27689_11_gram58_run0_eq (box27689_11_gram58_run32_eq)

def box27689_11_gram58 : Tree 12 := .close 60 0x7152753221b752b6b265b174b573b273b372b56232a0b49052b6b265b273a2735273b072b56232a052b6b26575a3b083b573b273a273527321738073b56253717051503132a052b6b26575a3b573b273a2735273537132a052b675a3b573b273a273a0735073537140313270b387a38775a3537143717031
private theorem box27689_11_gram58_checked : box27689_11_gram58.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram57_left = true :=
  Tree.checkToFrom_close_eq box27689_11_gram58_run (by decide +kernel)

private def box27689_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram57_right.bind (run row27689Orientation.signs 32 0xb072b76276b1b781b281b2618261b1766175b184b083763286b176b1b781b341b49063b8b17663756175b083b072763286b176b1b371b261862163b9b17663756175763276b19671762132a063b96375b1756175a273827396717621617597b475a35371762132a0b4909740617575a3b083a2732173807376b253717051503132a0b2a861a5b08475a3a273827380735073a6536352537132a084a775a352a3ba73a2735273b173a0736372a47140313270b387a387a18781739143537143717031))).map Grid.toRows)
private def box27689_11_gram59_run0 : Option (Grid 12) := box27689_11_gram59_run0Rows.map Grid.ofRows
private theorem box27689_11_gram59_run0_eq : (box27689_11_gram57_right.bind (run row27689Orientation.signs 32 0xb072b76276b1b781b281b2618261b1766175b184b083763286b176b1b781b341b49063b8b17663756175b083b072763286b176b1b371b261862163b9b17663756175763276b19671762132a063b96375b1756175a273827396717621617597b475a35371762132a0b4909740617575a3b083a2732173807376b253717051503132a0b2a861a5b08475a3a273827380735073a6536352537132a084a775a352a3ba73a2735273b173a0736372a47140313270b387a387a18781739143537143717031)) = box27689_11_gram59_run0 := by decide +kernel

private def box27689_11_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram59_run0.bind (run row27689Orientation.signs 32 0xb072b76276b1b781b281b2618261b1766175b184b083763286b176b1b781b341b49063b8b17663756175b083b072763286b176b1b371b261862163b9b17663756175763276b19671762132a063b96375b1756175a273827396717621617597b475a35371762132a0b4909740617575a3b083a2732173807376b253717051503132a0))).map Grid.toRows)
private def box27689_11_gram59_run32 : Option (Grid 12) := box27689_11_gram59_run32Rows.map Grid.ofRows
private theorem box27689_11_gram59_run32_eq : (box27689_11_gram59_run0.bind (run row27689Orientation.signs 32 0xb072b76276b1b781b281b2618261b1766175b184b083763286b176b1b781b341b49063b8b17663756175b083b072763286b176b1b371b261862163b9b17663756175763276b19671762132a063b96375b1756175a273827396717621617597b475a35371762132a0b4909740617575a3b083a2732173807376b253717051503132a0)) = box27689_11_gram59_run32 := by decide +kernel

private def box27689_11_gram59_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram59_run32.bind (run row27689Orientation.signs 32 0xb072b76276b1b781b281b2618261b1766175b184b083763286b176b1b781b341b49063b8b17663756175b083b072763286b176b1b371b261862163b9b17663756175))).map Grid.toRows)
private def box27689_11_gram59_run64 : Option (Grid 12) := box27689_11_gram59_run64Rows.map Grid.ofRows
private theorem box27689_11_gram59_run64_eq : (box27689_11_gram59_run32.bind (run row27689Orientation.signs 32 0xb072b76276b1b781b281b2618261b1766175b184b083763286b176b1b781b341b49063b8b17663756175b083b072763286b176b1b371b261862163b9b17663756175)) = box27689_11_gram59_run64 := by decide +kernel

private def box27689_11_gram59_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram59_run64.bind (run row27689Orientation.signs 1 0xb072))).map Grid.toRows)
private def box27689_11_gram59_run96 : Option (Grid 12) := box27689_11_gram59_run96Rows.map Grid.ofRows
private theorem box27689_11_gram59_run96_eq : (box27689_11_gram59_run64.bind (run row27689Orientation.signs 1 0xb072)) = box27689_11_gram59_run96 := by decide +kernel

private theorem box27689_11_gram59_run : box27689_11_gram57_right.bind (run row27689Orientation.signs 97 0xb072b76276b1b781b281b2618261b1766175b184b083763286b176b1b781b341b49063b8b17663756175b083b072763286b176b1b371b261862163b9b17663756175763276b19671762132a063b96375b1756175a273827396717621617597b475a35371762132a0b4909740617575a3b083a2732173807376b253717051503132a0b2a861a5b08475a3a273827380735073a6536352537132a084a775a352a3ba73a2735273b173a0736372a47140313270b387a387a18781739143537143717031) = box27689_11_gram59_run96 :=
  run_from_eq row27689Orientation.signs 32 65 0xb072b76276b1b781b281b2618261b1766175b184b083763286b176b1b781b341b49063b8b17663756175b083b072763286b176b1b371b261862163b9b17663756175763276b19671762132a063b96375b1756175a273827396717621617597b475a35371762132a0b4909740617575a3b083a2732173807376b253717051503132a0b2a861a5b08475a3a273827380735073a6536352537132a084a775a352a3ba73a2735273b173a0736372a47140313270b387a387a18781739143537143717031 box27689_11_gram59_run0_eq (run_from_eq row27689Orientation.signs 32 33 0xb072b76276b1b781b281b2618261b1766175b184b083763286b176b1b781b341b49063b8b17663756175b083b072763286b176b1b371b261862163b9b17663756175763276b19671762132a063b96375b1756175a273827396717621617597b475a35371762132a0b4909740617575a3b083a2732173807376b253717051503132a0 box27689_11_gram59_run32_eq (run_from_eq row27689Orientation.signs 32 1 0xb072b76276b1b781b281b2618261b1766175b184b083763286b176b1b781b341b49063b8b17663756175b083b072763286b176b1b371b261862163b9b17663756175 box27689_11_gram59_run64_eq (box27689_11_gram59_run96_eq)))

def box27689_11_gram59 : Tree 12 := .close 97 0xb072b76276b1b781b281b2618261b1766175b184b083763286b176b1b781b341b49063b8b17663756175b083b072763286b176b1b371b261862163b9b17663756175763276b19671762132a063b96375b1756175a273827396717621617597b475a35371762132a0b4909740617575a3b083a2732173807376b253717051503132a0b2a861a5b08475a3a273827380735073a6536352537132a084a775a352a3ba73a2735273b173a0736372a47140313270b387a387a18781739143537143717031
private theorem box27689_11_gram59_checked : box27689_11_gram59.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram57_right = true :=
  Tree.checkToFrom_close_eq box27689_11_gram59_run (by decide +kernel)

def box27689_11_gram57 : Tree 12 := .split 1 0x75a3 3 7 (63111031128814) box27689_11_gram58 box27689_11_gram59
private theorem box27689_11_gram57_checked : box27689_11_gram57.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram49_right = true :=
  Tree.checkToFrom_split_eq box27689_11_gram57_run box27689_11_gram57_left_eq box27689_11_gram57_right_eq box27689_11_gram58_checked box27689_11_gram59_checked

def box27689_11_gram49 : Tree 12 := .split 2 0x43a7a387 1 7 (-59079677828304) box27689_11_gram50 box27689_11_gram57
private theorem box27689_11_gram49_checked : box27689_11_gram49.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram41_right = true :=
  Tree.checkToFrom_split_eq box27689_11_gram49_run box27689_11_gram49_left_eq box27689_11_gram49_right_eq box27689_11_gram50_checked box27689_11_gram57_checked

def box27689_11_gram41 : Tree 12 := .split 4 0xa471a187a0877031 3 7 (51948717060130) box27689_11_gram42 box27689_11_gram49
private theorem box27689_11_gram41_checked : box27689_11_gram41.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram40_left = true :=
  Tree.checkToFrom_split_eq box27689_11_gram41_run box27689_11_gram41_left_eq box27689_11_gram41_right_eq box27689_11_gram42_checked box27689_11_gram49_checked

private def box27689_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram40_right.bind (run row27689Orientation.signs 5 0x2130a0313270a1877031))).map Grid.toRows)
private def box27689_11_gram60_run0 : Option (Grid 12) := box27689_11_gram60_run0Rows.map Grid.ofRows
private theorem box27689_11_gram60_run0_eq : (box27689_11_gram40_right.bind (run row27689Orientation.signs 5 0x2130a0313270a1877031)) = box27689_11_gram60_run0 := by decide +kernel

private theorem box27689_11_gram60_run : box27689_11_gram40_right.bind (run row27689Orientation.signs 5 0x2130a0313270a1877031) = box27689_11_gram60_run0 :=
  box27689_11_gram60_run0_eq

private def box27689_11_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram60_run0 0 0 3 7 (51948717060130) false).map Grid.toRows)
private def box27689_11_gram60_left : Option (Grid 12) := box27689_11_gram60_leftRows.map Grid.ofRows
private theorem box27689_11_gram60_left_eq : splitChild? row27689Orientation.signs box27689_11_gram60_run0 0 0 3 7 (51948717060130) false = box27689_11_gram60_left := by decide +kernel

private def box27689_11_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram60_run0 0 0 3 7 (51948717060130) true).map Grid.toRows)
private def box27689_11_gram60_right : Option (Grid 12) := box27689_11_gram60_rightRows.map Grid.ofRows
private theorem box27689_11_gram60_right_eq : splitChild? row27689Orientation.signs box27689_11_gram60_run0 0 0 3 7 (51948717060130) true = box27689_11_gram60_right := by decide +kernel

private def box27689_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram60_left.bind (run row27689Orientation.signs 32 0x87a5753275818571537175a885a781a752b671a5a17575a3b2735273b5627532b57185715371321052b6b26575a3b27352732173b5627532b57153712130321052b6b26575a3b27352732173b5627532b57153712130321052b6b265b273527321737532b5712130321052b675a3b27352732173b571537121303210b17575a3217353712130321075a3b173217321303210b38721733270))).map Grid.toRows)
private def box27689_11_gram61_run0 : Option (Grid 12) := box27689_11_gram61_run0Rows.map Grid.ofRows
private theorem box27689_11_gram61_run0_eq : (box27689_11_gram60_left.bind (run row27689Orientation.signs 32 0x87a5753275818571537175a885a781a752b671a5a17575a3b2735273b5627532b57185715371321052b6b26575a3b27352732173b5627532b57153712130321052b6b26575a3b27352732173b5627532b57153712130321052b6b265b273527321737532b5712130321052b675a3b27352732173b571537121303210b17575a3217353712130321075a3b173217321303210b38721733270)) = box27689_11_gram61_run0 := by decide +kernel

private def box27689_11_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram61_run0.bind (run row27689Orientation.signs 32 0x87a5753275818571537175a885a781a752b671a5a17575a3b2735273b5627532b57185715371321052b6b26575a3b27352732173b5627532b57153712130321052b6b26575a3b27352732173b5627532b571537121303210))).map Grid.toRows)
private def box27689_11_gram61_run32 : Option (Grid 12) := box27689_11_gram61_run32Rows.map Grid.ofRows
private theorem box27689_11_gram61_run32_eq : (box27689_11_gram61_run0.bind (run row27689Orientation.signs 32 0x87a5753275818571537175a885a781a752b671a5a17575a3b2735273b5627532b57185715371321052b6b26575a3b27352732173b5627532b57153712130321052b6b26575a3b27352732173b5627532b571537121303210)) = box27689_11_gram61_run32 := by decide +kernel

private def box27689_11_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram61_run32.bind (run row27689Orientation.signs 12 0x87a5753275818571537175a885a781a752b671a5a17575a3))).map Grid.toRows)
private def box27689_11_gram61_run64 : Option (Grid 12) := box27689_11_gram61_run64Rows.map Grid.ofRows
private theorem box27689_11_gram61_run64_eq : (box27689_11_gram61_run32.bind (run row27689Orientation.signs 12 0x87a5753275818571537175a885a781a752b671a5a17575a3)) = box27689_11_gram61_run64 := by decide +kernel

private theorem box27689_11_gram61_run : box27689_11_gram60_left.bind (run row27689Orientation.signs 76 0x87a5753275818571537175a885a781a752b671a5a17575a3b2735273b5627532b57185715371321052b6b26575a3b27352732173b5627532b57153712130321052b6b26575a3b27352732173b5627532b57153712130321052b6b265b273527321737532b5712130321052b675a3b27352732173b571537121303210b17575a3217353712130321075a3b173217321303210b38721733270) = box27689_11_gram61_run64 :=
  run_from_eq row27689Orientation.signs 32 44 0x87a5753275818571537175a885a781a752b671a5a17575a3b2735273b5627532b57185715371321052b6b26575a3b27352732173b5627532b57153712130321052b6b26575a3b27352732173b5627532b57153712130321052b6b265b273527321737532b5712130321052b675a3b27352732173b571537121303210b17575a3217353712130321075a3b173217321303210b38721733270 box27689_11_gram61_run0_eq (run_from_eq row27689Orientation.signs 32 12 0x87a5753275818571537175a885a781a752b671a5a17575a3b2735273b5627532b57185715371321052b6b26575a3b27352732173b5627532b57153712130321052b6b26575a3b27352732173b5627532b571537121303210 box27689_11_gram61_run32_eq (box27689_11_gram61_run64_eq))

def box27689_11_gram61 : Tree 12 := .close 76 0x87a5753275818571537175a885a781a752b671a5a17575a3b2735273b5627532b57185715371321052b6b26575a3b27352732173b5627532b57153712130321052b6b26575a3b27352732173b5627532b57153712130321052b6b265b273527321737532b5712130321052b675a3b27352732173b571537121303210b17575a3217353712130321075a3b173217321303210b38721733270
private theorem box27689_11_gram61_checked : box27689_11_gram61.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram60_left = true :=
  Tree.checkToFrom_close_eq box27689_11_gram61_run (by decide +kernel)

private def box27689_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram60_right.bind (run row27689Orientation.signs 6 0x213075a321733270a3877031))).map Grid.toRows)
private def box27689_11_gram62_run0 : Option (Grid 12) := box27689_11_gram62_run0Rows.map Grid.ofRows
private theorem box27689_11_gram62_run0_eq : (box27689_11_gram60_right.bind (run row27689Orientation.signs 6 0x213075a321733270a3877031)) = box27689_11_gram62_run0 := by decide +kernel

private theorem box27689_11_gram62_run : box27689_11_gram60_right.bind (run row27689Orientation.signs 6 0x213075a321733270a3877031) = box27689_11_gram62_run0 :=
  box27689_11_gram62_run0_eq

private def box27689_11_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram62_run0 0 0 1 7 (-36690539546167) false).map Grid.toRows)
private def box27689_11_gram62_left : Option (Grid 12) := box27689_11_gram62_leftRows.map Grid.ofRows
private theorem box27689_11_gram62_left_eq : splitChild? row27689Orientation.signs box27689_11_gram62_run0 0 0 1 7 (-36690539546167) false = box27689_11_gram62_left := by decide +kernel

private def box27689_11_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram62_run0 0 0 1 7 (-36690539546167) true).map Grid.toRows)
private def box27689_11_gram62_right : Option (Grid 12) := box27689_11_gram62_rightRows.map Grid.ofRows
private theorem box27689_11_gram62_right_eq : splitChild? row27689Orientation.signs box27689_11_gram62_run0 0 0 1 7 (-36690539546167) true = box27689_11_gram62_right := by decide +kernel

private def box27689_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram62_left.bind (run row27689Orientation.signs 3 0x75a353717031))).map Grid.toRows)
private def box27689_11_gram63_run0 : Option (Grid 12) := box27689_11_gram63_run0Rows.map Grid.ofRows
private theorem box27689_11_gram63_run0_eq : (box27689_11_gram62_left.bind (run row27689Orientation.signs 3 0x75a353717031)) = box27689_11_gram63_run0 := by decide +kernel

private theorem box27689_11_gram63_run : box27689_11_gram62_left.bind (run row27689Orientation.signs 3 0x75a353717031) = box27689_11_gram63_run0 :=
  box27689_11_gram63_run0_eq

private def box27689_11_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram63_run0 0 0 3 7 (63111031128814) false).map Grid.toRows)
private def box27689_11_gram63_left : Option (Grid 12) := box27689_11_gram63_leftRows.map Grid.ofRows
private theorem box27689_11_gram63_left_eq : splitChild? row27689Orientation.signs box27689_11_gram63_run0 0 0 3 7 (63111031128814) false = box27689_11_gram63_left := by decide +kernel

private def box27689_11_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram63_run0 0 0 3 7 (63111031128814) true).map Grid.toRows)
private def box27689_11_gram63_right : Option (Grid 12) := box27689_11_gram63_rightRows.map Grid.ofRows
private theorem box27689_11_gram63_right_eq : splitChild? row27689Orientation.signs box27689_11_gram63_run0 0 0 3 7 (63111031128814) true = box27689_11_gram63_right := by decide +kernel

private def box27689_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram63_left.bind (run row27689Orientation.signs 26 0x715353a2a352735271527532537132a052b675a352a3b573b273a2732173a073537132a0b387a38775a3a273a073537170313270))).map Grid.toRows)
private def box27689_11_gram64_run0 : Option (Grid 12) := box27689_11_gram64_run0Rows.map Grid.ofRows
private theorem box27689_11_gram64_run0_eq : (box27689_11_gram63_left.bind (run row27689Orientation.signs 26 0x715353a2a352735271527532537132a052b675a352a3b573b273a2732173a073537132a0b387a38775a3a273a073537170313270)) = box27689_11_gram64_run0 := by decide +kernel

private theorem box27689_11_gram64_run : box27689_11_gram63_left.bind (run row27689Orientation.signs 26 0x715353a2a352735271527532537132a052b675a352a3b573b273a2732173a073537132a0b387a38775a3a273a073537170313270) = box27689_11_gram64_run0 :=
  box27689_11_gram64_run0_eq

def box27689_11_gram64 : Tree 12 := .close 26 0x715353a2a352735271527532537132a052b675a352a3b573b273a2732173a073537132a0b387a38775a3a273a073537170313270
private theorem box27689_11_gram64_checked : box27689_11_gram64.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram63_left = true :=
  Tree.checkToFrom_close_eq box27689_11_gram64_run (by decide +kernel)

private def box27689_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram63_right.bind (run row27689Orientation.signs 32 0xa15252b6b573b273a27352732173b562537132a0b2a852b6b375b26575a352a3ba73b273a27382735273a073b571537132a0b387a387a187b17575a3a273b1738173a073537170313270))).map Grid.toRows)
private def box27689_11_gram65_run0 : Option (Grid 12) := box27689_11_gram65_run0Rows.map Grid.ofRows
private theorem box27689_11_gram65_run0_eq : (box27689_11_gram63_right.bind (run row27689Orientation.signs 32 0xa15252b6b573b273a27352732173b562537132a0b2a852b6b375b26575a352a3ba73b273a27382735273a073b571537132a0b387a387a187b17575a3a273b1738173a073537170313270)) = box27689_11_gram65_run0 := by decide +kernel

private def box27689_11_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram65_run0.bind (run row27689Orientation.signs 5 0xa15252b6b573b273a273))).map Grid.toRows)
private def box27689_11_gram65_run32 : Option (Grid 12) := box27689_11_gram65_run32Rows.map Grid.ofRows
private theorem box27689_11_gram65_run32_eq : (box27689_11_gram65_run0.bind (run row27689Orientation.signs 5 0xa15252b6b573b273a273)) = box27689_11_gram65_run32 := by decide +kernel

private theorem box27689_11_gram65_run : box27689_11_gram63_right.bind (run row27689Orientation.signs 37 0xa15252b6b573b273a27352732173b562537132a0b2a852b6b375b26575a352a3ba73b273a27382735273a073b571537132a0b387a387a187b17575a3a273b1738173a073537170313270) = box27689_11_gram65_run32 :=
  run_from_eq row27689Orientation.signs 32 5 0xa15252b6b573b273a27352732173b562537132a0b2a852b6b375b26575a352a3ba73b273a27382735273a073b571537132a0b387a387a187b17575a3a273b1738173a073537170313270 box27689_11_gram65_run0_eq (box27689_11_gram65_run32_eq)

def box27689_11_gram65 : Tree 12 := .close 37 0xa15252b6b573b273a27352732173b562537132a0b2a852b6b375b26575a352a3ba73b273a27382735273a073b571537132a0b387a387a187b17575a3a273b1738173a073537170313270
private theorem box27689_11_gram65_checked : box27689_11_gram65.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram63_right = true :=
  Tree.checkToFrom_close_eq box27689_11_gram65_run (by decide +kernel)

def box27689_11_gram63 : Tree 12 := .split 3 0x75a353717031 3 7 (63111031128814) box27689_11_gram64 box27689_11_gram65
private theorem box27689_11_gram63_checked : box27689_11_gram63.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram62_left = true :=
  Tree.checkToFrom_split_eq box27689_11_gram63_run box27689_11_gram63_left_eq box27689_11_gram63_right_eq box27689_11_gram64_checked box27689_11_gram65_checked

private def box27689_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram62_right.bind (run row27689Orientation.signs 32 0x52b65273b562b5715371b27121a5b265a2737532321052b6b2732173b5712130321075a352732173b37153712130321075a3b1832173b371537121303210a187b174817475a3b1732173537121303210))).map Grid.toRows)
private def box27689_11_gram66_run0 : Option (Grid 12) := box27689_11_gram66_run0Rows.map Grid.ofRows
private theorem box27689_11_gram66_run0_eq : (box27689_11_gram62_right.bind (run row27689Orientation.signs 32 0x52b65273b562b5715371b27121a5b265a2737532321052b6b2732173b5712130321075a352732173b37153712130321075a3b1832173b371537121303210a187b174817475a3b1732173537121303210)) = box27689_11_gram66_run0 := by decide +kernel

private def box27689_11_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram66_run0.bind (run row27689Orientation.signs 8 0x52b65273b562b5715371b27121a5b265))).map Grid.toRows)
private def box27689_11_gram66_run32 : Option (Grid 12) := box27689_11_gram66_run32Rows.map Grid.ofRows
private theorem box27689_11_gram66_run32_eq : (box27689_11_gram66_run0.bind (run row27689Orientation.signs 8 0x52b65273b562b5715371b27121a5b265)) = box27689_11_gram66_run32 := by decide +kernel

private theorem box27689_11_gram66_run : box27689_11_gram62_right.bind (run row27689Orientation.signs 40 0x52b65273b562b5715371b27121a5b265a2737532321052b6b2732173b5712130321075a352732173b37153712130321075a3b1832173b371537121303210a187b174817475a3b1732173537121303210) = box27689_11_gram66_run32 :=
  run_from_eq row27689Orientation.signs 32 8 0x52b65273b562b5715371b27121a5b265a2737532321052b6b2732173b5712130321075a352732173b37153712130321075a3b1832173b371537121303210a187b174817475a3b1732173537121303210 box27689_11_gram66_run0_eq (box27689_11_gram66_run32_eq)

def box27689_11_gram66 : Tree 12 := .close 40 0x52b65273b562b5715371b27121a5b265a2737532321052b6b2732173b5712130321075a352732173b37153712130321075a3b1832173b371537121303210a187b174817475a3b1732173537121303210
private theorem box27689_11_gram66_checked : box27689_11_gram66.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram62_right = true :=
  Tree.checkToFrom_close_eq box27689_11_gram66_run (by decide +kernel)

def box27689_11_gram62 : Tree 12 := .split 6 0x213075a321733270a3877031 1 7 (-36690539546167) box27689_11_gram63 box27689_11_gram66
private theorem box27689_11_gram62_checked : box27689_11_gram62.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram60_right = true :=
  Tree.checkToFrom_split_eq box27689_11_gram62_run box27689_11_gram62_left_eq box27689_11_gram62_right_eq box27689_11_gram63_checked box27689_11_gram66_checked

def box27689_11_gram60 : Tree 12 := .split 5 0x2130a0313270a1877031 3 7 (51948717060130) box27689_11_gram61 box27689_11_gram62
private theorem box27689_11_gram60_checked : box27689_11_gram60.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram40_right = true :=
  Tree.checkToFrom_split_eq box27689_11_gram60_run box27689_11_gram60_left_eq box27689_11_gram60_right_eq box27689_11_gram61_checked box27689_11_gram62_checked

def box27689_11_gram40 : Tree 12 := .split 4 0xb481b173b193b387 1 7 (-47885108687235) box27689_11_gram41 box27689_11_gram60
theorem box27689_11_gram40_checked : box27689_11_gram40.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram39_left = true :=
  Tree.checkToFrom_split_eq box27689_11_gram40_run box27689_11_gram40_left_eq box27689_11_gram40_right_eq box27689_11_gram41_checked box27689_11_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
