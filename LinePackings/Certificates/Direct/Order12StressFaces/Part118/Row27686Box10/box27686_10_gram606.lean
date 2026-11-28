module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_10_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram605_left.bind (run row27686Orientation.signs 2 0x98308073))).map Grid.toRows)
private def box27686_10_gram606_run0 : Option (Grid 12) := box27686_10_gram606_run0Rows.map Grid.ofRows
private theorem box27686_10_gram606_run0_eq : (box27686_10_gram605_left.bind (run row27686Orientation.signs 2 0x98308073)) = box27686_10_gram606_run0 := by decide +kernel

private theorem box27686_10_gram606_run : box27686_10_gram605_left.bind (run row27686Orientation.signs 2 0x98308073) = box27686_10_gram606_run0 :=
  box27686_10_gram606_run0_eq

private def box27686_10_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram606_run0 0 0 1 7 (-42338082536306) false).map Grid.toRows)
private def box27686_10_gram606_left : Option (Grid 12) := box27686_10_gram606_leftRows.map Grid.ofRows
private theorem box27686_10_gram606_left_eq : splitChild? row27686Orientation.signs box27686_10_gram606_run0 0 0 1 7 (-42338082536306) false = box27686_10_gram606_left := by decide +kernel

private def box27686_10_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram606_run0 0 0 1 7 (-42338082536306) true).map Grid.toRows)
private def box27686_10_gram606_right : Option (Grid 12) := box27686_10_gram606_rightRows.map Grid.ofRows
private theorem box27686_10_gram606_right_eq : splitChild? row27686Orientation.signs box27686_10_gram606_run0 0 0 1 7 (-42338082536306) true = box27686_10_gram606_right := by decide +kernel

private def box27686_10_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram606_left.bind (run row27686Orientation.signs 18 0x8174817387a184907184817484a1a48140818490983084a78493807387a1a47143717031))).map Grid.toRows)
private def box27686_10_gram607_run0 : Option (Grid 12) := box27686_10_gram607_run0Rows.map Grid.ofRows
private theorem box27686_10_gram607_run0_eq : (box27686_10_gram606_left.bind (run row27686Orientation.signs 18 0x8174817387a184907184817484a1a48140818490983084a78493807387a1a47143717031)) = box27686_10_gram607_run0 := by decide +kernel

private theorem box27686_10_gram607_run : box27686_10_gram606_left.bind (run row27686Orientation.signs 18 0x8174817387a184907184817484a1a48140818490983084a78493807387a1a47143717031) = box27686_10_gram607_run0 :=
  box27686_10_gram607_run0_eq

def box27686_10_gram607 : Tree 12 := .close 18 0x8174817387a184907184817484a1a48140818490983084a78493807387a1a47143717031
private theorem box27686_10_gram607_checked : box27686_10_gram607.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram606_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram607_run (by decide +kernel)

private def box27686_10_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram606_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_10_gram608_run0 : Option (Grid 12) := box27686_10_gram608_run0Rows.map Grid.ofRows
private theorem box27686_10_gram608_run0_eq : (box27686_10_gram606_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_10_gram608_run0 := by decide +kernel

private theorem box27686_10_gram608_run : box27686_10_gram606_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_10_gram608_run0 :=
  box27686_10_gram608_run0_eq

private def box27686_10_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram608_run0 0 0 1 10 (42338082536305) false).map Grid.toRows)
private def box27686_10_gram608_left : Option (Grid 12) := box27686_10_gram608_leftRows.map Grid.ofRows
private theorem box27686_10_gram608_left_eq : splitChild? row27686Orientation.signs box27686_10_gram608_run0 0 0 1 10 (42338082536305) false = box27686_10_gram608_left := by decide +kernel

private def box27686_10_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram608_run0 0 0 1 10 (42338082536305) true).map Grid.toRows)
private def box27686_10_gram608_right : Option (Grid 12) := box27686_10_gram608_rightRows.map Grid.ofRows
private theorem box27686_10_gram608_right_eq : splitChild? row27686Orientation.signs box27686_10_gram608_run0 0 0 1 10 (42338082536305) true = box27686_10_gram608_right := by decide +kernel

private def box27686_10_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram608_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_10_gram609_run0 : Option (Grid 12) := box27686_10_gram609_run0Rows.map Grid.ofRows
private theorem box27686_10_gram609_run0_eq : (box27686_10_gram608_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_10_gram609_run0 := by decide +kernel

private theorem box27686_10_gram609_run : box27686_10_gram608_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_10_gram609_run0 :=
  box27686_10_gram609_run0_eq

private def box27686_10_gram609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram609_run0 0 0 3 7 (73581334389453) false).map Grid.toRows)
private def box27686_10_gram609_left : Option (Grid 12) := box27686_10_gram609_leftRows.map Grid.ofRows
private theorem box27686_10_gram609_left_eq : splitChild? row27686Orientation.signs box27686_10_gram609_run0 0 0 3 7 (73581334389453) false = box27686_10_gram609_left := by decide +kernel

private def box27686_10_gram609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram609_run0 0 0 3 7 (73581334389453) true).map Grid.toRows)
private def box27686_10_gram609_right : Option (Grid 12) := box27686_10_gram609_rightRows.map Grid.ofRows
private theorem box27686_10_gram609_right_eq : splitChild? row27686Orientation.signs box27686_10_gram609_run0 0 0 3 7 (73581334389453) true = box27686_10_gram609_right := by decide +kernel

private def box27686_10_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram609_left.bind (run row27686Orientation.signs 30 0x765363724081849098402130321084a780737653637287a1408184904081849098302130321084a7b78381732173807387a121303210817321737031))).map Grid.toRows)
private def box27686_10_gram610_run0 : Option (Grid 12) := box27686_10_gram610_run0Rows.map Grid.ofRows
private theorem box27686_10_gram610_run0_eq : (box27686_10_gram609_left.bind (run row27686Orientation.signs 30 0x765363724081849098402130321084a780737653637287a1408184904081849098302130321084a7b78381732173807387a121303210817321737031)) = box27686_10_gram610_run0 := by decide +kernel

private theorem box27686_10_gram610_run : box27686_10_gram609_left.bind (run row27686Orientation.signs 30 0x765363724081849098402130321084a780737653637287a1408184904081849098302130321084a7b78381732173807387a121303210817321737031) = box27686_10_gram610_run0 :=
  box27686_10_gram610_run0_eq

private def box27686_10_gram610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram610_run0 0 0 1 7 (-30660818386996) false).map Grid.toRows)
private def box27686_10_gram610_left : Option (Grid 12) := box27686_10_gram610_leftRows.map Grid.ofRows
private theorem box27686_10_gram610_left_eq : splitChild? row27686Orientation.signs box27686_10_gram610_run0 0 0 1 7 (-30660818386996) false = box27686_10_gram610_left := by decide +kernel

private def box27686_10_gram610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram610_run0 0 0 1 7 (-30660818386996) true).map Grid.toRows)
private def box27686_10_gram610_right : Option (Grid 12) := box27686_10_gram610_rightRows.map Grid.ofRows
private theorem box27686_10_gram610_right_eq : splitChild? row27686Orientation.signs box27686_10_gram610_run0 0 0 1 7 (-30660818386996) true = box27686_10_gram610_right := by decide +kernel

private def box27686_10_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram610_left.bind (run row27686Orientation.signs 14 0xa87187418490981071849174817497838173807387a184a1a4717031))).map Grid.toRows)
private def box27686_10_gram611_run0 : Option (Grid 12) := box27686_10_gram611_run0Rows.map Grid.ofRows
private theorem box27686_10_gram611_run0_eq : (box27686_10_gram610_left.bind (run row27686Orientation.signs 14 0xa87187418490981071849174817497838173807387a184a1a4717031)) = box27686_10_gram611_run0 := by decide +kernel

private theorem box27686_10_gram611_run : box27686_10_gram610_left.bind (run row27686Orientation.signs 14 0xa87187418490981071849174817497838173807387a184a1a4717031) = box27686_10_gram611_run0 :=
  box27686_10_gram611_run0_eq

def box27686_10_gram611 : Tree 12 := .close 14 0xa87187418490981071849174817497838173807387a184a1a4717031
private theorem box27686_10_gram611_checked : box27686_10_gram611.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram610_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram611_run (by decide +kernel)

private def box27686_10_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram610_right.bind (run row27686Orientation.signs 32 0x82b6b2768673827363727632b7816387b183763287a16371864063203210b3a8618764a5b184817321738073a6537653607287a175a184a1a4715471a3715371407175417031))).map Grid.toRows)
private def box27686_10_gram612_run0 : Option (Grid 12) := box27686_10_gram612_run0Rows.map Grid.ofRows
private theorem box27686_10_gram612_run0_eq : (box27686_10_gram610_right.bind (run row27686Orientation.signs 32 0x82b6b2768673827363727632b7816387b183763287a16371864063203210b3a8618764a5b184817321738073a6537653607287a175a184a1a4715471a3715371407175417031)) = box27686_10_gram612_run0 := by decide +kernel

private def box27686_10_gram612_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram612_run0.bind (run row27686Orientation.signs 3 0x82b6b2768673))).map Grid.toRows)
private def box27686_10_gram612_run32 : Option (Grid 12) := box27686_10_gram612_run32Rows.map Grid.ofRows
private theorem box27686_10_gram612_run32_eq : (box27686_10_gram612_run0.bind (run row27686Orientation.signs 3 0x82b6b2768673)) = box27686_10_gram612_run32 := by decide +kernel

private theorem box27686_10_gram612_run : box27686_10_gram610_right.bind (run row27686Orientation.signs 35 0x82b6b2768673827363727632b7816387b183763287a16371864063203210b3a8618764a5b184817321738073a6537653607287a175a184a1a4715471a3715371407175417031) = box27686_10_gram612_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x82b6b2768673827363727632b7816387b183763287a16371864063203210b3a8618764a5b184817321738073a6537653607287a175a184a1a4715471a3715371407175417031 box27686_10_gram612_run0_eq (box27686_10_gram612_run32_eq)

def box27686_10_gram612 : Tree 12 := .close 35 0x82b6b2768673827363727632b7816387b183763287a16371864063203210b3a8618764a5b184817321738073a6537653607287a175a184a1a4715471a3715371407175417031
private theorem box27686_10_gram612_checked : box27686_10_gram612.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram610_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram612_run (by decide +kernel)

def box27686_10_gram610 : Tree 12 := .split 30 0x765363724081849098402130321084a780737653637287a1408184904081849098302130321084a7b78381732173807387a121303210817321737031 1 7 (-30660818386996) box27686_10_gram611 box27686_10_gram612
private theorem box27686_10_gram610_checked : box27686_10_gram610.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram609_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram610_run box27686_10_gram610_left_eq box27686_10_gram610_right_eq box27686_10_gram611_checked box27686_10_gram612_checked

private def box27686_10_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram609_right.bind (run row27686Orientation.signs 12 0x849098302130321084a781738073637287a1217376536372))).map Grid.toRows)
private def box27686_10_gram613_run0 : Option (Grid 12) := box27686_10_gram613_run0Rows.map Grid.ofRows
private theorem box27686_10_gram613_run0_eq : (box27686_10_gram609_right.bind (run row27686Orientation.signs 12 0x849098302130321084a781738073637287a1217376536372)) = box27686_10_gram613_run0 := by decide +kernel

private theorem box27686_10_gram613_run : box27686_10_gram609_right.bind (run row27686Orientation.signs 12 0x849098302130321084a781738073637287a1217376536372) = box27686_10_gram613_run0 :=
  box27686_10_gram613_run0_eq

private def box27686_10_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram613_run0 0 0 1 7 (-30660818386996) false).map Grid.toRows)
private def box27686_10_gram613_left : Option (Grid 12) := box27686_10_gram613_leftRows.map Grid.ofRows
private theorem box27686_10_gram613_left_eq : splitChild? row27686Orientation.signs box27686_10_gram613_run0 0 0 1 7 (-30660818386996) false = box27686_10_gram613_left := by decide +kernel

private def box27686_10_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram613_run0 0 0 1 7 (-30660818386996) true).map Grid.toRows)
private def box27686_10_gram613_right : Option (Grid 12) := box27686_10_gram613_rightRows.map Grid.ofRows
private theorem box27686_10_gram613_right_eq : splitChild? row27686Orientation.signs box27686_10_gram613_run0 0 0 1 7 (-30660818386996) true = box27686_10_gram613_right := by decide +kernel

private def box27686_10_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram613_left.bind (run row27686Orientation.signs 10 0x8174817387a184908174807387a184a1a4717031))).map Grid.toRows)
private def box27686_10_gram614_run0 : Option (Grid 12) := box27686_10_gram614_run0Rows.map Grid.ofRows
private theorem box27686_10_gram614_run0_eq : (box27686_10_gram613_left.bind (run row27686Orientation.signs 10 0x8174817387a184908174807387a184a1a4717031)) = box27686_10_gram614_run0 := by decide +kernel

private theorem box27686_10_gram614_run : box27686_10_gram613_left.bind (run row27686Orientation.signs 10 0x8174817387a184908174807387a184a1a4717031) = box27686_10_gram614_run0 :=
  box27686_10_gram614_run0_eq

def box27686_10_gram614 : Tree 12 := .close 10 0x8174817387a184908174807387a184a1a4717031
private theorem box27686_10_gram614_checked : box27686_10_gram614.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram613_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram614_run (by decide +kernel)

private def box27686_10_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram613_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b25386403210b3a8ba87b586528664a5857382735273a6536372607287a184a1b781408186402130321064a5b184b18381738073a65376536372607287a184a1547153718541849021303210b3a8b783817321738073765387a175a1a4715471a3715371407175417031))).map Grid.toRows)
private def box27686_10_gram615_run0 : Option (Grid 12) := box27686_10_gram615_run0Rows.map Grid.ofRows
private theorem box27686_10_gram615_run0_eq : (box27686_10_gram613_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b25386403210b3a8ba87b586528664a5857382735273a6536372607287a184a1b781408186402130321064a5b184b18381738073a65376536372607287a184a1547153718541849021303210b3a8b783817321738073765387a175a1a4715471a3715371407175417031)) = box27686_10_gram615_run0 := by decide +kernel

private def box27686_10_gram615_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram615_run0.bind (run row27686Orientation.signs 25 0x31203287218782b6b25386403210b3a8ba87b586528664a5857382735273a6536372607287a184a1b7814081864021303210))).map Grid.toRows)
private def box27686_10_gram615_run32 : Option (Grid 12) := box27686_10_gram615_run32Rows.map Grid.ofRows
private theorem box27686_10_gram615_run32_eq : (box27686_10_gram615_run0.bind (run row27686Orientation.signs 25 0x31203287218782b6b25386403210b3a8ba87b586528664a5857382735273a6536372607287a184a1b7814081864021303210)) = box27686_10_gram615_run32 := by decide +kernel

private theorem box27686_10_gram615_run : box27686_10_gram613_right.bind (run row27686Orientation.signs 57 0x31203287218782b6b25386403210b3a8ba87b586528664a5857382735273a6536372607287a184a1b781408186402130321064a5b184b18381738073a65376536372607287a184a1547153718541849021303210b3a8b783817321738073765387a175a1a4715471a3715371407175417031) = box27686_10_gram615_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x31203287218782b6b25386403210b3a8ba87b586528664a5857382735273a6536372607287a184a1b781408186402130321064a5b184b18381738073a65376536372607287a184a1547153718541849021303210b3a8b783817321738073765387a175a1a4715471a3715371407175417031 box27686_10_gram615_run0_eq (box27686_10_gram615_run32_eq)

def box27686_10_gram615 : Tree 12 := .close 57 0x31203287218782b6b25386403210b3a8ba87b586528664a5857382735273a6536372607287a184a1b781408186402130321064a5b184b18381738073a65376536372607287a184a1547153718541849021303210b3a8b783817321738073765387a175a1a4715471a3715371407175417031
private theorem box27686_10_gram615_checked : box27686_10_gram615.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram613_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram615_run (by decide +kernel)

def box27686_10_gram613 : Tree 12 := .split 12 0x849098302130321084a781738073637287a1217376536372 1 7 (-30660818386996) box27686_10_gram614 box27686_10_gram615
private theorem box27686_10_gram613_checked : box27686_10_gram613.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram609_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram613_run box27686_10_gram613_left_eq box27686_10_gram613_right_eq box27686_10_gram614_checked box27686_10_gram615_checked

def box27686_10_gram609 : Tree 12 := .split 2 0x75a1a471 3 7 (73581334389453) box27686_10_gram610 box27686_10_gram613
private theorem box27686_10_gram609_checked : box27686_10_gram609.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram608_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram609_run box27686_10_gram609_left_eq box27686_10_gram609_right_eq box27686_10_gram610_checked box27686_10_gram613_checked

private theorem box27686_10_gram616_run : box27686_10_gram608_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram608_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram608_right

private def box27686_10_gram616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram608_right 0 0 3 7 (73581334389453) false).map Grid.toRows)
private def box27686_10_gram616_left : Option (Grid 12) := box27686_10_gram616_leftRows.map Grid.ofRows
private theorem box27686_10_gram616_left_eq : splitChild? row27686Orientation.signs box27686_10_gram608_right 0 0 3 7 (73581334389453) false = box27686_10_gram616_left := by decide +kernel

private def box27686_10_gram616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram608_right 0 0 3 7 (73581334389453) true).map Grid.toRows)
private def box27686_10_gram616_right : Option (Grid 12) := box27686_10_gram616_rightRows.map Grid.ofRows
private theorem box27686_10_gram616_right_eq : splitChild? row27686Orientation.signs box27686_10_gram608_right 0 0 3 7 (73581334389453) true = box27686_10_gram616_right := by decide +kernel

private def box27686_10_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram616_left.bind (run row27686Orientation.signs 13 0x81732130321097839830213063202173807387a1321021737031))).map Grid.toRows)
private def box27686_10_gram617_run0 : Option (Grid 12) := box27686_10_gram617_run0Rows.map Grid.ofRows
private theorem box27686_10_gram617_run0_eq : (box27686_10_gram616_left.bind (run row27686Orientation.signs 13 0x81732130321097839830213063202173807387a1321021737031)) = box27686_10_gram617_run0 := by decide +kernel

private theorem box27686_10_gram617_run : box27686_10_gram616_left.bind (run row27686Orientation.signs 13 0x81732130321097839830213063202173807387a1321021737031) = box27686_10_gram617_run0 :=
  box27686_10_gram617_run0_eq

private def box27686_10_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram617_run0 0 0 1 7 (-30660818386996) false).map Grid.toRows)
private def box27686_10_gram617_left : Option (Grid 12) := box27686_10_gram617_leftRows.map Grid.ofRows
private theorem box27686_10_gram617_left_eq : splitChild? row27686Orientation.signs box27686_10_gram617_run0 0 0 1 7 (-30660818386996) false = box27686_10_gram617_left := by decide +kernel

private def box27686_10_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram617_run0 0 0 1 7 (-30660818386996) true).map Grid.toRows)
private def box27686_10_gram617_right : Option (Grid 12) := box27686_10_gram617_rightRows.map Grid.ofRows
private theorem box27686_10_gram617_right_eq : splitChild? row27686Orientation.signs box27686_10_gram617_run0 0 0 1 7 (-30660818386996) true = box27686_10_gram617_right := by decide +kernel

private def box27686_10_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram617_left.bind (run row27686Orientation.signs 26 0x81748493817387a187914371974171949174819397839183817387a1987197319180981043a791748173807387a1a471a3717031))).map Grid.toRows)
private def box27686_10_gram618_run0 : Option (Grid 12) := box27686_10_gram618_run0Rows.map Grid.ofRows
private theorem box27686_10_gram618_run0_eq : (box27686_10_gram617_left.bind (run row27686Orientation.signs 26 0x81748493817387a187914371974171949174819397839183817387a1987197319180981043a791748173807387a1a471a3717031)) = box27686_10_gram618_run0 := by decide +kernel

private theorem box27686_10_gram618_run : box27686_10_gram617_left.bind (run row27686Orientation.signs 26 0x81748493817387a187914371974171949174819397839183817387a1987197319180981043a791748173807387a1a471a3717031) = box27686_10_gram618_run0 :=
  box27686_10_gram618_run0_eq

def box27686_10_gram618 : Tree 12 := .close 26 0x81748493817387a187914371974171949174819397839183817387a1987197319180981043a791748173807387a1a471a3717031
private theorem box27686_10_gram618_checked : box27686_10_gram618.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram617_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram618_run (by decide +kernel)

private def box27686_10_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram617_right.bind (run row27686Orientation.signs 32 0x7062765160316387618761757632321063a8a6858673a6536352763285712130321063a886a5a685857352738173a6537653635287a1857121306320321052738173607287a153712130321081732173765375a1a3717031))).map Grid.toRows)
private def box27686_10_gram619_run0 : Option (Grid 12) := box27686_10_gram619_run0Rows.map Grid.ofRows
private theorem box27686_10_gram619_run0_eq : (box27686_10_gram617_right.bind (run row27686Orientation.signs 32 0x7062765160316387618761757632321063a8a6858673a6536352763285712130321063a886a5a685857352738173a6537653635287a1857121306320321052738173607287a153712130321081732173765375a1a3717031)) = box27686_10_gram619_run0 := by decide +kernel

private def box27686_10_gram619_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram619_run0.bind (run row27686Orientation.signs 12 0x7062765160316387618761757632321063a8a6858673a653))).map Grid.toRows)
private def box27686_10_gram619_run32 : Option (Grid 12) := box27686_10_gram619_run32Rows.map Grid.ofRows
private theorem box27686_10_gram619_run32_eq : (box27686_10_gram619_run0.bind (run row27686Orientation.signs 12 0x7062765160316387618761757632321063a8a6858673a653)) = box27686_10_gram619_run32 := by decide +kernel

private theorem box27686_10_gram619_run : box27686_10_gram617_right.bind (run row27686Orientation.signs 44 0x7062765160316387618761757632321063a8a6858673a6536352763285712130321063a886a5a685857352738173a6537653635287a1857121306320321052738173607287a153712130321081732173765375a1a3717031) = box27686_10_gram619_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x7062765160316387618761757632321063a8a6858673a6536352763285712130321063a886a5a685857352738173a6537653635287a1857121306320321052738173607287a153712130321081732173765375a1a3717031 box27686_10_gram619_run0_eq (box27686_10_gram619_run32_eq)

def box27686_10_gram619 : Tree 12 := .close 44 0x7062765160316387618761757632321063a8a6858673a6536352763285712130321063a886a5a685857352738173a6537653635287a1857121306320321052738173607287a153712130321081732173765375a1a3717031
private theorem box27686_10_gram619_checked : box27686_10_gram619.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram617_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram619_run (by decide +kernel)

def box27686_10_gram617 : Tree 12 := .split 13 0x81732130321097839830213063202173807387a1321021737031 1 7 (-30660818386996) box27686_10_gram618 box27686_10_gram619
private theorem box27686_10_gram617_checked : box27686_10_gram617.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram616_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram617_run box27686_10_gram617_left_eq box27686_10_gram617_right_eq box27686_10_gram618_checked box27686_10_gram619_checked

private def box27686_10_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram616_right.bind (run row27686Orientation.signs 5 0x32109783983021738073))).map Grid.toRows)
private def box27686_10_gram620_run0 : Option (Grid 12) := box27686_10_gram620_run0Rows.map Grid.ofRows
private theorem box27686_10_gram620_run0_eq : (box27686_10_gram616_right.bind (run row27686Orientation.signs 5 0x32109783983021738073)) = box27686_10_gram620_run0 := by decide +kernel

private theorem box27686_10_gram620_run : box27686_10_gram616_right.bind (run row27686Orientation.signs 5 0x32109783983021738073) = box27686_10_gram620_run0 :=
  box27686_10_gram620_run0_eq

private def box27686_10_gram620_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram620_run0 0 0 1 7 (-30660818386996) false).map Grid.toRows)
private def box27686_10_gram620_left : Option (Grid 12) := box27686_10_gram620_leftRows.map Grid.ofRows
private theorem box27686_10_gram620_left_eq : splitChild? row27686Orientation.signs box27686_10_gram620_run0 0 0 1 7 (-30660818386996) false = box27686_10_gram620_left := by decide +kernel

private def box27686_10_gram620_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram620_run0 0 0 1 7 (-30660818386996) true).map Grid.toRows)
private def box27686_10_gram620_right : Option (Grid 12) := box27686_10_gram620_rightRows.map Grid.ofRows
private theorem box27686_10_gram620_right_eq : splitChild? row27686Orientation.signs box27686_10_gram620_run0 0 0 1 7 (-30660818386996) true = box27686_10_gram620_right := by decide +kernel

private def box27686_10_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram620_left.bind (run row27686Orientation.signs 24 0x81748493817387a143717194917481939783918387a184a198719731918084a743a791748173807387a1a471a3717031))).map Grid.toRows)
private def box27686_10_gram621_run0 : Option (Grid 12) := box27686_10_gram621_run0Rows.map Grid.ofRows
private theorem box27686_10_gram621_run0_eq : (box27686_10_gram620_left.bind (run row27686Orientation.signs 24 0x81748493817387a143717194917481939783918387a184a198719731918084a743a791748173807387a1a471a3717031)) = box27686_10_gram621_run0 := by decide +kernel

private theorem box27686_10_gram621_run : box27686_10_gram620_left.bind (run row27686Orientation.signs 24 0x81748493817387a143717194917481939783918387a184a198719731918084a743a791748173807387a1a471a3717031) = box27686_10_gram621_run0 :=
  box27686_10_gram621_run0_eq

def box27686_10_gram621 : Tree 12 := .close 24 0x81748493817387a143717194917481939783918387a184a198719731918084a743a791748173807387a1a471a3717031
private theorem box27686_10_gram621_checked : box27686_10_gram621.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram620_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram621_run (by decide +kernel)

private def box27686_10_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram620_right.bind (run row27686Orientation.signs 17 0x321085738173607287a1213032108173765353712130632032102173607275a17031))).map Grid.toRows)
private def box27686_10_gram622_run0 : Option (Grid 12) := box27686_10_gram622_run0Rows.map Grid.ofRows
private theorem box27686_10_gram622_run0_eq : (box27686_10_gram620_right.bind (run row27686Orientation.signs 17 0x321085738173607287a1213032108173765353712130632032102173607275a17031)) = box27686_10_gram622_run0 := by decide +kernel

private theorem box27686_10_gram622_run : box27686_10_gram620_right.bind (run row27686Orientation.signs 17 0x321085738173607287a1213032108173765353712130632032102173607275a17031) = box27686_10_gram622_run0 :=
  box27686_10_gram622_run0_eq

private def box27686_10_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram622_run0 0 0 1 10 (54015346685615) false).map Grid.toRows)
private def box27686_10_gram622_left : Option (Grid 12) := box27686_10_gram622_leftRows.map Grid.ofRows
private theorem box27686_10_gram622_left_eq : splitChild? row27686Orientation.signs box27686_10_gram622_run0 0 0 1 10 (54015346685615) false = box27686_10_gram622_left := by decide +kernel

private def box27686_10_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram622_run0 0 0 1 10 (54015346685615) true).map Grid.toRows)
private def box27686_10_gram622_right : Option (Grid 12) := box27686_10_gram622_rightRows.map Grid.ofRows
private theorem box27686_10_gram622_right_eq : splitChild? row27686Orientation.signs box27686_10_gram622_run0 0 0 1 10 (54015346685615) true = box27686_10_gram622_right := by decide +kernel

private def box27686_10_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram622_left.bind (run row27686Orientation.signs 32 0x218721866175826586738273617352636352763287a163a85286a6858265867352738173a6536352763287a185a16371537161a5a6858573827352738173765387a185a175a1a3716320))).map Grid.toRows)
private def box27686_10_gram623_run0 : Option (Grid 12) := box27686_10_gram623_run0Rows.map Grid.ofRows
private theorem box27686_10_gram623_run0_eq : (box27686_10_gram622_left.bind (run row27686Orientation.signs 32 0x218721866175826586738273617352636352763287a163a85286a6858265867352738173a6536352763287a185a16371537161a5a6858573827352738173765387a185a175a1a3716320)) = box27686_10_gram623_run0 := by decide +kernel

private def box27686_10_gram623_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram623_run0.bind (run row27686Orientation.signs 5 0x21872186617582658673))).map Grid.toRows)
private def box27686_10_gram623_run32 : Option (Grid 12) := box27686_10_gram623_run32Rows.map Grid.ofRows
private theorem box27686_10_gram623_run32_eq : (box27686_10_gram623_run0.bind (run row27686Orientation.signs 5 0x21872186617582658673)) = box27686_10_gram623_run32 := by decide +kernel

private theorem box27686_10_gram623_run : box27686_10_gram622_left.bind (run row27686Orientation.signs 37 0x218721866175826586738273617352636352763287a163a85286a6858265867352738173a6536352763287a185a16371537161a5a6858573827352738173765387a185a175a1a3716320) = box27686_10_gram623_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x218721866175826586738273617352636352763287a163a85286a6858265867352738173a6536352763287a185a16371537161a5a6858573827352738173765387a185a175a1a3716320 box27686_10_gram623_run0_eq (box27686_10_gram623_run32_eq)

def box27686_10_gram623 : Tree 12 := .close 37 0x218721866175826586738273617352636352763287a163a85286a6858265867352738173a6536352763287a185a16371537161a5a6858573827352738173765387a185a175a1a3716320
private theorem box27686_10_gram623_checked : box27686_10_gram623.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram622_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram623_run (by decide +kernel)

private def box27686_10_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram622_right.bind (run row27686Orientation.signs 19 0x817661757653763287a163a886a5a6858573a653635285a1537163205273817387a175a1a371))).map Grid.toRows)
private def box27686_10_gram624_run0 : Option (Grid 12) := box27686_10_gram624_run0Rows.map Grid.ofRows
private theorem box27686_10_gram624_run0_eq : (box27686_10_gram622_right.bind (run row27686Orientation.signs 19 0x817661757653763287a163a886a5a6858573a653635285a1537163205273817387a175a1a371)) = box27686_10_gram624_run0 := by decide +kernel

private theorem box27686_10_gram624_run : box27686_10_gram622_right.bind (run row27686Orientation.signs 19 0x817661757653763287a163a886a5a6858573a653635285a1537163205273817387a175a1a371) = box27686_10_gram624_run0 :=
  box27686_10_gram624_run0_eq

def box27686_10_gram624 : Tree 12 := .close 19 0x817661757653763287a163a886a5a6858573a653635285a1537163205273817387a175a1a371
private theorem box27686_10_gram624_checked : box27686_10_gram624.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram622_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram624_run (by decide +kernel)

def box27686_10_gram622 : Tree 12 := .split 17 0x321085738173607287a1213032108173765353712130632032102173607275a17031 1 10 (54015346685615) box27686_10_gram623 box27686_10_gram624
private theorem box27686_10_gram622_checked : box27686_10_gram622.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram620_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram622_run box27686_10_gram622_left_eq box27686_10_gram622_right_eq box27686_10_gram623_checked box27686_10_gram624_checked

def box27686_10_gram620 : Tree 12 := .split 5 0x32109783983021738073 1 7 (-30660818386996) box27686_10_gram621 box27686_10_gram622
private theorem box27686_10_gram620_checked : box27686_10_gram620.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram616_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram620_run box27686_10_gram620_left_eq box27686_10_gram620_right_eq box27686_10_gram621_checked box27686_10_gram622_checked

def box27686_10_gram616 : Tree 12 := .split 0 0x0 3 7 (73581334389453) box27686_10_gram617 box27686_10_gram620
private theorem box27686_10_gram616_checked : box27686_10_gram616.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram608_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram616_run box27686_10_gram616_left_eq box27686_10_gram616_right_eq box27686_10_gram617_checked box27686_10_gram620_checked

def box27686_10_gram608 : Tree 12 := .split 2 0x32707031 1 10 (42338082536305) box27686_10_gram609 box27686_10_gram616
private theorem box27686_10_gram608_checked : box27686_10_gram608.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram606_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram608_run box27686_10_gram608_left_eq box27686_10_gram608_right_eq box27686_10_gram609_checked box27686_10_gram616_checked

def box27686_10_gram606 : Tree 12 := .split 2 0x98308073 1 7 (-42338082536306) box27686_10_gram607 box27686_10_gram608
theorem box27686_10_gram606_checked : box27686_10_gram606.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram605_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram606_run box27686_10_gram606_left_eq box27686_10_gram606_right_eq box27686_10_gram607_checked box27686_10_gram608_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
