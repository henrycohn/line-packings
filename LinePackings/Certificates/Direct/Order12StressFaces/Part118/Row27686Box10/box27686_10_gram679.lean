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
private def box27686_10_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram678_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_10_gram679_run0 : Option (Grid 12) := box27686_10_gram679_run0Rows.map Grid.ofRows
private theorem box27686_10_gram679_run0_eq : (box27686_10_gram678_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_10_gram679_run0 := by decide +kernel

private theorem box27686_10_gram679_run : box27686_10_gram678_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_10_gram679_run0 :=
  box27686_10_gram679_run0_eq

private def box27686_10_gram679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram679_run0 0 0 1 10 (89047139133544) false).map Grid.toRows)
private def box27686_10_gram679_left : Option (Grid 12) := box27686_10_gram679_leftRows.map Grid.ofRows
private theorem box27686_10_gram679_left_eq : splitChild? row27686Orientation.signs box27686_10_gram679_run0 0 0 1 10 (89047139133544) false = box27686_10_gram679_left := by decide +kernel

private def box27686_10_gram679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram679_run0 0 0 1 10 (89047139133544) true).map Grid.toRows)
private def box27686_10_gram679_right : Option (Grid 12) := box27686_10_gram679_rightRows.map Grid.ofRows
private theorem box27686_10_gram679_right_eq : splitChild? row27686Orientation.signs box27686_10_gram679_run0 0 0 1 10 (89047139133544) true = box27686_10_gram679_right := by decide +kernel

private def box27686_10_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram679_left.bind (run row27686Orientation.signs 32 0x71a8a1848174817387a1a481a47184718741849098407184819384a1a481408184a084909180917497838173807387a1a0814081a0518490983084a781738073507387a175a1a471))).map Grid.toRows)
private def box27686_10_gram680_run0 : Option (Grid 12) := box27686_10_gram680_run0Rows.map Grid.ofRows
private theorem box27686_10_gram680_run0_eq : (box27686_10_gram679_left.bind (run row27686Orientation.signs 32 0x71a8a1848174817387a1a481a47184718741849098407184819384a1a481408184a084909180917497838173807387a1a0814081a0518490983084a781738073507387a175a1a471)) = box27686_10_gram680_run0 := by decide +kernel

private def box27686_10_gram680_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram680_run0.bind (run row27686Orientation.signs 4 0x71a8a18481748173))).map Grid.toRows)
private def box27686_10_gram680_run32 : Option (Grid 12) := box27686_10_gram680_run32Rows.map Grid.ofRows
private theorem box27686_10_gram680_run32_eq : (box27686_10_gram680_run0.bind (run row27686Orientation.signs 4 0x71a8a18481748173)) = box27686_10_gram680_run32 := by decide +kernel

private theorem box27686_10_gram680_run : box27686_10_gram679_left.bind (run row27686Orientation.signs 36 0x71a8a1848174817387a1a481a47184718741849098407184819384a1a481408184a084909180917497838173807387a1a0814081a0518490983084a781738073507387a175a1a471) = box27686_10_gram680_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x71a8a1848174817387a1a481a47184718741849098407184819384a1a481408184a084909180917497838173807387a1a0814081a0518490983084a781738073507387a175a1a471 box27686_10_gram680_run0_eq (box27686_10_gram680_run32_eq)

def box27686_10_gram680 : Tree 12 := .close 36 0x71a8a1848174817387a1a481a47184718741849098407184819384a1a481408184a084909180917497838173807387a1a0814081a0518490983084a781738073507387a175a1a471
private theorem box27686_10_gram680_checked : box27686_10_gram680.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram679_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram680_run (by decide +kernel)

private def box27686_10_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram679_right.bind (run row27686Orientation.signs 4 0x4351547175a1a471))).map Grid.toRows)
private def box27686_10_gram681_run0 : Option (Grid 12) := box27686_10_gram681_run0Rows.map Grid.ofRows
private theorem box27686_10_gram681_run0_eq : (box27686_10_gram679_right.bind (run row27686Orientation.signs 4 0x4351547175a1a471)) = box27686_10_gram681_run0 := by decide +kernel

private theorem box27686_10_gram681_run : box27686_10_gram679_right.bind (run row27686Orientation.signs 4 0x4351547175a1a471) = box27686_10_gram681_run0 :=
  box27686_10_gram681_run0_eq

private def box27686_10_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram681_run0 0 0 3 7 (97624688250760) false).map Grid.toRows)
private def box27686_10_gram681_left : Option (Grid 12) := box27686_10_gram681_leftRows.map Grid.ofRows
private theorem box27686_10_gram681_left_eq : splitChild? row27686Orientation.signs box27686_10_gram681_run0 0 0 3 7 (97624688250760) false = box27686_10_gram681_left := by decide +kernel

private def box27686_10_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram681_run0 0 0 3 7 (97624688250760) true).map Grid.toRows)
private def box27686_10_gram681_right : Option (Grid 12) := box27686_10_gram681_rightRows.map Grid.ofRows
private theorem box27686_10_gram681_right_eq : splitChild? row27686Orientation.signs box27686_10_gram681_run0 0 0 3 7 (97624688250760) true = box27686_10_gram681_right := by decide +kernel

private def box27686_10_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram681_left.bind (run row27686Orientation.signs 31 0x8731719481939783917387a19871973191749783817387a1873181939173984091749783403184a084909830807387a1a05143a787a3a0735073a3717031))).map Grid.toRows)
private def box27686_10_gram682_run0 : Option (Grid 12) := box27686_10_gram682_run0Rows.map Grid.ofRows
private theorem box27686_10_gram682_run0_eq : (box27686_10_gram681_left.bind (run row27686Orientation.signs 31 0x8731719481939783917387a19871973191749783817387a1873181939173984091749783403184a084909830807387a1a05143a787a3a0735073a3717031)) = box27686_10_gram682_run0 := by decide +kernel

private theorem box27686_10_gram682_run : box27686_10_gram681_left.bind (run row27686Orientation.signs 31 0x8731719481939783917387a19871973191749783817387a1873181939173984091749783403184a084909830807387a1a05143a787a3a0735073a3717031) = box27686_10_gram682_run0 :=
  box27686_10_gram682_run0_eq

def box27686_10_gram682 : Tree 12 := .close 31 0x8731719481939783917387a19871973191749783817387a1873181939173984091749783403184a084909830807387a1a05143a787a3a0735073a3717031
private theorem box27686_10_gram682_checked : box27686_10_gram682.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram681_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram682_run (by decide +kernel)

private def box27686_10_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram681_right.bind (run row27686Orientation.signs 32 0x9084807387a140818471903170318490984084a7a48771949174978391838173807387a14081847187319031849098408193917391749783807340818471874184a084909830807387a1a051403187a3a0735073a37143717031))).map Grid.toRows)
private def box27686_10_gram683_run0 : Option (Grid 12) := box27686_10_gram683_run0Rows.map Grid.ofRows
private theorem box27686_10_gram683_run0_eq : (box27686_10_gram681_right.bind (run row27686Orientation.signs 32 0x9084807387a140818471903170318490984084a7a48771949174978391838173807387a14081847187319031849098408193917391749783807340818471874184a084909830807387a1a051403187a3a0735073a37143717031)) = box27686_10_gram683_run0 := by decide +kernel

private def box27686_10_gram683_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram683_run0.bind (run row27686Orientation.signs 13 0x9084807387a140818471903170318490984084a7a48771949174))).map Grid.toRows)
private def box27686_10_gram683_run32 : Option (Grid 12) := box27686_10_gram683_run32Rows.map Grid.ofRows
private theorem box27686_10_gram683_run32_eq : (box27686_10_gram683_run0.bind (run row27686Orientation.signs 13 0x9084807387a140818471903170318490984084a7a48771949174)) = box27686_10_gram683_run32 := by decide +kernel

private theorem box27686_10_gram683_run : box27686_10_gram681_right.bind (run row27686Orientation.signs 45 0x9084807387a140818471903170318490984084a7a48771949174978391838173807387a14081847187319031849098408193917391749783807340818471874184a084909830807387a1a051403187a3a0735073a37143717031) = box27686_10_gram683_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x9084807387a140818471903170318490984084a7a48771949174978391838173807387a14081847187319031849098408193917391749783807340818471874184a084909830807387a1a051403187a3a0735073a37143717031 box27686_10_gram683_run0_eq (box27686_10_gram683_run32_eq)

def box27686_10_gram683 : Tree 12 := .close 45 0x9084807387a140818471903170318490984084a7a48771949174978391838173807387a14081847187319031849098408193917391749783807340818471874184a084909830807387a1a051403187a3a0735073a37143717031
private theorem box27686_10_gram683_checked : box27686_10_gram683.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram681_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram683_run (by decide +kernel)

def box27686_10_gram681 : Tree 12 := .split 4 0x4351547175a1a471 3 7 (97624688250760) box27686_10_gram682 box27686_10_gram683
private theorem box27686_10_gram681_checked : box27686_10_gram681.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram679_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram681_run box27686_10_gram681_left_eq box27686_10_gram681_right_eq box27686_10_gram682_checked box27686_10_gram683_checked

def box27686_10_gram679 : Tree 12 := .split 2 0x84717031 1 10 (89047139133544) box27686_10_gram680 box27686_10_gram681
theorem box27686_10_gram679_checked : box27686_10_gram679.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram678_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram679_run box27686_10_gram679_left_eq box27686_10_gram679_right_eq box27686_10_gram680_checked box27686_10_gram681_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
