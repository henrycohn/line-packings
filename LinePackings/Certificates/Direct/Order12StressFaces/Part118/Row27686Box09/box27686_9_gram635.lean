module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

/-! # Gram checks for row 27686 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_9_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram634_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_9_gram635_run0 : Option (Grid 12) := box27686_9_gram635_run0Rows.map Grid.ofRows
private theorem box27686_9_gram635_run0_eq : (box27686_9_gram634_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_9_gram635_run0 := by decide +kernel

private theorem box27686_9_gram635_run : box27686_9_gram634_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_9_gram635_run0 :=
  box27686_9_gram635_run0_eq

private def box27686_9_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram635_run0 0 0 1 10 (88640651402743) false).map Grid.toRows)
private def box27686_9_gram635_left : Option (Grid 12) := box27686_9_gram635_leftRows.map Grid.ofRows
private theorem box27686_9_gram635_left_eq : splitChild? row27686Orientation.signs box27686_9_gram635_run0 0 0 1 10 (88640651402743) false = box27686_9_gram635_left := by decide +kernel

private def box27686_9_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram635_run0 0 0 1 10 (88640651402743) true).map Grid.toRows)
private def box27686_9_gram635_right : Option (Grid 12) := box27686_9_gram635_rightRows.map Grid.ofRows
private theorem box27686_9_gram635_right_eq : splitChild? row27686Orientation.signs box27686_9_gram635_run0 0 0 1 10 (88640651402743) true = box27686_9_gram635_right := by decide +kernel

private def box27686_9_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram635_left.bind (run row27686Orientation.signs 28 0x8174817387a18490984081938173807387a184a1a481408184a0918091749783a0814081a0518490983084a781738073507387a175a1a471))).map Grid.toRows)
private def box27686_9_gram636_run0 : Option (Grid 12) := box27686_9_gram636_run0Rows.map Grid.ofRows
private theorem box27686_9_gram636_run0_eq : (box27686_9_gram635_left.bind (run row27686Orientation.signs 28 0x8174817387a18490984081938173807387a184a1a481408184a0918091749783a0814081a0518490983084a781738073507387a175a1a471)) = box27686_9_gram636_run0 := by decide +kernel

private theorem box27686_9_gram636_run : box27686_9_gram635_left.bind (run row27686Orientation.signs 28 0x8174817387a18490984081938173807387a184a1a481408184a0918091749783a0814081a0518490983084a781738073507387a175a1a471) = box27686_9_gram636_run0 :=
  box27686_9_gram636_run0_eq

def box27686_9_gram636 : Tree 12 := .close 28 0x8174817387a18490984081938173807387a184a1a481408184a0918091749783a0814081a0518490983084a781738073507387a175a1a471
private theorem box27686_9_gram636_checked : box27686_9_gram636.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram635_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram636_run (by decide +kernel)

private def box27686_9_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram635_right.bind (run row27686Orientation.signs 4 0x4351547175a1a471))).map Grid.toRows)
private def box27686_9_gram637_run0 : Option (Grid 12) := box27686_9_gram637_run0Rows.map Grid.ofRows
private theorem box27686_9_gram637_run0_eq : (box27686_9_gram635_right.bind (run row27686Orientation.signs 4 0x4351547175a1a471)) = box27686_9_gram637_run0 := by decide +kernel

private theorem box27686_9_gram637_run : box27686_9_gram635_right.bind (run row27686Orientation.signs 4 0x4351547175a1a471) = box27686_9_gram637_run0 :=
  box27686_9_gram637_run0_eq

private def box27686_9_gram637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram637_run0 0 0 3 7 (97315743676151) false).map Grid.toRows)
private def box27686_9_gram637_left : Option (Grid 12) := box27686_9_gram637_leftRows.map Grid.ofRows
private theorem box27686_9_gram637_left_eq : splitChild? row27686Orientation.signs box27686_9_gram637_run0 0 0 3 7 (97315743676151) false = box27686_9_gram637_left := by decide +kernel

private def box27686_9_gram637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram637_run0 0 0 3 7 (97315743676151) true).map Grid.toRows)
private def box27686_9_gram637_right : Option (Grid 12) := box27686_9_gram637_rightRows.map Grid.ofRows
private theorem box27686_9_gram637_right_eq : splitChild? row27686Orientation.signs box27686_9_gram637_run0 0 0 3 7 (97315743676151) true = box27686_9_gram637_right := by decide +kernel

private def box27686_9_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram637_left.bind (run row27686Orientation.signs 32 0x91a881a7a987a1877194a974917481939783917387a1a4819871a471874197318490981084a7a48771949174a98397838173807387a1a3814081847187319031849081939173984091749783403184a084909830807387a14371a05143a787a3a0735073a3717031))).map Grid.toRows)
private def box27686_9_gram638_run0 : Option (Grid 12) := box27686_9_gram638_run0Rows.map Grid.ofRows
private theorem box27686_9_gram638_run0_eq : (box27686_9_gram637_left.bind (run row27686Orientation.signs 32 0x91a881a7a987a1877194a974917481939783917387a1a4819871a471874197318490981084a7a48771949174a98397838173807387a1a3814081847187319031849081939173984091749783403184a084909830807387a14371a05143a787a3a0735073a3717031)) = box27686_9_gram638_run0 := by decide +kernel

private def box27686_9_gram638_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram638_run0.bind (run row27686Orientation.signs 20 0x91a881a7a987a1877194a974917481939783917387a1a4819871a471874197318490981084a7a487))).map Grid.toRows)
private def box27686_9_gram638_run32 : Option (Grid 12) := box27686_9_gram638_run32Rows.map Grid.ofRows
private theorem box27686_9_gram638_run32_eq : (box27686_9_gram638_run0.bind (run row27686Orientation.signs 20 0x91a881a7a987a1877194a974917481939783917387a1a4819871a471874197318490981084a7a487)) = box27686_9_gram638_run32 := by decide +kernel

private theorem box27686_9_gram638_run : box27686_9_gram637_left.bind (run row27686Orientation.signs 52 0x91a881a7a987a1877194a974917481939783917387a1a4819871a471874197318490981084a7a48771949174a98397838173807387a1a3814081847187319031849081939173984091749783403184a084909830807387a14371a05143a787a3a0735073a3717031) = box27686_9_gram638_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x91a881a7a987a1877194a974917481939783917387a1a4819871a471874197318490981084a7a48771949174a98397838173807387a1a3814081847187319031849081939173984091749783403184a084909830807387a14371a05143a787a3a0735073a3717031 box27686_9_gram638_run0_eq (box27686_9_gram638_run32_eq)

def box27686_9_gram638 : Tree 12 := .close 52 0x91a881a7a987a1877194a974917481939783917387a1a4819871a471874197318490981084a7a48771949174a98397838173807387a1a3814081847187319031849081939173984091749783403184a084909830807387a14371a05143a787a3a0735073a3717031
private theorem box27686_9_gram638_checked : box27686_9_gram638.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram637_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram638_run (by decide +kernel)

private def box27686_9_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram637_right.bind (run row27686Orientation.signs 27 0x987197317194917497839183817387a187318193917391749783874184a084909830807387a1a051403187a3a0735073a37143717031))).map Grid.toRows)
private def box27686_9_gram639_run0 : Option (Grid 12) := box27686_9_gram639_run0Rows.map Grid.ofRows
private theorem box27686_9_gram639_run0_eq : (box27686_9_gram637_right.bind (run row27686Orientation.signs 27 0x987197317194917497839183817387a187318193917391749783874184a084909830807387a1a051403187a3a0735073a37143717031)) = box27686_9_gram639_run0 := by decide +kernel

private theorem box27686_9_gram639_run : box27686_9_gram637_right.bind (run row27686Orientation.signs 27 0x987197317194917497839183817387a187318193917391749783874184a084909830807387a1a051403187a3a0735073a37143717031) = box27686_9_gram639_run0 :=
  box27686_9_gram639_run0_eq

def box27686_9_gram639 : Tree 12 := .close 27 0x987197317194917497839183817387a187318193917391749783874184a084909830807387a1a051403187a3a0735073a37143717031
private theorem box27686_9_gram639_checked : box27686_9_gram639.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram637_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram639_run (by decide +kernel)

def box27686_9_gram637 : Tree 12 := .split 4 0x4351547175a1a471 3 7 (97315743676151) box27686_9_gram638 box27686_9_gram639
private theorem box27686_9_gram637_checked : box27686_9_gram637.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram635_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram637_run box27686_9_gram637_left_eq box27686_9_gram637_right_eq box27686_9_gram638_checked box27686_9_gram639_checked

def box27686_9_gram635 : Tree 12 := .split 2 0x84717031 1 10 (88640651402743) box27686_9_gram636 box27686_9_gram637
theorem box27686_9_gram635_checked : box27686_9_gram635.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram634_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram635_run box27686_9_gram635_left_eq box27686_9_gram635_right_eq box27686_9_gram636_checked box27686_9_gram637_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
