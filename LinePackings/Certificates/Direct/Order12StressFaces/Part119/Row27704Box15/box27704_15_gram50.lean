module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box15.Bounds

/-! # Gram checks for row 27704 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27704_15_gram50_run : box27704_15_gram32_right.bind (run row27704Orientation.signs 0 0x0) = box27704_15_gram32_right :=
  run_from_zero row27704Orientation.signs 0 box27704_15_gram32_right

private def box27704_15_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram32_right 0 0 0 8 (99733248854096) false).map Grid.toRows)
private def box27704_15_gram50_left : Option (Grid 12) := box27704_15_gram50_leftRows.map Grid.ofRows
private theorem box27704_15_gram50_left_eq : splitChild? row27704Orientation.signs box27704_15_gram32_right 0 0 0 8 (99733248854096) false = box27704_15_gram50_left := by decide +kernel

private def box27704_15_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram32_right 0 0 0 8 (99733248854096) true).map Grid.toRows)
private def box27704_15_gram50_right : Option (Grid 12) := box27704_15_gram50_rightRows.map Grid.ofRows
private theorem box27704_15_gram50_right_eq : splitChild? row27704Orientation.signs box27704_15_gram32_right 0 0 0 8 (99733248854096) true = box27704_15_gram50_right := by decide +kernel

private def box27704_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram50_left.bind (run row27704Orientation.signs 10 0x4081849040818490408184904081849090838130))).map Grid.toRows)
private def box27704_15_gram51_run0 : Option (Grid 12) := box27704_15_gram51_run0Rows.map Grid.ofRows
private theorem box27704_15_gram51_run0_eq : (box27704_15_gram50_left.bind (run row27704Orientation.signs 10 0x4081849040818490408184904081849090838130)) = box27704_15_gram51_run0 := by decide +kernel

private theorem box27704_15_gram51_run : box27704_15_gram50_left.bind (run row27704Orientation.signs 10 0x4081849040818490408184904081849090838130) = box27704_15_gram51_run0 :=
  box27704_15_gram51_run0_eq

private def box27704_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram51_run0 0 0 2 3 (77413779309275) false).map Grid.toRows)
private def box27704_15_gram51_left : Option (Grid 12) := box27704_15_gram51_leftRows.map Grid.ofRows
private theorem box27704_15_gram51_left_eq : splitChild? row27704Orientation.signs box27704_15_gram51_run0 0 0 2 3 (77413779309275) false = box27704_15_gram51_left := by decide +kernel

private def box27704_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram51_run0 0 0 2 3 (77413779309275) true).map Grid.toRows)
private def box27704_15_gram51_right : Option (Grid 12) := box27704_15_gram51_rightRows.map Grid.ofRows
private theorem box27704_15_gram51_right_eq : splitChild? row27704Orientation.signs box27704_15_gram51_run0 0 0 2 3 (77413779309275) true = box27704_15_gram51_right := by decide +kernel

private def box27704_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram51_left.bind (run row27704Orientation.signs 8 0xa1b5ba81b132b263b296928382302130))).map Grid.toRows)
private def box27704_15_gram52_run0 : Option (Grid 12) := box27704_15_gram52_run0Rows.map Grid.ofRows
private theorem box27704_15_gram52_run0_eq : (box27704_15_gram51_left.bind (run row27704Orientation.signs 8 0xa1b5ba81b132b263b296928382302130)) = box27704_15_gram52_run0 := by decide +kernel

private theorem box27704_15_gram52_run : box27704_15_gram51_left.bind (run row27704Orientation.signs 8 0xa1b5ba81b132b263b296928382302130) = box27704_15_gram52_run0 :=
  box27704_15_gram52_run0_eq

private def box27704_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram52_run0 0 0 0 8 (88736687974562) false).map Grid.toRows)
private def box27704_15_gram52_left : Option (Grid 12) := box27704_15_gram52_leftRows.map Grid.ofRows
private theorem box27704_15_gram52_left_eq : splitChild? row27704Orientation.signs box27704_15_gram52_run0 0 0 0 8 (88736687974562) false = box27704_15_gram52_left := by decide +kernel

private def box27704_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram52_run0 0 0 0 8 (88736687974562) true).map Grid.toRows)
private def box27704_15_gram52_right : Option (Grid 12) := box27704_15_gram52_rightRows.map Grid.ofRows
private theorem box27704_15_gram52_right_eq : splitChild? row27704Orientation.signs box27704_15_gram52_run0 0 0 0 8 (88736687974562) true = box27704_15_gram52_right := by decide +kernel

private def box27704_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram52_left.bind (run row27704Orientation.signs 32 0xa084a082a472a091a481a28142818490a1b5a274a472ba32a490a274a382a082a472428140818490a480a274a472428140818490a480a2878742a09142814081874184909180719490839742a2814281a08140818490918082308130))).map Grid.toRows)
private def box27704_15_gram53_run0 : Option (Grid 12) := box27704_15_gram53_run0Rows.map Grid.ofRows
private theorem box27704_15_gram53_run0_eq : (box27704_15_gram52_left.bind (run row27704Orientation.signs 32 0xa084a082a472a091a481a28142818490a1b5a274a472ba32a490a274a382a082a472428140818490a480a274a472428140818490a480a2878742a09142814081874184909180719490839742a2814281a08140818490918082308130)) = box27704_15_gram53_run0 := by decide +kernel

private def box27704_15_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram53_run0.bind (run row27704Orientation.signs 14 0xa084a082a472a091a481a28142818490a1b5a274a472ba32a490a274))).map Grid.toRows)
private def box27704_15_gram53_run32 : Option (Grid 12) := box27704_15_gram53_run32Rows.map Grid.ofRows
private theorem box27704_15_gram53_run32_eq : (box27704_15_gram53_run0.bind (run row27704Orientation.signs 14 0xa084a082a472a091a481a28142818490a1b5a274a472ba32a490a274)) = box27704_15_gram53_run32 := by decide +kernel

private theorem box27704_15_gram53_run : box27704_15_gram52_left.bind (run row27704Orientation.signs 46 0xa084a082a472a091a481a28142818490a1b5a274a472ba32a490a274a382a082a472428140818490a480a274a472428140818490a480a2878742a09142814081874184909180719490839742a2814281a08140818490918082308130) = box27704_15_gram53_run32 :=
  run_from_eq row27704Orientation.signs 32 14 0xa084a082a472a091a481a28142818490a1b5a274a472ba32a490a274a382a082a472428140818490a480a274a472428140818490a480a2878742a09142814081874184909180719490839742a2814281a08140818490918082308130 box27704_15_gram53_run0_eq (box27704_15_gram53_run32_eq)

def box27704_15_gram53 : Tree 12 := .close 46 0xa084a082a472a091a481a28142818490a1b5a274a472ba32a490a274a382a082a472428140818490a480a274a472428140818490a480a2878742a09142814081874184909180719490839742a2814281a08140818490918082308130
private theorem box27704_15_gram53_checked : box27704_15_gram53.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram52_left = true :=
  Tree.checkToFrom_close_eq box27704_15_gram53_run (by decide +kernel)

private def box27704_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram52_right.bind (run row27704Orientation.signs 32 0x21a8a1b5a274a472ba32a274a382a47242818490a48042a7a274a472428140818490a480a274a472a091a48142814081a49084909180a28790838742a2814281a08140818741849082308130))).map Grid.toRows)
private def box27704_15_gram54_run0 : Option (Grid 12) := box27704_15_gram54_run0Rows.map Grid.ofRows
private theorem box27704_15_gram54_run0_eq : (box27704_15_gram52_right.bind (run row27704Orientation.signs 32 0x21a8a1b5a274a472ba32a274a382a47242818490a48042a7a274a472428140818490a480a274a472a091a48142814081a49084909180a28790838742a2814281a08140818741849082308130)) = box27704_15_gram54_run0 := by decide +kernel

private def box27704_15_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram54_run0.bind (run row27704Orientation.signs 6 0x21a8a1b5a274a472ba32a274))).map Grid.toRows)
private def box27704_15_gram54_run32 : Option (Grid 12) := box27704_15_gram54_run32Rows.map Grid.ofRows
private theorem box27704_15_gram54_run32_eq : (box27704_15_gram54_run0.bind (run row27704Orientation.signs 6 0x21a8a1b5a274a472ba32a274)) = box27704_15_gram54_run32 := by decide +kernel

private theorem box27704_15_gram54_run : box27704_15_gram52_right.bind (run row27704Orientation.signs 38 0x21a8a1b5a274a472ba32a274a382a47242818490a48042a7a274a472428140818490a480a274a472a091a48142814081a49084909180a28790838742a2814281a08140818741849082308130) = box27704_15_gram54_run32 :=
  run_from_eq row27704Orientation.signs 32 6 0x21a8a1b5a274a472ba32a274a382a47242818490a48042a7a274a472428140818490a480a274a472a091a48142814081a49084909180a28790838742a2814281a08140818741849082308130 box27704_15_gram54_run0_eq (box27704_15_gram54_run32_eq)

def box27704_15_gram54 : Tree 12 := .close 38 0x21a8a1b5a274a472ba32a274a382a47242818490a48042a7a274a472428140818490a480a274a472a091a48142814081a49084909180a28790838742a2814281a08140818741849082308130
private theorem box27704_15_gram54_checked : box27704_15_gram54.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram52_right = true :=
  Tree.checkToFrom_close_eq box27704_15_gram54_run (by decide +kernel)

def box27704_15_gram52 : Tree 12 := .split 8 0xa1b5ba81b132b263b296928382302130 0 8 (88736687974562) box27704_15_gram53 box27704_15_gram54
private theorem box27704_15_gram52_checked : box27704_15_gram52.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram51_left = true :=
  Tree.checkToFrom_split_eq box27704_15_gram52_run box27704_15_gram52_left_eq box27704_15_gram52_right_eq box27704_15_gram53_checked box27704_15_gram54_checked

private def box27704_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram51_right.bind (run row27704Orientation.signs 10 0xa1b5ba81b132b2636492b2839283428182302130))).map Grid.toRows)
private def box27704_15_gram55_run0 : Option (Grid 12) := box27704_15_gram55_run0Rows.map Grid.ofRows
private theorem box27704_15_gram55_run0_eq : (box27704_15_gram51_right.bind (run row27704Orientation.signs 10 0xa1b5ba81b132b2636492b2839283428182302130)) = box27704_15_gram55_run0 := by decide +kernel

private theorem box27704_15_gram55_run : box27704_15_gram51_right.bind (run row27704Orientation.signs 10 0xa1b5ba81b132b2636492b2839283428182302130) = box27704_15_gram55_run0 :=
  box27704_15_gram55_run0_eq

private def box27704_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram55_run0 0 0 0 8 (88736687974562) false).map Grid.toRows)
private def box27704_15_gram55_left : Option (Grid 12) := box27704_15_gram55_leftRows.map Grid.ofRows
private theorem box27704_15_gram55_left_eq : splitChild? row27704Orientation.signs box27704_15_gram55_run0 0 0 0 8 (88736687974562) false = box27704_15_gram55_left := by decide +kernel

private def box27704_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram55_run0 0 0 0 8 (88736687974562) true).map Grid.toRows)
private def box27704_15_gram55_right : Option (Grid 12) := box27704_15_gram55_rightRows.map Grid.ofRows
private theorem box27704_15_gram55_right_eq : splitChild? row27704Orientation.signs box27704_15_gram55_run0 0 0 0 8 (88736687974562) true = box27704_15_gram55_right := by decide +kernel

private def box27704_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram55_left.bind (run row27704Orientation.signs 32 0xa16565b3a18265b1a621a6b861b8a297a1b5b1a5a274a182a672ba32a490a2747692a382a082a49042809740a274a0824081a4908490a274a082a490a274a08242814081a49084904280a274a0824281a490a2747092a08240818621a4908490a4804280a2749742613242814081a4908490a480619492839083a0814081702184909180218082308130))).map Grid.toRows)
private def box27704_15_gram56_run0 : Option (Grid 12) := box27704_15_gram56_run0Rows.map Grid.ofRows
private theorem box27704_15_gram56_run0_eq : (box27704_15_gram55_left.bind (run row27704Orientation.signs 32 0xa16565b3a18265b1a621a6b861b8a297a1b5b1a5a274a182a672ba32a490a2747692a382a082a49042809740a274a0824081a4908490a274a082a490a274a08242814081a49084904280a274a0824281a490a2747092a08240818621a4908490a4804280a2749742613242814081a4908490a480619492839083a0814081702184909180218082308130)) = box27704_15_gram56_run0 := by decide +kernel

private def box27704_15_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram56_run0.bind (run row27704Orientation.signs 32 0xa16565b3a18265b1a621a6b861b8a297a1b5b1a5a274a182a672ba32a490a2747692a382a082a49042809740a274a0824081a4908490a274a082a490a274a08242814081a49084904280))).map Grid.toRows)
private def box27704_15_gram56_run32 : Option (Grid 12) := box27704_15_gram56_run32Rows.map Grid.ofRows
private theorem box27704_15_gram56_run32_eq : (box27704_15_gram56_run0.bind (run row27704Orientation.signs 32 0xa16565b3a18265b1a621a6b861b8a297a1b5b1a5a274a182a672ba32a490a2747692a382a082a49042809740a274a0824081a4908490a274a082a490a274a08242814081a49084904280)) = box27704_15_gram56_run32 := by decide +kernel

private def box27704_15_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram56_run32.bind (run row27704Orientation.signs 5 0xa16565b3a18265b1a621))).map Grid.toRows)
private def box27704_15_gram56_run64 : Option (Grid 12) := box27704_15_gram56_run64Rows.map Grid.ofRows
private theorem box27704_15_gram56_run64_eq : (box27704_15_gram56_run32.bind (run row27704Orientation.signs 5 0xa16565b3a18265b1a621)) = box27704_15_gram56_run64 := by decide +kernel

private theorem box27704_15_gram56_run : box27704_15_gram55_left.bind (run row27704Orientation.signs 69 0xa16565b3a18265b1a621a6b861b8a297a1b5b1a5a274a182a672ba32a490a2747692a382a082a49042809740a274a0824081a4908490a274a082a490a274a08242814081a49084904280a274a0824281a490a2747092a08240818621a4908490a4804280a2749742613242814081a4908490a480619492839083a0814081702184909180218082308130) = box27704_15_gram56_run64 :=
  run_from_eq row27704Orientation.signs 32 37 0xa16565b3a18265b1a621a6b861b8a297a1b5b1a5a274a182a672ba32a490a2747692a382a082a49042809740a274a0824081a4908490a274a082a490a274a08242814081a49084904280a274a0824281a490a2747092a08240818621a4908490a4804280a2749742613242814081a4908490a480619492839083a0814081702184909180218082308130 box27704_15_gram56_run0_eq (run_from_eq row27704Orientation.signs 32 5 0xa16565b3a18265b1a621a6b861b8a297a1b5b1a5a274a182a672ba32a490a2747692a382a082a49042809740a274a0824081a4908490a274a082a490a274a08242814081a49084904280 box27704_15_gram56_run32_eq (box27704_15_gram56_run64_eq))

def box27704_15_gram56 : Tree 12 := .close 69 0xa16565b3a18265b1a621a6b861b8a297a1b5b1a5a274a182a672ba32a490a2747692a382a082a49042809740a274a0824081a4908490a274a082a490a274a08242814081a49084904280a274a0824281a490a2747092a08240818621a4908490a4804280a2749742613242814081a4908490a480619492839083a0814081702184909180218082308130
private theorem box27704_15_gram56_checked : box27704_15_gram56.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram55_left = true :=
  Tree.checkToFrom_close_eq box27704_15_gram56_run (by decide +kernel)

private def box27704_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram55_right.bind (run row27704Orientation.signs 32 0xa297a1b5a274ba81a490a190a097a082a2744281a490a08240819740a274a4908490a082a274a490a0824281a28770924081874184909740874071407192709240818490974070927082974242814081849091809283a08390834081849082308130))).map Grid.toRows)
private def box27704_15_gram57_run0 : Option (Grid 12) := box27704_15_gram57_run0Rows.map Grid.ofRows
private theorem box27704_15_gram57_run0_eq : (box27704_15_gram55_right.bind (run row27704Orientation.signs 32 0xa297a1b5a274ba81a490a190a097a082a2744281a490a08240819740a274a4908490a082a274a490a0824281a28770924081874184909740874071407192709240818490974070927082974242814081849091809283a08390834081849082308130)) = box27704_15_gram57_run0 := by decide +kernel

private def box27704_15_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram57_run0.bind (run row27704Orientation.signs 17 0xa297a1b5a274ba81a490a190a097a082a2744281a490a08240819740a274a4908490))).map Grid.toRows)
private def box27704_15_gram57_run32 : Option (Grid 12) := box27704_15_gram57_run32Rows.map Grid.ofRows
private theorem box27704_15_gram57_run32_eq : (box27704_15_gram57_run0.bind (run row27704Orientation.signs 17 0xa297a1b5a274ba81a490a190a097a082a2744281a490a08240819740a274a4908490)) = box27704_15_gram57_run32 := by decide +kernel

private theorem box27704_15_gram57_run : box27704_15_gram55_right.bind (run row27704Orientation.signs 49 0xa297a1b5a274ba81a490a190a097a082a2744281a490a08240819740a274a4908490a082a274a490a0824281a28770924081874184909740874071407192709240818490974070927082974242814081849091809283a08390834081849082308130) = box27704_15_gram57_run32 :=
  run_from_eq row27704Orientation.signs 32 17 0xa297a1b5a274ba81a490a190a097a082a2744281a490a08240819740a274a4908490a082a274a490a0824281a28770924081874184909740874071407192709240818490974070927082974242814081849091809283a08390834081849082308130 box27704_15_gram57_run0_eq (box27704_15_gram57_run32_eq)

private def box27704_15_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram57_run32 0 0 2 3 (85336680535221) false).map Grid.toRows)
private def box27704_15_gram57_left : Option (Grid 12) := box27704_15_gram57_leftRows.map Grid.ofRows
private theorem box27704_15_gram57_left_eq : splitChild? row27704Orientation.signs box27704_15_gram57_run32 0 0 2 3 (85336680535221) false = box27704_15_gram57_left := by decide +kernel

private def box27704_15_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram57_run32 0 0 2 3 (85336680535221) true).map Grid.toRows)
private def box27704_15_gram57_right : Option (Grid 12) := box27704_15_gram57_rightRows.map Grid.ofRows
private theorem box27704_15_gram57_right_eq : splitChild? row27704Orientation.signs box27704_15_gram57_run32 0 0 2 3 (85336680535221) true = box27704_15_gram57_right := by decide +kernel

private def box27704_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram57_left.bind (run row27704Orientation.signs 8 0xb2a3b263ba53a382ba32a28182302130))).map Grid.toRows)
private def box27704_15_gram58_run0 : Option (Grid 12) := box27704_15_gram58_run0Rows.map Grid.ofRows
private theorem box27704_15_gram58_run0_eq : (box27704_15_gram57_left.bind (run row27704Orientation.signs 8 0xb2a3b263ba53a382ba32a28182302130)) = box27704_15_gram58_run0 := by decide +kernel

private theorem box27704_15_gram58_run : box27704_15_gram57_left.bind (run row27704Orientation.signs 8 0xb2a3b263ba53a382ba32a28182302130) = box27704_15_gram58_run0 :=
  box27704_15_gram58_run0_eq

def box27704_15_gram58 : Tree 12 := .close 8 0xb2a3b263ba53a382ba32a28182302130
private theorem box27704_15_gram58_checked : box27704_15_gram58.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram57_left = true :=
  Tree.checkToFrom_close_eq box27704_15_gram58_run (by decide +kernel)

private def box27704_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram57_right.bind (run row27704Orientation.signs 4 0xa472a28182302130))).map Grid.toRows)
private def box27704_15_gram59_run0 : Option (Grid 12) := box27704_15_gram59_run0Rows.map Grid.ofRows
private theorem box27704_15_gram59_run0_eq : (box27704_15_gram57_right.bind (run row27704Orientation.signs 4 0xa472a28182302130)) = box27704_15_gram59_run0 := by decide +kernel

private theorem box27704_15_gram59_run : box27704_15_gram57_right.bind (run row27704Orientation.signs 4 0xa472a28182302130) = box27704_15_gram59_run0 :=
  box27704_15_gram59_run0_eq

def box27704_15_gram59 : Tree 12 := .close 4 0xa472a28182302130
private theorem box27704_15_gram59_checked : box27704_15_gram59.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram57_right = true :=
  Tree.checkToFrom_close_eq box27704_15_gram59_run (by decide +kernel)

def box27704_15_gram57 : Tree 12 := .split 49 0xa297a1b5a274ba81a490a190a097a082a2744281a490a08240819740a274a4908490a082a274a490a0824281a28770924081874184909740874071407192709240818490974070927082974242814081849091809283a08390834081849082308130 2 3 (85336680535221) box27704_15_gram58 box27704_15_gram59
private theorem box27704_15_gram57_checked : box27704_15_gram57.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram55_right = true :=
  Tree.checkToFrom_split_eq box27704_15_gram57_run box27704_15_gram57_left_eq box27704_15_gram57_right_eq box27704_15_gram58_checked box27704_15_gram59_checked

def box27704_15_gram55 : Tree 12 := .split 10 0xa1b5ba81b132b2636492b2839283428182302130 0 8 (88736687974562) box27704_15_gram56 box27704_15_gram57
private theorem box27704_15_gram55_checked : box27704_15_gram55.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram51_right = true :=
  Tree.checkToFrom_split_eq box27704_15_gram55_run box27704_15_gram55_left_eq box27704_15_gram55_right_eq box27704_15_gram56_checked box27704_15_gram57_checked

def box27704_15_gram51 : Tree 12 := .split 10 0x4081849040818490408184904081849090838130 2 3 (77413779309275) box27704_15_gram52 box27704_15_gram55
private theorem box27704_15_gram51_checked : box27704_15_gram51.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram50_left = true :=
  Tree.checkToFrom_split_eq box27704_15_gram51_run box27704_15_gram51_left_eq box27704_15_gram51_right_eq box27704_15_gram52_checked box27704_15_gram55_checked

private def box27704_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram50_right.bind (run row27704Orientation.signs 4 0xb283a08390838230))).map Grid.toRows)
private def box27704_15_gram60_run0 : Option (Grid 12) := box27704_15_gram60_run0Rows.map Grid.ofRows
private theorem box27704_15_gram60_run0_eq : (box27704_15_gram50_right.bind (run row27704Orientation.signs 4 0xb283a08390838230)) = box27704_15_gram60_run0 := by decide +kernel

private theorem box27704_15_gram60_run : box27704_15_gram50_right.bind (run row27704Orientation.signs 4 0xb283a08390838230) = box27704_15_gram60_run0 :=
  box27704_15_gram60_run0_eq

private def box27704_15_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram60_run0 0 0 2 3 (77413779309275) false).map Grid.toRows)
private def box27704_15_gram60_left : Option (Grid 12) := box27704_15_gram60_leftRows.map Grid.ofRows
private theorem box27704_15_gram60_left_eq : splitChild? row27704Orientation.signs box27704_15_gram60_run0 0 0 2 3 (77413779309275) false = box27704_15_gram60_left := by decide +kernel

private def box27704_15_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram60_run0 0 0 2 3 (77413779309275) true).map Grid.toRows)
private def box27704_15_gram60_right : Option (Grid 12) := box27704_15_gram60_rightRows.map Grid.ofRows
private theorem box27704_15_gram60_right_eq : splitChild? row27704Orientation.signs box27704_15_gram60_run0 0 0 2 3 (77413779309275) true = box27704_15_gram60_right := by decide +kernel

private def box27704_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram60_left.bind (run row27704Orientation.signs 5 0xa1b5ba81b132b2632130))).map Grid.toRows)
private def box27704_15_gram61_run0 : Option (Grid 12) := box27704_15_gram61_run0Rows.map Grid.ofRows
private theorem box27704_15_gram61_run0_eq : (box27704_15_gram60_left.bind (run row27704Orientation.signs 5 0xa1b5ba81b132b2632130)) = box27704_15_gram61_run0 := by decide +kernel

private theorem box27704_15_gram61_run : box27704_15_gram60_left.bind (run row27704Orientation.signs 5 0xa1b5ba81b132b2632130) = box27704_15_gram61_run0 :=
  box27704_15_gram61_run0_eq

private def box27704_15_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram61_run0 0 0 0 8 (110729809733630) false).map Grid.toRows)
private def box27704_15_gram61_left : Option (Grid 12) := box27704_15_gram61_leftRows.map Grid.ofRows
private theorem box27704_15_gram61_left_eq : splitChild? row27704Orientation.signs box27704_15_gram61_run0 0 0 0 8 (110729809733630) false = box27704_15_gram61_left := by decide +kernel

private def box27704_15_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram61_run0 0 0 0 8 (110729809733630) true).map Grid.toRows)
private def box27704_15_gram61_right : Option (Grid 12) := box27704_15_gram61_rightRows.map Grid.ofRows
private theorem box27704_15_gram61_right_eq : splitChild? row27704Orientation.signs box27704_15_gram61_run0 0 0 0 8 (110729809733630) true = box27704_15_gram61_right := by decide +kernel

private def box27704_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram61_left.bind (run row27704Orientation.signs 32 0xa094a084a082a472a28142a7a1b5a274a472ba32a480428042a7a274a382a082a472a48042a7a274a47240818490a480428042a7a274a472428140818490a480a0914081849091809083a281a0814081849082308130))).map Grid.toRows)
private def box27704_15_gram62_run0 : Option (Grid 12) := box27704_15_gram62_run0Rows.map Grid.ofRows
private theorem box27704_15_gram62_run0_eq : (box27704_15_gram61_left.bind (run row27704Orientation.signs 32 0xa094a084a082a472a28142a7a1b5a274a472ba32a480428042a7a274a382a082a472a48042a7a274a47240818490a480428042a7a274a472428140818490a480a0914081849091809083a281a0814081849082308130)) = box27704_15_gram62_run0 := by decide +kernel

private def box27704_15_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram62_run0.bind (run row27704Orientation.signs 11 0xa094a084a082a472a28142a7a1b5a274a472ba32a480))).map Grid.toRows)
private def box27704_15_gram62_run32 : Option (Grid 12) := box27704_15_gram62_run32Rows.map Grid.ofRows
private theorem box27704_15_gram62_run32_eq : (box27704_15_gram62_run0.bind (run row27704Orientation.signs 11 0xa094a084a082a472a28142a7a1b5a274a472ba32a480)) = box27704_15_gram62_run32 := by decide +kernel

private theorem box27704_15_gram62_run : box27704_15_gram61_left.bind (run row27704Orientation.signs 43 0xa094a084a082a472a28142a7a1b5a274a472ba32a480428042a7a274a382a082a472a48042a7a274a47240818490a480428042a7a274a472428140818490a480a0914081849091809083a281a0814081849082308130) = box27704_15_gram62_run32 :=
  run_from_eq row27704Orientation.signs 32 11 0xa094a084a082a472a28142a7a1b5a274a472ba32a480428042a7a274a382a082a472a48042a7a274a47240818490a480428042a7a274a472428140818490a480a0914081849091809083a281a0814081849082308130 box27704_15_gram62_run0_eq (box27704_15_gram62_run32_eq)

def box27704_15_gram62 : Tree 12 := .close 43 0xa094a084a082a472a28142a7a1b5a274a472ba32a480428042a7a274a382a082a472a48042a7a274a47240818490a480428042a7a274a472428140818490a480a0914081849091809083a281a0814081849082308130
private theorem box27704_15_gram62_checked : box27704_15_gram62.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram61_left = true :=
  Tree.checkToFrom_close_eq box27704_15_gram62_run (by decide +kernel)

private def box27704_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram61_right.bind (run row27704Orientation.signs 6 0x40818490a083908340818130))).map Grid.toRows)
private def box27704_15_gram63_run0 : Option (Grid 12) := box27704_15_gram63_run0Rows.map Grid.ofRows
private theorem box27704_15_gram63_run0_eq : (box27704_15_gram61_right.bind (run row27704Orientation.signs 6 0x40818490a083908340818130)) = box27704_15_gram63_run0 := by decide +kernel

private theorem box27704_15_gram63_run : box27704_15_gram61_right.bind (run row27704Orientation.signs 6 0x40818490a083908340818130) = box27704_15_gram63_run0 :=
  box27704_15_gram63_run0_eq

private def box27704_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram63_run0 0 0 2 3 (69490878083329) false).map Grid.toRows)
private def box27704_15_gram63_left : Option (Grid 12) := box27704_15_gram63_leftRows.map Grid.ofRows
private theorem box27704_15_gram63_left_eq : splitChild? row27704Orientation.signs box27704_15_gram63_run0 0 0 2 3 (69490878083329) false = box27704_15_gram63_left := by decide +kernel

private def box27704_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram63_run0 0 0 2 3 (69490878083329) true).map Grid.toRows)
private def box27704_15_gram63_right : Option (Grid 12) := box27704_15_gram63_rightRows.map Grid.ofRows
private theorem box27704_15_gram63_right_eq : splitChild? row27704Orientation.signs box27704_15_gram63_run0 0 0 2 3 (69490878083329) true = box27704_15_gram63_right := by decide +kernel

private def box27704_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram63_left.bind (run row27704Orientation.signs 13 0x42a7a274a472a481a281a1b5b132ba81b263b132428182302130))).map Grid.toRows)
private def box27704_15_gram64_run0 : Option (Grid 12) := box27704_15_gram64_run0Rows.map Grid.ofRows
private theorem box27704_15_gram64_run0_eq : (box27704_15_gram63_left.bind (run row27704Orientation.signs 13 0x42a7a274a472a481a281a1b5b132ba81b263b132428182302130)) = box27704_15_gram64_run0 := by decide +kernel

private theorem box27704_15_gram64_run : box27704_15_gram63_left.bind (run row27704Orientation.signs 13 0x42a7a274a472a481a281a1b5b132ba81b263b132428182302130) = box27704_15_gram64_run0 :=
  box27704_15_gram64_run0_eq

def box27704_15_gram64 : Tree 12 := .close 13 0x42a7a274a472a481a281a1b5b132ba81b263b132428182302130
private theorem box27704_15_gram64_checked : box27704_15_gram64.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram63_left = true :=
  Tree.checkToFrom_close_eq box27704_15_gram64_run (by decide +kernel)

private def box27704_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram63_right.bind (run row27704Orientation.signs 26 0x80a7a097a0947092a082a47297428742a28142a7a1b5a274a472b132ba81a281a490a1b59283b263a082b132a281428182302130))).map Grid.toRows)
private def box27704_15_gram65_run0 : Option (Grid 12) := box27704_15_gram65_run0Rows.map Grid.ofRows
private theorem box27704_15_gram65_run0_eq : (box27704_15_gram63_right.bind (run row27704Orientation.signs 26 0x80a7a097a0947092a082a47297428742a28142a7a1b5a274a472b132ba81a281a490a1b59283b263a082b132a281428182302130)) = box27704_15_gram65_run0 := by decide +kernel

private theorem box27704_15_gram65_run : box27704_15_gram63_right.bind (run row27704Orientation.signs 26 0x80a7a097a0947092a082a47297428742a28142a7a1b5a274a472b132ba81a281a490a1b59283b263a082b132a281428182302130) = box27704_15_gram65_run0 :=
  box27704_15_gram65_run0_eq

def box27704_15_gram65 : Tree 12 := .close 26 0x80a7a097a0947092a082a47297428742a28142a7a1b5a274a472b132ba81a281a490a1b59283b263a082b132a281428182302130
private theorem box27704_15_gram65_checked : box27704_15_gram65.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram63_right = true :=
  Tree.checkToFrom_close_eq box27704_15_gram65_run (by decide +kernel)

def box27704_15_gram63 : Tree 12 := .split 6 0x40818490a083908340818130 2 3 (69490878083329) box27704_15_gram64 box27704_15_gram65
private theorem box27704_15_gram63_checked : box27704_15_gram63.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram61_right = true :=
  Tree.checkToFrom_split_eq box27704_15_gram63_run box27704_15_gram63_left_eq box27704_15_gram63_right_eq box27704_15_gram64_checked box27704_15_gram65_checked

def box27704_15_gram61 : Tree 12 := .split 5 0xa1b5ba81b132b2632130 0 8 (110729809733630) box27704_15_gram62 box27704_15_gram63
private theorem box27704_15_gram61_checked : box27704_15_gram61.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram60_left = true :=
  Tree.checkToFrom_split_eq box27704_15_gram61_run box27704_15_gram61_left_eq box27704_15_gram61_right_eq box27704_15_gram62_checked box27704_15_gram63_checked

private def box27704_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram60_right.bind (run row27704Orientation.signs 1 0x2130))).map Grid.toRows)
private def box27704_15_gram66_run0 : Option (Grid 12) := box27704_15_gram66_run0Rows.map Grid.ofRows
private theorem box27704_15_gram66_run0_eq : (box27704_15_gram60_right.bind (run row27704Orientation.signs 1 0x2130)) = box27704_15_gram66_run0 := by decide +kernel

private theorem box27704_15_gram66_run : box27704_15_gram60_right.bind (run row27704Orientation.signs 1 0x2130) = box27704_15_gram66_run0 :=
  box27704_15_gram66_run0_eq

private def box27704_15_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram66_run0 0 0 0 8 (110729809733630) false).map Grid.toRows)
private def box27704_15_gram66_left : Option (Grid 12) := box27704_15_gram66_leftRows.map Grid.ofRows
private theorem box27704_15_gram66_left_eq : splitChild? row27704Orientation.signs box27704_15_gram66_run0 0 0 0 8 (110729809733630) false = box27704_15_gram66_left := by decide +kernel

private def box27704_15_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram66_run0 0 0 0 8 (110729809733630) true).map Grid.toRows)
private def box27704_15_gram66_right : Option (Grid 12) := box27704_15_gram66_rightRows.map Grid.ofRows
private theorem box27704_15_gram66_right_eq : splitChild? row27704Orientation.signs box27704_15_gram66_run0 0 0 0 8 (110729809733630) true = box27704_15_gram66_right := by decide +kernel

private def box27704_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram66_left.bind (run row27704Orientation.signs 30 0x7192408184909740709271824081879084909740709240818490974070929180974092839083a0827082974242814081874195319231918082308130))).map Grid.toRows)
private def box27704_15_gram67_run0 : Option (Grid 12) := box27704_15_gram67_run0Rows.map Grid.ofRows
private theorem box27704_15_gram67_run0_eq : (box27704_15_gram66_left.bind (run row27704Orientation.signs 30 0x7192408184909740709271824081879084909740709240818490974070929180974092839083a0827082974242814081874195319231918082308130)) = box27704_15_gram67_run0 := by decide +kernel

private theorem box27704_15_gram67_run : box27704_15_gram66_left.bind (run row27704Orientation.signs 30 0x7192408184909740709271824081879084909740709240818490974070929180974092839083a0827082974242814081874195319231918082308130) = box27704_15_gram67_run0 :=
  box27704_15_gram67_run0_eq

private def box27704_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram67_run0 0 0 2 3 (85336680535221) false).map Grid.toRows)
private def box27704_15_gram67_left : Option (Grid 12) := box27704_15_gram67_leftRows.map Grid.ofRows
private theorem box27704_15_gram67_left_eq : splitChild? row27704Orientation.signs box27704_15_gram67_run0 0 0 2 3 (85336680535221) false = box27704_15_gram67_left := by decide +kernel

private def box27704_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram67_run0 0 0 2 3 (85336680535221) true).map Grid.toRows)
private def box27704_15_gram67_right : Option (Grid 12) := box27704_15_gram67_rightRows.map Grid.ofRows
private theorem box27704_15_gram67_right_eq : splitChild? row27704Orientation.signs box27704_15_gram67_run0 0 0 2 3 (85336680535221) true = box27704_15_gram67_right := by decide +kernel

private def box27704_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram67_left.bind (run row27704Orientation.signs 23 0x21a8a297a1b5a274ba81a490a970974070a97092a182a0829740a2747092b132a4909283b263a082428182302130))).map Grid.toRows)
private def box27704_15_gram68_run0 : Option (Grid 12) := box27704_15_gram68_run0Rows.map Grid.ofRows
private theorem box27704_15_gram68_run0_eq : (box27704_15_gram67_left.bind (run row27704Orientation.signs 23 0x21a8a297a1b5a274ba81a490a970974070a97092a182a0829740a2747092b132a4909283b263a082428182302130)) = box27704_15_gram68_run0 := by decide +kernel

private theorem box27704_15_gram68_run : box27704_15_gram67_left.bind (run row27704Orientation.signs 23 0x21a8a297a1b5a274ba81a490a970974070a97092a182a0829740a2747092b132a4909283b263a082428182302130) = box27704_15_gram68_run0 :=
  box27704_15_gram68_run0_eq

def box27704_15_gram68 : Tree 12 := .close 23 0x21a8a297a1b5a274ba81a490a970974070a97092a182a0829740a2747092b132a4909283b263a082428182302130
private theorem box27704_15_gram68_checked : box27704_15_gram68.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram67_left = true :=
  Tree.checkToFrom_close_eq box27704_15_gram68_run (by decide +kernel)

private def box27704_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram67_right.bind (run row27704Orientation.signs 21 0xa952952152a8a297a2748521a490a970974052b3b28392835263a0827082428187415231a28082302130))).map Grid.toRows)
private def box27704_15_gram69_run0 : Option (Grid 12) := box27704_15_gram69_run0Rows.map Grid.ofRows
private theorem box27704_15_gram69_run0_eq : (box27704_15_gram67_right.bind (run row27704Orientation.signs 21 0xa952952152a8a297a2748521a490a970974052b3b28392835263a0827082428187415231a28082302130)) = box27704_15_gram69_run0 := by decide +kernel

private theorem box27704_15_gram69_run : box27704_15_gram67_right.bind (run row27704Orientation.signs 21 0xa952952152a8a297a2748521a490a970974052b3b28392835263a0827082428187415231a28082302130) = box27704_15_gram69_run0 :=
  box27704_15_gram69_run0_eq

def box27704_15_gram69 : Tree 12 := .close 21 0xa952952152a8a297a2748521a490a970974052b3b28392835263a0827082428187415231a28082302130
private theorem box27704_15_gram69_checked : box27704_15_gram69.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram67_right = true :=
  Tree.checkToFrom_close_eq box27704_15_gram69_run (by decide +kernel)

def box27704_15_gram67 : Tree 12 := .split 30 0x7192408184909740709271824081879084909740709240818490974070929180974092839083a0827082974242814081874195319231918082308130 2 3 (85336680535221) box27704_15_gram68 box27704_15_gram69
private theorem box27704_15_gram67_checked : box27704_15_gram67.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram66_left = true :=
  Tree.checkToFrom_split_eq box27704_15_gram67_run box27704_15_gram67_left_eq box27704_15_gram67_right_eq box27704_15_gram68_checked box27704_15_gram69_checked

private def box27704_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram66_right.bind (run row27704Orientation.signs 32 0xa9729742a2814281824197a0924042a7a1b5a2747092a182a082a472ba81a28197a0a4909740a2747092a182a082a472974042a7a2747092a4724081a4908490974042a77092a082a2814081a49084909740a1b5a082ba81a281b198a1b5ba81a2809180b1989283a0839083b982708297424281a081408187419280918082308130))).map Grid.toRows)
private def box27704_15_gram70_run0 : Option (Grid 12) := box27704_15_gram70_run0Rows.map Grid.ofRows
private theorem box27704_15_gram70_run0_eq : (box27704_15_gram66_right.bind (run row27704Orientation.signs 32 0xa9729742a2814281824197a0924042a7a1b5a2747092a182a082a472ba81a28197a0a4909740a2747092a182a082a472974042a7a2747092a4724081a4908490974042a77092a082a2814081a49084909740a1b5a082ba81a281b198a1b5ba81a2809180b1989283a0839083b982708297424281a081408187419280918082308130)) = box27704_15_gram70_run0 := by decide +kernel

private def box27704_15_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram70_run0.bind (run row27704Orientation.signs 32 0xa9729742a2814281824197a0924042a7a1b5a2747092a182a082a472ba81a28197a0a4909740a2747092a182a082a472974042a7a2747092a4724081a49084909740))).map Grid.toRows)
private def box27704_15_gram70_run32 : Option (Grid 12) := box27704_15_gram70_run32Rows.map Grid.ofRows
private theorem box27704_15_gram70_run32_eq : (box27704_15_gram70_run0.bind (run row27704Orientation.signs 32 0xa9729742a2814281824197a0924042a7a1b5a2747092a182a082a472ba81a28197a0a4909740a2747092a182a082a472974042a7a2747092a4724081a49084909740)) = box27704_15_gram70_run32 := by decide +kernel

private def box27704_15_gram70_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram70_run32.bind (run row27704Orientation.signs 1 0xa972))).map Grid.toRows)
private def box27704_15_gram70_run64 : Option (Grid 12) := box27704_15_gram70_run64Rows.map Grid.ofRows
private theorem box27704_15_gram70_run64_eq : (box27704_15_gram70_run32.bind (run row27704Orientation.signs 1 0xa972)) = box27704_15_gram70_run64 := by decide +kernel

private theorem box27704_15_gram70_run : box27704_15_gram66_right.bind (run row27704Orientation.signs 65 0xa9729742a2814281824197a0924042a7a1b5a2747092a182a082a472ba81a28197a0a4909740a2747092a182a082a472974042a7a2747092a4724081a4908490974042a77092a082a2814081a49084909740a1b5a082ba81a281b198a1b5ba81a2809180b1989283a0839083b982708297424281a081408187419280918082308130) = box27704_15_gram70_run64 :=
  run_from_eq row27704Orientation.signs 32 33 0xa9729742a2814281824197a0924042a7a1b5a2747092a182a082a472ba81a28197a0a4909740a2747092a182a082a472974042a7a2747092a4724081a4908490974042a77092a082a2814081a49084909740a1b5a082ba81a281b198a1b5ba81a2809180b1989283a0839083b982708297424281a081408187419280918082308130 box27704_15_gram70_run0_eq (run_from_eq row27704Orientation.signs 32 1 0xa9729742a2814281824197a0924042a7a1b5a2747092a182a082a472ba81a28197a0a4909740a2747092a182a082a472974042a7a2747092a4724081a49084909740 box27704_15_gram70_run32_eq (box27704_15_gram70_run64_eq))

def box27704_15_gram70 : Tree 12 := .close 65 0xa9729742a2814281824197a0924042a7a1b5a2747092a182a082a472ba81a28197a0a4909740a2747092a182a082a472974042a7a2747092a4724081a4908490974042a77092a082a2814081a49084909740a1b5a082ba81a281b198a1b5ba81a2809180b1989283a0839083b982708297424281a081408187419280918082308130
private theorem box27704_15_gram70_checked : box27704_15_gram70.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram66_right = true :=
  Tree.checkToFrom_close_eq box27704_15_gram70_run (by decide +kernel)

def box27704_15_gram66 : Tree 12 := .split 1 0x2130 0 8 (110729809733630) box27704_15_gram67 box27704_15_gram70
private theorem box27704_15_gram66_checked : box27704_15_gram66.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram60_right = true :=
  Tree.checkToFrom_split_eq box27704_15_gram66_run box27704_15_gram66_left_eq box27704_15_gram66_right_eq box27704_15_gram67_checked box27704_15_gram70_checked

def box27704_15_gram60 : Tree 12 := .split 4 0xb283a08390838230 2 3 (77413779309275) box27704_15_gram61 box27704_15_gram66
private theorem box27704_15_gram60_checked : box27704_15_gram60.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram50_right = true :=
  Tree.checkToFrom_split_eq box27704_15_gram60_run box27704_15_gram60_left_eq box27704_15_gram60_right_eq box27704_15_gram61_checked box27704_15_gram66_checked

def box27704_15_gram50 : Tree 12 := .split 0 0x0 0 8 (99733248854096) box27704_15_gram51 box27704_15_gram60
theorem box27704_15_gram50_checked : box27704_15_gram50.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram32_right = true :=
  Tree.checkToFrom_split_eq box27704_15_gram50_run box27704_15_gram50_left_eq box27704_15_gram50_right_eq box27704_15_gram51_checked box27704_15_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
