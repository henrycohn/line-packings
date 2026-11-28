module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

/-! # Gram checks for row 12112 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_27_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram93_left.bind (run row12112Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box12112_27_gram94_run0 : Option (Grid 12) := box12112_27_gram94_run0Rows.map Grid.ofRows
private theorem box12112_27_gram94_run0_eq : (box12112_27_gram93_left.bind (run row12112Orientation.signs 2 0x86737263)) = box12112_27_gram94_run0 := by decide +kernel

private theorem box12112_27_gram94_run : box12112_27_gram93_left.bind (run row12112Orientation.signs 2 0x86737263) = box12112_27_gram94_run0 :=
  box12112_27_gram94_run0_eq

private def box12112_27_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram94_run0 0 0 2 8 (-139623965299868) false).map Grid.toRows)
private def box12112_27_gram94_left : Option (Grid 12) := box12112_27_gram94_leftRows.map Grid.ofRows
private theorem box12112_27_gram94_left_eq : splitChild? row12112Orientation.signs box12112_27_gram94_run0 0 0 2 8 (-139623965299868) false = box12112_27_gram94_left := by decide +kernel

private def box12112_27_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram94_run0 0 0 2 8 (-139623965299868) true).map Grid.toRows)
private def box12112_27_gram94_right : Option (Grid 12) := box12112_27_gram94_rightRows.map Grid.ofRows
private theorem box12112_27_gram94_right_eq : splitChild? row12112Orientation.signs box12112_27_gram94_run0 0 0 2 8 (-139623965299868) true = box12112_27_gram94_right := by decide +kernel

private def box12112_27_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram94_left.bind (run row12112Orientation.signs 3 0x928672838632))).map Grid.toRows)
private def box12112_27_gram95_run0 : Option (Grid 12) := box12112_27_gram95_run0Rows.map Grid.ofRows
private theorem box12112_27_gram95_run0_eq : (box12112_27_gram94_left.bind (run row12112Orientation.signs 3 0x928672838632)) = box12112_27_gram95_run0 := by decide +kernel

private theorem box12112_27_gram95_run : box12112_27_gram94_left.bind (run row12112Orientation.signs 3 0x928672838632) = box12112_27_gram95_run0 :=
  box12112_27_gram95_run0_eq

private def box12112_27_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram95_run0 0 0 2 3 (40611498548930) false).map Grid.toRows)
private def box12112_27_gram95_left : Option (Grid 12) := box12112_27_gram95_leftRows.map Grid.ofRows
private theorem box12112_27_gram95_left_eq : splitChild? row12112Orientation.signs box12112_27_gram95_run0 0 0 2 3 (40611498548930) false = box12112_27_gram95_left := by decide +kernel

private def box12112_27_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram95_run0 0 0 2 3 (40611498548930) true).map Grid.toRows)
private def box12112_27_gram95_right : Option (Grid 12) := box12112_27_gram95_rightRows.map Grid.ofRows
private theorem box12112_27_gram95_right_eq : splitChild? row12112Orientation.signs box12112_27_gram95_run0 0 0 2 3 (40611498548930) true = box12112_27_gram95_right := by decide +kernel

private def box12112_27_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram95_left.bind (run row12112Orientation.signs 3 0x728391722130))).map Grid.toRows)
private def box12112_27_gram96_run0 : Option (Grid 12) := box12112_27_gram96_run0Rows.map Grid.ofRows
private theorem box12112_27_gram96_run0_eq : (box12112_27_gram95_left.bind (run row12112Orientation.signs 3 0x728391722130)) = box12112_27_gram96_run0 := by decide +kernel

private theorem box12112_27_gram96_run : box12112_27_gram95_left.bind (run row12112Orientation.signs 3 0x728391722130) = box12112_27_gram96_run0 :=
  box12112_27_gram96_run0_eq

private def box12112_27_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram96_run0 0 0 3 6 (-61906922351924) false).map Grid.toRows)
private def box12112_27_gram96_left : Option (Grid 12) := box12112_27_gram96_leftRows.map Grid.ofRows
private theorem box12112_27_gram96_left_eq : splitChild? row12112Orientation.signs box12112_27_gram96_run0 0 0 3 6 (-61906922351924) false = box12112_27_gram96_left := by decide +kernel

private def box12112_27_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram96_run0 0 0 3 6 (-61906922351924) true).map Grid.toRows)
private def box12112_27_gram96_right : Option (Grid 12) := box12112_27_gram96_rightRows.map Grid.ofRows
private theorem box12112_27_gram96_right_eq : splitChild? row12112Orientation.signs box12112_27_gram96_run0 0 0 3 6 (-61906922351924) true = box12112_27_gram96_right := by decide +kernel

private def box12112_27_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram96_left.bind (run row12112Orientation.signs 8 0x32969263936292719276768372638632))).map Grid.toRows)
private def box12112_27_gram97_run0 : Option (Grid 12) := box12112_27_gram97_run0Rows.map Grid.ofRows
private theorem box12112_27_gram97_run0_eq : (box12112_27_gram96_left.bind (run row12112Orientation.signs 8 0x32969263936292719276768372638632)) = box12112_27_gram97_run0 := by decide +kernel

private theorem box12112_27_gram97_run : box12112_27_gram96_left.bind (run row12112Orientation.signs 8 0x32969263936292719276768372638632) = box12112_27_gram97_run0 :=
  box12112_27_gram97_run0_eq

def box12112_27_gram97 : Tree 12 := .close 8 0x32969263936292719276768372638632
private theorem box12112_27_gram97_checked : box12112_27_gram97.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram96_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram97_run (by decide +kernel)

private def box12112_27_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram96_right.bind (run row12112Orientation.signs 5 0x92867683867372636532))).map Grid.toRows)
private def box12112_27_gram98_run0 : Option (Grid 12) := box12112_27_gram98_run0Rows.map Grid.ofRows
private theorem box12112_27_gram98_run0_eq : (box12112_27_gram96_right.bind (run row12112Orientation.signs 5 0x92867683867372636532)) = box12112_27_gram98_run0 := by decide +kernel

private theorem box12112_27_gram98_run : box12112_27_gram96_right.bind (run row12112Orientation.signs 5 0x92867683867372636532) = box12112_27_gram98_run0 :=
  box12112_27_gram98_run0_eq

private def box12112_27_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram98_run0 0 0 2 8 (-150138430306357) false).map Grid.toRows)
private def box12112_27_gram98_left : Option (Grid 12) := box12112_27_gram98_leftRows.map Grid.ofRows
private theorem box12112_27_gram98_left_eq : splitChild? row12112Orientation.signs box12112_27_gram98_run0 0 0 2 8 (-150138430306357) false = box12112_27_gram98_left := by decide +kernel

private def box12112_27_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram98_run0 0 0 2 8 (-150138430306357) true).map Grid.toRows)
private def box12112_27_gram98_right : Option (Grid 12) := box12112_27_gram98_rightRows.map Grid.ofRows
private theorem box12112_27_gram98_right_eq : splitChild? row12112Orientation.signs box12112_27_gram98_run0 0 0 2 8 (-150138430306357) true = box12112_27_gram98_right := by decide +kernel

private def box12112_27_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram98_left.bind (run row12112Orientation.signs 19 0x3296926392719285728597837583956353969365958291727532713292719276768372838632))).map Grid.toRows)
private def box12112_27_gram99_run0 : Option (Grid 12) := box12112_27_gram99_run0Rows.map Grid.ofRows
private theorem box12112_27_gram99_run0_eq : (box12112_27_gram98_left.bind (run row12112Orientation.signs 19 0x3296926392719285728597837583956353969365958291727532713292719276768372838632)) = box12112_27_gram99_run0 := by decide +kernel

private theorem box12112_27_gram99_run : box12112_27_gram98_left.bind (run row12112Orientation.signs 19 0x3296926392719285728597837583956353969365958291727532713292719276768372838632) = box12112_27_gram99_run0 :=
  box12112_27_gram99_run0_eq

def box12112_27_gram99 : Tree 12 := .close 19 0x3296926392719285728597837583956353969365958291727532713292719276768372838632
private theorem box12112_27_gram99_checked : box12112_27_gram99.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram98_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram99_run (by decide +kernel)

private def box12112_27_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram98_right.bind (run row12112Orientation.signs 15 0x329692859563539695829283927193659582917265329271927672835382))).map Grid.toRows)
private def box12112_27_gram100_run0 : Option (Grid 12) := box12112_27_gram100_run0Rows.map Grid.ofRows
private theorem box12112_27_gram100_run0_eq : (box12112_27_gram98_right.bind (run row12112Orientation.signs 15 0x329692859563539695829283927193659582917265329271927672835382)) = box12112_27_gram100_run0 := by decide +kernel

private theorem box12112_27_gram100_run : box12112_27_gram98_right.bind (run row12112Orientation.signs 15 0x329692859563539695829283927193659582917265329271927672835382) = box12112_27_gram100_run0 :=
  box12112_27_gram100_run0_eq

def box12112_27_gram100 : Tree 12 := .close 15 0x329692859563539695829283927193659582917265329271927672835382
private theorem box12112_27_gram100_checked : box12112_27_gram100.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram98_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram100_run (by decide +kernel)

def box12112_27_gram98 : Tree 12 := .split 5 0x92867683867372636532 2 8 (-150138430306357) box12112_27_gram99 box12112_27_gram100
private theorem box12112_27_gram98_checked : box12112_27_gram98.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram96_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram98_run box12112_27_gram98_left_eq box12112_27_gram98_right_eq box12112_27_gram99_checked box12112_27_gram100_checked

def box12112_27_gram96 : Tree 12 := .split 3 0x728391722130 3 6 (-61906922351924) box12112_27_gram97 box12112_27_gram98
private theorem box12112_27_gram96_checked : box12112_27_gram96.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram95_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram96_run box12112_27_gram96_left_eq box12112_27_gram96_right_eq box12112_27_gram97_checked box12112_27_gram98_checked

private def box12112_27_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram95_right.bind (run row12112Orientation.signs 18 0x659395636592958295629362927172969276768372837263917286326532713292712130))).map Grid.toRows)
private def box12112_27_gram101_run0 : Option (Grid 12) := box12112_27_gram101_run0Rows.map Grid.ofRows
private theorem box12112_27_gram101_run0_eq : (box12112_27_gram95_right.bind (run row12112Orientation.signs 18 0x659395636592958295629362927172969276768372837263917286326532713292712130)) = box12112_27_gram101_run0 := by decide +kernel

private theorem box12112_27_gram101_run : box12112_27_gram95_right.bind (run row12112Orientation.signs 18 0x659395636592958295629362927172969276768372837263917286326532713292712130) = box12112_27_gram101_run0 :=
  box12112_27_gram101_run0_eq

def box12112_27_gram101 : Tree 12 := .close 18 0x659395636592958295629362927172969276768372837263917286326532713292712130
private theorem box12112_27_gram101_checked : box12112_27_gram101.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram95_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram101_run (by decide +kernel)

def box12112_27_gram95 : Tree 12 := .split 3 0x928672838632 2 3 (40611498548930) box12112_27_gram96 box12112_27_gram101
private theorem box12112_27_gram95_checked : box12112_27_gram95.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram94_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram95_run box12112_27_gram95_left_eq box12112_27_gram95_right_eq box12112_27_gram96_checked box12112_27_gram101_checked

private theorem box12112_27_gram102_run : box12112_27_gram94_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram94_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram94_right

private def box12112_27_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram94_right 0 0 2 3 (40611498548930) false).map Grid.toRows)
private def box12112_27_gram102_left : Option (Grid 12) := box12112_27_gram102_leftRows.map Grid.ofRows
private theorem box12112_27_gram102_left_eq : splitChild? row12112Orientation.signs box12112_27_gram94_right 0 0 2 3 (40611498548930) false = box12112_27_gram102_left := by decide +kernel

private def box12112_27_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram94_right 0 0 2 3 (40611498548930) true).map Grid.toRows)
private def box12112_27_gram102_right : Option (Grid 12) := box12112_27_gram102_rightRows.map Grid.ofRows
private theorem box12112_27_gram102_right_eq : splitChild? row12112Orientation.signs box12112_27_gram94_right 0 0 2 3 (40611498548930) true = box12112_27_gram102_right := by decide +kernel

private theorem box12112_27_gram103_run : box12112_27_gram102_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram102_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram102_left

private def box12112_27_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram102_left 0 0 3 6 (-61906922351924) false).map Grid.toRows)
private def box12112_27_gram103_left : Option (Grid 12) := box12112_27_gram103_leftRows.map Grid.ofRows
private theorem box12112_27_gram103_left_eq : splitChild? row12112Orientation.signs box12112_27_gram102_left 0 0 3 6 (-61906922351924) false = box12112_27_gram103_left := by decide +kernel

private def box12112_27_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram102_left 0 0 3 6 (-61906922351924) true).map Grid.toRows)
private def box12112_27_gram103_right : Option (Grid 12) := box12112_27_gram103_rightRows.map Grid.ofRows
private theorem box12112_27_gram103_right_eq : splitChild? row12112Orientation.signs box12112_27_gram102_left 0 0 3 6 (-61906922351924) true = box12112_27_gram103_right := by decide +kernel

private def box12112_27_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram103_left.bind (run row12112Orientation.signs 5 0x93659582928686326532))).map Grid.toRows)
private def box12112_27_gram104_run0 : Option (Grid 12) := box12112_27_gram104_run0Rows.map Grid.ofRows
private theorem box12112_27_gram104_run0_eq : (box12112_27_gram103_left.bind (run row12112Orientation.signs 5 0x93659582928686326532)) = box12112_27_gram104_run0 := by decide +kernel

private theorem box12112_27_gram104_run : box12112_27_gram103_left.bind (run row12112Orientation.signs 5 0x93659582928686326532) = box12112_27_gram104_run0 :=
  box12112_27_gram104_run0_eq

private def box12112_27_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram104_run0 0 0 2 8 (-129109500293379) false).map Grid.toRows)
private def box12112_27_gram104_left : Option (Grid 12) := box12112_27_gram104_leftRows.map Grid.ofRows
private theorem box12112_27_gram104_left_eq : splitChild? row12112Orientation.signs box12112_27_gram104_run0 0 0 2 8 (-129109500293379) false = box12112_27_gram104_left := by decide +kernel

private def box12112_27_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram104_run0 0 0 2 8 (-129109500293379) true).map Grid.toRows)
private def box12112_27_gram104_right : Option (Grid 12) := box12112_27_gram104_rightRows.map Grid.ofRows
private theorem box12112_27_gram104_right_eq : splitChild? row12112Orientation.signs box12112_27_gram104_run0 0 0 2 8 (-129109500293379) true = box12112_27_gram104_right := by decide +kernel

private def box12112_27_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram104_left.bind (run row12112Orientation.signs 8 0x92769285768372839563658253828632))).map Grid.toRows)
private def box12112_27_gram105_run0 : Option (Grid 12) := box12112_27_gram105_run0Rows.map Grid.ofRows
private theorem box12112_27_gram105_run0_eq : (box12112_27_gram104_left.bind (run row12112Orientation.signs 8 0x92769285768372839563658253828632)) = box12112_27_gram105_run0 := by decide +kernel

private theorem box12112_27_gram105_run : box12112_27_gram104_left.bind (run row12112Orientation.signs 8 0x92769285768372839563658253828632) = box12112_27_gram105_run0 :=
  box12112_27_gram105_run0_eq

def box12112_27_gram105 : Tree 12 := .close 8 0x92769285768372839563658253828632
private theorem box12112_27_gram105_checked : box12112_27_gram105.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram104_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram105_run (by decide +kernel)

private def box12112_27_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram104_right.bind (run row12112Orientation.signs 8 0x92769285768372839563658253828632))).map Grid.toRows)
private def box12112_27_gram106_run0 : Option (Grid 12) := box12112_27_gram106_run0Rows.map Grid.ofRows
private theorem box12112_27_gram106_run0_eq : (box12112_27_gram104_right.bind (run row12112Orientation.signs 8 0x92769285768372839563658253828632)) = box12112_27_gram106_run0 := by decide +kernel

private theorem box12112_27_gram106_run : box12112_27_gram104_right.bind (run row12112Orientation.signs 8 0x92769285768372839563658253828632) = box12112_27_gram106_run0 :=
  box12112_27_gram106_run0_eq

def box12112_27_gram106 : Tree 12 := .close 8 0x92769285768372839563658253828632
private theorem box12112_27_gram106_checked : box12112_27_gram106.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram104_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram106_run (by decide +kernel)

def box12112_27_gram104 : Tree 12 := .split 5 0x93659582928686326532 2 8 (-129109500293379) box12112_27_gram105 box12112_27_gram106
private theorem box12112_27_gram104_checked : box12112_27_gram104.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram103_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram104_run box12112_27_gram104_left_eq box12112_27_gram104_right_eq box12112_27_gram105_checked box12112_27_gram106_checked

private def box12112_27_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram103_right.bind (run row12112Orientation.signs 3 0x928686326532))).map Grid.toRows)
private def box12112_27_gram107_run0 : Option (Grid 12) := box12112_27_gram107_run0Rows.map Grid.ofRows
private theorem box12112_27_gram107_run0_eq : (box12112_27_gram103_right.bind (run row12112Orientation.signs 3 0x928686326532)) = box12112_27_gram107_run0 := by decide +kernel

private theorem box12112_27_gram107_run : box12112_27_gram103_right.bind (run row12112Orientation.signs 3 0x928686326532) = box12112_27_gram107_run0 :=
  box12112_27_gram107_run0_eq

private def box12112_27_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram107_run0 0 0 2 8 (-129109500293379) false).map Grid.toRows)
private def box12112_27_gram107_left : Option (Grid 12) := box12112_27_gram107_leftRows.map Grid.ofRows
private theorem box12112_27_gram107_left_eq : splitChild? row12112Orientation.signs box12112_27_gram107_run0 0 0 2 8 (-129109500293379) false = box12112_27_gram107_left := by decide +kernel

private def box12112_27_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram107_run0 0 0 2 8 (-129109500293379) true).map Grid.toRows)
private def box12112_27_gram107_right : Option (Grid 12) := box12112_27_gram107_rightRows.map Grid.ofRows
private theorem box12112_27_gram107_right_eq : splitChild? row12112Orientation.signs box12112_27_gram107_run0 0 0 2 8 (-129109500293379) true = box12112_27_gram107_right := by decide +kernel

private def box12112_27_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram107_left.bind (run row12112Orientation.signs 15 0x659395639582936292769283938692869365768372839582658253828632))).map Grid.toRows)
private def box12112_27_gram108_run0 : Option (Grid 12) := box12112_27_gram108_run0Rows.map Grid.ofRows
private theorem box12112_27_gram108_run0_eq : (box12112_27_gram107_left.bind (run row12112Orientation.signs 15 0x659395639582936292769283938692869365768372839582658253828632)) = box12112_27_gram108_run0 := by decide +kernel

private theorem box12112_27_gram108_run : box12112_27_gram107_left.bind (run row12112Orientation.signs 15 0x659395639582936292769283938692869365768372839582658253828632) = box12112_27_gram108_run0 :=
  box12112_27_gram108_run0_eq

def box12112_27_gram108 : Tree 12 := .close 15 0x659395639582936292769283938692869365768372839582658253828632
private theorem box12112_27_gram108_checked : box12112_27_gram108.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram107_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram108_run (by decide +kernel)

private def box12112_27_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram107_right.bind (run row12112Orientation.signs 10 0x9862865282969285956393626532928653828632))).map Grid.toRows)
private def box12112_27_gram109_run0 : Option (Grid 12) := box12112_27_gram109_run0Rows.map Grid.ofRows
private theorem box12112_27_gram109_run0_eq : (box12112_27_gram107_right.bind (run row12112Orientation.signs 10 0x9862865282969285956393626532928653828632)) = box12112_27_gram109_run0 := by decide +kernel

private theorem box12112_27_gram109_run : box12112_27_gram107_right.bind (run row12112Orientation.signs 10 0x9862865282969285956393626532928653828632) = box12112_27_gram109_run0 :=
  box12112_27_gram109_run0_eq

def box12112_27_gram109 : Tree 12 := .close 10 0x9862865282969285956393626532928653828632
private theorem box12112_27_gram109_checked : box12112_27_gram109.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram107_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram109_run (by decide +kernel)

def box12112_27_gram107 : Tree 12 := .split 3 0x928686326532 2 8 (-129109500293379) box12112_27_gram108 box12112_27_gram109
private theorem box12112_27_gram107_checked : box12112_27_gram107.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram103_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram107_run box12112_27_gram107_left_eq box12112_27_gram107_right_eq box12112_27_gram108_checked box12112_27_gram109_checked

def box12112_27_gram103 : Tree 12 := .split 0 0x0 3 6 (-61906922351924) box12112_27_gram104 box12112_27_gram107
private theorem box12112_27_gram103_checked : box12112_27_gram103.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram102_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram103_run box12112_27_gram103_left_eq box12112_27_gram103_right_eq box12112_27_gram104_checked box12112_27_gram107_checked

private def box12112_27_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram102_right.bind (run row12112Orientation.signs 5 0x92719172713272832130))).map Grid.toRows)
private def box12112_27_gram110_run0 : Option (Grid 12) := box12112_27_gram110_run0Rows.map Grid.ofRows
private theorem box12112_27_gram110_run0_eq : (box12112_27_gram102_right.bind (run row12112Orientation.signs 5 0x92719172713272832130)) = box12112_27_gram110_run0 := by decide +kernel

private theorem box12112_27_gram110_run : box12112_27_gram102_right.bind (run row12112Orientation.signs 5 0x92719172713272832130) = box12112_27_gram110_run0 :=
  box12112_27_gram110_run0_eq

private def box12112_27_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram110_run0 0 0 3 6 (-61906922351924) false).map Grid.toRows)
private def box12112_27_gram110_left : Option (Grid 12) := box12112_27_gram110_leftRows.map Grid.ofRows
private theorem box12112_27_gram110_left_eq : splitChild? row12112Orientation.signs box12112_27_gram110_run0 0 0 3 6 (-61906922351924) false = box12112_27_gram110_left := by decide +kernel

private def box12112_27_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram110_run0 0 0 3 6 (-61906922351924) true).map Grid.toRows)
private def box12112_27_gram110_right : Option (Grid 12) := box12112_27_gram110_rightRows.map Grid.ofRows
private theorem box12112_27_gram110_right_eq : splitChild? row12112Orientation.signs box12112_27_gram110_run0 0 0 3 6 (-61906922351924) true = box12112_27_gram110_right := by decide +kernel

private def box12112_27_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram110_left.bind (run row12112Orientation.signs 4 0x8296926393628632))).map Grid.toRows)
private def box12112_27_gram111_run0 : Option (Grid 12) := box12112_27_gram111_run0Rows.map Grid.ofRows
private theorem box12112_27_gram111_run0_eq : (box12112_27_gram110_left.bind (run row12112Orientation.signs 4 0x8296926393628632)) = box12112_27_gram111_run0 := by decide +kernel

private theorem box12112_27_gram111_run : box12112_27_gram110_left.bind (run row12112Orientation.signs 4 0x8296926393628632) = box12112_27_gram111_run0 :=
  box12112_27_gram111_run0_eq

def box12112_27_gram111 : Tree 12 := .close 4 0x8296926393628632
private theorem box12112_27_gram111_checked : box12112_27_gram111.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram110_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram111_run (by decide +kernel)

private def box12112_27_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram110_right.bind (run row12112Orientation.signs 12 0x927692857683956286328296926393629286863286736532))).map Grid.toRows)
private def box12112_27_gram112_run0 : Option (Grid 12) := box12112_27_gram112_run0Rows.map Grid.ofRows
private theorem box12112_27_gram112_run0_eq : (box12112_27_gram110_right.bind (run row12112Orientation.signs 12 0x927692857683956286328296926393629286863286736532)) = box12112_27_gram112_run0 := by decide +kernel

private theorem box12112_27_gram112_run : box12112_27_gram110_right.bind (run row12112Orientation.signs 12 0x927692857683956286328296926393629286863286736532) = box12112_27_gram112_run0 :=
  box12112_27_gram112_run0_eq

def box12112_27_gram112 : Tree 12 := .close 12 0x927692857683956286328296926393629286863286736532
private theorem box12112_27_gram112_checked : box12112_27_gram112.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram110_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram112_run (by decide +kernel)

def box12112_27_gram110 : Tree 12 := .split 5 0x92719172713272832130 3 6 (-61906922351924) box12112_27_gram111 box12112_27_gram112
private theorem box12112_27_gram110_checked : box12112_27_gram110.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram102_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram110_run box12112_27_gram110_left_eq box12112_27_gram110_right_eq box12112_27_gram111_checked box12112_27_gram112_checked

def box12112_27_gram102 : Tree 12 := .split 0 0x0 2 3 (40611498548930) box12112_27_gram103 box12112_27_gram110
private theorem box12112_27_gram102_checked : box12112_27_gram102.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram94_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram102_run box12112_27_gram102_left_eq box12112_27_gram102_right_eq box12112_27_gram103_checked box12112_27_gram110_checked

def box12112_27_gram94 : Tree 12 := .split 2 0x86737263 2 8 (-139623965299868) box12112_27_gram95 box12112_27_gram102
theorem box12112_27_gram94_checked : box12112_27_gram94.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram93_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram94_run box12112_27_gram94_left_eq box12112_27_gram94_right_eq box12112_27_gram95_checked box12112_27_gram102_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
