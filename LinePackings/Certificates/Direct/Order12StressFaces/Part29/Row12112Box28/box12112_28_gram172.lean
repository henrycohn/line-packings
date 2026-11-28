module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

/-! # Gram checks for row 12112 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_28_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram94_right.bind (run row12112Orientation.signs 7 0x9271917261307283726360322130))).map Grid.toRows)
private def box12112_28_gram172_run0 : Option (Grid 12) := box12112_28_gram172_run0Rows.map Grid.ofRows
private theorem box12112_28_gram172_run0_eq : (box12112_28_gram94_right.bind (run row12112Orientation.signs 7 0x9271917261307283726360322130)) = box12112_28_gram172_run0 := by decide +kernel

private theorem box12112_28_gram172_run : box12112_28_gram94_right.bind (run row12112Orientation.signs 7 0x9271917261307283726360322130) = box12112_28_gram172_run0 :=
  box12112_28_gram172_run0_eq

private def box12112_28_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram172_run0 0 0 3 6 (-49615230648674) false).map Grid.toRows)
private def box12112_28_gram172_left : Option (Grid 12) := box12112_28_gram172_leftRows.map Grid.ofRows
private theorem box12112_28_gram172_left_eq : splitChild? row12112Orientation.signs box12112_28_gram172_run0 0 0 3 6 (-49615230648674) false = box12112_28_gram172_left := by decide +kernel

private def box12112_28_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram172_run0 0 0 3 6 (-49615230648674) true).map Grid.toRows)
private def box12112_28_gram172_right : Option (Grid 12) := box12112_28_gram172_rightRows.map Grid.ofRows
private theorem box12112_28_gram172_right_eq : splitChild? row12112Orientation.signs box12112_28_gram172_run0 0 0 3 6 (-49615230648674) true = box12112_28_gram172_right := by decide +kernel

private def box12112_28_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram172_left.bind (run row12112Orientation.signs 19 0x9285956292716598829672969276917295627632713292717296928676838673726386326532))).map Grid.toRows)
private def box12112_28_gram173_run0 : Option (Grid 12) := box12112_28_gram173_run0Rows.map Grid.ofRows
private theorem box12112_28_gram173_run0_eq : (box12112_28_gram172_left.bind (run row12112Orientation.signs 19 0x9285956292716598829672969276917295627632713292717296928676838673726386326532)) = box12112_28_gram173_run0 := by decide +kernel

private theorem box12112_28_gram173_run : box12112_28_gram172_left.bind (run row12112Orientation.signs 19 0x9285956292716598829672969276917295627632713292717296928676838673726386326532) = box12112_28_gram173_run0 :=
  box12112_28_gram173_run0_eq

def box12112_28_gram173 : Tree 12 := .close 19 0x9285956292716598829672969276917295627632713292717296928676838673726386326532
private theorem box12112_28_gram173_checked : box12112_28_gram173.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram172_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram173_run (by decide +kernel)

private def box12112_28_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram172_right.bind (run row12112Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box12112_28_gram174_run0 : Option (Grid 12) := box12112_28_gram174_run0Rows.map Grid.ofRows
private theorem box12112_28_gram174_run0_eq : (box12112_28_gram172_right.bind (run row12112Orientation.signs 2 0x86737263)) = box12112_28_gram174_run0 := by decide +kernel

private theorem box12112_28_gram174_run : box12112_28_gram172_right.bind (run row12112Orientation.signs 2 0x86737263) = box12112_28_gram174_run0 :=
  box12112_28_gram174_run0_eq

private def box12112_28_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram174_run0 0 0 2 8 (-139632807724321) false).map Grid.toRows)
private def box12112_28_gram174_left : Option (Grid 12) := box12112_28_gram174_leftRows.map Grid.ofRows
private theorem box12112_28_gram174_left_eq : splitChild? row12112Orientation.signs box12112_28_gram174_run0 0 0 2 8 (-139632807724321) false = box12112_28_gram174_left := by decide +kernel

private def box12112_28_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram174_run0 0 0 2 8 (-139632807724321) true).map Grid.toRows)
private def box12112_28_gram174_right : Option (Grid 12) := box12112_28_gram174_rightRows.map Grid.ofRows
private theorem box12112_28_gram174_right_eq : splitChild? row12112Orientation.signs box12112_28_gram174_run0 0 0 2 8 (-139632807724321) true = box12112_28_gram174_right := by decide +kernel

private def box12112_28_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram174_left.bind (run row12112Orientation.signs 3 0x803282968632))).map Grid.toRows)
private def box12112_28_gram175_run0 : Option (Grid 12) := box12112_28_gram175_run0Rows.map Grid.ofRows
private theorem box12112_28_gram175_run0_eq : (box12112_28_gram174_left.bind (run row12112Orientation.signs 3 0x803282968632)) = box12112_28_gram175_run0 := by decide +kernel

private theorem box12112_28_gram175_run : box12112_28_gram174_left.bind (run row12112Orientation.signs 3 0x803282968632) = box12112_28_gram175_run0 :=
  box12112_28_gram175_run0_eq

def box12112_28_gram175 : Tree 12 := .close 3 0x803282968632
private theorem box12112_28_gram175_checked : box12112_28_gram175.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram174_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram175_run (by decide +kernel)

private theorem box12112_28_gram176_run : box12112_28_gram174_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram174_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram174_right

private def box12112_28_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram174_right 0 0 2 3 (65499201282187) false).map Grid.toRows)
private def box12112_28_gram176_left : Option (Grid 12) := box12112_28_gram176_leftRows.map Grid.ofRows
private theorem box12112_28_gram176_left_eq : splitChild? row12112Orientation.signs box12112_28_gram174_right 0 0 2 3 (65499201282187) false = box12112_28_gram176_left := by decide +kernel

private def box12112_28_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram174_right 0 0 2 3 (65499201282187) true).map Grid.toRows)
private def box12112_28_gram176_right : Option (Grid 12) := box12112_28_gram176_rightRows.map Grid.ofRows
private theorem box12112_28_gram176_right_eq : splitChild? row12112Orientation.signs box12112_28_gram174_right 0 0 2 3 (65499201282187) true = box12112_28_gram176_right := by decide +kernel

private def box12112_28_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram176_left.bind (run row12112Orientation.signs 9 0x927191839362713272838632813292712130))).map Grid.toRows)
private def box12112_28_gram177_run0 : Option (Grid 12) := box12112_28_gram177_run0Rows.map Grid.ofRows
private theorem box12112_28_gram177_run0_eq : (box12112_28_gram176_left.bind (run row12112Orientation.signs 9 0x927191839362713272838632813292712130)) = box12112_28_gram177_run0 := by decide +kernel

private theorem box12112_28_gram177_run : box12112_28_gram176_left.bind (run row12112Orientation.signs 9 0x927191839362713272838632813292712130) = box12112_28_gram177_run0 :=
  box12112_28_gram177_run0_eq

private def box12112_28_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram177_run0 0 0 3 6 (-37853415446960) false).map Grid.toRows)
private def box12112_28_gram177_left : Option (Grid 12) := box12112_28_gram177_leftRows.map Grid.ofRows
private theorem box12112_28_gram177_left_eq : splitChild? row12112Orientation.signs box12112_28_gram177_run0 0 0 3 6 (-37853415446960) false = box12112_28_gram177_left := by decide +kernel

private def box12112_28_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram177_run0 0 0 3 6 (-37853415446960) true).map Grid.toRows)
private def box12112_28_gram177_right : Option (Grid 12) := box12112_28_gram177_rightRows.map Grid.ofRows
private theorem box12112_28_gram177_right_eq : splitChild? row12112Orientation.signs box12112_28_gram177_run0 0 0 3 6 (-37853415446960) true = box12112_28_gram177_right := by decide +kernel

private def box12112_28_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram177_left.bind (run row12112Orientation.signs 20 0x82969285956286326532927182967296918393628632713292718296729692867683867372638632))).map Grid.toRows)
private def box12112_28_gram178_run0 : Option (Grid 12) := box12112_28_gram178_run0Rows.map Grid.ofRows
private theorem box12112_28_gram178_run0_eq : (box12112_28_gram177_left.bind (run row12112Orientation.signs 20 0x82969285956286326532927182967296918393628632713292718296729692867683867372638632)) = box12112_28_gram178_run0 := by decide +kernel

private theorem box12112_28_gram178_run : box12112_28_gram177_left.bind (run row12112Orientation.signs 20 0x82969285956286326532927182967296918393628632713292718296729692867683867372638632) = box12112_28_gram178_run0 :=
  box12112_28_gram178_run0_eq

def box12112_28_gram178 : Tree 12 := .close 20 0x82969285956286326532927182967296918393628632713292718296729692867683867372638632
private theorem box12112_28_gram178_checked : box12112_28_gram178.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram177_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram178_run (by decide +kernel)

private def box12112_28_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram177_right.bind (run row12112Orientation.signs 2 0x61326032))).map Grid.toRows)
private def box12112_28_gram179_run0 : Option (Grid 12) := box12112_28_gram179_run0Rows.map Grid.ofRows
private theorem box12112_28_gram179_run0_eq : (box12112_28_gram177_right.bind (run row12112Orientation.signs 2 0x61326032)) = box12112_28_gram179_run0 := by decide +kernel

private theorem box12112_28_gram179_run : box12112_28_gram177_right.bind (run row12112Orientation.signs 2 0x61326032) = box12112_28_gram179_run0 :=
  box12112_28_gram179_run0_eq

private def box12112_28_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram179_run0 0 0 2 8 (-129297170374098) false).map Grid.toRows)
private def box12112_28_gram179_left : Option (Grid 12) := box12112_28_gram179_leftRows.map Grid.ofRows
private theorem box12112_28_gram179_left_eq : splitChild? row12112Orientation.signs box12112_28_gram179_run0 0 0 2 8 (-129297170374098) false = box12112_28_gram179_left := by decide +kernel

private def box12112_28_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram179_run0 0 0 2 8 (-129297170374098) true).map Grid.toRows)
private def box12112_28_gram179_right : Option (Grid 12) := box12112_28_gram179_rightRows.map Grid.ofRows
private theorem box12112_28_gram179_right_eq : splitChild? row12112Orientation.signs box12112_28_gram179_run0 0 0 2 8 (-129297170374098) true = box12112_28_gram179_right := by decide +kernel

private def box12112_28_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram179_left.bind (run row12112Orientation.signs 10 0x9286869286329271829692867283918386328132))).map Grid.toRows)
private def box12112_28_gram180_run0 : Option (Grid 12) := box12112_28_gram180_run0Rows.map Grid.ofRows
private theorem box12112_28_gram180_run0_eq : (box12112_28_gram179_left.bind (run row12112Orientation.signs 10 0x9286869286329271829692867283918386328132)) = box12112_28_gram180_run0 := by decide +kernel

private theorem box12112_28_gram180_run : box12112_28_gram179_left.bind (run row12112Orientation.signs 10 0x9286869286329271829692867283918386328132) = box12112_28_gram180_run0 :=
  box12112_28_gram180_run0_eq

def box12112_28_gram180 : Tree 12 := .close 10 0x9286869286329271829692867283918386328132
private theorem box12112_28_gram180_checked : box12112_28_gram180.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram179_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram180_run (by decide +kernel)

private def box12112_28_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram179_right.bind (run row12112Orientation.signs 32 0x8421421042968196928664838491439140814031869061988196908690659183806395829362813284914391927190718690928691838163806393629062863292719071928691838673936290627632653271327032503272838132))).map Grid.toRows)
private def box12112_28_gram181_run0 : Option (Grid 12) := box12112_28_gram181_run0Rows.map Grid.ofRows
private theorem box12112_28_gram181_run0_eq : (box12112_28_gram179_right.bind (run row12112Orientation.signs 32 0x8421421042968196928664838491439140814031869061988196908690659183806395829362813284914391927190718690928691838163806393629062863292719071928691838673936290627632653271327032503272838132)) = box12112_28_gram181_run0 := by decide +kernel

private def box12112_28_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram181_run0.bind (run row12112Orientation.signs 14 0x84214210429681969286648384914391408140318690619881969086))).map Grid.toRows)
private def box12112_28_gram181_run32 : Option (Grid 12) := box12112_28_gram181_run32Rows.map Grid.ofRows
private theorem box12112_28_gram181_run32_eq : (box12112_28_gram181_run0.bind (run row12112Orientation.signs 14 0x84214210429681969286648384914391408140318690619881969086)) = box12112_28_gram181_run32 := by decide +kernel

private theorem box12112_28_gram181_run : box12112_28_gram179_right.bind (run row12112Orientation.signs 46 0x8421421042968196928664838491439140814031869061988196908690659183806395829362813284914391927190718690928691838163806393629062863292719071928691838673936290627632653271327032503272838132) = box12112_28_gram181_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x8421421042968196928664838491439140814031869061988196908690659183806395829362813284914391927190718690928691838163806393629062863292719071928691838673936290627632653271327032503272838132 box12112_28_gram181_run0_eq (box12112_28_gram181_run32_eq)

def box12112_28_gram181 : Tree 12 := .close 46 0x8421421042968196928664838491439140814031869061988196908690659183806395829362813284914391927190718690928691838163806393629062863292719071928691838673936290627632653271327032503272838132
private theorem box12112_28_gram181_checked : box12112_28_gram181.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram179_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram181_run (by decide +kernel)

def box12112_28_gram179 : Tree 12 := .split 2 0x61326032 2 8 (-129297170374098) box12112_28_gram180 box12112_28_gram181
private theorem box12112_28_gram179_checked : box12112_28_gram179.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram177_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram179_run box12112_28_gram179_left_eq box12112_28_gram179_right_eq box12112_28_gram180_checked box12112_28_gram181_checked

def box12112_28_gram177 : Tree 12 := .split 9 0x927191839362713272838632813292712130 3 6 (-37853415446960) box12112_28_gram178 box12112_28_gram179
private theorem box12112_28_gram177_checked : box12112_28_gram177.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram176_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram177_run box12112_28_gram177_left_eq box12112_28_gram177_right_eq box12112_28_gram178_checked box12112_28_gram179_checked

private def box12112_28_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram176_right.bind (run row12112Orientation.signs 6 0x803282969286863292712130))).map Grid.toRows)
private def box12112_28_gram182_run0 : Option (Grid 12) := box12112_28_gram182_run0Rows.map Grid.ofRows
private theorem box12112_28_gram182_run0_eq : (box12112_28_gram176_right.bind (run row12112Orientation.signs 6 0x803282969286863292712130)) = box12112_28_gram182_run0 := by decide +kernel

private theorem box12112_28_gram182_run : box12112_28_gram176_right.bind (run row12112Orientation.signs 6 0x803282969286863292712130) = box12112_28_gram182_run0 :=
  box12112_28_gram182_run0_eq

def box12112_28_gram182 : Tree 12 := .close 6 0x803282969286863292712130
private theorem box12112_28_gram182_checked : box12112_28_gram182.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram176_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram182_run (by decide +kernel)

def box12112_28_gram176 : Tree 12 := .split 0 0x0 2 3 (65499201282187) box12112_28_gram177 box12112_28_gram182
private theorem box12112_28_gram176_checked : box12112_28_gram176.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram174_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram176_run box12112_28_gram176_left_eq box12112_28_gram176_right_eq box12112_28_gram177_checked box12112_28_gram182_checked

def box12112_28_gram174 : Tree 12 := .split 2 0x86737263 2 8 (-139632807724321) box12112_28_gram175 box12112_28_gram176
private theorem box12112_28_gram174_checked : box12112_28_gram174.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram172_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram174_run box12112_28_gram174_left_eq box12112_28_gram174_right_eq box12112_28_gram175_checked box12112_28_gram176_checked

def box12112_28_gram172 : Tree 12 := .split 7 0x9271917261307283726360322130 3 6 (-49615230648674) box12112_28_gram173 box12112_28_gram174
theorem box12112_28_gram172_checked : box12112_28_gram172.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram94_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram172_run box12112_28_gram172_left_eq box12112_28_gram172_right_eq box12112_28_gram173_checked box12112_28_gram174_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
