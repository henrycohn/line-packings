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
private theorem box27686_10_gram1098_run : box27686_10_gram1097_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram1097_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram1097_left

private def box27686_10_gram1098_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1097_left 0 0 1 7 (-36099589911175) false).map Grid.toRows)
private def box27686_10_gram1098_left : Option (Grid 12) := box27686_10_gram1098_leftRows.map Grid.ofRows
private theorem box27686_10_gram1098_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1097_left 0 0 1 7 (-36099589911175) false = box27686_10_gram1098_left := by decide +kernel

private def box27686_10_gram1098_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1097_left 0 0 1 7 (-36099589911175) true).map Grid.toRows)
private def box27686_10_gram1098_right : Option (Grid 12) := box27686_10_gram1098_rightRows.map Grid.ofRows
private theorem box27686_10_gram1098_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1097_left 0 0 1 7 (-36099589911175) true = box27686_10_gram1098_right := by decide +kernel

private def box27686_10_gram1099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1098_left.bind (run row27686Orientation.signs 19 0xa187a1847184817487a1a48187418490408184718490984084a78173807387a1a47187317031))).map Grid.toRows)
private def box27686_10_gram1099_run0 : Option (Grid 12) := box27686_10_gram1099_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1099_run0_eq : (box27686_10_gram1098_left.bind (run row27686Orientation.signs 19 0xa187a1847184817487a1a48187418490408184718490984084a78173807387a1a47187317031)) = box27686_10_gram1099_run0 := by decide +kernel

private theorem box27686_10_gram1099_run : box27686_10_gram1098_left.bind (run row27686Orientation.signs 19 0xa187a1847184817487a1a48187418490408184718490984084a78173807387a1a47187317031) = box27686_10_gram1099_run0 :=
  box27686_10_gram1099_run0_eq

def box27686_10_gram1099 : Tree 12 := .close 19 0xa187a1847184817487a1a48187418490408184718490984084a78173807387a1a47187317031
private theorem box27686_10_gram1099_checked : box27686_10_gram1099.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1098_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1099_run (by decide +kernel)

private def box27686_10_gram1100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1098_right.bind (run row27686Orientation.signs 10 0xa0819230a273807387a1a0739143a37143717031))).map Grid.toRows)
private def box27686_10_gram1100_run0 : Option (Grid 12) := box27686_10_gram1100_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1100_run0_eq : (box27686_10_gram1098_right.bind (run row27686Orientation.signs 10 0xa0819230a273807387a1a0739143a37143717031)) = box27686_10_gram1100_run0 := by decide +kernel

private theorem box27686_10_gram1100_run : box27686_10_gram1098_right.bind (run row27686Orientation.signs 10 0xa0819230a273807387a1a0739143a37143717031) = box27686_10_gram1100_run0 :=
  box27686_10_gram1100_run0_eq

private def box27686_10_gram1100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1100_run0 0 0 3 7 (121668042112067) false).map Grid.toRows)
private def box27686_10_gram1100_left : Option (Grid 12) := box27686_10_gram1100_leftRows.map Grid.ofRows
private theorem box27686_10_gram1100_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1100_run0 0 0 3 7 (121668042112067) false = box27686_10_gram1100_left := by decide +kernel

private def box27686_10_gram1100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1100_run0 0 0 3 7 (121668042112067) true).map Grid.toRows)
private def box27686_10_gram1100_right : Option (Grid 12) := box27686_10_gram1100_rightRows.map Grid.ofRows
private theorem box27686_10_gram1100_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1100_run0 0 0 3 7 (121668042112067) true = box27686_10_gram1100_right := by decide +kernel

private def box27686_10_gram1101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1100_left.bind (run row27686Orientation.signs 3 0x327098307031))).map Grid.toRows)
private def box27686_10_gram1101_run0 : Option (Grid 12) := box27686_10_gram1101_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1101_run0_eq : (box27686_10_gram1100_left.bind (run row27686Orientation.signs 3 0x327098307031)) = box27686_10_gram1101_run0 := by decide +kernel

private theorem box27686_10_gram1101_run : box27686_10_gram1100_left.bind (run row27686Orientation.signs 3 0x327098307031) = box27686_10_gram1101_run0 :=
  box27686_10_gram1101_run0_eq

private def box27686_10_gram1101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1101_run0 0 0 1 10 (77369874984234) false).map Grid.toRows)
private def box27686_10_gram1101_left : Option (Grid 12) := box27686_10_gram1101_leftRows.map Grid.ofRows
private theorem box27686_10_gram1101_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1101_run0 0 0 1 10 (77369874984234) false = box27686_10_gram1101_left := by decide +kernel

private def box27686_10_gram1101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1101_run0 0 0 1 10 (77369874984234) true).map Grid.toRows)
private def box27686_10_gram1101_right : Option (Grid 12) := box27686_10_gram1101_rightRows.map Grid.ofRows
private theorem box27686_10_gram1101_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1101_run0 0 0 1 10 (77369874984234) true = box27686_10_gram1101_right := by decide +kernel

private def box27686_10_gram1102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1101_left.bind (run row27686Orientation.signs 32 0x647221a04297b197b062b781a27192a021a06320b183a08170814081a971a2719831903184903270b398b19397839183817321738073607287a184a1708198319830b0a8a983b783918384738173807387a175a1a471a371))).map Grid.toRows)
private def box27686_10_gram1102_run0 : Option (Grid 12) := box27686_10_gram1102_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1102_run0_eq : (box27686_10_gram1101_left.bind (run row27686Orientation.signs 32 0x647221a04297b197b062b781a27192a021a06320b183a08170814081a971a2719831903184903270b398b19397839183817321738073607287a184a1708198319830b0a8a983b783918384738173807387a175a1a471a371)) = box27686_10_gram1102_run0 := by decide +kernel

private def box27686_10_gram1102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1102_run0.bind (run row27686Orientation.signs 12 0x647221a04297b197b062b781a27192a021a06320b183a081))).map Grid.toRows)
private def box27686_10_gram1102_run32 : Option (Grid 12) := box27686_10_gram1102_run32Rows.map Grid.ofRows
private theorem box27686_10_gram1102_run32_eq : (box27686_10_gram1102_run0.bind (run row27686Orientation.signs 12 0x647221a04297b197b062b781a27192a021a06320b183a081)) = box27686_10_gram1102_run32 := by decide +kernel

private theorem box27686_10_gram1102_run : box27686_10_gram1101_left.bind (run row27686Orientation.signs 44 0x647221a04297b197b062b781a27192a021a06320b183a08170814081a971a2719831903184903270b398b19397839183817321738073607287a184a1708198319830b0a8a983b783918384738173807387a175a1a471a371) = box27686_10_gram1102_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x647221a04297b197b062b781a27192a021a06320b183a08170814081a971a2719831903184903270b398b19397839183817321738073607287a184a1708198319830b0a8a983b783918384738173807387a175a1a471a371 box27686_10_gram1102_run0_eq (box27686_10_gram1102_run32_eq)

private def box27686_10_gram1102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1102_run32 0 0 1 7 (-27541572074431) false).map Grid.toRows)
private def box27686_10_gram1102_left : Option (Grid 12) := box27686_10_gram1102_leftRows.map Grid.ofRows
private theorem box27686_10_gram1102_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1102_run32 0 0 1 7 (-27541572074431) false = box27686_10_gram1102_left := by decide +kernel

private def box27686_10_gram1102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1102_run32 0 0 1 7 (-27541572074431) true).map Grid.toRows)
private def box27686_10_gram1102_right : Option (Grid 12) := box27686_10_gram1102_rightRows.map Grid.ofRows
private theorem box27686_10_gram1102_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1102_run32 0 0 1 7 (-27541572074431) true = box27686_10_gram1102_right := by decide +kernel

private def box27686_10_gram1103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1102_left.bind (run row27686Orientation.signs 30 0x80b990b8b072b781b2818271874121a08490b1809840b098b297b1979783918382738173a073807387a184a1b7819871a471a371a271974187317031))).map Grid.toRows)
private def box27686_10_gram1103_run0 : Option (Grid 12) := box27686_10_gram1103_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1103_run0_eq : (box27686_10_gram1102_left.bind (run row27686Orientation.signs 30 0x80b990b8b072b781b2818271874121a08490b1809840b098b297b1979783918382738173a073807387a184a1b7819871a471a371a271974187317031)) = box27686_10_gram1103_run0 := by decide +kernel

private theorem box27686_10_gram1103_run : box27686_10_gram1102_left.bind (run row27686Orientation.signs 30 0x80b990b8b072b781b2818271874121a08490b1809840b098b297b1979783918382738173a073807387a184a1b7819871a471a371a271974187317031) = box27686_10_gram1103_run0 :=
  box27686_10_gram1103_run0_eq

def box27686_10_gram1103 : Tree 12 := .close 30 0x80b990b8b072b781b2818271874121a08490b1809840b098b297b1979783918382738173a073807387a184a1b7819871a471a371a271974187317031
private theorem box27686_10_gram1103_checked : box27686_10_gram1103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1102_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1103_run (by decide +kernel)

private def box27686_10_gram1104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1102_right.bind (run row27686Orientation.signs 32 0x7683867387637692967263729762637192a0768086b960a996b861a5a685765396728571a27192a021a0327086406320a983a07380736453607287a175a184a1a971a4715471a371637153714371a271765197317031))).map Grid.toRows)
private def box27686_10_gram1104_run0 : Option (Grid 12) := box27686_10_gram1104_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1104_run0_eq : (box27686_10_gram1102_right.bind (run row27686Orientation.signs 32 0x7683867387637692967263729762637192a0768086b960a996b861a5a685765396728571a27192a021a0327086406320a983a07380736453607287a175a184a1a971a4715471a371637153714371a271765197317031)) = box27686_10_gram1104_run0 := by decide +kernel

private def box27686_10_gram1104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1104_run0.bind (run row27686Orientation.signs 11 0x7683867387637692967263729762637192a0768086b9))).map Grid.toRows)
private def box27686_10_gram1104_run32 : Option (Grid 12) := box27686_10_gram1104_run32Rows.map Grid.ofRows
private theorem box27686_10_gram1104_run32_eq : (box27686_10_gram1104_run0.bind (run row27686Orientation.signs 11 0x7683867387637692967263729762637192a0768086b9)) = box27686_10_gram1104_run32 := by decide +kernel

private theorem box27686_10_gram1104_run : box27686_10_gram1102_right.bind (run row27686Orientation.signs 43 0x7683867387637692967263729762637192a0768086b960a996b861a5a685765396728571a27192a021a0327086406320a983a07380736453607287a175a184a1a971a4715471a371637153714371a271765197317031) = box27686_10_gram1104_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x7683867387637692967263729762637192a0768086b960a996b861a5a685765396728571a27192a021a0327086406320a983a07380736453607287a175a184a1a971a4715471a371637153714371a271765197317031 box27686_10_gram1104_run0_eq (box27686_10_gram1104_run32_eq)

def box27686_10_gram1104 : Tree 12 := .close 43 0x7683867387637692967263729762637192a0768086b960a996b861a5a685765396728571a27192a021a0327086406320a983a07380736453607287a175a184a1a971a4715471a371637153714371a271765197317031
private theorem box27686_10_gram1104_checked : box27686_10_gram1104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1102_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1104_run (by decide +kernel)

def box27686_10_gram1102 : Tree 12 := .split 44 0x647221a04297b197b062b781a27192a021a06320b183a08170814081a971a2719831903184903270b398b19397839183817321738073607287a184a1708198319830b0a8a983b783918384738173807387a175a1a471a371 1 7 (-27541572074431) box27686_10_gram1103 box27686_10_gram1104
private theorem box27686_10_gram1102_checked : box27686_10_gram1102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1101_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1102_run box27686_10_gram1102_left_eq box27686_10_gram1102_right_eq box27686_10_gram1103_checked box27686_10_gram1104_checked

private def box27686_10_gram1105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1101_right.bind (run row27686Orientation.signs 3 0x8473817375a1))).map Grid.toRows)
private def box27686_10_gram1105_run0 : Option (Grid 12) := box27686_10_gram1105_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1105_run0_eq : (box27686_10_gram1101_right.bind (run row27686Orientation.signs 3 0x8473817375a1)) = box27686_10_gram1105_run0 := by decide +kernel

private theorem box27686_10_gram1105_run : box27686_10_gram1101_right.bind (run row27686Orientation.signs 3 0x8473817375a1) = box27686_10_gram1105_run0 :=
  box27686_10_gram1105_run0_eq

private def box27686_10_gram1105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1105_run0 0 0 1 7 (-27541572074431) false).map Grid.toRows)
private def box27686_10_gram1105_left : Option (Grid 12) := box27686_10_gram1105_leftRows.map Grid.ofRows
private theorem box27686_10_gram1105_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1105_run0 0 0 1 7 (-27541572074431) false = box27686_10_gram1105_left := by decide +kernel

private def box27686_10_gram1105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1105_run0 0 0 1 7 (-27541572074431) true).map Grid.toRows)
private def box27686_10_gram1105_right : Option (Grid 12) := box27686_10_gram1105_rightRows.map Grid.ofRows
private theorem box27686_10_gram1105_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1105_run0 0 0 1 7 (-27541572074431) true = box27686_10_gram1105_right := by decide +kernel

private def box27686_10_gram1106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1105_left.bind (run row27686Orientation.signs 32 0x8760762086b960a996b8a68580739672857197418741854192a08490a980a94098408640917497839183817380736453647287a142a1a08140818471547153714371a2719031849098406320918381732173a0738073607287a175a184a1a471a371637176517031))).map Grid.toRows)
private def box27686_10_gram1106_run0 : Option (Grid 12) := box27686_10_gram1106_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1106_run0_eq : (box27686_10_gram1105_left.bind (run row27686Orientation.signs 32 0x8760762086b960a996b8a68580739672857197418741854192a08490a980a94098408640917497839183817380736453647287a142a1a08140818471547153714371a2719031849098406320918381732173a0738073607287a175a184a1a471a371637176517031)) = box27686_10_gram1106_run0 := by decide +kernel

private def box27686_10_gram1106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1106_run0.bind (run row27686Orientation.signs 20 0x8760762086b960a996b8a68580739672857197418741854192a08490a980a9409840864091749783))).map Grid.toRows)
private def box27686_10_gram1106_run32 : Option (Grid 12) := box27686_10_gram1106_run32Rows.map Grid.ofRows
private theorem box27686_10_gram1106_run32_eq : (box27686_10_gram1106_run0.bind (run row27686Orientation.signs 20 0x8760762086b960a996b8a68580739672857197418741854192a08490a980a9409840864091749783)) = box27686_10_gram1106_run32 := by decide +kernel

private theorem box27686_10_gram1106_run : box27686_10_gram1105_left.bind (run row27686Orientation.signs 52 0x8760762086b960a996b8a68580739672857197418741854192a08490a980a94098408640917497839183817380736453647287a142a1a08140818471547153714371a2719031849098406320918381732173a0738073607287a175a184a1a471a371637176517031) = box27686_10_gram1106_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x8760762086b960a996b8a68580739672857197418741854192a08490a980a94098408640917497839183817380736453647287a142a1a08140818471547153714371a2719031849098406320918381732173a0738073607287a175a184a1a471a371637176517031 box27686_10_gram1106_run0_eq (box27686_10_gram1106_run32_eq)

def box27686_10_gram1106 : Tree 12 := .close 52 0x8760762086b960a996b8a68580739672857197418741854192a08490a980a94098408640917497839183817380736453647287a142a1a08140818471547153714371a2719031849098406320918381732173a0738073607287a175a184a1a471a371637176517031
private theorem box27686_10_gram1106_checked : box27686_10_gram1106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1105_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1106_run (by decide +kernel)

private def box27686_10_gram1107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1105_right.bind (run row27686Orientation.signs 32 0x86b996b8864086b996b8645360728640634086b996b86453769296726472607292a08640634086b996b84297645376929672a27192a086406340632021a7647260726453914376929672a271954192a0439096b8b0a821a79783a2714051983186406320427381732173807364536472607287a184a150a1a9715471537176514051973150318490327098306320a98342738173a073807350739143a072607287a175a184a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_10_gram1107_run0 : Option (Grid 12) := box27686_10_gram1107_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1107_run0_eq : (box27686_10_gram1105_right.bind (run row27686Orientation.signs 32 0x86b996b8864086b996b8645360728640634086b996b86453769296726472607292a08640634086b996b84297645376929672a27192a086406340632021a7647260726453914376929672a271954192a0439096b8b0a821a79783a2714051983186406320427381732173807364536472607287a184a150a1a9715471537176514051973150318490327098306320a98342738173a073807350739143a072607287a175a184a1a4715471a3716371537143717031)) = box27686_10_gram1107_run0 := by decide +kernel

private def box27686_10_gram1107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1107_run0.bind (run row27686Orientation.signs 32 0x86b996b8864086b996b8645360728640634086b996b86453769296726472607292a08640634086b996b84297645376929672a27192a086406340632021a7647260726453914376929672a271954192a0439096b8b0a821a79783a2714051983186406320427381732173807364536472607287a1))).map Grid.toRows)
private def box27686_10_gram1107_run32 : Option (Grid 12) := box27686_10_gram1107_run32Rows.map Grid.ofRows
private theorem box27686_10_gram1107_run32_eq : (box27686_10_gram1107_run0.bind (run row27686Orientation.signs 32 0x86b996b8864086b996b8645360728640634086b996b86453769296726472607292a08640634086b996b84297645376929672a27192a086406340632021a7647260726453914376929672a271954192a0439096b8b0a821a79783a2714051983186406320427381732173807364536472607287a1)) = box27686_10_gram1107_run32 := by decide +kernel

private def box27686_10_gram1107_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1107_run32.bind (run row27686Orientation.signs 26 0x86b996b8864086b996b8645360728640634086b996b86453769296726472607292a08640634086b996b84297645376929672a271))).map Grid.toRows)
private def box27686_10_gram1107_run64 : Option (Grid 12) := box27686_10_gram1107_run64Rows.map Grid.ofRows
private theorem box27686_10_gram1107_run64_eq : (box27686_10_gram1107_run32.bind (run row27686Orientation.signs 26 0x86b996b8864086b996b8645360728640634086b996b86453769296726472607292a08640634086b996b84297645376929672a271)) = box27686_10_gram1107_run64 := by decide +kernel

private theorem box27686_10_gram1107_run : box27686_10_gram1105_right.bind (run row27686Orientation.signs 90 0x86b996b8864086b996b8645360728640634086b996b86453769296726472607292a08640634086b996b84297645376929672a27192a086406340632021a7647260726453914376929672a271954192a0439096b8b0a821a79783a2714051983186406320427381732173807364536472607287a184a150a1a9715471537176514051973150318490327098306320a98342738173a073807350739143a072607287a175a184a1a4715471a3716371537143717031) = box27686_10_gram1107_run64 :=
  run_from_eq row27686Orientation.signs 32 58 0x86b996b8864086b996b8645360728640634086b996b86453769296726472607292a08640634086b996b84297645376929672a27192a086406340632021a7647260726453914376929672a271954192a0439096b8b0a821a79783a2714051983186406320427381732173807364536472607287a184a150a1a9715471537176514051973150318490327098306320a98342738173a073807350739143a072607287a175a184a1a4715471a3716371537143717031 box27686_10_gram1107_run0_eq (run_from_eq row27686Orientation.signs 32 26 0x86b996b8864086b996b8645360728640634086b996b86453769296726472607292a08640634086b996b84297645376929672a27192a086406340632021a7647260726453914376929672a271954192a0439096b8b0a821a79783a2714051983186406320427381732173807364536472607287a1 box27686_10_gram1107_run32_eq (box27686_10_gram1107_run64_eq))

private def box27686_10_gram1107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1107_run64 0 0 3 7 (115657203646740) false).map Grid.toRows)
private def box27686_10_gram1107_left : Option (Grid 12) := box27686_10_gram1107_leftRows.map Grid.ofRows
private theorem box27686_10_gram1107_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1107_run64 0 0 3 7 (115657203646740) false = box27686_10_gram1107_left := by decide +kernel

private def box27686_10_gram1107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1107_run64 0 0 3 7 (115657203646740) true).map Grid.toRows)
private def box27686_10_gram1107_right : Option (Grid 12) := box27686_10_gram1107_rightRows.map Grid.ofRows
private theorem box27686_10_gram1107_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1107_run64 0 0 3 7 (115657203646740) true = box27686_10_gram1107_right := by decide +kernel

private def box27686_10_gram1108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1107_left.bind (run row27686Orientation.signs 32 0x764176216490648086b996b860a821a764a561a5a685a6539672607263528571a27140519831503192a021a0849063703270864086b996b832a7a983857352738173a0738073975376536453a0726072a371537170313270))).map Grid.toRows)
private def box27686_10_gram1108_run0 : Option (Grid 12) := box27686_10_gram1108_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1108_run0_eq : (box27686_10_gram1107_left.bind (run row27686Orientation.signs 32 0x764176216490648086b996b860a821a764a561a5a685a6539672607263528571a27140519831503192a021a0849063703270864086b996b832a7a983857352738173a0738073975376536453a0726072a371537170313270)) = box27686_10_gram1108_run0 := by decide +kernel

private def box27686_10_gram1108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1108_run0.bind (run row27686Orientation.signs 12 0x764176216490648086b996b860a821a764a561a5a685a653))).map Grid.toRows)
private def box27686_10_gram1108_run32 : Option (Grid 12) := box27686_10_gram1108_run32Rows.map Grid.ofRows
private theorem box27686_10_gram1108_run32_eq : (box27686_10_gram1108_run0.bind (run row27686Orientation.signs 12 0x764176216490648086b996b860a821a764a561a5a685a653)) = box27686_10_gram1108_run32 := by decide +kernel

private theorem box27686_10_gram1108_run : box27686_10_gram1107_left.bind (run row27686Orientation.signs 44 0x764176216490648086b996b860a821a764a561a5a685a6539672607263528571a27140519831503192a021a0849063703270864086b996b832a7a983857352738173a0738073975376536453a0726072a371537170313270) = box27686_10_gram1108_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x764176216490648086b996b860a821a764a561a5a685a6539672607263528571a27140519831503192a021a0849063703270864086b996b832a7a983857352738173a0738073975376536453a0726072a371537170313270 box27686_10_gram1108_run0_eq (box27686_10_gram1108_run32_eq)

def box27686_10_gram1108 : Tree 12 := .close 44 0x764176216490648086b996b860a821a764a561a5a685a6539672607263528571a27140519831503192a021a0849063703270864086b996b832a7a983857352738173a0738073975376536453a0726072a371537170313270
private theorem box27686_10_gram1108_checked : box27686_10_gram1108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1107_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1108_run (by decide +kernel)

private def box27686_10_gram1109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1107_right.bind (run row27686Orientation.signs 32 0x21b8b198b297b19798b62186b17676858675617582658573827352738173b792769261829672615287a152a1b7818571a27182719831973192a082a0b1a03270213086b996b8b09832a7b197a983b783978391838173a07380739043b7929672a072a9719871a3715371437197317031))).map Grid.toRows)
private def box27686_10_gram1109_run0 : Option (Grid 12) := box27686_10_gram1109_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1109_run0_eq : (box27686_10_gram1107_right.bind (run row27686Orientation.signs 32 0x21b8b198b297b19798b62186b17676858675617582658573827352738173b792769261829672615287a152a1b7818571a27182719831973192a082a0b1a03270213086b996b8b09832a7b197a983b783978391838173a07380739043b7929672a072a9719871a3715371437197317031)) = box27686_10_gram1109_run0 := by decide +kernel

private def box27686_10_gram1109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1109_run0.bind (run row27686Orientation.signs 24 0x21b8b198b297b19798b62186b17676858675617582658573827352738173b792769261829672615287a152a1b7818571))).map Grid.toRows)
private def box27686_10_gram1109_run32 : Option (Grid 12) := box27686_10_gram1109_run32Rows.map Grid.ofRows
private theorem box27686_10_gram1109_run32_eq : (box27686_10_gram1109_run0.bind (run row27686Orientation.signs 24 0x21b8b198b297b19798b62186b17676858675617582658573827352738173b792769261829672615287a152a1b7818571)) = box27686_10_gram1109_run32 := by decide +kernel

private theorem box27686_10_gram1109_run : box27686_10_gram1107_right.bind (run row27686Orientation.signs 56 0x21b8b198b297b19798b62186b17676858675617582658573827352738173b792769261829672615287a152a1b7818571a27182719831973192a082a0b1a03270213086b996b8b09832a7b197a983b783978391838173a07380739043b7929672a072a9719871a3715371437197317031) = box27686_10_gram1109_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x21b8b198b297b19798b62186b17676858675617582658573827352738173b792769261829672615287a152a1b7818571a27182719831973192a082a0b1a03270213086b996b8b09832a7b197a983b783978391838173a07380739043b7929672a072a9719871a3715371437197317031 box27686_10_gram1109_run0_eq (box27686_10_gram1109_run32_eq)

def box27686_10_gram1109 : Tree 12 := .close 56 0x21b8b198b297b19798b62186b17676858675617582658573827352738173b792769261829672615287a152a1b7818571a27182719831973192a082a0b1a03270213086b996b8b09832a7b197a983b783978391838173a07380739043b7929672a072a9719871a3715371437197317031
private theorem box27686_10_gram1109_checked : box27686_10_gram1109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1107_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1109_run (by decide +kernel)

def box27686_10_gram1107 : Tree 12 := .split 90 0x86b996b8864086b996b8645360728640634086b996b86453769296726472607292a08640634086b996b84297645376929672a27192a086406340632021a7647260726453914376929672a271954192a0439096b8b0a821a79783a2714051983186406320427381732173807364536472607287a184a150a1a9715471537176514051973150318490327098306320a98342738173a073807350739143a072607287a175a184a1a4715471a3716371537143717031 3 7 (115657203646740) box27686_10_gram1108 box27686_10_gram1109
private theorem box27686_10_gram1107_checked : box27686_10_gram1107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1105_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1107_run box27686_10_gram1107_left_eq box27686_10_gram1107_right_eq box27686_10_gram1108_checked box27686_10_gram1109_checked

def box27686_10_gram1105 : Tree 12 := .split 3 0x8473817375a1 1 7 (-27541572074431) box27686_10_gram1106 box27686_10_gram1107
private theorem box27686_10_gram1105_checked : box27686_10_gram1105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1101_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1105_run box27686_10_gram1105_left_eq box27686_10_gram1105_right_eq box27686_10_gram1106_checked box27686_10_gram1107_checked

def box27686_10_gram1101 : Tree 12 := .split 3 0x327098307031 1 10 (77369874984234) box27686_10_gram1102 box27686_10_gram1105
private theorem box27686_10_gram1101_checked : box27686_10_gram1101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1100_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1101_run box27686_10_gram1101_left_eq box27686_10_gram1101_right_eq box27686_10_gram1102_checked box27686_10_gram1105_checked

private def box27686_10_gram1110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1100_right.bind (run row27686Orientation.signs 32 0xb197b072b781b281b780b197b072b281b780b197b072b781b780b197b072b781b281b780b197b072b781b281b098b1978273b781b197b781b197978387a1b781b297b197b183b781708198319731903192a0a98021803270b398b197b18391838173807387a1b781a0817081a971a2718271983197319031a980b1802180b398b098b197b78397838173807387a19831b0a882a7918382738173807398713271973187317031))).map Grid.toRows)
private def box27686_10_gram1110_run0 : Option (Grid 12) := box27686_10_gram1110_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1110_run0_eq : (box27686_10_gram1100_right.bind (run row27686Orientation.signs 32 0xb197b072b781b281b780b197b072b281b780b197b072b781b780b197b072b781b281b780b197b072b781b281b098b1978273b781b197b781b197978387a1b781b297b197b183b781708198319731903192a0a98021803270b398b197b18391838173807387a1b781a0817081a971a2718271983197319031a980b1802180b398b098b197b78397838173807387a19831b0a882a7918382738173807398713271973187317031)) = box27686_10_gram1110_run0 := by decide +kernel

private def box27686_10_gram1110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1110_run0.bind (run row27686Orientation.signs 32 0xb197b072b781b281b780b197b072b281b780b197b072b781b780b197b072b781b281b780b197b072b781b281b098b1978273b781b197b781b197978387a1b781b297b197b183b781708198319731903192a0a98021803270b398b197b18391838173807387a1))).map Grid.toRows)
private def box27686_10_gram1110_run32 : Option (Grid 12) := box27686_10_gram1110_run32Rows.map Grid.ofRows
private theorem box27686_10_gram1110_run32_eq : (box27686_10_gram1110_run0.bind (run row27686Orientation.signs 32 0xb197b072b781b281b780b197b072b281b780b197b072b781b780b197b072b781b281b780b197b072b781b281b098b1978273b781b197b781b197978387a1b781b297b197b183b781708198319731903192a0a98021803270b398b197b18391838173807387a1)) = box27686_10_gram1110_run32 := by decide +kernel

private def box27686_10_gram1110_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1110_run32.bind (run row27686Orientation.signs 19 0xb197b072b781b281b780b197b072b281b780b197b072b781b780b197b072b781b281b780b197))).map Grid.toRows)
private def box27686_10_gram1110_run64 : Option (Grid 12) := box27686_10_gram1110_run64Rows.map Grid.ofRows
private theorem box27686_10_gram1110_run64_eq : (box27686_10_gram1110_run32.bind (run row27686Orientation.signs 19 0xb197b072b781b281b780b197b072b281b780b197b072b781b780b197b072b781b281b780b197)) = box27686_10_gram1110_run64 := by decide +kernel

private theorem box27686_10_gram1110_run : box27686_10_gram1100_right.bind (run row27686Orientation.signs 83 0xb197b072b781b281b780b197b072b281b780b197b072b781b780b197b072b781b281b780b197b072b781b281b098b1978273b781b197b781b197978387a1b781b297b197b183b781708198319731903192a0a98021803270b398b197b18391838173807387a1b781a0817081a971a2718271983197319031a980b1802180b398b098b197b78397838173807387a19831b0a882a7918382738173807398713271973187317031) = box27686_10_gram1110_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0xb197b072b781b281b780b197b072b281b780b197b072b781b780b197b072b781b281b780b197b072b781b281b098b1978273b781b197b781b197978387a1b781b297b197b183b781708198319731903192a0a98021803270b398b197b18391838173807387a1b781a0817081a971a2718271983197319031a980b1802180b398b098b197b78397838173807387a19831b0a882a7918382738173807398713271973187317031 box27686_10_gram1110_run0_eq (run_from_eq row27686Orientation.signs 32 19 0xb197b072b781b281b780b197b072b281b780b197b072b781b780b197b072b781b281b780b197b072b781b281b098b1978273b781b197b781b197978387a1b781b297b197b183b781708198319731903192a0a98021803270b398b197b18391838173807387a1 box27686_10_gram1110_run32_eq (box27686_10_gram1110_run64_eq))

private def box27686_10_gram1110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1110_run64 0 0 1 10 (77369874984234) false).map Grid.toRows)
private def box27686_10_gram1110_left : Option (Grid 12) := box27686_10_gram1110_leftRows.map Grid.ofRows
private theorem box27686_10_gram1110_left_eq : splitChild? row27686Orientation.signs box27686_10_gram1110_run64 0 0 1 10 (77369874984234) false = box27686_10_gram1110_left := by decide +kernel

private def box27686_10_gram1110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram1110_run64 0 0 1 10 (77369874984234) true).map Grid.toRows)
private def box27686_10_gram1110_right : Option (Grid 12) := box27686_10_gram1110_rightRows.map Grid.ofRows
private theorem box27686_10_gram1110_right_eq : splitChild? row27686Orientation.signs box27686_10_gram1110_run64 0 0 1 10 (77369874984234) true = box27686_10_gram1110_right := by decide +kernel

private def box27686_10_gram1111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1110_left.bind (run row27686Orientation.signs 21 0x907397b2b792b2a1ba81b781ba7192a0a980b1802180b098b19797839183718382738173807387a1a081))).map Grid.toRows)
private def box27686_10_gram1111_run0 : Option (Grid 12) := box27686_10_gram1111_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1111_run0_eq : (box27686_10_gram1110_left.bind (run row27686Orientation.signs 21 0x907397b2b792b2a1ba81b781ba7192a0a980b1802180b098b19797839183718382738173807387a1a081)) = box27686_10_gram1111_run0 := by decide +kernel

private theorem box27686_10_gram1111_run : box27686_10_gram1110_left.bind (run row27686Orientation.signs 21 0x907397b2b792b2a1ba81b781ba7192a0a980b1802180b098b19797839183718382738173807387a1a081) = box27686_10_gram1111_run0 :=
  box27686_10_gram1111_run0_eq

def box27686_10_gram1111 : Tree 12 := .close 21 0x907397b2b792b2a1ba81b781ba7192a0a980b1802180b098b19797839183718382738173807387a1a081
private theorem box27686_10_gram1111_checked : box27686_10_gram1111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1110_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1111_run (by decide +kernel)

private def box27686_10_gram1112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram1110_right.bind (run row27686Orientation.signs 15 0x90b8b072b781b2a0b1a0ba80b0988073b07287a1b781b281a081ba71b780))).map Grid.toRows)
private def box27686_10_gram1112_run0 : Option (Grid 12) := box27686_10_gram1112_run0Rows.map Grid.ofRows
private theorem box27686_10_gram1112_run0_eq : (box27686_10_gram1110_right.bind (run row27686Orientation.signs 15 0x90b8b072b781b2a0b1a0ba80b0988073b07287a1b781b281a081ba71b780)) = box27686_10_gram1112_run0 := by decide +kernel

private theorem box27686_10_gram1112_run : box27686_10_gram1110_right.bind (run row27686Orientation.signs 15 0x90b8b072b781b2a0b1a0ba80b0988073b07287a1b781b281a081ba71b780) = box27686_10_gram1112_run0 :=
  box27686_10_gram1112_run0_eq

def box27686_10_gram1112 : Tree 12 := .close 15 0x90b8b072b781b2a0b1a0ba80b0988073b07287a1b781b281a081ba71b780
private theorem box27686_10_gram1112_checked : box27686_10_gram1112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1110_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram1112_run (by decide +kernel)

def box27686_10_gram1110 : Tree 12 := .split 83 0xb197b072b781b281b780b197b072b281b780b197b072b781b780b197b072b781b281b780b197b072b781b281b098b1978273b781b197b781b197978387a1b781b297b197b183b781708198319731903192a0a98021803270b398b197b18391838173807387a1b781a0817081a971a2718271983197319031a980b1802180b398b098b197b78397838173807387a19831b0a882a7918382738173807398713271973187317031 1 10 (77369874984234) box27686_10_gram1111 box27686_10_gram1112
private theorem box27686_10_gram1110_checked : box27686_10_gram1110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1100_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1110_run box27686_10_gram1110_left_eq box27686_10_gram1110_right_eq box27686_10_gram1111_checked box27686_10_gram1112_checked

def box27686_10_gram1100 : Tree 12 := .split 10 0xa0819230a273807387a1a0739143a37143717031 3 7 (121668042112067) box27686_10_gram1101 box27686_10_gram1110
private theorem box27686_10_gram1100_checked : box27686_10_gram1100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1098_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1100_run box27686_10_gram1100_left_eq box27686_10_gram1100_right_eq box27686_10_gram1101_checked box27686_10_gram1110_checked

def box27686_10_gram1098 : Tree 12 := .split 0 0x0 1 7 (-36099589911175) box27686_10_gram1099 box27686_10_gram1100
theorem box27686_10_gram1098_checked : box27686_10_gram1098.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram1097_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram1098_run box27686_10_gram1098_left_eq box27686_10_gram1098_right_eq box27686_10_gram1099_checked box27686_10_gram1100_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
