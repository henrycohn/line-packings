module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8141 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8141_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8141Pattern row8141Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box8141_5_start : Option (Grid 12) := box8141_5_startRows.map Grid.ofRows
private theorem box8141_5_start_eq : (some (angleStart row8141Pattern row8141Cuts (205635062673177, 206004498580110))) = box8141_5_start := by decide +kernel

private def box8141_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_5_start.bind (run row8141Orientation.signs 14 0xb3988397b2a5a285402185ba87b9a9b8b49872949674a17491425142))).map Grid.toRows)
private def box8141_5_gram0_run0 : Option (Grid 12) := box8141_5_gram0_run0Rows.map Grid.ofRows
private theorem box8141_5_gram0_run0_eq : (box8141_5_start.bind (run row8141Orientation.signs 14 0xb3988397b2a5a285402185ba87b9a9b8b49872949674a17491425142)) = box8141_5_gram0_run0 := by decide +kernel

private theorem box8141_5_gram0_run : box8141_5_start.bind (run row8141Orientation.signs 14 0xb3988397b2a5a285402185ba87b9a9b8b49872949674a17491425142) = box8141_5_gram0_run0 :=
  box8141_5_gram0_run0_eq

private def box8141_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_5_gram0_run0 0 0 1 9 (116345879972849) false).map Grid.toRows)
private def box8141_5_gram0_left : Option (Grid 12) := box8141_5_gram0_leftRows.map Grid.ofRows
private theorem box8141_5_gram0_left_eq : splitChild? row8141Orientation.signs box8141_5_gram0_run0 0 0 1 9 (116345879972849) false = box8141_5_gram0_left := by decide +kernel

private def box8141_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_5_gram0_run0 0 0 1 9 (116345879972849) true).map Grid.toRows)
private def box8141_5_gram0_right : Option (Grid 12) := box8141_5_gram0_rightRows.map Grid.ofRows
private theorem box8141_5_gram0_right_eq : splitChild? row8141Orientation.signs box8141_5_gram0_run0 0 0 1 9 (116345879972849) true = box8141_5_gram0_right := by decide +kernel

private def box8141_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_5_gram0_left.bind (run row8141Orientation.signs 7 0x76b996b776b996b776b9b1948194))).map Grid.toRows)
private def box8141_5_gram1_run0 : Option (Grid 12) := box8141_5_gram1_run0Rows.map Grid.ofRows
private theorem box8141_5_gram1_run0_eq : (box8141_5_gram0_left.bind (run row8141Orientation.signs 7 0x76b996b776b996b776b9b1948194)) = box8141_5_gram1_run0 := by decide +kernel

private theorem box8141_5_gram1_run : box8141_5_gram0_left.bind (run row8141Orientation.signs 7 0x76b996b776b996b776b9b1948194) = box8141_5_gram1_run0 :=
  box8141_5_gram1_run0_eq

private def box8141_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_5_gram1_run0 0 0 1 7 (78765876866771) false).map Grid.toRows)
private def box8141_5_gram1_left : Option (Grid 12) := box8141_5_gram1_leftRows.map Grid.ofRows
private theorem box8141_5_gram1_left_eq : splitChild? row8141Orientation.signs box8141_5_gram1_run0 0 0 1 7 (78765876866771) false = box8141_5_gram1_left := by decide +kernel

private def box8141_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_5_gram1_run0 0 0 1 7 (78765876866771) true).map Grid.toRows)
private def box8141_5_gram1_right : Option (Grid 12) := box8141_5_gram1_rightRows.map Grid.ofRows
private theorem box8141_5_gram1_right_eq : splitChild? row8141Orientation.signs box8141_5_gram1_run0 0 0 1 7 (78765876866771) true = box8141_5_gram1_right := by decide +kernel

private def box8141_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_5_gram1_left.bind (run row8141Orientation.signs 3 0x96b776b996b7))).map Grid.toRows)
private def box8141_5_gram2_run0 : Option (Grid 12) := box8141_5_gram2_run0Rows.map Grid.ofRows
private theorem box8141_5_gram2_run0_eq : (box8141_5_gram1_left.bind (run row8141Orientation.signs 3 0x96b776b996b7)) = box8141_5_gram2_run0 := by decide +kernel

private theorem box8141_5_gram2_run : box8141_5_gram1_left.bind (run row8141Orientation.signs 3 0x96b776b996b7) = box8141_5_gram2_run0 :=
  box8141_5_gram2_run0_eq

private def box8141_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_5_gram2_run0 0 0 1 9 (71516570669218) false).map Grid.toRows)
private def box8141_5_gram2_left : Option (Grid 12) := box8141_5_gram2_leftRows.map Grid.ofRows
private theorem box8141_5_gram2_left_eq : splitChild? row8141Orientation.signs box8141_5_gram2_run0 0 0 1 9 (71516570669218) false = box8141_5_gram2_left := by decide +kernel

private def box8141_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_5_gram2_run0 0 0 1 9 (71516570669218) true).map Grid.toRows)
private def box8141_5_gram2_right : Option (Grid 12) := box8141_5_gram2_rightRows.map Grid.ofRows
private theorem box8141_5_gram2_right_eq : splitChild? row8141Orientation.signs box8141_5_gram2_run0 0 0 1 9 (71516570669218) true = box8141_5_gram2_right := by decide +kernel

private def box8141_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_5_gram2_left.bind (run row8141Orientation.signs 3 0x97b676919671))).map Grid.toRows)
private def box8141_5_gram3_run0 : Option (Grid 12) := box8141_5_gram3_run0Rows.map Grid.ofRows
private theorem box8141_5_gram3_run0_eq : (box8141_5_gram2_left.bind (run row8141Orientation.signs 3 0x97b676919671)) = box8141_5_gram3_run0 := by decide +kernel

private theorem box8141_5_gram3_run : box8141_5_gram2_left.bind (run row8141Orientation.signs 3 0x97b676919671) = box8141_5_gram3_run0 :=
  box8141_5_gram3_run0_eq

def box8141_5_gram3 : Tree 12 := .close 3 0x97b676919671
private theorem box8141_5_gram3_checked : box8141_5_gram3.checkToFrom row8141Orientation.signs (fun _ => false) box8141_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box8141_5_gram3_run (by decide +kernel)

private def box8141_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_5_gram2_right.bind (run row8141Orientation.signs 3 0x96b776b9b198))).map Grid.toRows)
private def box8141_5_gram4_run0 : Option (Grid 12) := box8141_5_gram4_run0Rows.map Grid.ofRows
private theorem box8141_5_gram4_run0_eq : (box8141_5_gram2_right.bind (run row8141Orientation.signs 3 0x96b776b9b198)) = box8141_5_gram4_run0 := by decide +kernel

private theorem box8141_5_gram4_run : box8141_5_gram2_right.bind (run row8141Orientation.signs 3 0x96b776b9b198) = box8141_5_gram4_run0 :=
  box8141_5_gram4_run0_eq

private def box8141_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_5_gram4_run0 0 0 1 7 (48874715552228) false).map Grid.toRows)
private def box8141_5_gram4_left : Option (Grid 12) := box8141_5_gram4_leftRows.map Grid.ofRows
private theorem box8141_5_gram4_left_eq : splitChild? row8141Orientation.signs box8141_5_gram4_run0 0 0 1 7 (48874715552228) false = box8141_5_gram4_left := by decide +kernel

private def box8141_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_5_gram4_run0 0 0 1 7 (48874715552228) true).map Grid.toRows)
private def box8141_5_gram4_right : Option (Grid 12) := box8141_5_gram4_rightRows.map Grid.ofRows
private theorem box8141_5_gram4_right_eq : splitChild? row8141Orientation.signs box8141_5_gram4_run0 0 0 1 7 (48874715552228) true = box8141_5_gram4_right := by decide +kernel

private def box8141_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_5_gram4_left.bind (run row8141Orientation.signs 4 0x769196b776919671))).map Grid.toRows)
private def box8141_5_gram5_run0 : Option (Grid 12) := box8141_5_gram5_run0Rows.map Grid.ofRows
private theorem box8141_5_gram5_run0_eq : (box8141_5_gram4_left.bind (run row8141Orientation.signs 4 0x769196b776919671)) = box8141_5_gram5_run0 := by decide +kernel

private theorem box8141_5_gram5_run : box8141_5_gram4_left.bind (run row8141Orientation.signs 4 0x769196b776919671) = box8141_5_gram5_run0 :=
  box8141_5_gram5_run0_eq

def box8141_5_gram5 : Tree 12 := .close 4 0x769196b776919671
private theorem box8141_5_gram5_checked : box8141_5_gram5.checkToFrom row8141Orientation.signs (fun _ => false) box8141_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box8141_5_gram5_run (by decide +kernel)

private def box8141_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_5_gram4_right.bind (run row8141Orientation.signs 32 0x6052504265b15091607165215490519021909250b1306520b3105198509890b7b097807476b1809150914091b071907190418041903151b891b7b197b1739073b062607140717031))).map Grid.toRows)
private def box8141_5_gram6_run0 : Option (Grid 12) := box8141_5_gram6_run0Rows.map Grid.ofRows
private theorem box8141_5_gram6_run0_eq : (box8141_5_gram4_right.bind (run row8141Orientation.signs 32 0x6052504265b15091607165215490519021909250b1306520b3105198509890b7b097807476b1809150914091b071907190418041903151b891b7b197b1739073b062607140717031)) = box8141_5_gram6_run0 := by decide +kernel

private def box8141_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_5_gram6_run0.bind (run row8141Orientation.signs 4 0x6052504265b15091))).map Grid.toRows)
private def box8141_5_gram6_run32 : Option (Grid 12) := box8141_5_gram6_run32Rows.map Grid.ofRows
private theorem box8141_5_gram6_run32_eq : (box8141_5_gram6_run0.bind (run row8141Orientation.signs 4 0x6052504265b15091)) = box8141_5_gram6_run32 := by decide +kernel

private theorem box8141_5_gram6_run : box8141_5_gram4_right.bind (run row8141Orientation.signs 36 0x6052504265b15091607165215490519021909250b1306520b3105198509890b7b097807476b1809150914091b071907190418041903151b891b7b197b1739073b062607140717031) = box8141_5_gram6_run32 :=
  run_from_eq row8141Orientation.signs 32 4 0x6052504265b15091607165215490519021909250b1306520b3105198509890b7b097807476b1809150914091b071907190418041903151b891b7b197b1739073b062607140717031 box8141_5_gram6_run0_eq (box8141_5_gram6_run32_eq)

def box8141_5_gram6 : Tree 12 := .close 36 0x6052504265b15091607165215490519021909250b1306520b3105198509890b7b097807476b1809150914091b071907190418041903151b891b7b197b1739073b062607140717031
private theorem box8141_5_gram6_checked : box8141_5_gram6.checkToFrom row8141Orientation.signs (fun _ => false) box8141_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box8141_5_gram6_run (by decide +kernel)

def box8141_5_gram4 : Tree 12 := .split 3 0x96b776b9b198 1 7 (48874715552228) box8141_5_gram5 box8141_5_gram6
private theorem box8141_5_gram4_checked : box8141_5_gram4.checkToFrom row8141Orientation.signs (fun _ => false) box8141_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box8141_5_gram4_run box8141_5_gram4_left_eq box8141_5_gram4_right_eq box8141_5_gram5_checked box8141_5_gram6_checked

def box8141_5_gram2 : Tree 12 := .split 3 0x96b776b996b7 1 9 (71516570669218) box8141_5_gram3 box8141_5_gram4
private theorem box8141_5_gram2_checked : box8141_5_gram2.checkToFrom row8141Orientation.signs (fun _ => false) box8141_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box8141_5_gram2_run box8141_5_gram2_left_eq box8141_5_gram2_right_eq box8141_5_gram3_checked box8141_5_gram4_checked

private def box8141_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_5_gram1_right.bind (run row8141Orientation.signs 21 0x51b8b1734371713070317130703171307031713096b790737031713076b996b7703176b996b781747143))).map Grid.toRows)
private def box8141_5_gram7_run0 : Option (Grid 12) := box8141_5_gram7_run0Rows.map Grid.ofRows
private theorem box8141_5_gram7_run0_eq : (box8141_5_gram1_right.bind (run row8141Orientation.signs 21 0x51b8b1734371713070317130703171307031713096b790737031713076b996b7703176b996b781747143)) = box8141_5_gram7_run0 := by decide +kernel

private theorem box8141_5_gram7_run : box8141_5_gram1_right.bind (run row8141Orientation.signs 21 0x51b8b1734371713070317130703171307031713096b790737031713076b996b7703176b996b781747143) = box8141_5_gram7_run0 :=
  box8141_5_gram7_run0_eq

private def box8141_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_5_gram7_run0 0 0 1 9 (71516570669218) false).map Grid.toRows)
private def box8141_5_gram7_left : Option (Grid 12) := box8141_5_gram7_leftRows.map Grid.ofRows
private theorem box8141_5_gram7_left_eq : splitChild? row8141Orientation.signs box8141_5_gram7_run0 0 0 1 9 (71516570669218) false = box8141_5_gram7_left := by decide +kernel

private def box8141_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_5_gram7_run0 0 0 1 9 (71516570669218) true).map Grid.toRows)
private def box8141_5_gram7_right : Option (Grid 12) := box8141_5_gram7_rightRows.map Grid.ofRows
private theorem box8141_5_gram7_right_eq : splitChild? row8141Orientation.signs box8141_5_gram7_run0 0 0 1 9 (71516570669218) true = box8141_5_gram7_right := by decide +kernel

private def box8141_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_5_gram7_left.bind (run row8141Orientation.signs 18 0x931091b7b197b1969085b19450948074986496b154918091409196419041804190314031))).map Grid.toRows)
private def box8141_5_gram8_run0 : Option (Grid 12) := box8141_5_gram8_run0Rows.map Grid.ofRows
private theorem box8141_5_gram8_run0_eq : (box8141_5_gram7_left.bind (run row8141Orientation.signs 18 0x931091b7b197b1969085b19450948074986496b154918091409196419041804190314031)) = box8141_5_gram8_run0 := by decide +kernel

private theorem box8141_5_gram8_run : box8141_5_gram7_left.bind (run row8141Orientation.signs 18 0x931091b7b197b1969085b19450948074986496b154918091409196419041804190314031) = box8141_5_gram8_run0 :=
  box8141_5_gram8_run0_eq

def box8141_5_gram8 : Tree 12 := .close 18 0x931091b7b197b1969085b19450948074986496b154918091409196419041804190314031
private theorem box8141_5_gram8_checked : box8141_5_gram8.checkToFrom row8141Orientation.signs (fun _ => false) box8141_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box8141_5_gram8_run (by decide +kernel)

private def box8141_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_5_gram7_right.bind (run row8141Orientation.signs 7 0x32102140b1984091903170314031))).map Grid.toRows)
private def box8141_5_gram9_run0 : Option (Grid 12) := box8141_5_gram9_run0Rows.map Grid.ofRows
private theorem box8141_5_gram9_run0_eq : (box8141_5_gram7_right.bind (run row8141Orientation.signs 7 0x32102140b1984091903170314031)) = box8141_5_gram9_run0 := by decide +kernel

private theorem box8141_5_gram9_run : box8141_5_gram7_right.bind (run row8141Orientation.signs 7 0x32102140b1984091903170314031) = box8141_5_gram9_run0 :=
  box8141_5_gram9_run0_eq

private def box8141_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_5_gram9_run0 0 0 1 9 (93931225321033) false).map Grid.toRows)
private def box8141_5_gram9_left : Option (Grid 12) := box8141_5_gram9_leftRows.map Grid.ofRows
private theorem box8141_5_gram9_left_eq : splitChild? row8141Orientation.signs box8141_5_gram9_run0 0 0 1 9 (93931225321033) false = box8141_5_gram9_left := by decide +kernel

private def box8141_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_5_gram9_run0 0 0 1 9 (93931225321033) true).map Grid.toRows)
private def box8141_5_gram9_right : Option (Grid 12) := box8141_5_gram9_rightRows.map Grid.ofRows
private theorem box8141_5_gram9_right_eq : splitChild? row8141Orientation.signs box8141_5_gram9_run0 0 0 1 9 (93931225321033) true = box8141_5_gram9_right := by decide +kernel

private def box8141_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_5_gram9_left.bind (run row8141Orientation.signs 12 0x9052509192519051519092105198986496b1964190419031))).map Grid.toRows)
private def box8141_5_gram10_run0 : Option (Grid 12) := box8141_5_gram10_run0Rows.map Grid.ofRows
private theorem box8141_5_gram10_run0_eq : (box8141_5_gram9_left.bind (run row8141Orientation.signs 12 0x9052509192519051519092105198986496b1964190419031)) = box8141_5_gram10_run0 := by decide +kernel

private theorem box8141_5_gram10_run : box8141_5_gram9_left.bind (run row8141Orientation.signs 12 0x9052509192519051519092105198986496b1964190419031) = box8141_5_gram10_run0 :=
  box8141_5_gram10_run0_eq

def box8141_5_gram10 : Tree 12 := .close 12 0x9052509192519051519092105198986496b1964190419031
private theorem box8141_5_gram10_checked : box8141_5_gram10.checkToFrom row8141Orientation.signs (fun _ => false) box8141_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box8141_5_gram10_run (by decide +kernel)

private def box8141_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_5_gram9_right.bind (run row8141Orientation.signs 32 0x721072b621b6b2a5b173a2b12170a1b8b19872b6a1b581b5b2a5a285b394b473b173519051b890b782b6b085b394b473b17380915091b2615190219090b792a5a285b085b394b473b173b06281b9519882b6b276b3946074b473b17376b1509180417240b394b473b1734031b3948074b4737243439140919031703172307130))).map Grid.toRows)
private def box8141_5_gram11_run0 : Option (Grid 12) := box8141_5_gram11_run0Rows.map Grid.ofRows
private theorem box8141_5_gram11_run0_eq : (box8141_5_gram9_right.bind (run row8141Orientation.signs 32 0x721072b621b6b2a5b173a2b12170a1b8b19872b6a1b581b5b2a5a285b394b473b173519051b890b782b6b085b394b473b17380915091b2615190219090b792a5a285b085b394b473b173b06281b9519882b6b276b3946074b473b17376b1509180417240b394b473b1734031b3948074b4737243439140919031703172307130)) = box8141_5_gram11_run0 := by decide +kernel

private def box8141_5_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_5_gram11_run0.bind (run row8141Orientation.signs 32 0x721072b621b6b2a5b173a2b12170a1b8b19872b6a1b581b5b2a5a285b394b473b173519051b890b782b6b085b394b473b17380915091b2615190219090b792a5))).map Grid.toRows)
private def box8141_5_gram11_run32 : Option (Grid 12) := box8141_5_gram11_run32Rows.map Grid.ofRows
private theorem box8141_5_gram11_run32_eq : (box8141_5_gram11_run0.bind (run row8141Orientation.signs 32 0x721072b621b6b2a5b173a2b12170a1b8b19872b6a1b581b5b2a5a285b394b473b173519051b890b782b6b085b394b473b17380915091b2615190219090b792a5)) = box8141_5_gram11_run32 := by decide +kernel

private theorem box8141_5_gram11_run : box8141_5_gram9_right.bind (run row8141Orientation.signs 64 0x721072b621b6b2a5b173a2b12170a1b8b19872b6a1b581b5b2a5a285b394b473b173519051b890b782b6b085b394b473b17380915091b2615190219090b792a5a285b085b394b473b173b06281b9519882b6b276b3946074b473b17376b1509180417240b394b473b1734031b3948074b4737243439140919031703172307130) = box8141_5_gram11_run32 :=
  run_from_eq row8141Orientation.signs 32 32 0x721072b621b6b2a5b173a2b12170a1b8b19872b6a1b581b5b2a5a285b394b473b173519051b890b782b6b085b394b473b17380915091b2615190219090b792a5a285b085b394b473b173b06281b9519882b6b276b3946074b473b17376b1509180417240b394b473b1734031b3948074b4737243439140919031703172307130 box8141_5_gram11_run0_eq (box8141_5_gram11_run32_eq)

def box8141_5_gram11 : Tree 12 := .close 64 0x721072b621b6b2a5b173a2b12170a1b8b19872b6a1b581b5b2a5a285b394b473b173519051b890b782b6b085b394b473b17380915091b2615190219090b792a5a285b085b394b473b173b06281b9519882b6b276b3946074b473b17376b1509180417240b394b473b1734031b3948074b4737243439140919031703172307130
private theorem box8141_5_gram11_checked : box8141_5_gram11.checkToFrom row8141Orientation.signs (fun _ => false) box8141_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box8141_5_gram11_run (by decide +kernel)

def box8141_5_gram9 : Tree 12 := .split 7 0x32102140b1984091903170314031 1 9 (93931225321033) box8141_5_gram10 box8141_5_gram11
private theorem box8141_5_gram9_checked : box8141_5_gram9.checkToFrom row8141Orientation.signs (fun _ => false) box8141_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box8141_5_gram9_run box8141_5_gram9_left_eq box8141_5_gram9_right_eq box8141_5_gram10_checked box8141_5_gram11_checked

def box8141_5_gram7 : Tree 12 := .split 21 0x51b8b1734371713070317130703171307031713096b790737031713076b996b7703176b996b781747143 1 9 (71516570669218) box8141_5_gram8 box8141_5_gram9
private theorem box8141_5_gram7_checked : box8141_5_gram7.checkToFrom row8141Orientation.signs (fun _ => false) box8141_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box8141_5_gram7_run box8141_5_gram7_left_eq box8141_5_gram7_right_eq box8141_5_gram8_checked box8141_5_gram9_checked

def box8141_5_gram1 : Tree 12 := .split 7 0x76b996b776b996b776b9b1948194 1 7 (78765876866771) box8141_5_gram2 box8141_5_gram7
private theorem box8141_5_gram1_checked : box8141_5_gram1.checkToFrom row8141Orientation.signs (fun _ => false) box8141_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box8141_5_gram1_run box8141_5_gram1_left_eq box8141_5_gram1_right_eq box8141_5_gram2_checked box8141_5_gram7_checked

private def box8141_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_5_gram0_right.bind (run row8141Orientation.signs 5 0x76b996b776b996b776b9))).map Grid.toRows)
private def box8141_5_gram12_run0 : Option (Grid 12) := box8141_5_gram12_run0Rows.map Grid.ofRows
private theorem box8141_5_gram12_run0_eq : (box8141_5_gram0_right.bind (run row8141Orientation.signs 5 0x76b996b776b996b776b9)) = box8141_5_gram12_run0 := by decide +kernel

private theorem box8141_5_gram12_run : box8141_5_gram0_right.bind (run row8141Orientation.signs 5 0x76b996b776b996b776b9) = box8141_5_gram12_run0 :=
  box8141_5_gram12_run0_eq

private def box8141_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_5_gram12_run0 0 0 1 7 (76185270255076) false).map Grid.toRows)
private def box8141_5_gram12_left : Option (Grid 12) := box8141_5_gram12_leftRows.map Grid.ofRows
private theorem box8141_5_gram12_left_eq : splitChild? row8141Orientation.signs box8141_5_gram12_run0 0 0 1 7 (76185270255076) false = box8141_5_gram12_left := by decide +kernel

private def box8141_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_5_gram12_run0 0 0 1 7 (76185270255076) true).map Grid.toRows)
private def box8141_5_gram12_right : Option (Grid 12) := box8141_5_gram12_rightRows.map Grid.ofRows
private theorem box8141_5_gram12_right_eq : splitChild? row8141Orientation.signs box8141_5_gram12_run0 0 0 1 7 (76185270255076) true = box8141_5_gram12_right := by decide +kernel

private def box8141_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_5_gram12_left.bind (run row8141Orientation.signs 5 0x96b776b996b776b996b7))).map Grid.toRows)
private def box8141_5_gram13_run0 : Option (Grid 12) := box8141_5_gram13_run0Rows.map Grid.ofRows
private theorem box8141_5_gram13_run0_eq : (box8141_5_gram12_left.bind (run row8141Orientation.signs 5 0x96b776b996b776b996b7)) = box8141_5_gram13_run0 := by decide +kernel

private theorem box8141_5_gram13_run : box8141_5_gram12_left.bind (run row8141Orientation.signs 5 0x96b776b996b776b996b7) = box8141_5_gram13_run0 :=
  box8141_5_gram13_run0_eq

private def box8141_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_5_gram13_run0 0 0 1 9 (161175189276479) false).map Grid.toRows)
private def box8141_5_gram13_left : Option (Grid 12) := box8141_5_gram13_leftRows.map Grid.ofRows
private theorem box8141_5_gram13_left_eq : splitChild? row8141Orientation.signs box8141_5_gram13_run0 0 0 1 9 (161175189276479) false = box8141_5_gram13_left := by decide +kernel

private def box8141_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_5_gram13_run0 0 0 1 9 (161175189276479) true).map Grid.toRows)
private def box8141_5_gram13_right : Option (Grid 12) := box8141_5_gram13_rightRows.map Grid.ofRows
private theorem box8141_5_gram13_right_eq : splitChild? row8141Orientation.signs box8141_5_gram13_run0 0 0 1 9 (161175189276479) true = box8141_5_gram13_right := by decide +kernel

private theorem box8141_5_gram14_run : box8141_5_gram13_left.bind (run row8141Orientation.signs 0 0x0) = box8141_5_gram13_left :=
  run_from_zero row8141Orientation.signs 0 box8141_5_gram13_left

private def box8141_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_5_gram13_left 0 0 1 7 (47584412246381) false).map Grid.toRows)
private def box8141_5_gram14_left : Option (Grid 12) := box8141_5_gram14_leftRows.map Grid.ofRows
private theorem box8141_5_gram14_left_eq : splitChild? row8141Orientation.signs box8141_5_gram13_left 0 0 1 7 (47584412246381) false = box8141_5_gram14_left := by decide +kernel

private def box8141_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_5_gram13_left 0 0 1 7 (47584412246381) true).map Grid.toRows)
private def box8141_5_gram14_right : Option (Grid 12) := box8141_5_gram14_rightRows.map Grid.ofRows
private theorem box8141_5_gram14_right_eq : splitChild? row8141Orientation.signs box8141_5_gram13_left 0 0 1 7 (47584412246381) true = box8141_5_gram14_right := by decide +kernel

private def box8141_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_5_gram14_left.bind (run row8141Orientation.signs 11 0x21303210217472b6b2a5a28582b6b276724040717031))).map Grid.toRows)
private def box8141_5_gram15_run0 : Option (Grid 12) := box8141_5_gram15_run0Rows.map Grid.ofRows
private theorem box8141_5_gram15_run0_eq : (box8141_5_gram14_left.bind (run row8141Orientation.signs 11 0x21303210217472b6b2a5a28582b6b276724040717031)) = box8141_5_gram15_run0 := by decide +kernel

private theorem box8141_5_gram15_run : box8141_5_gram14_left.bind (run row8141Orientation.signs 11 0x21303210217472b6b2a5a28582b6b276724040717031) = box8141_5_gram15_run0 :=
  box8141_5_gram15_run0_eq

private def box8141_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_5_gram15_run0 0 0 1 9 (138760534624664) false).map Grid.toRows)
private def box8141_5_gram15_left : Option (Grid 12) := box8141_5_gram15_leftRows.map Grid.ofRows
private theorem box8141_5_gram15_left_eq : splitChild? row8141Orientation.signs box8141_5_gram15_run0 0 0 1 9 (138760534624664) false = box8141_5_gram15_left := by decide +kernel

private def box8141_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_5_gram15_run0 0 0 1 9 (138760534624664) true).map Grid.toRows)
private def box8141_5_gram15_right : Option (Grid 12) := box8141_5_gram15_rightRows.map Grid.ofRows
private theorem box8141_5_gram15_right_eq : splitChild? row8141Orientation.signs box8141_5_gram15_run0 0 0 1 9 (138760534624664) true = box8141_5_gram15_right := by decide +kernel

private def box8141_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_5_gram15_left.bind (run row8141Orientation.signs 32 0x764274324271726143212130321076b974a896b772b642b6b4962176b2a56174876496712130321076b974a8b59896b7a29772b6b2a592a5a28561949864967172612130321085ba87b976b9a9b8b59896b782b6b2766194217498647691967176b996b772b6b2a5a28576b996b782b6b27676b996b1b197b19421303210))).map Grid.toRows)
private def box8141_5_gram16_run0 : Option (Grid 12) := box8141_5_gram16_run0Rows.map Grid.ofRows
private theorem box8141_5_gram16_run0_eq : (box8141_5_gram15_left.bind (run row8141Orientation.signs 32 0x764274324271726143212130321076b974a896b772b642b6b4962176b2a56174876496712130321076b974a8b59896b7a29772b6b2a592a5a28561949864967172612130321085ba87b976b9a9b8b59896b782b6b2766194217498647691967176b996b772b6b2a5a28576b996b782b6b27676b996b1b197b19421303210)) = box8141_5_gram16_run0 := by decide +kernel

private def box8141_5_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_5_gram16_run0.bind (run row8141Orientation.signs 31 0x764274324271726143212130321076b974a896b772b642b6b4962176b2a56174876496712130321076b974a8b59896b7a29772b6b2a592a5a28561949864))).map Grid.toRows)
private def box8141_5_gram16_run32 : Option (Grid 12) := box8141_5_gram16_run32Rows.map Grid.ofRows
private theorem box8141_5_gram16_run32_eq : (box8141_5_gram16_run0.bind (run row8141Orientation.signs 31 0x764274324271726143212130321076b974a896b772b642b6b4962176b2a56174876496712130321076b974a8b59896b7a29772b6b2a592a5a28561949864)) = box8141_5_gram16_run32 := by decide +kernel

private theorem box8141_5_gram16_run : box8141_5_gram15_left.bind (run row8141Orientation.signs 63 0x764274324271726143212130321076b974a896b772b642b6b4962176b2a56174876496712130321076b974a8b59896b7a29772b6b2a592a5a28561949864967172612130321085ba87b976b9a9b8b59896b782b6b2766194217498647691967176b996b772b6b2a5a28576b996b782b6b27676b996b1b197b19421303210) = box8141_5_gram16_run32 :=
  run_from_eq row8141Orientation.signs 32 31 0x764274324271726143212130321076b974a896b772b642b6b4962176b2a56174876496712130321076b974a8b59896b7a29772b6b2a592a5a28561949864967172612130321085ba87b976b9a9b8b59896b782b6b2766194217498647691967176b996b772b6b2a5a28576b996b782b6b27676b996b1b197b19421303210 box8141_5_gram16_run0_eq (box8141_5_gram16_run32_eq)

def box8141_5_gram16 : Tree 12 := .close 63 0x764274324271726143212130321076b974a896b772b642b6b4962176b2a56174876496712130321076b974a8b59896b7a29772b6b2a592a5a28561949864967172612130321085ba87b976b9a9b8b59896b782b6b2766194217498647691967176b996b772b6b2a5a28576b996b782b6b27676b996b1b197b19421303210
private theorem box8141_5_gram16_checked : box8141_5_gram16.checkToFrom row8141Orientation.signs (fun _ => false) box8141_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box8141_5_gram16_run (by decide +kernel)

private def box8141_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_5_gram15_right.bind (run row8141Orientation.signs 1 0xb194))).map Grid.toRows)
private def box8141_5_gram17_run0 : Option (Grid 12) := box8141_5_gram17_run0Rows.map Grid.ofRows
private theorem box8141_5_gram17_run0_eq : (box8141_5_gram15_right.bind (run row8141Orientation.signs 1 0xb194)) = box8141_5_gram17_run0 := by decide +kernel

private theorem box8141_5_gram17_run : box8141_5_gram15_right.bind (run row8141Orientation.signs 1 0xb194) = box8141_5_gram17_run0 :=
  box8141_5_gram17_run0_eq

private def box8141_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_5_gram17_run0 0 0 1 7 (33283983242033) false).map Grid.toRows)
private def box8141_5_gram17_left : Option (Grid 12) := box8141_5_gram17_leftRows.map Grid.ofRows
private theorem box8141_5_gram17_left_eq : splitChild? row8141Orientation.signs box8141_5_gram17_run0 0 0 1 7 (33283983242033) false = box8141_5_gram17_left := by decide +kernel

private def box8141_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_5_gram17_run0 0 0 1 7 (33283983242033) true).map Grid.toRows)
private def box8141_5_gram17_right : Option (Grid 12) := box8141_5_gram17_rightRows.map Grid.ofRows
private theorem box8141_5_gram17_right_eq : splitChild? row8141Orientation.signs box8141_5_gram17_run0 0 0 1 7 (33283983242033) true = box8141_5_gram17_right := by decide +kernel

private def box8141_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_5_gram17_left.bind (run row8141Orientation.signs 32 0xb2a5a295a28582649263637276b1427163212130321085baa9b8b59872b6b27682b5b2a5217498649671726196b7a29772b6b276b2a592a5a285617476b172612130321082b6b276617476b121303210b197b1946174217476b1b47121306320321072b6b496b2a5a2856174217476b196b782b6b276617476b160717240b19740717031))).map Grid.toRows)
private def box8141_5_gram18_run0 : Option (Grid 12) := box8141_5_gram18_run0Rows.map Grid.ofRows
private theorem box8141_5_gram18_run0_eq : (box8141_5_gram17_left.bind (run row8141Orientation.signs 32 0xb2a5a295a28582649263637276b1427163212130321085baa9b8b59872b6b27682b5b2a5217498649671726196b7a29772b6b276b2a592a5a285617476b172612130321082b6b276617476b121303210b197b1946174217476b1b47121306320321072b6b496b2a5a2856174217476b196b782b6b276617476b160717240b19740717031)) = box8141_5_gram18_run0 := by decide +kernel

private def box8141_5_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_5_gram18_run0.bind (run row8141Orientation.signs 32 0xb2a5a295a28582649263637276b1427163212130321085baa9b8b59872b6b27682b5b2a5217498649671726196b7a29772b6b276b2a592a5a285617476b1726121303210))).map Grid.toRows)
private def box8141_5_gram18_run32 : Option (Grid 12) := box8141_5_gram18_run32Rows.map Grid.ofRows
private theorem box8141_5_gram18_run32_eq : (box8141_5_gram18_run0.bind (run row8141Orientation.signs 32 0xb2a5a295a28582649263637276b1427163212130321085baa9b8b59872b6b27682b5b2a5217498649671726196b7a29772b6b276b2a592a5a285617476b1726121303210)) = box8141_5_gram18_run32 := by decide +kernel

private def box8141_5_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_5_gram18_run32.bind (run row8141Orientation.signs 2 0xb2a5a295))).map Grid.toRows)
private def box8141_5_gram18_run64 : Option (Grid 12) := box8141_5_gram18_run64Rows.map Grid.ofRows
private theorem box8141_5_gram18_run64_eq : (box8141_5_gram18_run32.bind (run row8141Orientation.signs 2 0xb2a5a295)) = box8141_5_gram18_run64 := by decide +kernel

private theorem box8141_5_gram18_run : box8141_5_gram17_left.bind (run row8141Orientation.signs 66 0xb2a5a295a28582649263637276b1427163212130321085baa9b8b59872b6b27682b5b2a5217498649671726196b7a29772b6b276b2a592a5a285617476b172612130321082b6b276617476b121303210b197b1946174217476b1b47121306320321072b6b496b2a5a2856174217476b196b782b6b276617476b160717240b19740717031) = box8141_5_gram18_run64 :=
  run_from_eq row8141Orientation.signs 32 34 0xb2a5a295a28582649263637276b1427163212130321085baa9b8b59872b6b27682b5b2a5217498649671726196b7a29772b6b276b2a592a5a285617476b172612130321082b6b276617476b121303210b197b1946174217476b1b47121306320321072b6b496b2a5a2856174217476b196b782b6b276617476b160717240b19740717031 box8141_5_gram18_run0_eq (run_from_eq row8141Orientation.signs 32 2 0xb2a5a295a28582649263637276b1427163212130321085baa9b8b59872b6b27682b5b2a5217498649671726196b7a29772b6b276b2a592a5a285617476b1726121303210 box8141_5_gram18_run32_eq (box8141_5_gram18_run64_eq))

def box8141_5_gram18 : Tree 12 := .close 66 0xb2a5a295a28582649263637276b1427163212130321085baa9b8b59872b6b27682b5b2a5217498649671726196b7a29772b6b276b2a592a5a285617476b172612130321082b6b276617476b121303210b197b1946174217476b1b47121306320321072b6b496b2a5a2856174217476b196b782b6b276617476b160717240b19740717031
private theorem box8141_5_gram18_checked : box8141_5_gram18.checkToFrom row8141Orientation.signs (fun _ => false) box8141_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box8141_5_gram18_run (by decide +kernel)

private def box8141_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_5_gram17_right.bind (run row8141Orientation.signs 12 0x82a7a29782b6b27692a582a5a29592412170724040717031))).map Grid.toRows)
private def box8141_5_gram19_run0 : Option (Grid 12) := box8141_5_gram19_run0Rows.map Grid.ofRows
private theorem box8141_5_gram19_run0_eq : (box8141_5_gram17_right.bind (run row8141Orientation.signs 12 0x82a7a29782b6b27692a582a5a29592412170724040717031)) = box8141_5_gram19_run0 := by decide +kernel

private theorem box8141_5_gram19_run : box8141_5_gram17_right.bind (run row8141Orientation.signs 12 0x82a7a29782b6b27692a582a5a29592412170724040717031) = box8141_5_gram19_run0 :=
  box8141_5_gram19_run0_eq

def box8141_5_gram19 : Tree 12 := .close 12 0x82a7a29782b6b27692a582a5a29592412170724040717031
private theorem box8141_5_gram19_checked : box8141_5_gram19.checkToFrom row8141Orientation.signs (fun _ => false) box8141_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box8141_5_gram19_run (by decide +kernel)

def box8141_5_gram17 : Tree 12 := .split 1 0xb194 1 7 (33283983242033) box8141_5_gram18 box8141_5_gram19
private theorem box8141_5_gram17_checked : box8141_5_gram17.checkToFrom row8141Orientation.signs (fun _ => false) box8141_5_gram15_right = true :=
  Tree.checkToFrom_split_eq box8141_5_gram17_run box8141_5_gram17_left_eq box8141_5_gram17_right_eq box8141_5_gram18_checked box8141_5_gram19_checked

def box8141_5_gram15 : Tree 12 := .split 11 0x21303210217472b6b2a5a28582b6b276724040717031 1 9 (138760534624664) box8141_5_gram16 box8141_5_gram17
private theorem box8141_5_gram15_checked : box8141_5_gram15.checkToFrom row8141Orientation.signs (fun _ => false) box8141_5_gram14_left = true :=
  Tree.checkToFrom_split_eq box8141_5_gram15_run box8141_5_gram15_left_eq box8141_5_gram15_right_eq box8141_5_gram16_checked box8141_5_gram17_checked

private def box8141_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_5_gram14_right.bind (run row8141Orientation.signs 20 0x82a7a29772b6b2a592a582a5a29592412170a29772b6b2a592a5a285213082b6b276724040717031))).map Grid.toRows)
private def box8141_5_gram20_run0 : Option (Grid 12) := box8141_5_gram20_run0Rows.map Grid.ofRows
private theorem box8141_5_gram20_run0_eq : (box8141_5_gram14_right.bind (run row8141Orientation.signs 20 0x82a7a29772b6b2a592a582a5a29592412170a29772b6b2a592a5a285213082b6b276724040717031)) = box8141_5_gram20_run0 := by decide +kernel

private theorem box8141_5_gram20_run : box8141_5_gram14_right.bind (run row8141Orientation.signs 20 0x82a7a29772b6b2a592a582a5a29592412170a29772b6b2a592a5a285213082b6b276724040717031) = box8141_5_gram20_run0 :=
  box8141_5_gram20_run0_eq

def box8141_5_gram20 : Tree 12 := .close 20 0x82a7a29772b6b2a592a582a5a29592412170a29772b6b2a592a5a285213082b6b276724040717031
private theorem box8141_5_gram20_checked : box8141_5_gram20.checkToFrom row8141Orientation.signs (fun _ => false) box8141_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box8141_5_gram20_run (by decide +kernel)

def box8141_5_gram14 : Tree 12 := .split 0 0x0 1 7 (47584412246381) box8141_5_gram15 box8141_5_gram20
private theorem box8141_5_gram14_checked : box8141_5_gram14.checkToFrom row8141Orientation.signs (fun _ => false) box8141_5_gram13_left = true :=
  Tree.checkToFrom_split_eq box8141_5_gram14_run box8141_5_gram14_left_eq box8141_5_gram14_right_eq box8141_5_gram15_checked box8141_5_gram20_checked

private def box8141_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_5_gram13_right.bind (run row8141Orientation.signs 1 0x9041))).map Grid.toRows)
private def box8141_5_gram21_run0 : Option (Grid 12) := box8141_5_gram21_run0Rows.map Grid.ofRows
private theorem box8141_5_gram21_run0_eq : (box8141_5_gram13_right.bind (run row8141Orientation.signs 1 0x9041)) = box8141_5_gram21_run0 := by decide +kernel

private theorem box8141_5_gram21_run : box8141_5_gram13_right.bind (run row8141Orientation.signs 1 0x9041) = box8141_5_gram21_run0 :=
  box8141_5_gram21_run0_eq

private def box8141_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_5_gram21_run0 0 0 1 7 (47002403271711) false).map Grid.toRows)
private def box8141_5_gram21_left : Option (Grid 12) := box8141_5_gram21_leftRows.map Grid.ofRows
private theorem box8141_5_gram21_left_eq : splitChild? row8141Orientation.signs box8141_5_gram21_run0 0 0 1 7 (47002403271711) false = box8141_5_gram21_left := by decide +kernel

private def box8141_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_5_gram21_run0 0 0 1 7 (47002403271711) true).map Grid.toRows)
private def box8141_5_gram21_right : Option (Grid 12) := box8141_5_gram21_rightRows.map Grid.ofRows
private theorem box8141_5_gram21_right_eq : splitChild? row8141Orientation.signs box8141_5_gram21_run0 0 0 1 7 (47002403271711) true = box8141_5_gram21_right := by decide +kernel

private def box8141_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_5_gram21_left.bind (run row8141Orientation.signs 13 0x21303210217472b6b2a5a28582b6b27672402140b19740717031))).map Grid.toRows)
private def box8141_5_gram22_run0 : Option (Grid 12) := box8141_5_gram22_run0Rows.map Grid.ofRows
private theorem box8141_5_gram22_run0_eq : (box8141_5_gram21_left.bind (run row8141Orientation.signs 13 0x21303210217472b6b2a5a28582b6b27672402140b19740717031)) = box8141_5_gram22_run0 := by decide +kernel

private theorem box8141_5_gram22_run : box8141_5_gram21_left.bind (run row8141Orientation.signs 13 0x21303210217472b6b2a5a28582b6b27672402140b19740717031) = box8141_5_gram22_run0 :=
  box8141_5_gram22_run0_eq

private def box8141_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_5_gram22_run0 0 0 1 9 (183589843928294) false).map Grid.toRows)
private def box8141_5_gram22_left : Option (Grid 12) := box8141_5_gram22_leftRows.map Grid.ofRows
private theorem box8141_5_gram22_left_eq : splitChild? row8141Orientation.signs box8141_5_gram22_run0 0 0 1 9 (183589843928294) false = box8141_5_gram22_left := by decide +kernel

private def box8141_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_5_gram22_run0 0 0 1 9 (183589843928294) true).map Grid.toRows)
private def box8141_5_gram22_right : Option (Grid 12) := box8141_5_gram22_rightRows.map Grid.ofRows
private theorem box8141_5_gram22_right_eq : splitChild? row8141Orientation.signs box8141_5_gram22_run0 0 0 1 9 (183589843928294) true = box8141_5_gram22_right := by decide +kernel

private def box8141_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_5_gram22_left.bind (run row8141Orientation.signs 4 0xa1b551b8b1943210))).map Grid.toRows)
private def box8141_5_gram23_run0 : Option (Grid 12) := box8141_5_gram23_run0Rows.map Grid.ofRows
private theorem box8141_5_gram23_run0_eq : (box8141_5_gram22_left.bind (run row8141Orientation.signs 4 0xa1b551b8b1943210)) = box8141_5_gram23_run0 := by decide +kernel

private theorem box8141_5_gram23_run : box8141_5_gram22_left.bind (run row8141Orientation.signs 4 0xa1b551b8b1943210) = box8141_5_gram23_run0 :=
  box8141_5_gram23_run0_eq

private def box8141_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_5_gram23_run0 0 0 1 7 (32992978754698) false).map Grid.toRows)
private def box8141_5_gram23_left : Option (Grid 12) := box8141_5_gram23_leftRows.map Grid.ofRows
private theorem box8141_5_gram23_left_eq : splitChild? row8141Orientation.signs box8141_5_gram23_run0 0 0 1 7 (32992978754698) false = box8141_5_gram23_left := by decide +kernel

private def box8141_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_5_gram23_run0 0 0 1 7 (32992978754698) true).map Grid.toRows)
private def box8141_5_gram23_right : Option (Grid 12) := box8141_5_gram23_rightRows.map Grid.ofRows
private theorem box8141_5_gram23_right_eq : splitChild? row8141Orientation.signs box8141_5_gram23_run0 0 0 1 7 (32992978754698) true = box8141_5_gram23_right := by decide +kernel

private def box8141_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_5_gram23_left.bind (run row8141Orientation.signs 32 0xb2a5a295a28582644271b26192412130321072b621b682b5b2a5b1946174b49276b14271b261924121303210a29772b6b2a592a5b19461742174b49276b1427121303210a29772b6b2a592a5a285b194b49282b6b276b2a5a29576b1924072402130b1972174907440717031))).map Grid.toRows)
private def box8141_5_gram24_run0 : Option (Grid 12) := box8141_5_gram24_run0Rows.map Grid.ofRows
private theorem box8141_5_gram24_run0_eq : (box8141_5_gram23_left.bind (run row8141Orientation.signs 32 0xb2a5a295a28582644271b26192412130321072b621b682b5b2a5b1946174b49276b14271b261924121303210a29772b6b2a592a5b19461742174b49276b1427121303210a29772b6b2a592a5a285b194b49282b6b276b2a5a29576b1924072402130b1972174907440717031)) = box8141_5_gram24_run0 := by decide +kernel

private def box8141_5_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_5_gram24_run0.bind (run row8141Orientation.signs 22 0xb2a5a295a28582644271b26192412130321072b621b682b5b2a5b1946174b49276b14271b261924121303210))).map Grid.toRows)
private def box8141_5_gram24_run32 : Option (Grid 12) := box8141_5_gram24_run32Rows.map Grid.ofRows
private theorem box8141_5_gram24_run32_eq : (box8141_5_gram24_run0.bind (run row8141Orientation.signs 22 0xb2a5a295a28582644271b26192412130321072b621b682b5b2a5b1946174b49276b14271b261924121303210)) = box8141_5_gram24_run32 := by decide +kernel

private theorem box8141_5_gram24_run : box8141_5_gram23_left.bind (run row8141Orientation.signs 54 0xb2a5a295a28582644271b26192412130321072b621b682b5b2a5b1946174b49276b14271b261924121303210a29772b6b2a592a5b19461742174b49276b1427121303210a29772b6b2a592a5a285b194b49282b6b276b2a5a29576b1924072402130b1972174907440717031) = box8141_5_gram24_run32 :=
  run_from_eq row8141Orientation.signs 32 22 0xb2a5a295a28582644271b26192412130321072b621b682b5b2a5b1946174b49276b14271b261924121303210a29772b6b2a592a5b19461742174b49276b1427121303210a29772b6b2a592a5a285b194b49282b6b276b2a5a29576b1924072402130b1972174907440717031 box8141_5_gram24_run0_eq (box8141_5_gram24_run32_eq)

def box8141_5_gram24 : Tree 12 := .close 54 0xb2a5a295a28582644271b26192412130321072b621b682b5b2a5b1946174b49276b14271b261924121303210a29772b6b2a592a5b19461742174b49276b1427121303210a29772b6b2a592a5a285b194b49282b6b276b2a5a29576b1924072402130b1972174907440717031
private theorem box8141_5_gram24_checked : box8141_5_gram24.checkToFrom row8141Orientation.signs (fun _ => false) box8141_5_gram23_left = true :=
  Tree.checkToFrom_close_eq box8141_5_gram24_run (by decide +kernel)

private def box8141_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_5_gram23_right.bind (run row8141Orientation.signs 17 0xba52a271b261b17021707240b19772b6b2a5a2959243b06293714371607140717031))).map Grid.toRows)
private def box8141_5_gram25_run0 : Option (Grid 12) := box8141_5_gram25_run0Rows.map Grid.ofRows
private theorem box8141_5_gram25_run0_eq : (box8141_5_gram23_right.bind (run row8141Orientation.signs 17 0xba52a271b261b17021707240b19772b6b2a5a2959243b06293714371607140717031)) = box8141_5_gram25_run0 := by decide +kernel

private theorem box8141_5_gram25_run : box8141_5_gram23_right.bind (run row8141Orientation.signs 17 0xba52a271b261b17021707240b19772b6b2a5a2959243b06293714371607140717031) = box8141_5_gram25_run0 :=
  box8141_5_gram25_run0_eq

def box8141_5_gram25 : Tree 12 := .close 17 0xba52a271b261b17021707240b19772b6b2a5a2959243b06293714371607140717031
private theorem box8141_5_gram25_checked : box8141_5_gram25.checkToFrom row8141Orientation.signs (fun _ => false) box8141_5_gram23_right = true :=
  Tree.checkToFrom_close_eq box8141_5_gram25_run (by decide +kernel)

def box8141_5_gram23 : Tree 12 := .split 4 0xa1b551b8b1943210 1 7 (32992978754698) box8141_5_gram24 box8141_5_gram25
private theorem box8141_5_gram23_checked : box8141_5_gram23.checkToFrom row8141Orientation.signs (fun _ => false) box8141_5_gram22_left = true :=
  Tree.checkToFrom_split_eq box8141_5_gram23_run box8141_5_gram23_left_eq box8141_5_gram23_right_eq box8141_5_gram24_checked box8141_5_gram25_checked

private def box8141_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_5_gram22_right.bind (run row8141Orientation.signs 1 0x9031))).map Grid.toRows)
private def box8141_5_gram26_run0 : Option (Grid 12) := box8141_5_gram26_run0Rows.map Grid.ofRows
private theorem box8141_5_gram26_run0_eq : (box8141_5_gram22_right.bind (run row8141Orientation.signs 1 0x9031)) = box8141_5_gram26_run0 := by decide +kernel

private theorem box8141_5_gram26_run : box8141_5_gram22_right.bind (run row8141Orientation.signs 1 0x9031) = box8141_5_gram26_run0 :=
  box8141_5_gram26_run0_eq

def box8141_5_gram26 : Tree 12 := .close 1 0x9031
private theorem box8141_5_gram26_checked : box8141_5_gram26.checkToFrom row8141Orientation.signs (fun _ => false) box8141_5_gram22_right = true :=
  Tree.checkToFrom_close_eq box8141_5_gram26_run (by decide +kernel)

def box8141_5_gram22 : Tree 12 := .split 13 0x21303210217472b6b2a5a28582b6b27672402140b19740717031 1 9 (183589843928294) box8141_5_gram23 box8141_5_gram26
private theorem box8141_5_gram22_checked : box8141_5_gram22.checkToFrom row8141Orientation.signs (fun _ => false) box8141_5_gram21_left = true :=
  Tree.checkToFrom_split_eq box8141_5_gram22_run box8141_5_gram22_left_eq box8141_5_gram22_right_eq box8141_5_gram23_checked box8141_5_gram26_checked

private def box8141_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_5_gram21_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_5_gram27_run0 : Option (Grid 12) := box8141_5_gram27_run0Rows.map Grid.ofRows
private theorem box8141_5_gram27_run0_eq : (box8141_5_gram21_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_5_gram27_run0 := by decide +kernel

private theorem box8141_5_gram27_run : box8141_5_gram21_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_5_gram27_run0 :=
  box8141_5_gram27_run0_eq

def box8141_5_gram27 : Tree 12 := .close 1 0x9071
private theorem box8141_5_gram27_checked : box8141_5_gram27.checkToFrom row8141Orientation.signs (fun _ => false) box8141_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box8141_5_gram27_run (by decide +kernel)

def box8141_5_gram21 : Tree 12 := .split 1 0x9041 1 7 (47002403271711) box8141_5_gram22 box8141_5_gram27
private theorem box8141_5_gram21_checked : box8141_5_gram21.checkToFrom row8141Orientation.signs (fun _ => false) box8141_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box8141_5_gram21_run box8141_5_gram21_left_eq box8141_5_gram21_right_eq box8141_5_gram22_checked box8141_5_gram27_checked

def box8141_5_gram13 : Tree 12 := .split 5 0x96b776b996b776b996b7 1 9 (161175189276479) box8141_5_gram14 box8141_5_gram21
private theorem box8141_5_gram13_checked : box8141_5_gram13.checkToFrom row8141Orientation.signs (fun _ => false) box8141_5_gram12_left = true :=
  Tree.checkToFrom_split_eq box8141_5_gram13_run box8141_5_gram13_left_eq box8141_5_gram13_right_eq box8141_5_gram14_checked box8141_5_gram21_checked

private theorem box8141_5_gram28_run : box8141_5_gram12_right.bind (run row8141Orientation.signs 0 0x0) = box8141_5_gram12_right :=
  run_from_zero row8141Orientation.signs 0 box8141_5_gram12_right

private def box8141_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_5_gram12_right 0 0 1 9 (142170997622217) false).map Grid.toRows)
private def box8141_5_gram28_left : Option (Grid 12) := box8141_5_gram28_leftRows.map Grid.ofRows
private theorem box8141_5_gram28_left_eq : splitChild? row8141Orientation.signs box8141_5_gram12_right 0 0 1 9 (142170997622217) false = box8141_5_gram28_left := by decide +kernel

private def box8141_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_5_gram12_right 0 0 1 9 (142170997622217) true).map Grid.toRows)
private def box8141_5_gram28_right : Option (Grid 12) := box8141_5_gram28_rightRows.map Grid.ofRows
private theorem box8141_5_gram28_right_eq : splitChild? row8141Orientation.signs box8141_5_gram12_right 0 0 1 9 (142170997622217) true = box8141_5_gram28_right := by decide +kernel

private def box8141_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_5_gram28_left.bind (run row8141Orientation.signs 2 0x32102140))).map Grid.toRows)
private def box8141_5_gram29_run0 : Option (Grid 12) := box8141_5_gram29_run0Rows.map Grid.ofRows
private theorem box8141_5_gram29_run0_eq : (box8141_5_gram28_left.bind (run row8141Orientation.signs 2 0x32102140)) = box8141_5_gram29_run0 := by decide +kernel

private theorem box8141_5_gram29_run : box8141_5_gram28_left.bind (run row8141Orientation.signs 2 0x32102140) = box8141_5_gram29_run0 :=
  box8141_5_gram29_run0_eq

private def box8141_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_5_gram29_run0 0 0 1 7 (100541614296951) false).map Grid.toRows)
private def box8141_5_gram29_left : Option (Grid 12) := box8141_5_gram29_leftRows.map Grid.ofRows
private theorem box8141_5_gram29_left_eq : splitChild? row8141Orientation.signs box8141_5_gram29_run0 0 0 1 7 (100541614296951) false = box8141_5_gram29_left := by decide +kernel

private def box8141_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_5_gram29_run0 0 0 1 7 (100541614296951) true).map Grid.toRows)
private def box8141_5_gram29_right : Option (Grid 12) := box8141_5_gram29_rightRows.map Grid.ofRows
private theorem box8141_5_gram29_right_eq : splitChild? row8141Orientation.signs box8141_5_gram29_run0 0 0 1 7 (100541614296951) true = box8141_5_gram29_right := by decide +kernel

private def box8141_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_5_gram29_left.bind (run row8141Orientation.signs 22 0x219551b2b2619241217051b872b6b2a5a285b194b17382b6b276b394b47372407230b394b473437140717031))).map Grid.toRows)
private def box8141_5_gram30_run0 : Option (Grid 12) := box8141_5_gram30_run0Rows.map Grid.ofRows
private theorem box8141_5_gram30_run0_eq : (box8141_5_gram29_left.bind (run row8141Orientation.signs 22 0x219551b2b2619241217051b872b6b2a5a285b194b17382b6b276b394b47372407230b394b473437140717031)) = box8141_5_gram30_run0 := by decide +kernel

private theorem box8141_5_gram30_run : box8141_5_gram29_left.bind (run row8141Orientation.signs 22 0x219551b2b2619241217051b872b6b2a5a285b194b17382b6b276b394b47372407230b394b473437140717031) = box8141_5_gram30_run0 :=
  box8141_5_gram30_run0_eq

def box8141_5_gram30 : Tree 12 := .close 22 0x219551b2b2619241217051b872b6b2a5a285b194b17382b6b276b394b47372407230b394b473437140717031
private theorem box8141_5_gram30_checked : box8141_5_gram30.checkToFrom row8141Orientation.signs (fun _ => false) box8141_5_gram29_left = true :=
  Tree.checkToFrom_close_eq box8141_5_gram30_run (by decide +kernel)

private def box8141_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_5_gram29_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_5_gram31_run0 : Option (Grid 12) := box8141_5_gram31_run0Rows.map Grid.ofRows
private theorem box8141_5_gram31_run0_eq : (box8141_5_gram29_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_5_gram31_run0 := by decide +kernel

private theorem box8141_5_gram31_run : box8141_5_gram29_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_5_gram31_run0 :=
  box8141_5_gram31_run0_eq

def box8141_5_gram31 : Tree 12 := .close 1 0x9071
private theorem box8141_5_gram31_checked : box8141_5_gram31.checkToFrom row8141Orientation.signs (fun _ => false) box8141_5_gram29_right = true :=
  Tree.checkToFrom_close_eq box8141_5_gram31_run (by decide +kernel)

def box8141_5_gram29 : Tree 12 := .split 2 0x32102140 1 7 (100541614296951) box8141_5_gram30 box8141_5_gram31
private theorem box8141_5_gram29_checked : box8141_5_gram29.checkToFrom row8141Orientation.signs (fun _ => false) box8141_5_gram28_left = true :=
  Tree.checkToFrom_split_eq box8141_5_gram29_run box8141_5_gram29_left_eq box8141_5_gram29_right_eq box8141_5_gram30_checked box8141_5_gram31_checked

private def box8141_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_5_gram28_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_5_gram32_run0 : Option (Grid 12) := box8141_5_gram32_run0Rows.map Grid.ofRows
private theorem box8141_5_gram32_run0_eq : (box8141_5_gram28_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_5_gram32_run0 := by decide +kernel

private theorem box8141_5_gram32_run : box8141_5_gram28_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_5_gram32_run0 :=
  box8141_5_gram32_run0_eq

def box8141_5_gram32 : Tree 12 := .close 1 0x9071
private theorem box8141_5_gram32_checked : box8141_5_gram32.checkToFrom row8141Orientation.signs (fun _ => false) box8141_5_gram28_right = true :=
  Tree.checkToFrom_close_eq box8141_5_gram32_run (by decide +kernel)

def box8141_5_gram28 : Tree 12 := .split 0 0x0 1 9 (142170997622217) box8141_5_gram29 box8141_5_gram32
private theorem box8141_5_gram28_checked : box8141_5_gram28.checkToFrom row8141Orientation.signs (fun _ => false) box8141_5_gram12_right = true :=
  Tree.checkToFrom_split_eq box8141_5_gram28_run box8141_5_gram28_left_eq box8141_5_gram28_right_eq box8141_5_gram29_checked box8141_5_gram32_checked

def box8141_5_gram12 : Tree 12 := .split 5 0x76b996b776b996b776b9 1 7 (76185270255076) box8141_5_gram13 box8141_5_gram28
private theorem box8141_5_gram12_checked : box8141_5_gram12.checkToFrom row8141Orientation.signs (fun _ => false) box8141_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box8141_5_gram12_run box8141_5_gram12_left_eq box8141_5_gram12_right_eq box8141_5_gram13_checked box8141_5_gram28_checked

def box8141_5_gram0 : Tree 12 := .split 14 0xb3988397b2a5a285402185ba87b9a9b8b49872949674a17491425142 1 9 (116345879972849) box8141_5_gram1 box8141_5_gram12
private theorem box8141_5_gram0_checked : box8141_5_gram0.checkToFrom row8141Orientation.signs (fun _ => false) box8141_5_start = true :=
  Tree.checkToFrom_split_eq box8141_5_gram0_run box8141_5_gram0_left_eq box8141_5_gram0_right_eq box8141_5_gram1_checked box8141_5_gram12_checked

def box8141_5 : CoherenceTree 12 := .box box8141_5_gram0

theorem box8141_5_checked : box8141_5.withAngles row8141Pattern row8141Orientation.signs row8141Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8141Pattern) (s := row8141Orientation.signs) (cuts := row8141Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box8141_5_gram0)
    box8141_5_start_eq box8141_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
