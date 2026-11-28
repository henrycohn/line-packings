module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18679Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18679Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18679 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18679_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18679Pattern row18679Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box18679_7_start : Option (Grid 12) := box18679_7_startRows.map Grid.ofRows
private theorem box18679_7_start_eq : (some (angleStart row18679Pattern row18679Cuts (206373934487043, 206743370393976))) = box18679_7_start := by decide +kernel

private def box18679_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_7_start.bind (run row18679Orientation.signs 15 0x21532130321021532130321086b9b4989084215363519531438021303210))).map Grid.toRows)
private def box18679_7_gram0_run0 : Option (Grid 12) := box18679_7_gram0_run0Rows.map Grid.ofRows
private theorem box18679_7_gram0_run0_eq : (box18679_7_start.bind (run row18679Orientation.signs 15 0x21532130321021532130321086b9b4989084215363519531438021303210)) = box18679_7_gram0_run0 := by decide +kernel

private theorem box18679_7_gram0_run : box18679_7_start.bind (run row18679Orientation.signs 15 0x21532130321021532130321086b9b4989084215363519531438021303210) = box18679_7_gram0_run0 :=
  box18679_7_gram0_run0_eq

private def box18679_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_7_gram0_run0 0 0 3 9 (-113944985933378) false).map Grid.toRows)
private def box18679_7_gram0_left : Option (Grid 12) := box18679_7_gram0_leftRows.map Grid.ofRows
private theorem box18679_7_gram0_left_eq : splitChild? row18679Orientation.signs box18679_7_gram0_run0 0 0 3 9 (-113944985933378) false = box18679_7_gram0_left := by decide +kernel

private def box18679_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_7_gram0_run0 0 0 3 9 (-113944985933378) true).map Grid.toRows)
private def box18679_7_gram0_right : Option (Grid 12) := box18679_7_gram0_rightRows.map Grid.ofRows
private theorem box18679_7_gram0_right_eq : splitChild? row18679Orientation.signs box18679_7_gram0_run0 0 0 3 9 (-113944985933378) true = box18679_7_gram0_right := by decide +kernel

private def box18679_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_7_gram0_left.bind (run row18679Orientation.signs 6 0x823182304398639781939083))).map Grid.toRows)
private def box18679_7_gram1_run0 : Option (Grid 12) := box18679_7_gram1_run0Rows.map Grid.ofRows
private theorem box18679_7_gram1_run0_eq : (box18679_7_gram0_left.bind (run row18679Orientation.signs 6 0x823182304398639781939083)) = box18679_7_gram1_run0 := by decide +kernel

private theorem box18679_7_gram1_run : box18679_7_gram0_left.bind (run row18679Orientation.signs 6 0x823182304398639781939083) = box18679_7_gram1_run0 :=
  box18679_7_gram1_run0_eq

private def box18679_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_7_gram1_run0 0 0 3 9 (-160344178163677) false).map Grid.toRows)
private def box18679_7_gram1_left : Option (Grid 12) := box18679_7_gram1_leftRows.map Grid.ofRows
private theorem box18679_7_gram1_left_eq : splitChild? row18679Orientation.signs box18679_7_gram1_run0 0 0 3 9 (-160344178163677) false = box18679_7_gram1_left := by decide +kernel

private def box18679_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_7_gram1_run0 0 0 3 9 (-160344178163677) true).map Grid.toRows)
private def box18679_7_gram1_right : Option (Grid 12) := box18679_7_gram1_rightRows.map Grid.ofRows
private theorem box18679_7_gram1_right_eq : splitChild? row18679Orientation.signs box18679_7_gram1_run0 0 0 3 9 (-160344178163677) true = box18679_7_gram1_right := by decide +kernel

private def box18679_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_7_gram1_left.bind (run row18679Orientation.signs 1 0x9043))).map Grid.toRows)
private def box18679_7_gram2_run0 : Option (Grid 12) := box18679_7_gram2_run0Rows.map Grid.ofRows
private theorem box18679_7_gram2_run0_eq : (box18679_7_gram1_left.bind (run row18679Orientation.signs 1 0x9043)) = box18679_7_gram2_run0 := by decide +kernel

private theorem box18679_7_gram2_run : box18679_7_gram1_left.bind (run row18679Orientation.signs 1 0x9043) = box18679_7_gram2_run0 :=
  box18679_7_gram2_run0_eq

def box18679_7_gram2 : Tree 12 := .close 1 0x9043
private theorem box18679_7_gram2_checked : box18679_7_gram2.checkToFrom row18679Orientation.signs (fun _ => false) box18679_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box18679_7_gram2_run (by decide +kernel)

private theorem box18679_7_gram3_run : box18679_7_gram1_right.bind (run row18679Orientation.signs 0 0x0) = box18679_7_gram1_right :=
  run_from_zero row18679Orientation.signs 0 box18679_7_gram1_right

private def box18679_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_7_gram1_right 0 0 3 4 (90474810799220) false).map Grid.toRows)
private def box18679_7_gram3_left : Option (Grid 12) := box18679_7_gram3_leftRows.map Grid.ofRows
private theorem box18679_7_gram3_left_eq : splitChild? row18679Orientation.signs box18679_7_gram1_right 0 0 3 4 (90474810799220) false = box18679_7_gram3_left := by decide +kernel

private def box18679_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_7_gram1_right 0 0 3 4 (90474810799220) true).map Grid.toRows)
private def box18679_7_gram3_right : Option (Grid 12) := box18679_7_gram3_rightRows.map Grid.ofRows
private theorem box18679_7_gram3_right_eq : splitChild? row18679Orientation.signs box18679_7_gram1_right 0 0 3 4 (90474810799220) true = box18679_7_gram3_right := by decide +kernel

private def box18679_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_7_gram3_left.bind (run row18679Orientation.signs 32 0x824032402130928490846084215381438043605286428541403150214380824032402130b19882b6b26586426532543291324031438082403240b59882b6215380438541403143808642953254324031438082403240b265b184814380436532543140313240))).map Grid.toRows)
private def box18679_7_gram4_run0 : Option (Grid 12) := box18679_7_gram4_run0Rows.map Grid.ofRows
private theorem box18679_7_gram4_run0_eq : (box18679_7_gram3_left.bind (run row18679Orientation.signs 32 0x824032402130928490846084215381438043605286428541403150214380824032402130b19882b6b26586426532543291324031438082403240b59882b6215380438541403143808642953254324031438082403240b265b184814380436532543140313240)) = box18679_7_gram4_run0 := by decide +kernel

private def box18679_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_7_gram4_run0.bind (run row18679Orientation.signs 19 0x824032402130928490846084215381438043605286428541403150214380824032402130b198))).map Grid.toRows)
private def box18679_7_gram4_run32 : Option (Grid 12) := box18679_7_gram4_run32Rows.map Grid.ofRows
private theorem box18679_7_gram4_run32_eq : (box18679_7_gram4_run0.bind (run row18679Orientation.signs 19 0x824032402130928490846084215381438043605286428541403150214380824032402130b198)) = box18679_7_gram4_run32 := by decide +kernel

private theorem box18679_7_gram4_run : box18679_7_gram3_left.bind (run row18679Orientation.signs 51 0x824032402130928490846084215381438043605286428541403150214380824032402130b19882b6b26586426532543291324031438082403240b59882b6215380438541403143808642953254324031438082403240b265b184814380436532543140313240) = box18679_7_gram4_run32 :=
  run_from_eq row18679Orientation.signs 32 19 0x824032402130928490846084215381438043605286428541403150214380824032402130b19882b6b26586426532543291324031438082403240b59882b6215380438541403143808642953254324031438082403240b265b184814380436532543140313240 box18679_7_gram4_run0_eq (box18679_7_gram4_run32_eq)

private def box18679_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_7_gram4_run32 0 0 3 9 (-137144582048528) false).map Grid.toRows)
private def box18679_7_gram4_left : Option (Grid 12) := box18679_7_gram4_leftRows.map Grid.ofRows
private theorem box18679_7_gram4_left_eq : splitChild? row18679Orientation.signs box18679_7_gram4_run32 0 0 3 9 (-137144582048528) false = box18679_7_gram4_left := by decide +kernel

private def box18679_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_7_gram4_run32 0 0 3 9 (-137144582048528) true).map Grid.toRows)
private def box18679_7_gram4_right : Option (Grid 12) := box18679_7_gram4_rightRows.map Grid.ofRows
private theorem box18679_7_gram4_right_eq : splitChild? row18679Orientation.signs box18679_7_gram4_run32 0 0 3 9 (-137144582048528) true = box18679_7_gram4_right := by decide +kernel

private def box18679_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_7_gram4_left.bind (run row18679Orientation.signs 25 0x9083906398b263926092b29192619031913092b890b8b19882b69263b062b291b06190319130b19863979183908392539531))).map Grid.toRows)
private def box18679_7_gram5_run0 : Option (Grid 12) := box18679_7_gram5_run0Rows.map Grid.ofRows
private theorem box18679_7_gram5_run0_eq : (box18679_7_gram4_left.bind (run row18679Orientation.signs 25 0x9083906398b263926092b29192619031913092b890b8b19882b69263b062b291b06190319130b19863979183908392539531)) = box18679_7_gram5_run0 := by decide +kernel

private theorem box18679_7_gram5_run : box18679_7_gram4_left.bind (run row18679Orientation.signs 25 0x9083906398b263926092b29192619031913092b890b8b19882b69263b062b291b06190319130b19863979183908392539531) = box18679_7_gram5_run0 :=
  box18679_7_gram5_run0_eq

def box18679_7_gram5 : Tree 12 := .close 25 0x9083906398b263926092b29192619031913092b890b8b19882b69263b062b291b06190319130b19863979183908392539531
private theorem box18679_7_gram5_checked : box18679_7_gram5.checkToFrom row18679Orientation.signs (fun _ => false) box18679_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box18679_7_gram5_run (by decide +kernel)

private def box18679_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_7_gram4_right.bind (run row18679Orientation.signs 4 0xb062b5989532b061))).map Grid.toRows)
private def box18679_7_gram6_run0 : Option (Grid 12) := box18679_7_gram6_run0Rows.map Grid.ofRows
private theorem box18679_7_gram6_run0_eq : (box18679_7_gram4_right.bind (run row18679Orientation.signs 4 0xb062b5989532b061)) = box18679_7_gram6_run0 := by decide +kernel

private theorem box18679_7_gram6_run : box18679_7_gram4_right.bind (run row18679Orientation.signs 4 0xb062b5989532b061) = box18679_7_gram6_run0 :=
  box18679_7_gram6_run0_eq

private def box18679_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_7_gram6_run0 0 0 3 4 (69364700112684) false).map Grid.toRows)
private def box18679_7_gram6_left : Option (Grid 12) := box18679_7_gram6_leftRows.map Grid.ofRows
private theorem box18679_7_gram6_left_eq : splitChild? row18679Orientation.signs box18679_7_gram6_run0 0 0 3 4 (69364700112684) false = box18679_7_gram6_left := by decide +kernel

private def box18679_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_7_gram6_run0 0 0 3 4 (69364700112684) true).map Grid.toRows)
private def box18679_7_gram6_right : Option (Grid 12) := box18679_7_gram6_rightRows.map Grid.ofRows
private theorem box18679_7_gram6_right_eq : splitChild? row18679Orientation.signs box18679_7_gram6_run0 0 0 3 4 (69364700112684) true = box18679_7_gram6_right := by decide +kernel

private def box18679_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_7_gram6_left.bind (run row18679Orientation.signs 18 0xb084b062b261b420b298b198b098b265b084908460844083926382438143804363413240))).map Grid.toRows)
private def box18679_7_gram7_run0 : Option (Grid 12) := box18679_7_gram7_run0Rows.map Grid.ofRows
private theorem box18679_7_gram7_run0_eq : (box18679_7_gram6_left.bind (run row18679Orientation.signs 18 0xb084b062b261b420b298b198b098b265b084908460844083926382438143804363413240)) = box18679_7_gram7_run0 := by decide +kernel

private theorem box18679_7_gram7_run : box18679_7_gram6_left.bind (run row18679Orientation.signs 18 0xb084b062b261b420b298b198b098b265b084908460844083926382438143804363413240) = box18679_7_gram7_run0 :=
  box18679_7_gram7_run0_eq

def box18679_7_gram7 : Tree 12 := .close 18 0xb084b062b261b420b298b198b098b265b084908460844083926382438143804363413240
private theorem box18679_7_gram7_checked : box18679_7_gram7.checkToFrom row18679Orientation.signs (fun _ => false) box18679_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box18679_7_gram7_run (by decide +kernel)

private def box18679_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_7_gram6_right.bind (run row18679Orientation.signs 25 0x906363926092906292616321213092b8b29882b6b265928460848642653282403240b59882b6b26591439532653240313240))).map Grid.toRows)
private def box18679_7_gram8_run0 : Option (Grid 12) := box18679_7_gram8_run0Rows.map Grid.ofRows
private theorem box18679_7_gram8_run0_eq : (box18679_7_gram6_right.bind (run row18679Orientation.signs 25 0x906363926092906292616321213092b8b29882b6b265928460848642653282403240b59882b6b26591439532653240313240)) = box18679_7_gram8_run0 := by decide +kernel

private theorem box18679_7_gram8_run : box18679_7_gram6_right.bind (run row18679Orientation.signs 25 0x906363926092906292616321213092b8b29882b6b265928460848642653282403240b59882b6b26591439532653240313240) = box18679_7_gram8_run0 :=
  box18679_7_gram8_run0_eq

def box18679_7_gram8 : Tree 12 := .close 25 0x906363926092906292616321213092b8b29882b6b265928460848642653282403240b59882b6b26591439532653240313240
private theorem box18679_7_gram8_checked : box18679_7_gram8.checkToFrom row18679Orientation.signs (fun _ => false) box18679_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box18679_7_gram8_run (by decide +kernel)

def box18679_7_gram6 : Tree 12 := .split 4 0xb062b5989532b061 3 4 (69364700112684) box18679_7_gram7 box18679_7_gram8
private theorem box18679_7_gram6_checked : box18679_7_gram6.checkToFrom row18679Orientation.signs (fun _ => false) box18679_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box18679_7_gram6_run box18679_7_gram6_left_eq box18679_7_gram6_right_eq box18679_7_gram7_checked box18679_7_gram8_checked

def box18679_7_gram4 : Tree 12 := .split 51 0x824032402130928490846084215381438043605286428541403150214380824032402130b19882b6b26586426532543291324031438082403240b59882b6215380438541403143808642953254324031438082403240b265b184814380436532543140313240 3 9 (-137144582048528) box18679_7_gram5 box18679_7_gram6
private theorem box18679_7_gram4_checked : box18679_7_gram4.checkToFrom row18679Orientation.signs (fun _ => false) box18679_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box18679_7_gram4_run box18679_7_gram4_left_eq box18679_7_gram4_right_eq box18679_7_gram5_checked box18679_7_gram6_checked

private def box18679_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_7_gram3_right.bind (run row18679Orientation.signs 17 0x3094906292b8b29882b6b26592846084653286918240324091306394814390434031))).map Grid.toRows)
private def box18679_7_gram9_run0 : Option (Grid 12) := box18679_7_gram9_run0Rows.map Grid.ofRows
private theorem box18679_7_gram9_run0_eq : (box18679_7_gram3_right.bind (run row18679Orientation.signs 17 0x3094906292b8b29882b6b26592846084653286918240324091306394814390434031)) = box18679_7_gram9_run0 := by decide +kernel

private theorem box18679_7_gram9_run : box18679_7_gram3_right.bind (run row18679Orientation.signs 17 0x3094906292b8b29882b6b26592846084653286918240324091306394814390434031) = box18679_7_gram9_run0 :=
  box18679_7_gram9_run0_eq

def box18679_7_gram9 : Tree 12 := .close 17 0x3094906292b8b29882b6b26592846084653286918240324091306394814390434031
private theorem box18679_7_gram9_checked : box18679_7_gram9.checkToFrom row18679Orientation.signs (fun _ => false) box18679_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box18679_7_gram9_run (by decide +kernel)

def box18679_7_gram3 : Tree 12 := .split 0 0x0 3 4 (90474810799220) box18679_7_gram4 box18679_7_gram9
private theorem box18679_7_gram3_checked : box18679_7_gram3.checkToFrom row18679Orientation.signs (fun _ => false) box18679_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box18679_7_gram3_run box18679_7_gram3_left_eq box18679_7_gram3_right_eq box18679_7_gram4_checked box18679_7_gram9_checked

def box18679_7_gram1 : Tree 12 := .split 6 0x823182304398639781939083 3 9 (-160344178163677) box18679_7_gram2 box18679_7_gram3
private theorem box18679_7_gram1_checked : box18679_7_gram1.checkToFrom row18679Orientation.signs (fun _ => false) box18679_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box18679_7_gram1_run box18679_7_gram1_left_eq box18679_7_gram1_right_eq box18679_7_gram2_checked box18679_7_gram3_checked

private def box18679_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_7_gram0_right.bind (run row18679Orientation.signs 15 0x823021303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box18679_7_gram10_run0 : Option (Grid 12) := box18679_7_gram10_run0Rows.map Grid.ofRows
private theorem box18679_7_gram10_run0_eq : (box18679_7_gram0_right.bind (run row18679Orientation.signs 15 0x823021303210215321303210215321303210215321303210215321303210)) = box18679_7_gram10_run0 := by decide +kernel

private theorem box18679_7_gram10_run : box18679_7_gram0_right.bind (run row18679Orientation.signs 15 0x823021303210215321303210215321303210215321303210215321303210) = box18679_7_gram10_run0 :=
  box18679_7_gram10_run0_eq

private def box18679_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_7_gram10_run0 0 0 3 4 (126379104998198) false).map Grid.toRows)
private def box18679_7_gram10_left : Option (Grid 12) := box18679_7_gram10_leftRows.map Grid.ofRows
private theorem box18679_7_gram10_left_eq : splitChild? row18679Orientation.signs box18679_7_gram10_run0 0 0 3 4 (126379104998198) false = box18679_7_gram10_left := by decide +kernel

private def box18679_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_7_gram10_run0 0 0 3 4 (126379104998198) true).map Grid.toRows)
private def box18679_7_gram10_right : Option (Grid 12) := box18679_7_gram10_rightRows.map Grid.ofRows
private theorem box18679_7_gram10_right_eq : splitChild? row18679Orientation.signs box18679_7_gram10_run0 0 0 3 4 (126379104998198) true = box18679_7_gram10_right := by decide +kernel

private def box18679_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_7_gram10_left.bind (run row18679Orientation.signs 4 0x9284824082318143))).map Grid.toRows)
private def box18679_7_gram11_run0 : Option (Grid 12) := box18679_7_gram11_run0Rows.map Grid.ofRows
private theorem box18679_7_gram11_run0_eq : (box18679_7_gram10_left.bind (run row18679Orientation.signs 4 0x9284824082318143)) = box18679_7_gram11_run0 := by decide +kernel

private theorem box18679_7_gram11_run : box18679_7_gram10_left.bind (run row18679Orientation.signs 4 0x9284824082318143) = box18679_7_gram11_run0 :=
  box18679_7_gram11_run0_eq

private def box18679_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_7_gram11_run0 0 0 3 9 (-67545793703079) false).map Grid.toRows)
private def box18679_7_gram11_left : Option (Grid 12) := box18679_7_gram11_leftRows.map Grid.ofRows
private theorem box18679_7_gram11_left_eq : splitChild? row18679Orientation.signs box18679_7_gram11_run0 0 0 3 9 (-67545793703079) false = box18679_7_gram11_left := by decide +kernel

private def box18679_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_7_gram11_run0 0 0 3 9 (-67545793703079) true).map Grid.toRows)
private def box18679_7_gram11_right : Option (Grid 12) := box18679_7_gram11_rightRows.map Grid.ofRows
private theorem box18679_7_gram11_right_eq : splitChild? row18679Orientation.signs box18679_7_gram11_run0 0 0 3 9 (-67545793703079) true = box18679_7_gram11_right := by decide +kernel

private theorem box18679_7_gram12_run : box18679_7_gram11_left.bind (run row18679Orientation.signs 0 0x0) = box18679_7_gram11_left :=
  run_from_zero row18679Orientation.signs 0 box18679_7_gram11_left

private def box18679_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_7_gram11_left 0 0 3 4 (86196972300309) false).map Grid.toRows)
private def box18679_7_gram12_left : Option (Grid 12) := box18679_7_gram12_leftRows.map Grid.ofRows
private theorem box18679_7_gram12_left_eq : splitChild? row18679Orientation.signs box18679_7_gram11_left 0 0 3 4 (86196972300309) false = box18679_7_gram12_left := by decide +kernel

private def box18679_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_7_gram11_left 0 0 3 4 (86196972300309) true).map Grid.toRows)
private def box18679_7_gram12_right : Option (Grid 12) := box18679_7_gram12_rightRows.map Grid.ofRows
private theorem box18679_7_gram12_right_eq : splitChild? row18679Orientation.signs box18679_7_gram11_left 0 0 3 4 (86196972300309) true = box18679_7_gram12_right := by decide +kernel

private def box18679_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_7_gram12_left.bind (run row18679Orientation.signs 12 0x917443804031438032407430213081438043634140313240))).map Grid.toRows)
private def box18679_7_gram13_run0 : Option (Grid 12) := box18679_7_gram13_run0Rows.map Grid.ofRows
private theorem box18679_7_gram13_run0_eq : (box18679_7_gram12_left.bind (run row18679Orientation.signs 12 0x917443804031438032407430213081438043634140313240)) = box18679_7_gram13_run0 := by decide +kernel

private theorem box18679_7_gram13_run : box18679_7_gram12_left.bind (run row18679Orientation.signs 12 0x917443804031438032407430213081438043634140313240) = box18679_7_gram13_run0 :=
  box18679_7_gram13_run0_eq

private def box18679_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_7_gram13_run0 0 0 3 9 (-90745389818229) false).map Grid.toRows)
private def box18679_7_gram13_left : Option (Grid 12) := box18679_7_gram13_leftRows.map Grid.ofRows
private theorem box18679_7_gram13_left_eq : splitChild? row18679Orientation.signs box18679_7_gram13_run0 0 0 3 9 (-90745389818229) false = box18679_7_gram13_left := by decide +kernel

private def box18679_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_7_gram13_run0 0 0 3 9 (-90745389818229) true).map Grid.toRows)
private def box18679_7_gram13_right : Option (Grid 12) := box18679_7_gram13_rightRows.map Grid.ofRows
private theorem box18679_7_gram13_right_eq : splitChild? row18679Orientation.signs box18679_7_gram13_run0 0 0 3 9 (-90745389818229) true = box18679_7_gram13_right := by decide +kernel

private theorem box18679_7_gram14_run : box18679_7_gram13_left.bind (run row18679Orientation.signs 0 0x0) = box18679_7_gram13_left :=
  run_from_zero row18679Orientation.signs 0 box18679_7_gram13_left

private def box18679_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_7_gram13_left 0 0 3 4 (67905403159649) false).map Grid.toRows)
private def box18679_7_gram14_left : Option (Grid 12) := box18679_7_gram14_leftRows.map Grid.ofRows
private theorem box18679_7_gram14_left_eq : splitChild? row18679Orientation.signs box18679_7_gram13_left 0 0 3 4 (67905403159649) false = box18679_7_gram14_left := by decide +kernel

private def box18679_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_7_gram13_left 0 0 3 4 (67905403159649) true).map Grid.toRows)
private def box18679_7_gram14_right : Option (Grid 12) := box18679_7_gram14_rightRows.map Grid.ofRows
private theorem box18679_7_gram14_right_eq : splitChild? row18679Orientation.signs box18679_7_gram13_left 0 0 3 4 (67905403159649) true = box18679_7_gram14_right := by decide +kernel

private def box18679_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_7_gram14_left.bind (run row18679Orientation.signs 3 0x329692436341))).map Grid.toRows)
private def box18679_7_gram15_run0 : Option (Grid 12) := box18679_7_gram15_run0Rows.map Grid.ofRows
private theorem box18679_7_gram15_run0_eq : (box18679_7_gram14_left.bind (run row18679Orientation.signs 3 0x329692436341)) = box18679_7_gram15_run0 := by decide +kernel

private theorem box18679_7_gram15_run : box18679_7_gram14_left.bind (run row18679Orientation.signs 3 0x329692436341) = box18679_7_gram15_run0 :=
  box18679_7_gram15_run0_eq

def box18679_7_gram15 : Tree 12 := .close 3 0x329692436341
private theorem box18679_7_gram15_checked : box18679_7_gram15.checkToFrom row18679Orientation.signs (fun _ => false) box18679_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box18679_7_gram15_run (by decide +kernel)

private def box18679_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_7_gram14_right.bind (run row18679Orientation.signs 19 0x9162914291324280213082b992b8b298b2939263824321436342632182403240213040313240))).map Grid.toRows)
private def box18679_7_gram16_run0 : Option (Grid 12) := box18679_7_gram16_run0Rows.map Grid.ofRows
private theorem box18679_7_gram16_run0_eq : (box18679_7_gram14_right.bind (run row18679Orientation.signs 19 0x9162914291324280213082b992b8b298b2939263824321436342632182403240213040313240)) = box18679_7_gram16_run0 := by decide +kernel

private theorem box18679_7_gram16_run : box18679_7_gram14_right.bind (run row18679Orientation.signs 19 0x9162914291324280213082b992b8b298b2939263824321436342632182403240213040313240) = box18679_7_gram16_run0 :=
  box18679_7_gram16_run0_eq

def box18679_7_gram16 : Tree 12 := .close 19 0x9162914291324280213082b992b8b298b2939263824321436342632182403240213040313240
private theorem box18679_7_gram16_checked : box18679_7_gram16.checkToFrom row18679Orientation.signs (fun _ => false) box18679_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box18679_7_gram16_run (by decide +kernel)

def box18679_7_gram14 : Tree 12 := .split 0 0x0 3 4 (67905403159649) box18679_7_gram15 box18679_7_gram16
private theorem box18679_7_gram14_checked : box18679_7_gram14.checkToFrom row18679Orientation.signs (fun _ => false) box18679_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box18679_7_gram14_run box18679_7_gram14_left_eq box18679_7_gram14_right_eq box18679_7_gram15_checked box18679_7_gram16_checked

private def box18679_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_7_gram13_right.bind (run row18679Orientation.signs 9 0x321032962196928482934293918392639243))).map Grid.toRows)
private def box18679_7_gram17_run0 : Option (Grid 12) := box18679_7_gram17_run0Rows.map Grid.ofRows
private theorem box18679_7_gram17_run0_eq : (box18679_7_gram13_right.bind (run row18679Orientation.signs 9 0x321032962196928482934293918392639243)) = box18679_7_gram17_run0 := by decide +kernel

private theorem box18679_7_gram17_run : box18679_7_gram13_right.bind (run row18679Orientation.signs 9 0x321032962196928482934293918392639243) = box18679_7_gram17_run0 :=
  box18679_7_gram17_run0_eq

def box18679_7_gram17 : Tree 12 := .close 9 0x321032962196928482934293918392639243
private theorem box18679_7_gram17_checked : box18679_7_gram17.checkToFrom row18679Orientation.signs (fun _ => false) box18679_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box18679_7_gram17_run (by decide +kernel)

def box18679_7_gram13 : Tree 12 := .split 12 0x917443804031438032407430213081438043634140313240 3 9 (-90745389818229) box18679_7_gram14 box18679_7_gram17
private theorem box18679_7_gram13_checked : box18679_7_gram13.checkToFrom row18679Orientation.signs (fun _ => false) box18679_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box18679_7_gram13_run box18679_7_gram13_left_eq box18679_7_gram13_right_eq box18679_7_gram14_checked box18679_7_gram17_checked

private def box18679_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_7_gram12_right.bind (run row18679Orientation.signs 12 0x6384864282b6b29692848642824032404231213032404031))).map Grid.toRows)
private def box18679_7_gram18_run0 : Option (Grid 12) := box18679_7_gram18_run0Rows.map Grid.ofRows
private theorem box18679_7_gram18_run0_eq : (box18679_7_gram12_right.bind (run row18679Orientation.signs 12 0x6384864282b6b29692848642824032404231213032404031)) = box18679_7_gram18_run0 := by decide +kernel

private theorem box18679_7_gram18_run : box18679_7_gram12_right.bind (run row18679Orientation.signs 12 0x6384864282b6b29692848642824032404231213032404031) = box18679_7_gram18_run0 :=
  box18679_7_gram18_run0_eq

private def box18679_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_7_gram18_run0 0 0 3 9 (-90745389818229) false).map Grid.toRows)
private def box18679_7_gram18_left : Option (Grid 12) := box18679_7_gram18_leftRows.map Grid.ofRows
private theorem box18679_7_gram18_left_eq : splitChild? row18679Orientation.signs box18679_7_gram18_run0 0 0 3 9 (-90745389818229) false = box18679_7_gram18_left := by decide +kernel

private def box18679_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_7_gram18_run0 0 0 3 9 (-90745389818229) true).map Grid.toRows)
private def box18679_7_gram18_right : Option (Grid 12) := box18679_7_gram18_rightRows.map Grid.ofRows
private theorem box18679_7_gram18_right_eq : splitChild? row18679Orientation.signs box18679_7_gram18_run0 0 0 3 9 (-90745389818229) true = box18679_7_gram18_right := by decide +kernel

private theorem box18679_7_gram19_run : box18679_7_gram18_left.bind (run row18679Orientation.signs 0 0x0) = box18679_7_gram18_left :=
  run_from_zero row18679Orientation.signs 0 box18679_7_gram18_left

private def box18679_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_7_gram18_left 0 0 3 4 (106288038649253) false).map Grid.toRows)
private def box18679_7_gram19_left : Option (Grid 12) := box18679_7_gram19_leftRows.map Grid.ofRows
private theorem box18679_7_gram19_left_eq : splitChild? row18679Orientation.signs box18679_7_gram18_left 0 0 3 4 (106288038649253) false = box18679_7_gram19_left := by decide +kernel

private def box18679_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_7_gram18_left 0 0 3 4 (106288038649253) true).map Grid.toRows)
private def box18679_7_gram19_right : Option (Grid 12) := box18679_7_gram19_rightRows.map Grid.ofRows
private theorem box18679_7_gram19_right_eq : splitChild? row18679Orientation.signs box18679_7_gram18_left 0 0 3 4 (106288038649253) true = box18679_7_gram19_right := by decide +kernel

private def box18679_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_7_gram19_left.bind (run row18679Orientation.signs 14 0xb29882b6b29692649263864263424231632182403240213040313240))).map Grid.toRows)
private def box18679_7_gram20_run0 : Option (Grid 12) := box18679_7_gram20_run0Rows.map Grid.ofRows
private theorem box18679_7_gram20_run0_eq : (box18679_7_gram19_left.bind (run row18679Orientation.signs 14 0xb29882b6b29692649263864263424231632182403240213040313240)) = box18679_7_gram20_run0 := by decide +kernel

private theorem box18679_7_gram20_run : box18679_7_gram19_left.bind (run row18679Orientation.signs 14 0xb29882b6b29692649263864263424231632182403240213040313240) = box18679_7_gram20_run0 :=
  box18679_7_gram20_run0_eq

def box18679_7_gram20 : Tree 12 := .close 14 0xb29882b6b29692649263864263424231632182403240213040313240
private theorem box18679_7_gram20_checked : box18679_7_gram20.checkToFrom row18679Orientation.signs (fun _ => false) box18679_7_gram19_left = true :=
  Tree.checkToFrom_close_eq box18679_7_gram20_run (by decide +kernel)

private def box18679_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_7_gram19_right.bind (run row18679Orientation.signs 5 0xb29882b6b29692644231))).map Grid.toRows)
private def box18679_7_gram21_run0 : Option (Grid 12) := box18679_7_gram21_run0Rows.map Grid.ofRows
private theorem box18679_7_gram21_run0_eq : (box18679_7_gram19_right.bind (run row18679Orientation.signs 5 0xb29882b6b29692644231)) = box18679_7_gram21_run0 := by decide +kernel

private theorem box18679_7_gram21_run : box18679_7_gram19_right.bind (run row18679Orientation.signs 5 0xb29882b6b29692644231) = box18679_7_gram21_run0 :=
  box18679_7_gram21_run0_eq

def box18679_7_gram21 : Tree 12 := .close 5 0xb29882b6b29692644231
private theorem box18679_7_gram21_checked : box18679_7_gram21.checkToFrom row18679Orientation.signs (fun _ => false) box18679_7_gram19_right = true :=
  Tree.checkToFrom_close_eq box18679_7_gram21_run (by decide +kernel)

def box18679_7_gram19 : Tree 12 := .split 0 0x0 3 4 (106288038649253) box18679_7_gram20 box18679_7_gram21
private theorem box18679_7_gram19_checked : box18679_7_gram19.checkToFrom row18679Orientation.signs (fun _ => false) box18679_7_gram18_left = true :=
  Tree.checkToFrom_split_eq box18679_7_gram19_run box18679_7_gram19_left_eq box18679_7_gram19_right_eq box18679_7_gram20_checked box18679_7_gram21_checked

private def box18679_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_7_gram18_right.bind (run row18679Orientation.signs 12 0x843232414321428082b992b8b29882b6b293926363422130))).map Grid.toRows)
private def box18679_7_gram22_run0 : Option (Grid 12) := box18679_7_gram22_run0Rows.map Grid.ofRows
private theorem box18679_7_gram22_run0_eq : (box18679_7_gram18_right.bind (run row18679Orientation.signs 12 0x843232414321428082b992b8b29882b6b293926363422130)) = box18679_7_gram22_run0 := by decide +kernel

private theorem box18679_7_gram22_run : box18679_7_gram18_right.bind (run row18679Orientation.signs 12 0x843232414321428082b992b8b29882b6b293926363422130) = box18679_7_gram22_run0 :=
  box18679_7_gram22_run0_eq

def box18679_7_gram22 : Tree 12 := .close 12 0x843232414321428082b992b8b29882b6b293926363422130
private theorem box18679_7_gram22_checked : box18679_7_gram22.checkToFrom row18679Orientation.signs (fun _ => false) box18679_7_gram18_right = true :=
  Tree.checkToFrom_close_eq box18679_7_gram22_run (by decide +kernel)

def box18679_7_gram18 : Tree 12 := .split 12 0x6384864282b6b29692848642824032404231213032404031 3 9 (-90745389818229) box18679_7_gram19 box18679_7_gram22
private theorem box18679_7_gram18_checked : box18679_7_gram18.checkToFrom row18679Orientation.signs (fun _ => false) box18679_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box18679_7_gram18_run box18679_7_gram18_left_eq box18679_7_gram18_right_eq box18679_7_gram19_checked box18679_7_gram22_checked

def box18679_7_gram12 : Tree 12 := .split 0 0x0 3 4 (86196972300309) box18679_7_gram13 box18679_7_gram18
private theorem box18679_7_gram12_checked : box18679_7_gram12.checkToFrom row18679Orientation.signs (fun _ => false) box18679_7_gram11_left = true :=
  Tree.checkToFrom_split_eq box18679_7_gram12_run box18679_7_gram12_left_eq box18679_7_gram12_right_eq box18679_7_gram13_checked box18679_7_gram18_checked

private def box18679_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_7_gram11_right.bind (run row18679Orientation.signs 17 0xb054b593549393b2b9329532b4325432321042962196917495b374b392b3b293b398))).map Grid.toRows)
private def box18679_7_gram23_run0 : Option (Grid 12) := box18679_7_gram23_run0Rows.map Grid.ofRows
private theorem box18679_7_gram23_run0_eq : (box18679_7_gram11_right.bind (run row18679Orientation.signs 17 0xb054b593549393b2b9329532b4325432321042962196917495b374b392b3b293b398)) = box18679_7_gram23_run0 := by decide +kernel

private theorem box18679_7_gram23_run : box18679_7_gram11_right.bind (run row18679Orientation.signs 17 0xb054b593549393b2b9329532b4325432321042962196917495b374b392b3b293b398) = box18679_7_gram23_run0 :=
  box18679_7_gram23_run0_eq

def box18679_7_gram23 : Tree 12 := .close 17 0xb054b593549393b2b9329532b4325432321042962196917495b374b392b3b293b398
private theorem box18679_7_gram23_checked : box18679_7_gram23.checkToFrom row18679Orientation.signs (fun _ => false) box18679_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box18679_7_gram23_run (by decide +kernel)

def box18679_7_gram11 : Tree 12 := .split 4 0x9284824082318143 3 9 (-67545793703079) box18679_7_gram12 box18679_7_gram23
private theorem box18679_7_gram11_checked : box18679_7_gram11.checkToFrom row18679Orientation.signs (fun _ => false) box18679_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box18679_7_gram11_run box18679_7_gram11_left_eq box18679_7_gram11_right_eq box18679_7_gram12_checked box18679_7_gram23_checked

private def box18679_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_7_gram10_right.bind (run row18679Orientation.signs 2 0x42314031))).map Grid.toRows)
private def box18679_7_gram24_run0 : Option (Grid 12) := box18679_7_gram24_run0Rows.map Grid.ofRows
private theorem box18679_7_gram24_run0_eq : (box18679_7_gram10_right.bind (run row18679Orientation.signs 2 0x42314031)) = box18679_7_gram24_run0 := by decide +kernel

private theorem box18679_7_gram24_run : box18679_7_gram10_right.bind (run row18679Orientation.signs 2 0x42314031) = box18679_7_gram24_run0 :=
  box18679_7_gram24_run0_eq

private def box18679_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_7_gram24_run0 0 0 3 9 (-67545793703079) false).map Grid.toRows)
private def box18679_7_gram24_left : Option (Grid 12) := box18679_7_gram24_leftRows.map Grid.ofRows
private theorem box18679_7_gram24_left_eq : splitChild? row18679Orientation.signs box18679_7_gram24_run0 0 0 3 9 (-67545793703079) false = box18679_7_gram24_left := by decide +kernel

private def box18679_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_7_gram24_run0 0 0 3 9 (-67545793703079) true).map Grid.toRows)
private def box18679_7_gram24_right : Option (Grid 12) := box18679_7_gram24_rightRows.map Grid.ofRows
private theorem box18679_7_gram24_right_eq : splitChild? row18679Orientation.signs box18679_7_gram24_run0 0 0 3 9 (-67545793703079) true = box18679_7_gram24_right := by decide +kernel

private def box18679_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_7_gram24_left.bind (run row18679Orientation.signs 11 0xb29882b6b29692638243634232414231432143986397))).map Grid.toRows)
private def box18679_7_gram25_run0 : Option (Grid 12) := box18679_7_gram25_run0Rows.map Grid.ofRows
private theorem box18679_7_gram25_run0_eq : (box18679_7_gram24_left.bind (run row18679Orientation.signs 11 0xb29882b6b29692638243634232414231432143986397)) = box18679_7_gram25_run0 := by decide +kernel

private theorem box18679_7_gram25_run : box18679_7_gram24_left.bind (run row18679Orientation.signs 11 0xb29882b6b29692638243634232414231432143986397) = box18679_7_gram25_run0 :=
  box18679_7_gram25_run0_eq

def box18679_7_gram25 : Tree 12 := .close 11 0xb29882b6b29692638243634232414231432143986397
private theorem box18679_7_gram25_checked : box18679_7_gram25.checkToFrom row18679Orientation.signs (fun _ => false) box18679_7_gram24_left = true :=
  Tree.checkToFrom_close_eq box18679_7_gram25_run (by decide +kernel)

private def box18679_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_7_gram24_right.bind (run row18679Orientation.signs 14 0x208482934083925380428231829481949174926495b374b392b3b398))).map Grid.toRows)
private def box18679_7_gram26_run0 : Option (Grid 12) := box18679_7_gram26_run0Rows.map Grid.ofRows
private theorem box18679_7_gram26_run0_eq : (box18679_7_gram24_right.bind (run row18679Orientation.signs 14 0x208482934083925380428231829481949174926495b374b392b3b398)) = box18679_7_gram26_run0 := by decide +kernel

private theorem box18679_7_gram26_run : box18679_7_gram24_right.bind (run row18679Orientation.signs 14 0x208482934083925380428231829481949174926495b374b392b3b398) = box18679_7_gram26_run0 :=
  box18679_7_gram26_run0_eq

def box18679_7_gram26 : Tree 12 := .close 14 0x208482934083925380428231829481949174926495b374b392b3b398
private theorem box18679_7_gram26_checked : box18679_7_gram26.checkToFrom row18679Orientation.signs (fun _ => false) box18679_7_gram24_right = true :=
  Tree.checkToFrom_close_eq box18679_7_gram26_run (by decide +kernel)

def box18679_7_gram24 : Tree 12 := .split 2 0x42314031 3 9 (-67545793703079) box18679_7_gram25 box18679_7_gram26
private theorem box18679_7_gram24_checked : box18679_7_gram24.checkToFrom row18679Orientation.signs (fun _ => false) box18679_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box18679_7_gram24_run box18679_7_gram24_left_eq box18679_7_gram24_right_eq box18679_7_gram25_checked box18679_7_gram26_checked

def box18679_7_gram10 : Tree 12 := .split 15 0x823021303210215321303210215321303210215321303210215321303210 3 4 (126379104998198) box18679_7_gram11 box18679_7_gram24
private theorem box18679_7_gram10_checked : box18679_7_gram10.checkToFrom row18679Orientation.signs (fun _ => false) box18679_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box18679_7_gram10_run box18679_7_gram10_left_eq box18679_7_gram10_right_eq box18679_7_gram11_checked box18679_7_gram24_checked

def box18679_7_gram0 : Tree 12 := .split 15 0x21532130321021532130321086b9b4989084215363519531438021303210 3 9 (-113944985933378) box18679_7_gram1 box18679_7_gram10
private theorem box18679_7_gram0_checked : box18679_7_gram0.checkToFrom row18679Orientation.signs (fun _ => false) box18679_7_start = true :=
  Tree.checkToFrom_split_eq box18679_7_gram0_run box18679_7_gram0_left_eq box18679_7_gram0_right_eq box18679_7_gram1_checked box18679_7_gram10_checked

def box18679_7 : CoherenceTree 12 := .box box18679_7_gram0

theorem box18679_7_checked : box18679_7.withAngles row18679Pattern row18679Orientation.signs row18679Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18679Pattern) (s := row18679Orientation.signs) (cuts := row18679Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box18679_7_gram0)
    box18679_7_start_eq box18679_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
