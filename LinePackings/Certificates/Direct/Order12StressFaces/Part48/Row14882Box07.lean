module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14882Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14882Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14882 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14882_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14882Pattern row14882Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box14882_7_start : Option (Grid 12) := box14882_7_startRows.map Grid.ofRows
private theorem box14882_7_start_eq : (some (angleStart row14882Pattern row14882Cuts (206373934487043, 206743370393976))) = box14882_7_start := by decide +kernel

private def box14882_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_7_start.bind (run row14882Orientation.signs 3 0x92865183b973))).map Grid.toRows)
private def box14882_7_gram0_run0 : Option (Grid 12) := box14882_7_gram0_run0Rows.map Grid.ofRows
private theorem box14882_7_gram0_run0_eq : (box14882_7_start.bind (run row14882Orientation.signs 3 0x92865183b973)) = box14882_7_gram0_run0 := by decide +kernel

private theorem box14882_7_gram0_run : box14882_7_start.bind (run row14882Orientation.signs 3 0x92865183b973) = box14882_7_gram0_run0 :=
  box14882_7_gram0_run0_eq

private def box14882_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_7_gram0_run0 0 0 2 7 (113944985933378) false).map Grid.toRows)
private def box14882_7_gram0_left : Option (Grid 12) := box14882_7_gram0_leftRows.map Grid.ofRows
private theorem box14882_7_gram0_left_eq : splitChild? row14882Orientation.signs box14882_7_gram0_run0 0 0 2 7 (113944985933378) false = box14882_7_gram0_left := by decide +kernel

private def box14882_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_7_gram0_run0 0 0 2 7 (113944985933378) true).map Grid.toRows)
private def box14882_7_gram0_right : Option (Grid 12) := box14882_7_gram0_rightRows.map Grid.ofRows
private theorem box14882_7_gram0_right_eq : splitChild? row14882Orientation.signs box14882_7_gram0_run0 0 0 2 7 (113944985933378) true = box14882_7_gram0_right := by decide +kernel

private theorem box14882_7_gram1_run : box14882_7_gram0_left.bind (run row14882Orientation.signs 0 0x0) = box14882_7_gram0_left :=
  run_from_zero row14882Orientation.signs 0 box14882_7_gram0_left

private def box14882_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_7_gram0_left 0 0 2 3 (86702369746827) false).map Grid.toRows)
private def box14882_7_gram1_left : Option (Grid 12) := box14882_7_gram1_leftRows.map Grid.ofRows
private theorem box14882_7_gram1_left_eq : splitChild? row14882Orientation.signs box14882_7_gram0_left 0 0 2 3 (86702369746827) false = box14882_7_gram1_left := by decide +kernel

private def box14882_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_7_gram0_left 0 0 2 3 (86702369746827) true).map Grid.toRows)
private def box14882_7_gram1_right : Option (Grid 12) := box14882_7_gram1_rightRows.map Grid.ofRows
private theorem box14882_7_gram1_right_eq : splitChild? row14882Orientation.signs box14882_7_gram0_left 0 0 2 3 (86702369746827) true = box14882_7_gram1_right := by decide +kernel

private def box14882_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_7_gram1_left.bind (run row14882Orientation.signs 4 0x6582612092712130))).map Grid.toRows)
private def box14882_7_gram2_run0 : Option (Grid 12) := box14882_7_gram2_run0Rows.map Grid.ofRows
private theorem box14882_7_gram2_run0_eq : (box14882_7_gram1_left.bind (run row14882Orientation.signs 4 0x6582612092712130)) = box14882_7_gram2_run0 := by decide +kernel

private theorem box14882_7_gram2_run : box14882_7_gram1_left.bind (run row14882Orientation.signs 4 0x6582612092712130) = box14882_7_gram2_run0 :=
  box14882_7_gram2_run0_eq

private def box14882_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_7_gram2_run0 0 0 2 7 (67545793703079) false).map Grid.toRows)
private def box14882_7_gram2_left : Option (Grid 12) := box14882_7_gram2_leftRows.map Grid.ofRows
private theorem box14882_7_gram2_left_eq : splitChild? row14882Orientation.signs box14882_7_gram2_run0 0 0 2 7 (67545793703079) false = box14882_7_gram2_left := by decide +kernel

private def box14882_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_7_gram2_run0 0 0 2 7 (67545793703079) true).map Grid.toRows)
private def box14882_7_gram2_right : Option (Grid 12) := box14882_7_gram2_rightRows.map Grid.ofRows
private theorem box14882_7_gram2_right_eq : splitChild? row14882Orientation.signs box14882_7_gram2_run0 0 0 2 7 (67545793703079) true = box14882_7_gram2_right := by decide +kernel

private theorem box14882_7_gram3_run : box14882_7_gram2_left.bind (run row14882Orientation.signs 0 0x0) = box14882_7_gram2_left :=
  run_from_zero row14882Orientation.signs 0 box14882_7_gram2_left

private def box14882_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_7_gram2_left 0 0 2 3 (53924485609803) false).map Grid.toRows)
private def box14882_7_gram3_left : Option (Grid 12) := box14882_7_gram3_leftRows.map Grid.ofRows
private theorem box14882_7_gram3_left_eq : splitChild? row14882Orientation.signs box14882_7_gram2_left 0 0 2 3 (53924485609803) false = box14882_7_gram3_left := by decide +kernel

private def box14882_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_7_gram2_left 0 0 2 3 (53924485609803) true).map Grid.toRows)
private def box14882_7_gram3_right : Option (Grid 12) := box14882_7_gram3_rightRows.map Grid.ofRows
private theorem box14882_7_gram3_right_eq : splitChild? row14882Orientation.signs box14882_7_gram2_left 0 0 2 3 (53924485609803) true = box14882_7_gram3_right := by decide +kernel

private def box14882_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_7_gram3_left.bind (run row14882Orientation.signs 9 0x8265658282656582865282658273b253b872))).map Grid.toRows)
private def box14882_7_gram4_run0 : Option (Grid 12) := box14882_7_gram4_run0Rows.map Grid.ofRows
private theorem box14882_7_gram4_run0_eq : (box14882_7_gram3_left.bind (run row14882Orientation.signs 9 0x8265658282656582865282658273b253b872)) = box14882_7_gram4_run0 := by decide +kernel

private theorem box14882_7_gram4_run : box14882_7_gram3_left.bind (run row14882Orientation.signs 9 0x8265658282656582865282658273b253b872) = box14882_7_gram4_run0 :=
  box14882_7_gram4_run0_eq

private def box14882_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_7_gram4_run0 0 0 2 7 (44346197587929) false).map Grid.toRows)
private def box14882_7_gram4_left : Option (Grid 12) := box14882_7_gram4_leftRows.map Grid.ofRows
private theorem box14882_7_gram4_left_eq : splitChild? row14882Orientation.signs box14882_7_gram4_run0 0 0 2 7 (44346197587929) false = box14882_7_gram4_left := by decide +kernel

private def box14882_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_7_gram4_run0 0 0 2 7 (44346197587929) true).map Grid.toRows)
private def box14882_7_gram4_right : Option (Grid 12) := box14882_7_gram4_rightRows.map Grid.ofRows
private theorem box14882_7_gram4_right_eq : splitChild? row14882Orientation.signs box14882_7_gram4_run0 0 0 2 7 (44346197587929) true = box14882_7_gram4_right := by decide +kernel

private def box14882_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_7_gram4_left.bind (run row14882Orientation.signs 6 0x312032989287218792738273))).map Grid.toRows)
private def box14882_7_gram5_run0 : Option (Grid 12) := box14882_7_gram5_run0Rows.map Grid.ofRows
private theorem box14882_7_gram5_run0_eq : (box14882_7_gram4_left.bind (run row14882Orientation.signs 6 0x312032989287218792738273)) = box14882_7_gram5_run0 := by decide +kernel

private theorem box14882_7_gram5_run : box14882_7_gram4_left.bind (run row14882Orientation.signs 6 0x312032989287218792738273) = box14882_7_gram5_run0 :=
  box14882_7_gram5_run0_eq

def box14882_7_gram5 : Tree 12 := .close 6 0x312032989287218792738273
private theorem box14882_7_gram5_checked : box14882_7_gram5.checkToFrom row14882Orientation.signs (fun _ => false) box14882_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box14882_7_gram5_run (by decide +kernel)

private def box14882_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_7_gram4_right.bind (run row14882Orientation.signs 19 0xb285b897b972b285b897b972b285b897b972b832a28682656532618092738273637260727032))).map Grid.toRows)
private def box14882_7_gram6_run0 : Option (Grid 12) := box14882_7_gram6_run0Rows.map Grid.ofRows
private theorem box14882_7_gram6_run0_eq : (box14882_7_gram4_right.bind (run row14882Orientation.signs 19 0xb285b897b972b285b897b972b285b897b972b832a28682656532618092738273637260727032)) = box14882_7_gram6_run0 := by decide +kernel

private theorem box14882_7_gram6_run : box14882_7_gram4_right.bind (run row14882Orientation.signs 19 0xb285b897b972b285b897b972b285b897b972b832a28682656532618092738273637260727032) = box14882_7_gram6_run0 :=
  box14882_7_gram6_run0_eq

private def box14882_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_7_gram6_run0 0 0 2 3 (37535543541291) false).map Grid.toRows)
private def box14882_7_gram6_left : Option (Grid 12) := box14882_7_gram6_leftRows.map Grid.ofRows
private theorem box14882_7_gram6_left_eq : splitChild? row14882Orientation.signs box14882_7_gram6_run0 0 0 2 3 (37535543541291) false = box14882_7_gram6_left := by decide +kernel

private def box14882_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_7_gram6_run0 0 0 2 3 (37535543541291) true).map Grid.toRows)
private def box14882_7_gram6_right : Option (Grid 12) := box14882_7_gram6_rightRows.map Grid.ofRows
private theorem box14882_7_gram6_right_eq : splitChild? row14882Orientation.signs box14882_7_gram6_run0 0 0 2 3 (37535543541291) true = box14882_7_gram6_right := by decide +kernel

private def box14882_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_7_gram6_left.bind (run row14882Orientation.signs 24 0x83a9a365a5929582658263825382a562a281a86161808265a1b4ba92a892b9728652b28592738273b8326532b1322130))).map Grid.toRows)
private def box14882_7_gram7_run0 : Option (Grid 12) := box14882_7_gram7_run0Rows.map Grid.ofRows
private theorem box14882_7_gram7_run0_eq : (box14882_7_gram6_left.bind (run row14882Orientation.signs 24 0x83a9a365a5929582658263825382a562a281a86161808265a1b4ba92a892b9728652b28592738273b8326532b1322130)) = box14882_7_gram7_run0 := by decide +kernel

private theorem box14882_7_gram7_run : box14882_7_gram6_left.bind (run row14882Orientation.signs 24 0x83a9a365a5929582658263825382a562a281a86161808265a1b4ba92a892b9728652b28592738273b8326532b1322130) = box14882_7_gram7_run0 :=
  box14882_7_gram7_run0_eq

def box14882_7_gram7 : Tree 12 := .close 24 0x83a9a365a5929582658263825382a562a281a86161808265a1b4ba92a892b9728652b28592738273b8326532b1322130
private theorem box14882_7_gram7_checked : box14882_7_gram7.checkToFrom row14882Orientation.signs (fun _ => false) box14882_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box14882_7_gram7_run (by decide +kernel)

private def box14882_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_7_gram6_right.bind (run row14882Orientation.signs 32 0xa093a362a0626032a281a081a371a861a721a890a1806180a896a296a286a086a1b481939683967392738273917390738073ba92b9726372b1726172a06286527132703260329271827172302130))).map Grid.toRows)
private def box14882_7_gram8_run0 : Option (Grid 12) := box14882_7_gram8_run0Rows.map Grid.ofRows
private theorem box14882_7_gram8_run0_eq : (box14882_7_gram6_right.bind (run row14882Orientation.signs 32 0xa093a362a0626032a281a081a371a861a721a890a1806180a896a296a286a086a1b481939683967392738273917390738073ba92b9726372b1726172a06286527132703260329271827172302130)) = box14882_7_gram8_run0 := by decide +kernel

private def box14882_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_7_gram8_run0.bind (run row14882Orientation.signs 7 0xa093a362a0626032a281a081a371))).map Grid.toRows)
private def box14882_7_gram8_run32 : Option (Grid 12) := box14882_7_gram8_run32Rows.map Grid.ofRows
private theorem box14882_7_gram8_run32_eq : (box14882_7_gram8_run0.bind (run row14882Orientation.signs 7 0xa093a362a0626032a281a081a371)) = box14882_7_gram8_run32 := by decide +kernel

private theorem box14882_7_gram8_run : box14882_7_gram6_right.bind (run row14882Orientation.signs 39 0xa093a362a0626032a281a081a371a861a721a890a1806180a896a296a286a086a1b481939683967392738273917390738073ba92b9726372b1726172a06286527132703260329271827172302130) = box14882_7_gram8_run32 :=
  run_from_eq row14882Orientation.signs 32 7 0xa093a362a0626032a281a081a371a861a721a890a1806180a896a296a286a086a1b481939683967392738273917390738073ba92b9726372b1726172a06286527132703260329271827172302130 box14882_7_gram8_run0_eq (box14882_7_gram8_run32_eq)

def box14882_7_gram8 : Tree 12 := .close 39 0xa093a362a0626032a281a081a371a861a721a890a1806180a896a296a286a086a1b481939683967392738273917390738073ba92b9726372b1726172a06286527132703260329271827172302130
private theorem box14882_7_gram8_checked : box14882_7_gram8.checkToFrom row14882Orientation.signs (fun _ => false) box14882_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box14882_7_gram8_run (by decide +kernel)

def box14882_7_gram6 : Tree 12 := .split 19 0xb285b897b972b285b897b972b285b897b972b832a28682656532618092738273637260727032 2 3 (37535543541291) box14882_7_gram7 box14882_7_gram8
private theorem box14882_7_gram6_checked : box14882_7_gram6.checkToFrom row14882Orientation.signs (fun _ => false) box14882_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box14882_7_gram6_run box14882_7_gram6_left_eq box14882_7_gram6_right_eq box14882_7_gram7_checked box14882_7_gram8_checked

def box14882_7_gram4 : Tree 12 := .split 9 0x8265658282656582865282658273b253b872 2 7 (44346197587929) box14882_7_gram5 box14882_7_gram6
private theorem box14882_7_gram4_checked : box14882_7_gram4.checkToFrom row14882Orientation.signs (fun _ => false) box14882_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box14882_7_gram4_run box14882_7_gram4_left_eq box14882_7_gram4_right_eq box14882_7_gram5_checked box14882_7_gram6_checked

private def box14882_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_7_gram3_right.bind (run row14882Orientation.signs 1 0x7230))).map Grid.toRows)
private def box14882_7_gram9_run0 : Option (Grid 12) := box14882_7_gram9_run0Rows.map Grid.ofRows
private theorem box14882_7_gram9_run0_eq : (box14882_7_gram3_right.bind (run row14882Orientation.signs 1 0x7230)) = box14882_7_gram9_run0 := by decide +kernel

private theorem box14882_7_gram9_run : box14882_7_gram3_right.bind (run row14882Orientation.signs 1 0x7230) = box14882_7_gram9_run0 :=
  box14882_7_gram9_run0_eq

def box14882_7_gram9 : Tree 12 := .close 1 0x7230
private theorem box14882_7_gram9_checked : box14882_7_gram9.checkToFrom row14882Orientation.signs (fun _ => false) box14882_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box14882_7_gram9_run (by decide +kernel)

def box14882_7_gram3 : Tree 12 := .split 0 0x0 2 3 (53924485609803) box14882_7_gram4 box14882_7_gram9
private theorem box14882_7_gram3_checked : box14882_7_gram3.checkToFrom row14882Orientation.signs (fun _ => false) box14882_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box14882_7_gram3_run box14882_7_gram3_left_eq box14882_7_gram3_right_eq box14882_7_gram4_checked box14882_7_gram9_checked

private def box14882_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_7_gram2_right.bind (run row14882Orientation.signs 1 0xb872))).map Grid.toRows)
private def box14882_7_gram10_run0 : Option (Grid 12) := box14882_7_gram10_run0Rows.map Grid.ofRows
private theorem box14882_7_gram10_run0_eq : (box14882_7_gram2_right.bind (run row14882Orientation.signs 1 0xb872)) = box14882_7_gram10_run0 := by decide +kernel

private theorem box14882_7_gram10_run : box14882_7_gram2_right.bind (run row14882Orientation.signs 1 0xb872) = box14882_7_gram10_run0 :=
  box14882_7_gram10_run0_eq

private def box14882_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_7_gram10_run0 0 0 2 3 (53924485609803) false).map Grid.toRows)
private def box14882_7_gram10_left : Option (Grid 12) := box14882_7_gram10_leftRows.map Grid.ofRows
private theorem box14882_7_gram10_left_eq : splitChild? row14882Orientation.signs box14882_7_gram10_run0 0 0 2 3 (53924485609803) false = box14882_7_gram10_left := by decide +kernel

private def box14882_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_7_gram10_run0 0 0 2 3 (53924485609803) true).map Grid.toRows)
private def box14882_7_gram10_right : Option (Grid 12) := box14882_7_gram10_rightRows.map Grid.ofRows
private theorem box14882_7_gram10_right_eq : splitChild? row14882Orientation.signs box14882_7_gram10_run0 0 0 2 3 (53924485609803) true = box14882_7_gram10_right := by decide +kernel

private def box14882_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_7_gram10_left.bind (run row14882Orientation.signs 7 0xb8328265653292738273b2536372))).map Grid.toRows)
private def box14882_7_gram11_run0 : Option (Grid 12) := box14882_7_gram11_run0Rows.map Grid.ofRows
private theorem box14882_7_gram11_run0_eq : (box14882_7_gram10_left.bind (run row14882Orientation.signs 7 0xb8328265653292738273b2536372)) = box14882_7_gram11_run0 := by decide +kernel

private theorem box14882_7_gram11_run : box14882_7_gram10_left.bind (run row14882Orientation.signs 7 0xb8328265653292738273b2536372) = box14882_7_gram11_run0 :=
  box14882_7_gram11_run0_eq

private def box14882_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_7_gram11_run0 0 0 2 7 (90745389818228) false).map Grid.toRows)
private def box14882_7_gram11_left : Option (Grid 12) := box14882_7_gram11_leftRows.map Grid.ofRows
private theorem box14882_7_gram11_left_eq : splitChild? row14882Orientation.signs box14882_7_gram11_run0 0 0 2 7 (90745389818228) false = box14882_7_gram11_left := by decide +kernel

private def box14882_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_7_gram11_run0 0 0 2 7 (90745389818228) true).map Grid.toRows)
private def box14882_7_gram11_right : Option (Grid 12) := box14882_7_gram11_rightRows.map Grid.ofRows
private theorem box14882_7_gram11_right_eq : splitChild? row14882Orientation.signs box14882_7_gram11_run0 0 0 2 7 (90745389818228) true = box14882_7_gram11_right := by decide +kernel

private def box14882_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_7_gram11_left.bind (run row14882Orientation.signs 8 0xb897b987b9726180b8979273b9726072))).map Grid.toRows)
private def box14882_7_gram12_run0 : Option (Grid 12) := box14882_7_gram12_run0Rows.map Grid.ofRows
private theorem box14882_7_gram12_run0_eq : (box14882_7_gram11_left.bind (run row14882Orientation.signs 8 0xb897b987b9726180b8979273b9726072)) = box14882_7_gram12_run0 := by decide +kernel

private theorem box14882_7_gram12_run : box14882_7_gram11_left.bind (run row14882Orientation.signs 8 0xb897b987b9726180b8979273b9726072) = box14882_7_gram12_run0 :=
  box14882_7_gram12_run0_eq

private def box14882_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_7_gram12_run0 0 0 2 3 (37535543541291) false).map Grid.toRows)
private def box14882_7_gram12_left : Option (Grid 12) := box14882_7_gram12_leftRows.map Grid.ofRows
private theorem box14882_7_gram12_left_eq : splitChild? row14882Orientation.signs box14882_7_gram12_run0 0 0 2 3 (37535543541291) false = box14882_7_gram12_left := by decide +kernel

private def box14882_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_7_gram12_run0 0 0 2 3 (37535543541291) true).map Grid.toRows)
private def box14882_7_gram12_right : Option (Grid 12) := box14882_7_gram12_rightRows.map Grid.ofRows
private theorem box14882_7_gram12_right_eq : splitChild? row14882Orientation.signs box14882_7_gram12_run0 0 0 2 3 (37535543541291) true = box14882_7_gram12_right := by decide +kernel

private def box14882_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_7_gram12_left.bind (run row14882Orientation.signs 13 0x86b7b632b132b387a286b285b897b97261329273827363722130))).map Grid.toRows)
private def box14882_7_gram13_run0 : Option (Grid 12) := box14882_7_gram13_run0Rows.map Grid.ofRows
private theorem box14882_7_gram13_run0_eq : (box14882_7_gram12_left.bind (run row14882Orientation.signs 13 0x86b7b632b132b387a286b285b897b97261329273827363722130)) = box14882_7_gram13_run0 := by decide +kernel

private theorem box14882_7_gram13_run : box14882_7_gram12_left.bind (run row14882Orientation.signs 13 0x86b7b632b132b387a286b285b897b97261329273827363722130) = box14882_7_gram13_run0 :=
  box14882_7_gram13_run0_eq

private def box14882_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_7_gram13_run0 0 0 2 7 (79145591760653) false).map Grid.toRows)
private def box14882_7_gram13_left : Option (Grid 12) := box14882_7_gram13_leftRows.map Grid.ofRows
private theorem box14882_7_gram13_left_eq : splitChild? row14882Orientation.signs box14882_7_gram13_run0 0 0 2 7 (79145591760653) false = box14882_7_gram13_left := by decide +kernel

private def box14882_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_7_gram13_run0 0 0 2 7 (79145591760653) true).map Grid.toRows)
private def box14882_7_gram13_right : Option (Grid 12) := box14882_7_gram13_rightRows.map Grid.ofRows
private theorem box14882_7_gram13_right_eq : splitChild? row14882Orientation.signs box14882_7_gram13_run0 0 0 2 7 (79145591760653) true = box14882_7_gram13_right := by decide +kernel

private def box14882_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_7_gram13_left.bind (run row14882Orientation.signs 21 0xa821a180a810a2968265a1b4ba92a892b9729672a06265326032a296a286b28596839673927382736372))).map Grid.toRows)
private def box14882_7_gram14_run0 : Option (Grid 12) := box14882_7_gram14_run0Rows.map Grid.ofRows
private theorem box14882_7_gram14_run0_eq : (box14882_7_gram13_left.bind (run row14882Orientation.signs 21 0xa821a180a810a2968265a1b4ba92a892b9729672a06265326032a296a286b28596839673927382736372)) = box14882_7_gram14_run0 := by decide +kernel

private theorem box14882_7_gram14_run : box14882_7_gram13_left.bind (run row14882Orientation.signs 21 0xa821a180a810a2968265a1b4ba92a892b9729672a06265326032a296a286b28596839673927382736372) = box14882_7_gram14_run0 :=
  box14882_7_gram14_run0_eq

def box14882_7_gram14 : Tree 12 := .close 21 0xa821a180a810a2968265a1b4ba92a892b9729672a06265326032a296a286b28596839673927382736372
private theorem box14882_7_gram14_checked : box14882_7_gram14.checkToFrom row14882Orientation.signs (fun _ => false) box14882_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box14882_7_gram14_run (by decide +kernel)

private def box14882_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_7_gram13_right.bind (run row14882Orientation.signs 27 0xb18781a6a1b4b1a4a893a193ba92b972a3626132a281a86186b7a896a296b285a1b49683b87392738273ba92b972b672b37263726172))).map Grid.toRows)
private def box14882_7_gram15_run0 : Option (Grid 12) := box14882_7_gram15_run0Rows.map Grid.ofRows
private theorem box14882_7_gram15_run0_eq : (box14882_7_gram13_right.bind (run row14882Orientation.signs 27 0xb18781a6a1b4b1a4a893a193ba92b972a3626132a281a86186b7a896a296b285a1b49683b87392738273ba92b972b672b37263726172)) = box14882_7_gram15_run0 := by decide +kernel

private theorem box14882_7_gram15_run : box14882_7_gram13_right.bind (run row14882Orientation.signs 27 0xb18781a6a1b4b1a4a893a193ba92b972a3626132a281a86186b7a896a296b285a1b49683b87392738273ba92b972b672b37263726172) = box14882_7_gram15_run0 :=
  box14882_7_gram15_run0_eq

def box14882_7_gram15 : Tree 12 := .close 27 0xb18781a6a1b4b1a4a893a193ba92b972a3626132a281a86186b7a896a296b285a1b49683b87392738273ba92b972b672b37263726172
private theorem box14882_7_gram15_checked : box14882_7_gram15.checkToFrom row14882Orientation.signs (fun _ => false) box14882_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box14882_7_gram15_run (by decide +kernel)

def box14882_7_gram13 : Tree 12 := .split 13 0x86b7b632b132b387a286b285b897b97261329273827363722130 2 7 (79145591760653) box14882_7_gram14 box14882_7_gram15
private theorem box14882_7_gram13_checked : box14882_7_gram13.checkToFrom row14882Orientation.signs (fun _ => false) box14882_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box14882_7_gram13_run box14882_7_gram13_left_eq box14882_7_gram13_right_eq box14882_7_gram14_checked box14882_7_gram15_checked

private def box14882_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_7_gram12_right.bind (run row14882Orientation.signs 25 0xb1a4a193a362a281ba90a890a1b4ba92a892a062b132b03260329130b097a286b285927382739073807363727032b0212130))).map Grid.toRows)
private def box14882_7_gram16_run0 : Option (Grid 12) := box14882_7_gram16_run0Rows.map Grid.ofRows
private theorem box14882_7_gram16_run0_eq : (box14882_7_gram12_right.bind (run row14882Orientation.signs 25 0xb1a4a193a362a281ba90a890a1b4ba92a892a062b132b03260329130b097a286b285927382739073807363727032b0212130)) = box14882_7_gram16_run0 := by decide +kernel

private theorem box14882_7_gram16_run : box14882_7_gram12_right.bind (run row14882Orientation.signs 25 0xb1a4a193a362a281ba90a890a1b4ba92a892a062b132b03260329130b097a286b285927382739073807363727032b0212130) = box14882_7_gram16_run0 :=
  box14882_7_gram16_run0_eq

def box14882_7_gram16 : Tree 12 := .close 25 0xb1a4a193a362a281ba90a890a1b4ba92a892a062b132b03260329130b097a286b285927382739073807363727032b0212130
private theorem box14882_7_gram16_checked : box14882_7_gram16.checkToFrom row14882Orientation.signs (fun _ => false) box14882_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box14882_7_gram16_run (by decide +kernel)

def box14882_7_gram12 : Tree 12 := .split 8 0xb897b987b9726180b8979273b9726072 2 3 (37535543541291) box14882_7_gram13 box14882_7_gram16
private theorem box14882_7_gram12_checked : box14882_7_gram12.checkToFrom row14882Orientation.signs (fun _ => false) box14882_7_gram11_left = true :=
  Tree.checkToFrom_split_eq box14882_7_gram12_run box14882_7_gram12_left_eq box14882_7_gram12_right_eq box14882_7_gram13_checked box14882_7_gram16_checked

private def box14882_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_7_gram11_right.bind (run row14882Orientation.signs 8 0xb897b972b987b8739273b37263726072))).map Grid.toRows)
private def box14882_7_gram17_run0 : Option (Grid 12) := box14882_7_gram17_run0Rows.map Grid.ofRows
private theorem box14882_7_gram17_run0_eq : (box14882_7_gram11_right.bind (run row14882Orientation.signs 8 0xb897b972b987b8739273b37263726072)) = box14882_7_gram17_run0 := by decide +kernel

private theorem box14882_7_gram17_run : box14882_7_gram11_right.bind (run row14882Orientation.signs 8 0xb897b972b987b8739273b37263726072) = box14882_7_gram17_run0 :=
  box14882_7_gram17_run0_eq

private def box14882_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_7_gram17_run0 0 0 2 3 (37535543541291) false).map Grid.toRows)
private def box14882_7_gram17_left : Option (Grid 12) := box14882_7_gram17_leftRows.map Grid.ofRows
private theorem box14882_7_gram17_left_eq : splitChild? row14882Orientation.signs box14882_7_gram17_run0 0 0 2 3 (37535543541291) false = box14882_7_gram17_left := by decide +kernel

private def box14882_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_7_gram17_run0 0 0 2 3 (37535543541291) true).map Grid.toRows)
private def box14882_7_gram17_right : Option (Grid 12) := box14882_7_gram17_rightRows.map Grid.ofRows
private theorem box14882_7_gram17_right_eq : splitChild? row14882Orientation.signs box14882_7_gram17_run0 0 0 2 3 (37535543541291) true = box14882_7_gram17_right := by decide +kernel

private def box14882_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_7_gram17_left.bind (run row14882Orientation.signs 32 0xa193a362a281a890a896a296a1b4ba92a062b132a281a081a04196b7a896a1b492b39683b253ba92b972b372b632b13240b196b786b7b0975386a28692b392738273b253b3726372b6326532b132703260322130))).map Grid.toRows)
private def box14882_7_gram18_run0 : Option (Grid 12) := box14882_7_gram18_run0Rows.map Grid.ofRows
private theorem box14882_7_gram18_run0_eq : (box14882_7_gram17_left.bind (run row14882Orientation.signs 32 0xa193a362a281a890a896a296a1b4ba92a062b132a281a081a04196b7a896a1b492b39683b253ba92b972b372b632b13240b196b786b7b0975386a28692b392738273b253b3726372b6326532b132703260322130)) = box14882_7_gram18_run0 := by decide +kernel

private def box14882_7_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_7_gram18_run0.bind (run row14882Orientation.signs 10 0xa193a362a281a890a896a296a1b4ba92a062b132))).map Grid.toRows)
private def box14882_7_gram18_run32 : Option (Grid 12) := box14882_7_gram18_run32Rows.map Grid.ofRows
private theorem box14882_7_gram18_run32_eq : (box14882_7_gram18_run0.bind (run row14882Orientation.signs 10 0xa193a362a281a890a896a296a1b4ba92a062b132)) = box14882_7_gram18_run32 := by decide +kernel

private theorem box14882_7_gram18_run : box14882_7_gram17_left.bind (run row14882Orientation.signs 42 0xa193a362a281a890a896a296a1b4ba92a062b132a281a081a04196b7a896a1b492b39683b253ba92b972b372b632b13240b196b786b7b0975386a28692b392738273b253b3726372b6326532b132703260322130) = box14882_7_gram18_run32 :=
  run_from_eq row14882Orientation.signs 32 10 0xa193a362a281a890a896a296a1b4ba92a062b132a281a081a04196b7a896a1b492b39683b253ba92b972b372b632b13240b196b786b7b0975386a28692b392738273b253b3726372b6326532b132703260322130 box14882_7_gram18_run0_eq (box14882_7_gram18_run32_eq)

def box14882_7_gram18 : Tree 12 := .close 42 0xa193a362a281a890a896a296a1b4ba92a062b132a281a081a04196b7a896a1b492b39683b253ba92b972b372b632b13240b196b786b7b0975386a28692b392738273b253b3726372b6326532b132703260322130
private theorem box14882_7_gram18_checked : box14882_7_gram18.checkToFrom row14882Orientation.signs (fun _ => false) box14882_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box14882_7_gram18_run (by decide +kernel)

private def box14882_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_7_gram17_right.bind (run row14882Orientation.signs 32 0xa193a362a281a890a896a1b4a0b49683ba92b972a062b132b032603240b196b786b7b097b187a286b285927382739173b073907380736372b632713270322130))).map Grid.toRows)
private def box14882_7_gram19_run0 : Option (Grid 12) := box14882_7_gram19_run0Rows.map Grid.ofRows
private theorem box14882_7_gram19_run0_eq : (box14882_7_gram17_right.bind (run row14882Orientation.signs 32 0xa193a362a281a890a896a1b4a0b49683ba92b972a062b132b032603240b196b786b7b097b187a286b285927382739173b073907380736372b632713270322130)) = box14882_7_gram19_run0 := by decide +kernel

private theorem box14882_7_gram19_run : box14882_7_gram17_right.bind (run row14882Orientation.signs 32 0xa193a362a281a890a896a1b4a0b49683ba92b972a062b132b032603240b196b786b7b097b187a286b285927382739173b073907380736372b632713270322130) = box14882_7_gram19_run0 :=
  box14882_7_gram19_run0_eq

def box14882_7_gram19 : Tree 12 := .close 32 0xa193a362a281a890a896a1b4a0b49683ba92b972a062b132b032603240b196b786b7b097b187a286b285927382739173b073907380736372b632713270322130
private theorem box14882_7_gram19_checked : box14882_7_gram19.checkToFrom row14882Orientation.signs (fun _ => false) box14882_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box14882_7_gram19_run (by decide +kernel)

def box14882_7_gram17 : Tree 12 := .split 8 0xb897b972b987b8739273b37263726072 2 3 (37535543541291) box14882_7_gram18 box14882_7_gram19
private theorem box14882_7_gram17_checked : box14882_7_gram17.checkToFrom row14882Orientation.signs (fun _ => false) box14882_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box14882_7_gram17_run box14882_7_gram17_left_eq box14882_7_gram17_right_eq box14882_7_gram18_checked box14882_7_gram19_checked

def box14882_7_gram11 : Tree 12 := .split 7 0xb8328265653292738273b2536372 2 7 (90745389818228) box14882_7_gram12 box14882_7_gram17
private theorem box14882_7_gram11_checked : box14882_7_gram11.checkToFrom row14882Orientation.signs (fun _ => false) box14882_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box14882_7_gram11_run box14882_7_gram11_left_eq box14882_7_gram11_right_eq box14882_7_gram12_checked box14882_7_gram17_checked

private def box14882_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_7_gram10_right.bind (run row14882Orientation.signs 32 0x81a6a1b48193a1726172a762a281ba90a89091307130a1b4a0b490738073a892a062b032703240b1ba903270b097b187a286a086b2859273827390738073b9726072a0627032603292718271618072307130b897a286b972b8726372607270329271827172302130))).map Grid.toRows)
private def box14882_7_gram20_run0 : Option (Grid 12) := box14882_7_gram20_run0Rows.map Grid.ofRows
private theorem box14882_7_gram20_run0_eq : (box14882_7_gram10_right.bind (run row14882Orientation.signs 32 0x81a6a1b48193a1726172a762a281ba90a89091307130a1b4a0b490738073a892a062b032703240b1ba903270b097b187a286a086b2859273827390738073b9726072a0627032603292718271618072307130b897a286b972b8726372607270329271827172302130)) = box14882_7_gram20_run0 := by decide +kernel

private def box14882_7_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_7_gram20_run0.bind (run row14882Orientation.signs 20 0x81a6a1b48193a1726172a762a281ba90a89091307130a1b4a0b490738073a892a062b032703240b1))).map Grid.toRows)
private def box14882_7_gram20_run32 : Option (Grid 12) := box14882_7_gram20_run32Rows.map Grid.ofRows
private theorem box14882_7_gram20_run32_eq : (box14882_7_gram20_run0.bind (run row14882Orientation.signs 20 0x81a6a1b48193a1726172a762a281ba90a89091307130a1b4a0b490738073a892a062b032703240b1)) = box14882_7_gram20_run32 := by decide +kernel

private theorem box14882_7_gram20_run : box14882_7_gram10_right.bind (run row14882Orientation.signs 52 0x81a6a1b48193a1726172a762a281ba90a89091307130a1b4a0b490738073a892a062b032703240b1ba903270b097b187a286a086b2859273827390738073b9726072a0627032603292718271618072307130b897a286b972b8726372607270329271827172302130) = box14882_7_gram20_run32 :=
  run_from_eq row14882Orientation.signs 32 20 0x81a6a1b48193a1726172a762a281ba90a89091307130a1b4a0b490738073a892a062b032703240b1ba903270b097b187a286a086b2859273827390738073b9726072a0627032603292718271618072307130b897a286b972b8726372607270329271827172302130 box14882_7_gram20_run0_eq (box14882_7_gram20_run32_eq)

def box14882_7_gram20 : Tree 12 := .close 52 0x81a6a1b48193a1726172a762a281ba90a89091307130a1b4a0b490738073a892a062b032703240b1ba903270b097b187a286a086b2859273827390738073b9726072a0627032603292718271618072307130b897a286b972b8726372607270329271827172302130
private theorem box14882_7_gram20_checked : box14882_7_gram20.checkToFrom row14882Orientation.signs (fun _ => false) box14882_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box14882_7_gram20_run (by decide +kernel)

def box14882_7_gram10 : Tree 12 := .split 1 0xb872 2 3 (53924485609803) box14882_7_gram11 box14882_7_gram20
private theorem box14882_7_gram10_checked : box14882_7_gram10.checkToFrom row14882Orientation.signs (fun _ => false) box14882_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box14882_7_gram10_run box14882_7_gram10_left_eq box14882_7_gram10_right_eq box14882_7_gram11_checked box14882_7_gram20_checked

def box14882_7_gram2 : Tree 12 := .split 4 0x6582612092712130 2 7 (67545793703079) box14882_7_gram3 box14882_7_gram10
private theorem box14882_7_gram2_checked : box14882_7_gram2.checkToFrom row14882Orientation.signs (fun _ => false) box14882_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box14882_7_gram2_run box14882_7_gram2_left_eq box14882_7_gram2_right_eq box14882_7_gram3_checked box14882_7_gram10_checked

private def box14882_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_7_gram1_right.bind (run row14882Orientation.signs 1 0x7230))).map Grid.toRows)
private def box14882_7_gram21_run0 : Option (Grid 12) := box14882_7_gram21_run0Rows.map Grid.ofRows
private theorem box14882_7_gram21_run0_eq : (box14882_7_gram1_right.bind (run row14882Orientation.signs 1 0x7230)) = box14882_7_gram21_run0 := by decide +kernel

private theorem box14882_7_gram21_run : box14882_7_gram1_right.bind (run row14882Orientation.signs 1 0x7230) = box14882_7_gram21_run0 :=
  box14882_7_gram21_run0_eq

def box14882_7_gram21 : Tree 12 := .close 1 0x7230
private theorem box14882_7_gram21_checked : box14882_7_gram21.checkToFrom row14882Orientation.signs (fun _ => false) box14882_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box14882_7_gram21_run (by decide +kernel)

def box14882_7_gram1 : Tree 12 := .split 0 0x0 2 3 (86702369746827) box14882_7_gram2 box14882_7_gram21
private theorem box14882_7_gram1_checked : box14882_7_gram1.checkToFrom row14882Orientation.signs (fun _ => false) box14882_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box14882_7_gram1_run box14882_7_gram1_left_eq box14882_7_gram1_right_eq box14882_7_gram2_checked box14882_7_gram21_checked

private def box14882_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_7_gram0_right.bind (run row14882Orientation.signs 19 0x72b332105132213032102130321021303210213061203210213092b732b7b987b187a276b872))).map Grid.toRows)
private def box14882_7_gram22_run0 : Option (Grid 12) := box14882_7_gram22_run0Rows.map Grid.ofRows
private theorem box14882_7_gram22_run0_eq : (box14882_7_gram0_right.bind (run row14882Orientation.signs 19 0x72b332105132213032102130321021303210213061203210213092b732b7b987b187a276b872)) = box14882_7_gram22_run0 := by decide +kernel

private theorem box14882_7_gram22_run : box14882_7_gram0_right.bind (run row14882Orientation.signs 19 0x72b332105132213032102130321021303210213061203210213092b732b7b987b187a276b872) = box14882_7_gram22_run0 :=
  box14882_7_gram22_run0_eq

private def box14882_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_7_gram22_run0 0 0 2 3 (81309343637536) false).map Grid.toRows)
private def box14882_7_gram22_left : Option (Grid 12) := box14882_7_gram22_leftRows.map Grid.ofRows
private theorem box14882_7_gram22_left_eq : splitChild? row14882Orientation.signs box14882_7_gram22_run0 0 0 2 3 (81309343637536) false = box14882_7_gram22_left := by decide +kernel

private def box14882_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_7_gram22_run0 0 0 2 3 (81309343637536) true).map Grid.toRows)
private def box14882_7_gram22_right : Option (Grid 12) := box14882_7_gram22_rightRows.map Grid.ofRows
private theorem box14882_7_gram22_right_eq : splitChild? row14882Orientation.signs box14882_7_gram22_run0 0 0 2 3 (81309343637536) true = box14882_7_gram22_right := by decide +kernel

private def box14882_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_7_gram22_left.bind (run row14882Orientation.signs 2 0x92312130))).map Grid.toRows)
private def box14882_7_gram23_run0 : Option (Grid 12) := box14882_7_gram23_run0Rows.map Grid.ofRows
private theorem box14882_7_gram23_run0_eq : (box14882_7_gram22_left.bind (run row14882Orientation.signs 2 0x92312130)) = box14882_7_gram23_run0 := by decide +kernel

private theorem box14882_7_gram23_run : box14882_7_gram22_left.bind (run row14882Orientation.signs 2 0x92312130) = box14882_7_gram23_run0 :=
  box14882_7_gram23_run0_eq

private def box14882_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_7_gram23_run0 0 0 2 7 (135728550966172) false).map Grid.toRows)
private def box14882_7_gram23_left : Option (Grid 12) := box14882_7_gram23_leftRows.map Grid.ofRows
private theorem box14882_7_gram23_left_eq : splitChild? row14882Orientation.signs box14882_7_gram23_run0 0 0 2 7 (135728550966172) false = box14882_7_gram23_left := by decide +kernel

private def box14882_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_7_gram23_run0 0 0 2 7 (135728550966172) true).map Grid.toRows)
private def box14882_7_gram23_right : Option (Grid 12) := box14882_7_gram23_rightRows.map Grid.ofRows
private theorem box14882_7_gram23_right_eq : splitChild? row14882Orientation.signs box14882_7_gram23_run0 0 0 2 7 (135728550966172) true = box14882_7_gram23_right := by decide +kernel

private def box14882_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_7_gram23_left.bind (run row14882Orientation.signs 26 0xb1a4a172a762a281ba90a890a892a062a281a041a1b4ba92a892b972b13240b1b021b297b097a286927382738073b97260727032))).map Grid.toRows)
private def box14882_7_gram24_run0 : Option (Grid 12) := box14882_7_gram24_run0Rows.map Grid.ofRows
private theorem box14882_7_gram24_run0_eq : (box14882_7_gram23_left.bind (run row14882Orientation.signs 26 0xb1a4a172a762a281ba90a890a892a062a281a041a1b4ba92a892b972b13240b1b021b297b097a286927382738073b97260727032)) = box14882_7_gram24_run0 := by decide +kernel

private theorem box14882_7_gram24_run : box14882_7_gram23_left.bind (run row14882Orientation.signs 26 0xb1a4a172a762a281ba90a890a892a062a281a041a1b4ba92a892b972b13240b1b021b297b097a286927382738073b97260727032) = box14882_7_gram24_run0 :=
  box14882_7_gram24_run0_eq

def box14882_7_gram24 : Tree 12 := .close 26 0xb1a4a172a762a281ba90a890a892a062a281a041a1b4ba92a892b972b13240b1b021b297b097a286927382738073b97260727032
private theorem box14882_7_gram24_checked : box14882_7_gram24.checkToFrom row14882Orientation.signs (fun _ => false) box14882_7_gram23_left = true :=
  Tree.checkToFrom_close_eq box14882_7_gram24_run (by decide +kernel)

private def box14882_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_7_gram23_right.bind (run row14882Orientation.signs 1 0x32b7))).map Grid.toRows)
private def box14882_7_gram25_run0 : Option (Grid 12) := box14882_7_gram25_run0Rows.map Grid.ofRows
private theorem box14882_7_gram25_run0_eq : (box14882_7_gram23_right.bind (run row14882Orientation.signs 1 0x32b7)) = box14882_7_gram25_run0 := by decide +kernel

private theorem box14882_7_gram25_run : box14882_7_gram23_right.bind (run row14882Orientation.signs 1 0x32b7) = box14882_7_gram25_run0 :=
  box14882_7_gram25_run0_eq

def box14882_7_gram25 : Tree 12 := .close 1 0x32b7
private theorem box14882_7_gram25_checked : box14882_7_gram25.checkToFrom row14882Orientation.signs (fun _ => false) box14882_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box14882_7_gram25_run (by decide +kernel)

def box14882_7_gram23 : Tree 12 := .split 2 0x92312130 2 7 (135728550966172) box14882_7_gram24 box14882_7_gram25
private theorem box14882_7_gram23_checked : box14882_7_gram23.checkToFrom row14882Orientation.signs (fun _ => false) box14882_7_gram22_left = true :=
  Tree.checkToFrom_split_eq box14882_7_gram23_run box14882_7_gram23_left_eq box14882_7_gram23_right_eq box14882_7_gram24_checked box14882_7_gram25_checked

private def box14882_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_7_gram22_right.bind (run row14882Orientation.signs 32 0xa165a1b461b4b193a5b291b2ba92b692a182b9729672b6326532b1325132823192b032b0b23072302130b320321072b970b9a598539895b792b7b297b097a276957365826182b9726372b032b271927182317521b02172302130))).map Grid.toRows)
private def box14882_7_gram26_run0 : Option (Grid 12) := box14882_7_gram26_run0Rows.map Grid.ofRows
private theorem box14882_7_gram26_run0_eq : (box14882_7_gram22_right.bind (run row14882Orientation.signs 32 0xa165a1b461b4b193a5b291b2ba92b692a182b9729672b6326532b1325132823192b032b0b23072302130b320321072b970b9a598539895b792b7b297b097a276957365826182b9726372b032b271927182317521b02172302130)) = box14882_7_gram26_run0 := by decide +kernel

private def box14882_7_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_7_gram26_run0.bind (run row14882Orientation.signs 13 0xa165a1b461b4b193a5b291b2ba92b692a182b9729672b6326532))).map Grid.toRows)
private def box14882_7_gram26_run32 : Option (Grid 12) := box14882_7_gram26_run32Rows.map Grid.ofRows
private theorem box14882_7_gram26_run32_eq : (box14882_7_gram26_run0.bind (run row14882Orientation.signs 13 0xa165a1b461b4b193a5b291b2ba92b692a182b9729672b6326532)) = box14882_7_gram26_run32 := by decide +kernel

private theorem box14882_7_gram26_run : box14882_7_gram22_right.bind (run row14882Orientation.signs 45 0xa165a1b461b4b193a5b291b2ba92b692a182b9729672b6326532b1325132823192b032b0b23072302130b320321072b970b9a598539895b792b7b297b097a276957365826182b9726372b032b271927182317521b02172302130) = box14882_7_gram26_run32 :=
  run_from_eq row14882Orientation.signs 32 13 0xa165a1b461b4b193a5b291b2ba92b692a182b9729672b6326532b1325132823192b032b0b23072302130b320321072b970b9a598539895b792b7b297b097a276957365826182b9726372b032b271927182317521b02172302130 box14882_7_gram26_run0_eq (box14882_7_gram26_run32_eq)

def box14882_7_gram26 : Tree 12 := .close 45 0xa165a1b461b4b193a5b291b2ba92b692a182b9729672b6326532b1325132823192b032b0b23072302130b320321072b970b9a598539895b792b7b297b097a276957365826182b9726372b032b271927182317521b02172302130
private theorem box14882_7_gram26_checked : box14882_7_gram26.checkToFrom row14882Orientation.signs (fun _ => false) box14882_7_gram22_right = true :=
  Tree.checkToFrom_close_eq box14882_7_gram26_run (by decide +kernel)

def box14882_7_gram22 : Tree 12 := .split 19 0x72b332105132213032102130321021303210213061203210213092b732b7b987b187a276b872 2 3 (81309343637536) box14882_7_gram23 box14882_7_gram26
private theorem box14882_7_gram22_checked : box14882_7_gram22.checkToFrom row14882Orientation.signs (fun _ => false) box14882_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box14882_7_gram22_run box14882_7_gram22_left_eq box14882_7_gram22_right_eq box14882_7_gram23_checked box14882_7_gram26_checked

def box14882_7_gram0 : Tree 12 := .split 3 0x92865183b973 2 7 (113944985933378) box14882_7_gram1 box14882_7_gram22
private theorem box14882_7_gram0_checked : box14882_7_gram0.checkToFrom row14882Orientation.signs (fun _ => false) box14882_7_start = true :=
  Tree.checkToFrom_split_eq box14882_7_gram0_run box14882_7_gram0_left_eq box14882_7_gram0_right_eq box14882_7_gram1_checked box14882_7_gram22_checked

def box14882_7 : CoherenceTree 12 := .box box14882_7_gram0

theorem box14882_7_checked : box14882_7.withAngles row14882Pattern row14882Orientation.signs row14882Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14882Pattern) (s := row14882Orientation.signs) (cuts := row14882Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box14882_7_gram0)
    box14882_7_start_eq box14882_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
