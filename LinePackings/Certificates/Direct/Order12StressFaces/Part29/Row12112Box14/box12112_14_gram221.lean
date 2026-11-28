module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.Bounds

/-! # Gram checks for row 12112 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_14_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram173_right.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_14_gram221_run0 : Option (Grid 12) := box12112_14_gram221_run0Rows.map Grid.ofRows
private theorem box12112_14_gram221_run0_eq : (box12112_14_gram173_right.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_14_gram221_run0 := by decide +kernel

private theorem box12112_14_gram221_run : box12112_14_gram173_right.bind (run row12112Orientation.signs 2 0x72832130) = box12112_14_gram221_run0 :=
  box12112_14_gram221_run0_eq

private def box12112_14_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram221_run0 0 0 3 6 (-8825760515265) false).map Grid.toRows)
private def box12112_14_gram221_left : Option (Grid 12) := box12112_14_gram221_leftRows.map Grid.ofRows
private theorem box12112_14_gram221_left_eq : splitChild? row12112Orientation.signs box12112_14_gram221_run0 0 0 3 6 (-8825760515265) false = box12112_14_gram221_left := by decide +kernel

private def box12112_14_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram221_run0 0 0 3 6 (-8825760515265) true).map Grid.toRows)
private def box12112_14_gram221_right : Option (Grid 12) := box12112_14_gram221_rightRows.map Grid.ofRows
private theorem box12112_14_gram221_right_eq : splitChild? row12112Orientation.signs box12112_14_gram221_run0 0 0 3 6 (-8825760515265) true = box12112_14_gram221_right := by decide +kernel

private def box12112_14_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram221_left.bind (run row12112Orientation.signs 7 0x5132512086737263506365326032))).map Grid.toRows)
private def box12112_14_gram222_run0 : Option (Grid 12) := box12112_14_gram222_run0Rows.map Grid.ofRows
private theorem box12112_14_gram222_run0_eq : (box12112_14_gram221_left.bind (run row12112Orientation.signs 7 0x5132512086737263506365326032)) = box12112_14_gram222_run0 := by decide +kernel

private theorem box12112_14_gram222_run : box12112_14_gram221_left.bind (run row12112Orientation.signs 7 0x5132512086737263506365326032) = box12112_14_gram222_run0 :=
  box12112_14_gram222_run0_eq

private def box12112_14_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram222_run0 0 0 2 8 (-137029133327611) false).map Grid.toRows)
private def box12112_14_gram222_left : Option (Grid 12) := box12112_14_gram222_leftRows.map Grid.ofRows
private theorem box12112_14_gram222_left_eq : splitChild? row12112Orientation.signs box12112_14_gram222_run0 0 0 2 8 (-137029133327611) false = box12112_14_gram222_left := by decide +kernel

private def box12112_14_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram222_run0 0 0 2 8 (-137029133327611) true).map Grid.toRows)
private def box12112_14_gram222_right : Option (Grid 12) := box12112_14_gram222_rightRows.map Grid.ofRows
private theorem box12112_14_gram222_right_eq : splitChild? row12112Orientation.signs box12112_14_gram222_run0 0 0 2 8 (-137029133327611) true = box12112_14_gram222_right := by decide +kernel

private def box12112_14_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram222_left.bind (run row12112Orientation.signs 3 0x728575217283))).map Grid.toRows)
private def box12112_14_gram223_run0 : Option (Grid 12) := box12112_14_gram223_run0Rows.map Grid.ofRows
private theorem box12112_14_gram223_run0_eq : (box12112_14_gram222_left.bind (run row12112Orientation.signs 3 0x728575217283)) = box12112_14_gram223_run0 := by decide +kernel

private theorem box12112_14_gram223_run : box12112_14_gram222_left.bind (run row12112Orientation.signs 3 0x728575217283) = box12112_14_gram223_run0 :=
  box12112_14_gram223_run0_eq

private def box12112_14_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram223_run0 0 0 2 3 (63567992933218) false).map Grid.toRows)
private def box12112_14_gram223_left : Option (Grid 12) := box12112_14_gram223_leftRows.map Grid.ofRows
private theorem box12112_14_gram223_left_eq : splitChild? row12112Orientation.signs box12112_14_gram223_run0 0 0 2 3 (63567992933218) false = box12112_14_gram223_left := by decide +kernel

private def box12112_14_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram223_run0 0 0 2 3 (63567992933218) true).map Grid.toRows)
private def box12112_14_gram223_right : Option (Grid 12) := box12112_14_gram223_rightRows.map Grid.ofRows
private theorem box12112_14_gram223_right_eq : splitChild? row12112Orientation.signs box12112_14_gram223_run0 0 0 2 3 (63567992933218) true = box12112_14_gram223_right := by decide +kernel

private def box12112_14_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram223_left.bind (run row12112Orientation.signs 16 0x8296928686328296927172857283918371839362815286327532813292712130))).map Grid.toRows)
private def box12112_14_gram224_run0 : Option (Grid 12) := box12112_14_gram224_run0Rows.map Grid.ofRows
private theorem box12112_14_gram224_run0_eq : (box12112_14_gram223_left.bind (run row12112Orientation.signs 16 0x8296928686328296927172857283918371839362815286327532813292712130)) = box12112_14_gram224_run0 := by decide +kernel

private theorem box12112_14_gram224_run : box12112_14_gram223_left.bind (run row12112Orientation.signs 16 0x8296928686328296927172857283918371839362815286327532813292712130) = box12112_14_gram224_run0 :=
  box12112_14_gram224_run0_eq

def box12112_14_gram224 : Tree 12 := .close 16 0x8296928686328296927172857283918371839362815286327532813292712130
private theorem box12112_14_gram224_checked : box12112_14_gram224.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram223_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram224_run (by decide +kernel)

private def box12112_14_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram223_right.bind (run row12112Orientation.signs 7 0x9286928595628632653292712130))).map Grid.toRows)
private def box12112_14_gram225_run0 : Option (Grid 12) := box12112_14_gram225_run0Rows.map Grid.ofRows
private theorem box12112_14_gram225_run0_eq : (box12112_14_gram223_right.bind (run row12112Orientation.signs 7 0x9286928595628632653292712130)) = box12112_14_gram225_run0 := by decide +kernel

private theorem box12112_14_gram225_run : box12112_14_gram223_right.bind (run row12112Orientation.signs 7 0x9286928595628632653292712130) = box12112_14_gram225_run0 :=
  box12112_14_gram225_run0_eq

def box12112_14_gram225 : Tree 12 := .close 7 0x9286928595628632653292712130
private theorem box12112_14_gram225_checked : box12112_14_gram225.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram223_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram225_run (by decide +kernel)

def box12112_14_gram223 : Tree 12 := .split 3 0x728575217283 2 3 (63567992933218) box12112_14_gram224 box12112_14_gram225
private theorem box12112_14_gram223_checked : box12112_14_gram223.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram222_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram223_run box12112_14_gram223_left_eq box12112_14_gram223_right_eq box12112_14_gram224_checked box12112_14_gram225_checked

private theorem box12112_14_gram226_run : box12112_14_gram222_right.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram222_right :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram222_right

private def box12112_14_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram222_right 0 0 2 3 (63567992933218) false).map Grid.toRows)
private def box12112_14_gram226_left : Option (Grid 12) := box12112_14_gram226_leftRows.map Grid.ofRows
private theorem box12112_14_gram226_left_eq : splitChild? row12112Orientation.signs box12112_14_gram222_right 0 0 2 3 (63567992933218) false = box12112_14_gram226_left := by decide +kernel

private def box12112_14_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram222_right 0 0 2 3 (63567992933218) true).map Grid.toRows)
private def box12112_14_gram226_right : Option (Grid 12) := box12112_14_gram226_rightRows.map Grid.ofRows
private theorem box12112_14_gram226_right_eq : splitChild? row12112Orientation.signs box12112_14_gram222_right 0 0 2 3 (63567992933218) true = box12112_14_gram226_right := by decide +kernel

private def box12112_14_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram226_left.bind (run row12112Orientation.signs 7 0x8652815265325132503292712130))).map Grid.toRows)
private def box12112_14_gram227_run0 : Option (Grid 12) := box12112_14_gram227_run0Rows.map Grid.ofRows
private theorem box12112_14_gram227_run0_eq : (box12112_14_gram226_left.bind (run row12112Orientation.signs 7 0x8652815265325132503292712130)) = box12112_14_gram227_run0 := by decide +kernel

private theorem box12112_14_gram227_run : box12112_14_gram226_left.bind (run row12112Orientation.signs 7 0x8652815265325132503292712130) = box12112_14_gram227_run0 :=
  box12112_14_gram227_run0_eq

private def box12112_14_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram227_run0 0 0 3 6 (-20791561235030) false).map Grid.toRows)
private def box12112_14_gram227_left : Option (Grid 12) := box12112_14_gram227_leftRows.map Grid.ofRows
private theorem box12112_14_gram227_left_eq : splitChild? row12112Orientation.signs box12112_14_gram227_run0 0 0 3 6 (-20791561235030) false = box12112_14_gram227_left := by decide +kernel

private def box12112_14_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram227_run0 0 0 3 6 (-20791561235030) true).map Grid.toRows)
private def box12112_14_gram227_right : Option (Grid 12) := box12112_14_gram227_rightRows.map Grid.ofRows
private theorem box12112_14_gram227_right_eq : splitChild? row12112Orientation.signs box12112_14_gram227_run0 0 0 3 6 (-20791561235030) true = box12112_14_gram227_right := by decide +kernel

private def box12112_14_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram227_left.bind (run row12112Orientation.signs 6 0xb26393629062653261326032))).map Grid.toRows)
private def box12112_14_gram228_run0 : Option (Grid 12) := box12112_14_gram228_run0Rows.map Grid.ofRows
private theorem box12112_14_gram228_run0_eq : (box12112_14_gram227_left.bind (run row12112Orientation.signs 6 0xb26393629062653261326032)) = box12112_14_gram228_run0 := by decide +kernel

private theorem box12112_14_gram228_run : box12112_14_gram227_left.bind (run row12112Orientation.signs 6 0xb26393629062653261326032) = box12112_14_gram228_run0 :=
  box12112_14_gram228_run0_eq

private def box12112_14_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram228_run0 0 0 2 8 (-125440880142128) false).map Grid.toRows)
private def box12112_14_gram228_left : Option (Grid 12) := box12112_14_gram228_leftRows.map Grid.ofRows
private theorem box12112_14_gram228_left_eq : splitChild? row12112Orientation.signs box12112_14_gram228_run0 0 0 2 8 (-125440880142128) false = box12112_14_gram228_left := by decide +kernel

private def box12112_14_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram228_run0 0 0 2 8 (-125440880142128) true).map Grid.toRows)
private def box12112_14_gram228_right : Option (Grid 12) := box12112_14_gram228_rightRows.map Grid.ofRows
private theorem box12112_14_gram228_right_eq : splitChild? row12112Orientation.signs box12112_14_gram228_run0 0 0 2 8 (-125440880142128) true = box12112_14_gram228_right := by decide +kernel

private def box12112_14_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram228_left.bind (run row12112Orientation.signs 23 0x61988196918386929362619892868163869090659582927190717285706375217683728391835082805286328132))).map Grid.toRows)
private def box12112_14_gram229_run0 : Option (Grid 12) := box12112_14_gram229_run0Rows.map Grid.ofRows
private theorem box12112_14_gram229_run0_eq : (box12112_14_gram228_left.bind (run row12112Orientation.signs 23 0x61988196918386929362619892868163869090659582927190717285706375217683728391835082805286328132)) = box12112_14_gram229_run0 := by decide +kernel

private theorem box12112_14_gram229_run : box12112_14_gram228_left.bind (run row12112Orientation.signs 23 0x61988196918386929362619892868163869090659582927190717285706375217683728391835082805286328132) = box12112_14_gram229_run0 :=
  box12112_14_gram229_run0_eq

def box12112_14_gram229 : Tree 12 := .close 23 0x61988196918386929362619892868163869090659582927190717285706375217683728391835082805286328132
private theorem box12112_14_gram229_checked : box12112_14_gram229.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram228_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram229_run (by decide +kernel)

private def box12112_14_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram228_right.bind (run row12112Orientation.signs 21 0xb372b36272b1b271b1a5a194b563b2639182b372653271329286b276b165768372835382518286328132))).map Grid.toRows)
private def box12112_14_gram230_run0 : Option (Grid 12) := box12112_14_gram230_run0Rows.map Grid.ofRows
private theorem box12112_14_gram230_run0_eq : (box12112_14_gram228_right.bind (run row12112Orientation.signs 21 0xb372b36272b1b271b1a5a194b563b2639182b372653271329286b276b165768372835382518286328132)) = box12112_14_gram230_run0 := by decide +kernel

private theorem box12112_14_gram230_run : box12112_14_gram228_right.bind (run row12112Orientation.signs 21 0xb372b36272b1b271b1a5a194b563b2639182b372653271329286b276b165768372835382518286328132) = box12112_14_gram230_run0 :=
  box12112_14_gram230_run0_eq

def box12112_14_gram230 : Tree 12 := .close 21 0xb372b36272b1b271b1a5a194b563b2639182b372653271329286b276b165768372835382518286328132
private theorem box12112_14_gram230_checked : box12112_14_gram230.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram228_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram230_run (by decide +kernel)

def box12112_14_gram228 : Tree 12 := .split 6 0xb26393629062653261326032 2 8 (-125440880142128) box12112_14_gram229 box12112_14_gram230
private theorem box12112_14_gram228_checked : box12112_14_gram228.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram227_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram228_run box12112_14_gram228_left_eq box12112_14_gram228_right_eq box12112_14_gram229_checked box12112_14_gram230_checked

private def box12112_14_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram227_right.bind (run row12112Orientation.signs 6 0x936290628652653261326032))).map Grid.toRows)
private def box12112_14_gram231_run0 : Option (Grid 12) := box12112_14_gram231_run0Rows.map Grid.ofRows
private theorem box12112_14_gram231_run0_eq : (box12112_14_gram227_right.bind (run row12112Orientation.signs 6 0x936290628652653261326032)) = box12112_14_gram231_run0 := by decide +kernel

private theorem box12112_14_gram231_run : box12112_14_gram227_right.bind (run row12112Orientation.signs 6 0x936290628652653261326032) = box12112_14_gram231_run0 :=
  box12112_14_gram231_run0_eq

private def box12112_14_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram231_run0 0 0 2 8 (-125440880142128) false).map Grid.toRows)
private def box12112_14_gram231_left : Option (Grid 12) := box12112_14_gram231_leftRows.map Grid.ofRows
private theorem box12112_14_gram231_left_eq : splitChild? row12112Orientation.signs box12112_14_gram231_run0 0 0 2 8 (-125440880142128) false = box12112_14_gram231_left := by decide +kernel

private def box12112_14_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram231_run0 0 0 2 8 (-125440880142128) true).map Grid.toRows)
private def box12112_14_gram231_right : Option (Grid 12) := box12112_14_gram231_rightRows.map Grid.ofRows
private theorem box12112_14_gram231_right_eq : splitChild? row12112Orientation.signs box12112_14_gram231_run0 0 0 2 8 (-125440880142128) true = box12112_14_gram231_right := by decide +kernel

private def box12112_14_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram231_left.bind (run row12112Orientation.signs 32 0x864186908490619881969086918381638063936284919071869092869065819391838063958293629271907186909286806371327032869072839071728570637521768372839183508286328132))).map Grid.toRows)
private def box12112_14_gram232_run0 : Option (Grid 12) := box12112_14_gram232_run0Rows.map Grid.ofRows
private theorem box12112_14_gram232_run0_eq : (box12112_14_gram231_left.bind (run row12112Orientation.signs 32 0x864186908490619881969086918381638063936284919071869092869065819391838063958293629271907186909286806371327032869072839071728570637521768372839183508286328132)) = box12112_14_gram232_run0 := by decide +kernel

private def box12112_14_gram232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram232_run0.bind (run row12112Orientation.signs 7 0x8641869084906198819690869183))).map Grid.toRows)
private def box12112_14_gram232_run32 : Option (Grid 12) := box12112_14_gram232_run32Rows.map Grid.ofRows
private theorem box12112_14_gram232_run32_eq : (box12112_14_gram232_run0.bind (run row12112Orientation.signs 7 0x8641869084906198819690869183)) = box12112_14_gram232_run32 := by decide +kernel

private theorem box12112_14_gram232_run : box12112_14_gram231_left.bind (run row12112Orientation.signs 39 0x864186908490619881969086918381638063936284919071869092869065819391838063958293629271907186909286806371327032869072839071728570637521768372839183508286328132) = box12112_14_gram232_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x864186908490619881969086918381638063936284919071869092869065819391838063958293629271907186909286806371327032869072839071728570637521768372839183508286328132 box12112_14_gram232_run0_eq (box12112_14_gram232_run32_eq)

def box12112_14_gram232 : Tree 12 := .close 39 0x864186908490619881969086918381638063936284919071869092869065819391838063958293629271907186909286806371327032869072839071728570637521768372839183508286328132
private theorem box12112_14_gram232_checked : box12112_14_gram232.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram231_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram232_run (by decide +kernel)

private def box12112_14_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram231_right.bind (run row12112Orientation.signs 18 0x21b7b1a5a194b563b2639182b372653271329286b276b165768372835382518286328132))).map Grid.toRows)
private def box12112_14_gram233_run0 : Option (Grid 12) := box12112_14_gram233_run0Rows.map Grid.ofRows
private theorem box12112_14_gram233_run0_eq : (box12112_14_gram231_right.bind (run row12112Orientation.signs 18 0x21b7b1a5a194b563b2639182b372653271329286b276b165768372835382518286328132)) = box12112_14_gram233_run0 := by decide +kernel

private theorem box12112_14_gram233_run : box12112_14_gram231_right.bind (run row12112Orientation.signs 18 0x21b7b1a5a194b563b2639182b372653271329286b276b165768372835382518286328132) = box12112_14_gram233_run0 :=
  box12112_14_gram233_run0_eq

def box12112_14_gram233 : Tree 12 := .close 18 0x21b7b1a5a194b563b2639182b372653271329286b276b165768372835382518286328132
private theorem box12112_14_gram233_checked : box12112_14_gram233.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram231_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram233_run (by decide +kernel)

def box12112_14_gram231 : Tree 12 := .split 6 0x936290628652653261326032 2 8 (-125440880142128) box12112_14_gram232 box12112_14_gram233
private theorem box12112_14_gram231_checked : box12112_14_gram231.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram227_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram231_run box12112_14_gram231_left_eq box12112_14_gram231_right_eq box12112_14_gram232_checked box12112_14_gram233_checked

def box12112_14_gram227 : Tree 12 := .split 7 0x8652815265325132503292712130 3 6 (-20791561235030) box12112_14_gram228 box12112_14_gram231
private theorem box12112_14_gram227_checked : box12112_14_gram227.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram226_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram227_run box12112_14_gram227_left_eq box12112_14_gram227_right_eq box12112_14_gram228_checked box12112_14_gram231_checked

private def box12112_14_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram226_right.bind (run row12112Orientation.signs 9 0x927176837283918393628632813292712130))).map Grid.toRows)
private def box12112_14_gram234_run0 : Option (Grid 12) := box12112_14_gram234_run0Rows.map Grid.ofRows
private theorem box12112_14_gram234_run0_eq : (box12112_14_gram226_right.bind (run row12112Orientation.signs 9 0x927176837283918393628632813292712130)) = box12112_14_gram234_run0 := by decide +kernel

private theorem box12112_14_gram234_run : box12112_14_gram226_right.bind (run row12112Orientation.signs 9 0x927176837283918393628632813292712130) = box12112_14_gram234_run0 :=
  box12112_14_gram234_run0_eq

private def box12112_14_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram234_run0 0 0 3 6 (-20791561235030) false).map Grid.toRows)
private def box12112_14_gram234_left : Option (Grid 12) := box12112_14_gram234_leftRows.map Grid.ofRows
private theorem box12112_14_gram234_left_eq : splitChild? row12112Orientation.signs box12112_14_gram234_run0 0 0 3 6 (-20791561235030) false = box12112_14_gram234_left := by decide +kernel

private def box12112_14_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram234_run0 0 0 3 6 (-20791561235030) true).map Grid.toRows)
private def box12112_14_gram234_right : Option (Grid 12) := box12112_14_gram234_rightRows.map Grid.ofRows
private theorem box12112_14_gram234_right_eq : splitChild? row12112Orientation.signs box12112_14_gram234_run0 0 0 3 6 (-20791561235030) true = box12112_14_gram234_right := by decide +kernel

private def box12112_14_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram234_left.bind (run row12112Orientation.signs 9 0x928692859562865265988296956286326532))).map Grid.toRows)
private def box12112_14_gram235_run0 : Option (Grid 12) := box12112_14_gram235_run0Rows.map Grid.ofRows
private theorem box12112_14_gram235_run0_eq : (box12112_14_gram234_left.bind (run row12112Orientation.signs 9 0x928692859562865265988296956286326532)) = box12112_14_gram235_run0 := by decide +kernel

private theorem box12112_14_gram235_run : box12112_14_gram234_left.bind (run row12112Orientation.signs 9 0x928692859562865265988296956286326532) = box12112_14_gram235_run0 :=
  box12112_14_gram235_run0_eq

def box12112_14_gram235 : Tree 12 := .close 9 0x928692859562865265988296956286326532
private theorem box12112_14_gram235_checked : box12112_14_gram235.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram234_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram235_run (by decide +kernel)

private def box12112_14_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram234_right.bind (run row12112Orientation.signs 22 0x6198819691839362869061989286816380638690867390717690706390719031768391837063936261326032))).map Grid.toRows)
private def box12112_14_gram236_run0 : Option (Grid 12) := box12112_14_gram236_run0Rows.map Grid.ofRows
private theorem box12112_14_gram236_run0_eq : (box12112_14_gram234_right.bind (run row12112Orientation.signs 22 0x6198819691839362869061989286816380638690867390717690706390719031768391837063936261326032)) = box12112_14_gram236_run0 := by decide +kernel

private theorem box12112_14_gram236_run : box12112_14_gram234_right.bind (run row12112Orientation.signs 22 0x6198819691839362869061989286816380638690867390717690706390719031768391837063936261326032) = box12112_14_gram236_run0 :=
  box12112_14_gram236_run0_eq

def box12112_14_gram236 : Tree 12 := .close 22 0x6198819691839362869061989286816380638690867390717690706390719031768391837063936261326032
private theorem box12112_14_gram236_checked : box12112_14_gram236.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram234_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram236_run (by decide +kernel)

def box12112_14_gram234 : Tree 12 := .split 9 0x927176837283918393628632813292712130 3 6 (-20791561235030) box12112_14_gram235 box12112_14_gram236
private theorem box12112_14_gram234_checked : box12112_14_gram234.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram226_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram234_run box12112_14_gram234_left_eq box12112_14_gram234_right_eq box12112_14_gram235_checked box12112_14_gram236_checked

def box12112_14_gram226 : Tree 12 := .split 0 0x0 2 3 (63567992933218) box12112_14_gram227 box12112_14_gram234
private theorem box12112_14_gram226_checked : box12112_14_gram226.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram222_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram226_run box12112_14_gram226_left_eq box12112_14_gram226_right_eq box12112_14_gram227_checked box12112_14_gram234_checked

def box12112_14_gram222 : Tree 12 := .split 7 0x5132512086737263506365326032 2 8 (-137029133327611) box12112_14_gram223 box12112_14_gram226
private theorem box12112_14_gram222_checked : box12112_14_gram222.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram221_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram222_run box12112_14_gram222_left_eq box12112_14_gram222_right_eq box12112_14_gram223_checked box12112_14_gram226_checked

private def box12112_14_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram221_right.bind (run row12112Orientation.signs 7 0x5132867350635162653261326032))).map Grid.toRows)
private def box12112_14_gram237_run0 : Option (Grid 12) := box12112_14_gram237_run0Rows.map Grid.ofRows
private theorem box12112_14_gram237_run0_eq : (box12112_14_gram221_right.bind (run row12112Orientation.signs 7 0x5132867350635162653261326032)) = box12112_14_gram237_run0 := by decide +kernel

private theorem box12112_14_gram237_run : box12112_14_gram221_right.bind (run row12112Orientation.signs 7 0x5132867350635162653261326032) = box12112_14_gram237_run0 :=
  box12112_14_gram237_run0_eq

private def box12112_14_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram237_run0 0 0 2 8 (-137029133327611) false).map Grid.toRows)
private def box12112_14_gram237_left : Option (Grid 12) := box12112_14_gram237_leftRows.map Grid.ofRows
private theorem box12112_14_gram237_left_eq : splitChild? row12112Orientation.signs box12112_14_gram237_run0 0 0 2 8 (-137029133327611) false = box12112_14_gram237_left := by decide +kernel

private def box12112_14_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram237_run0 0 0 2 8 (-137029133327611) true).map Grid.toRows)
private def box12112_14_gram237_right : Option (Grid 12) := box12112_14_gram237_rightRows.map Grid.ofRows
private theorem box12112_14_gram237_right_eq : splitChild? row12112Orientation.signs box12112_14_gram237_run0 0 0 2 8 (-137029133327611) true = box12112_14_gram237_right := by decide +kernel

private def box12112_14_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram237_left.bind (run row12112Orientation.signs 3 0x728575217283))).map Grid.toRows)
private def box12112_14_gram238_run0 : Option (Grid 12) := box12112_14_gram238_run0Rows.map Grid.ofRows
private theorem box12112_14_gram238_run0_eq : (box12112_14_gram237_left.bind (run row12112Orientation.signs 3 0x728575217283)) = box12112_14_gram238_run0 := by decide +kernel

private theorem box12112_14_gram238_run : box12112_14_gram237_left.bind (run row12112Orientation.signs 3 0x728575217283) = box12112_14_gram238_run0 :=
  box12112_14_gram238_run0_eq

private def box12112_14_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram238_run0 0 0 2 3 (63567992933218) false).map Grid.toRows)
private def box12112_14_gram238_left : Option (Grid 12) := box12112_14_gram238_leftRows.map Grid.ofRows
private theorem box12112_14_gram238_left_eq : splitChild? row12112Orientation.signs box12112_14_gram238_run0 0 0 2 3 (63567992933218) false = box12112_14_gram238_left := by decide +kernel

private def box12112_14_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram238_run0 0 0 2 3 (63567992933218) true).map Grid.toRows)
private def box12112_14_gram238_right : Option (Grid 12) := box12112_14_gram238_rightRows.map Grid.ofRows
private theorem box12112_14_gram238_right_eq : splitChild? row12112Orientation.signs box12112_14_gram238_run0 0 0 2 3 (63567992933218) true = box12112_14_gram238_right := by decide +kernel

private def box12112_14_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram238_left.bind (run row12112Orientation.signs 32 0x619464818490648061989086816384918690908691839362906292868690867390717632713270327285752172857283918371839362906281528052863281326132513260325032927175212130))).map Grid.toRows)
private def box12112_14_gram239_run0 : Option (Grid 12) := box12112_14_gram239_run0Rows.map Grid.ofRows
private theorem box12112_14_gram239_run0_eq : (box12112_14_gram238_left.bind (run row12112Orientation.signs 32 0x619464818490648061989086816384918690908691839362906292868690867390717632713270327285752172857283918371839362906281528052863281326132513260325032927175212130)) = box12112_14_gram239_run0 := by decide +kernel

private def box12112_14_gram239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram239_run0.bind (run row12112Orientation.signs 7 0x6194648184906480619890868163))).map Grid.toRows)
private def box12112_14_gram239_run32 : Option (Grid 12) := box12112_14_gram239_run32Rows.map Grid.ofRows
private theorem box12112_14_gram239_run32_eq : (box12112_14_gram239_run0.bind (run row12112Orientation.signs 7 0x6194648184906480619890868163)) = box12112_14_gram239_run32 := by decide +kernel

private theorem box12112_14_gram239_run : box12112_14_gram238_left.bind (run row12112Orientation.signs 39 0x619464818490648061989086816384918690908691839362906292868690867390717632713270327285752172857283918371839362906281528052863281326132513260325032927175212130) = box12112_14_gram239_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x619464818490648061989086816384918690908691839362906292868690867390717632713270327285752172857283918371839362906281528052863281326132513260325032927175212130 box12112_14_gram239_run0_eq (box12112_14_gram239_run32_eq)

def box12112_14_gram239 : Tree 12 := .close 39 0x619464818490648061989086816384918690908691839362906292868690867390717632713270327285752172857283918371839362906281528052863281326132513260325032927175212130
private theorem box12112_14_gram239_checked : box12112_14_gram239.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram238_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram239_run (by decide +kernel)

private def box12112_14_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram238_right.bind (run row12112Orientation.signs 10 0x8196918393829362815286328132613292712130))).map Grid.toRows)
private def box12112_14_gram240_run0 : Option (Grid 12) := box12112_14_gram240_run0Rows.map Grid.ofRows
private theorem box12112_14_gram240_run0_eq : (box12112_14_gram238_right.bind (run row12112Orientation.signs 10 0x8196918393829362815286328132613292712130)) = box12112_14_gram240_run0 := by decide +kernel

private theorem box12112_14_gram240_run : box12112_14_gram238_right.bind (run row12112Orientation.signs 10 0x8196918393829362815286328132613292712130) = box12112_14_gram240_run0 :=
  box12112_14_gram240_run0_eq

def box12112_14_gram240 : Tree 12 := .close 10 0x8196918393829362815286328132613292712130
private theorem box12112_14_gram240_checked : box12112_14_gram240.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram238_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram240_run (by decide +kernel)

def box12112_14_gram238 : Tree 12 := .split 3 0x728575217283 2 3 (63567992933218) box12112_14_gram239 box12112_14_gram240
private theorem box12112_14_gram238_checked : box12112_14_gram238.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram237_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram238_run box12112_14_gram238_left_eq box12112_14_gram238_right_eq box12112_14_gram239_checked box12112_14_gram240_checked

private theorem box12112_14_gram241_run : box12112_14_gram237_right.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram237_right :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram237_right

private def box12112_14_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram237_right 0 0 2 3 (63567992933218) false).map Grid.toRows)
private def box12112_14_gram241_left : Option (Grid 12) := box12112_14_gram241_leftRows.map Grid.ofRows
private theorem box12112_14_gram241_left_eq : splitChild? row12112Orientation.signs box12112_14_gram237_right 0 0 2 3 (63567992933218) false = box12112_14_gram241_left := by decide +kernel

private def box12112_14_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram237_right 0 0 2 3 (63567992933218) true).map Grid.toRows)
private def box12112_14_gram241_right : Option (Grid 12) := box12112_14_gram241_rightRows.map Grid.ofRows
private theorem box12112_14_gram241_right_eq : splitChild? row12112Orientation.signs box12112_14_gram237_right 0 0 2 3 (63567992933218) true = box12112_14_gram241_right := by decide +kernel

private def box12112_14_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram241_left.bind (run row12112Orientation.signs 11 0x92717521728575217285b16586528152653251322130))).map Grid.toRows)
private def box12112_14_gram242_run0 : Option (Grid 12) := box12112_14_gram242_run0Rows.map Grid.ofRows
private theorem box12112_14_gram242_run0_eq : (box12112_14_gram241_left.bind (run row12112Orientation.signs 11 0x92717521728575217285b16586528152653251322130)) = box12112_14_gram242_run0 := by decide +kernel

private theorem box12112_14_gram242_run : box12112_14_gram241_left.bind (run row12112Orientation.signs 11 0x92717521728575217285b16586528152653251322130) = box12112_14_gram242_run0 :=
  box12112_14_gram242_run0_eq

private def box12112_14_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram242_run0 0 0 3 6 (3140040204500) false).map Grid.toRows)
private def box12112_14_gram242_left : Option (Grid 12) := box12112_14_gram242_leftRows.map Grid.ofRows
private theorem box12112_14_gram242_left_eq : splitChild? row12112Orientation.signs box12112_14_gram242_run0 0 0 3 6 (3140040204500) false = box12112_14_gram242_left := by decide +kernel

private def box12112_14_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram242_run0 0 0 3 6 (3140040204500) true).map Grid.toRows)
private def box12112_14_gram242_right : Option (Grid 12) := box12112_14_gram242_rightRows.map Grid.ofRows
private theorem box12112_14_gram242_right_eq : splitChild? row12112Orientation.signs box12112_14_gram242_run0 0 0 3 6 (3140040204500) true = box12112_14_gram242_right := by decide +kernel

private def box12112_14_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram242_left.bind (run row12112Orientation.signs 5 0x7285b063936265326032))).map Grid.toRows)
private def box12112_14_gram243_run0 : Option (Grid 12) := box12112_14_gram243_run0Rows.map Grid.ofRows
private theorem box12112_14_gram243_run0_eq : (box12112_14_gram242_left.bind (run row12112Orientation.signs 5 0x7285b063936265326032)) = box12112_14_gram243_run0 := by decide +kernel

private theorem box12112_14_gram243_run : box12112_14_gram242_left.bind (run row12112Orientation.signs 5 0x7285b063936265326032) = box12112_14_gram243_run0 :=
  box12112_14_gram243_run0_eq

private def box12112_14_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram243_run0 0 0 2 8 (-125440880142128) false).map Grid.toRows)
private def box12112_14_gram243_left : Option (Grid 12) := box12112_14_gram243_leftRows.map Grid.ofRows
private theorem box12112_14_gram243_left_eq : splitChild? row12112Orientation.signs box12112_14_gram243_run0 0 0 2 8 (-125440880142128) false = box12112_14_gram243_left := by decide +kernel

private def box12112_14_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram243_run0 0 0 2 8 (-125440880142128) true).map Grid.toRows)
private def box12112_14_gram243_right : Option (Grid 12) := box12112_14_gram243_rightRows.map Grid.ofRows
private theorem box12112_14_gram243_right_eq : splitChild? row12112Orientation.signs box12112_14_gram243_run0 0 0 2 8 (-125440880142128) true = box12112_14_gram243_right := by decide +kernel

private def box12112_14_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram243_left.bind (run row12112Orientation.signs 32 0xb194b983b183b873817371b2b372b962713272b1b271b321b1a5b563b263b372b172b263b3729271b263b37271327283b263b38772857521b860a1947283918386328132))).map Grid.toRows)
private def box12112_14_gram244_run0 : Option (Grid 12) := box12112_14_gram244_run0Rows.map Grid.ofRows
private theorem box12112_14_gram244_run0_eq : (box12112_14_gram243_left.bind (run row12112Orientation.signs 32 0xb194b983b183b873817371b2b372b962713272b1b271b321b1a5b563b263b372b172b263b3729271b263b37271327283b263b38772857521b860a1947283918386328132)) = box12112_14_gram244_run0 := by decide +kernel

private def box12112_14_gram244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram244_run0.bind (run row12112Orientation.signs 2 0xb194b983))).map Grid.toRows)
private def box12112_14_gram244_run32 : Option (Grid 12) := box12112_14_gram244_run32Rows.map Grid.ofRows
private theorem box12112_14_gram244_run32_eq : (box12112_14_gram244_run0.bind (run row12112Orientation.signs 2 0xb194b983)) = box12112_14_gram244_run32 := by decide +kernel

private theorem box12112_14_gram244_run : box12112_14_gram243_left.bind (run row12112Orientation.signs 34 0xb194b983b183b873817371b2b372b962713272b1b271b321b1a5b563b263b372b172b263b3729271b263b37271327283b263b38772857521b860a1947283918386328132) = box12112_14_gram244_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb194b983b183b873817371b2b372b962713272b1b271b321b1a5b563b263b372b172b263b3729271b263b37271327283b263b38772857521b860a1947283918386328132 box12112_14_gram244_run0_eq (box12112_14_gram244_run32_eq)

def box12112_14_gram244 : Tree 12 := .close 34 0xb194b983b183b873817371b2b372b962713272b1b271b321b1a5b563b263b372b172b263b3729271b263b37271327283b263b38772857521b860a1947283918386328132
private theorem box12112_14_gram244_checked : box12112_14_gram244.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram243_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram244_run (by decide +kernel)

private def box12112_14_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram243_right.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b37265327132b276a1947683728353829182518286328132))).map Grid.toRows)
private def box12112_14_gram245_run0 : Option (Grid 12) := box12112_14_gram245_run0Rows.map Grid.ofRows
private theorem box12112_14_gram245_run0_eq : (box12112_14_gram243_right.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b37265327132b276a1947683728353829182518286328132)) = box12112_14_gram245_run0 := by decide +kernel

private theorem box12112_14_gram245_run : box12112_14_gram243_right.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b37265327132b276a1947683728353829182518286328132) = box12112_14_gram245_run0 :=
  box12112_14_gram245_run0_eq

def box12112_14_gram245 : Tree 12 := .close 16 0x21b7b1a5b563b263b37265327132b276a1947683728353829182518286328132
private theorem box12112_14_gram245_checked : box12112_14_gram245.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram243_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram245_run (by decide +kernel)

def box12112_14_gram243 : Tree 12 := .split 5 0x7285b063936265326032 2 8 (-125440880142128) box12112_14_gram244 box12112_14_gram245
private theorem box12112_14_gram243_checked : box12112_14_gram243.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram242_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram243_run box12112_14_gram243_left_eq box12112_14_gram243_right_eq box12112_14_gram244_checked box12112_14_gram245_checked

private def box12112_14_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram242_right.bind (run row12112Orientation.signs 3 0x728586526532))).map Grid.toRows)
private def box12112_14_gram246_run0 : Option (Grid 12) := box12112_14_gram246_run0Rows.map Grid.ofRows
private theorem box12112_14_gram246_run0_eq : (box12112_14_gram242_right.bind (run row12112Orientation.signs 3 0x728586526532)) = box12112_14_gram246_run0 := by decide +kernel

private theorem box12112_14_gram246_run : box12112_14_gram242_right.bind (run row12112Orientation.signs 3 0x728586526532) = box12112_14_gram246_run0 :=
  box12112_14_gram246_run0_eq

private def box12112_14_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram246_run0 0 0 2 8 (-125440880142128) false).map Grid.toRows)
private def box12112_14_gram246_left : Option (Grid 12) := box12112_14_gram246_leftRows.map Grid.ofRows
private theorem box12112_14_gram246_left_eq : splitChild? row12112Orientation.signs box12112_14_gram246_run0 0 0 2 8 (-125440880142128) false = box12112_14_gram246_left := by decide +kernel

private def box12112_14_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram246_run0 0 0 2 8 (-125440880142128) true).map Grid.toRows)
private def box12112_14_gram246_right : Option (Grid 12) := box12112_14_gram246_rightRows.map Grid.ofRows
private theorem box12112_14_gram246_right_eq : splitChild? row12112Orientation.signs box12112_14_gram246_run0 0 0 2 8 (-125440880142128) true = box12112_14_gram246_right := by decide +kernel

private def box12112_14_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram246_left.bind (run row12112Orientation.signs 22 0xb172713272b1b1a5a1949183b563b263b372936292719183b263b372936271327283b2637285752172838132))).map Grid.toRows)
private def box12112_14_gram247_run0 : Option (Grid 12) := box12112_14_gram247_run0Rows.map Grid.ofRows
private theorem box12112_14_gram247_run0_eq : (box12112_14_gram246_left.bind (run row12112Orientation.signs 22 0xb172713272b1b1a5a1949183b563b263b372936292719183b263b372936271327283b2637285752172838132)) = box12112_14_gram247_run0 := by decide +kernel

private theorem box12112_14_gram247_run : box12112_14_gram246_left.bind (run row12112Orientation.signs 22 0xb172713272b1b1a5a1949183b563b263b372936292719183b263b372936271327283b2637285752172838132) = box12112_14_gram247_run0 :=
  box12112_14_gram247_run0_eq

def box12112_14_gram247 : Tree 12 := .close 22 0xb172713272b1b1a5a1949183b563b263b372936292719183b263b372936271327283b2637285752172838132
private theorem box12112_14_gram247_checked : box12112_14_gram247.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram246_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram247_run (by decide +kernel)

private def box12112_14_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram246_right.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b3727132b276a194768372839182518286328132))).map Grid.toRows)
private def box12112_14_gram248_run0 : Option (Grid 12) := box12112_14_gram248_run0Rows.map Grid.ofRows
private theorem box12112_14_gram248_run0_eq : (box12112_14_gram246_right.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b3727132b276a194768372839182518286328132)) = box12112_14_gram248_run0 := by decide +kernel

private theorem box12112_14_gram248_run : box12112_14_gram246_right.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b3727132b276a194768372839182518286328132) = box12112_14_gram248_run0 :=
  box12112_14_gram248_run0_eq

def box12112_14_gram248 : Tree 12 := .close 14 0x21b7b1a5b563b263b3727132b276a194768372839182518286328132
private theorem box12112_14_gram248_checked : box12112_14_gram248.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram246_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram248_run (by decide +kernel)

def box12112_14_gram246 : Tree 12 := .split 3 0x728586526532 2 8 (-125440880142128) box12112_14_gram247 box12112_14_gram248
private theorem box12112_14_gram246_checked : box12112_14_gram246.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram242_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram246_run box12112_14_gram246_left_eq box12112_14_gram246_right_eq box12112_14_gram247_checked box12112_14_gram248_checked

def box12112_14_gram242 : Tree 12 := .split 11 0x92717521728575217285b16586528152653251322130 3 6 (3140040204500) box12112_14_gram243 box12112_14_gram246
private theorem box12112_14_gram242_checked : box12112_14_gram242.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram241_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram242_run box12112_14_gram242_left_eq box12112_14_gram242_right_eq box12112_14_gram243_checked box12112_14_gram246_checked

private def box12112_14_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram241_right.bind (run row12112Orientation.signs 9 0x927172837183726381528632813251322130))).map Grid.toRows)
private def box12112_14_gram249_run0 : Option (Grid 12) := box12112_14_gram249_run0Rows.map Grid.ofRows
private theorem box12112_14_gram249_run0_eq : (box12112_14_gram241_right.bind (run row12112Orientation.signs 9 0x927172837183726381528632813251322130)) = box12112_14_gram249_run0 := by decide +kernel

private theorem box12112_14_gram249_run : box12112_14_gram241_right.bind (run row12112Orientation.signs 9 0x927172837183726381528632813251322130) = box12112_14_gram249_run0 :=
  box12112_14_gram249_run0_eq

private def box12112_14_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram249_run0 0 0 3 6 (3140040204500) false).map Grid.toRows)
private def box12112_14_gram249_left : Option (Grid 12) := box12112_14_gram249_leftRows.map Grid.ofRows
private theorem box12112_14_gram249_left_eq : splitChild? row12112Orientation.signs box12112_14_gram249_run0 0 0 3 6 (3140040204500) false = box12112_14_gram249_left := by decide +kernel

private def box12112_14_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram249_run0 0 0 3 6 (3140040204500) true).map Grid.toRows)
private def box12112_14_gram249_right : Option (Grid 12) := box12112_14_gram249_rightRows.map Grid.ofRows
private theorem box12112_14_gram249_right_eq : splitChild? row12112Orientation.signs box12112_14_gram249_run0 0 0 3 6 (3140040204500) true = box12112_14_gram249_right := by decide +kernel

private def box12112_14_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram249_left.bind (run row12112Orientation.signs 32 0x61946481869064806198816380638491907186909183816380639362906290718690928671838163806386908673907170637683918393629062863261326032))).map Grid.toRows)
private def box12112_14_gram250_run0 : Option (Grid 12) := box12112_14_gram250_run0Rows.map Grid.ofRows
private theorem box12112_14_gram250_run0_eq : (box12112_14_gram249_left.bind (run row12112Orientation.signs 32 0x61946481869064806198816380638491907186909183816380639362906290718690928671838163806386908673907170637683918393629062863261326032)) = box12112_14_gram250_run0 := by decide +kernel

private theorem box12112_14_gram250_run : box12112_14_gram249_left.bind (run row12112Orientation.signs 32 0x61946481869064806198816380638491907186909183816380639362906290718690928671838163806386908673907170637683918393629062863261326032) = box12112_14_gram250_run0 :=
  box12112_14_gram250_run0_eq

def box12112_14_gram250 : Tree 12 := .close 32 0x61946481869064806198816380638491907186909183816380639362906290718690928671838163806386908673907170637683918393629062863261326032
private theorem box12112_14_gram250_checked : box12112_14_gram250.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram249_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram250_run (by decide +kernel)

private def box12112_14_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram249_right.bind (run row12112Orientation.signs 32 0xb26372638063b37271329071869076839183b26372638063b372936271329271907186907683b26372638063b37286907683b26372638063b37271329071869076839183b26372638063b3729362713292719071869076839183b2637263b372936271329271907186907683b26372638063b3728690a194768391837183b2637263816380639362927190718690b3767683718372638163806386907683806390718690706390717683918370639362b162906286527632653261326032))).map Grid.toRows)
private def box12112_14_gram251_run0 : Option (Grid 12) := box12112_14_gram251_run0Rows.map Grid.ofRows
private theorem box12112_14_gram251_run0_eq : (box12112_14_gram249_right.bind (run row12112Orientation.signs 32 0xb26372638063b37271329071869076839183b26372638063b372936271329271907186907683b26372638063b37286907683b26372638063b37271329071869076839183b26372638063b3729362713292719071869076839183b2637263b372936271329271907186907683b26372638063b3728690a194768391837183b2637263816380639362927190718690b3767683718372638163806386907683806390718690706390717683918370639362b162906286527632653261326032)) = box12112_14_gram251_run0 := by decide +kernel

private def box12112_14_gram251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram251_run0.bind (run row12112Orientation.signs 32 0xb26372638063b37271329071869076839183b26372638063b372936271329271907186907683b26372638063b37286907683b26372638063b37271329071869076839183b26372638063b3729362713292719071869076839183b2637263b372936271329271907186907683b26372638063b3728690a194768391837183))).map Grid.toRows)
private def box12112_14_gram251_run32 : Option (Grid 12) := box12112_14_gram251_run32Rows.map Grid.ofRows
private theorem box12112_14_gram251_run32_eq : (box12112_14_gram251_run0.bind (run row12112Orientation.signs 32 0xb26372638063b37271329071869076839183b26372638063b372936271329271907186907683b26372638063b37286907683b26372638063b37271329071869076839183b26372638063b3729362713292719071869076839183b2637263b372936271329271907186907683b26372638063b3728690a194768391837183)) = box12112_14_gram251_run32 := by decide +kernel

private def box12112_14_gram251_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram251_run32.bind (run row12112Orientation.signs 31 0xb26372638063b37271329071869076839183b26372638063b372936271329271907186907683b26372638063b37286907683b26372638063b37271329071))).map Grid.toRows)
private def box12112_14_gram251_run64 : Option (Grid 12) := box12112_14_gram251_run64Rows.map Grid.ofRows
private theorem box12112_14_gram251_run64_eq : (box12112_14_gram251_run32.bind (run row12112Orientation.signs 31 0xb26372638063b37271329071869076839183b26372638063b372936271329271907186907683b26372638063b37286907683b26372638063b37271329071)) = box12112_14_gram251_run64 := by decide +kernel

private theorem box12112_14_gram251_run : box12112_14_gram249_right.bind (run row12112Orientation.signs 95 0xb26372638063b37271329071869076839183b26372638063b372936271329271907186907683b26372638063b37286907683b26372638063b37271329071869076839183b26372638063b3729362713292719071869076839183b2637263b372936271329271907186907683b26372638063b3728690a194768391837183b2637263816380639362927190718690b3767683718372638163806386907683806390718690706390717683918370639362b162906286527632653261326032) = box12112_14_gram251_run64 :=
  run_from_eq row12112Orientation.signs 32 63 0xb26372638063b37271329071869076839183b26372638063b372936271329271907186907683b26372638063b37286907683b26372638063b37271329071869076839183b26372638063b3729362713292719071869076839183b2637263b372936271329271907186907683b26372638063b3728690a194768391837183b2637263816380639362927190718690b3767683718372638163806386907683806390718690706390717683918370639362b162906286527632653261326032 box12112_14_gram251_run0_eq (run_from_eq row12112Orientation.signs 32 31 0xb26372638063b37271329071869076839183b26372638063b372936271329271907186907683b26372638063b37286907683b26372638063b37271329071869076839183b26372638063b3729362713292719071869076839183b2637263b372936271329271907186907683b26372638063b3728690a194768391837183 box12112_14_gram251_run32_eq (box12112_14_gram251_run64_eq))

private def box12112_14_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram251_run64 0 0 2 8 (-125440880142128) false).map Grid.toRows)
private def box12112_14_gram251_left : Option (Grid 12) := box12112_14_gram251_leftRows.map Grid.ofRows
private theorem box12112_14_gram251_left_eq : splitChild? row12112Orientation.signs box12112_14_gram251_run64 0 0 2 8 (-125440880142128) false = box12112_14_gram251_left := by decide +kernel

private def box12112_14_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram251_run64 0 0 2 8 (-125440880142128) true).map Grid.toRows)
private def box12112_14_gram251_right : Option (Grid 12) := box12112_14_gram251_rightRows.map Grid.ofRows
private theorem box12112_14_gram251_right_eq : splitChild? row12112Orientation.signs box12112_14_gram251_run64 0 0 2 8 (-125440880142128) true = box12112_14_gram251_right := by decide +kernel

private def box12112_14_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram251_left.bind (run row12112Orientation.signs 23 0x8173816371b2869272919271972161989286b1a5728391837183b563b263816365829382b3728632813292718690))).map Grid.toRows)
private def box12112_14_gram252_run0 : Option (Grid 12) := box12112_14_gram252_run0Rows.map Grid.ofRows
private theorem box12112_14_gram252_run0_eq : (box12112_14_gram251_left.bind (run row12112Orientation.signs 23 0x8173816371b2869272919271972161989286b1a5728391837183b563b263816365829382b3728632813292718690)) = box12112_14_gram252_run0 := by decide +kernel

private theorem box12112_14_gram252_run : box12112_14_gram251_left.bind (run row12112Orientation.signs 23 0x8173816371b2869272919271972161989286b1a5728391837183b563b263816365829382b3728632813292718690) = box12112_14_gram252_run0 :=
  box12112_14_gram252_run0_eq

def box12112_14_gram252 : Tree 12 := .close 23 0x8173816371b2869272919271972161989286b1a5728391837183b563b263816365829382b3728632813292718690
private theorem box12112_14_gram252_checked : box12112_14_gram252.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram251_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram252_run (by decide +kernel)

private def box12112_14_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram251_right.bind (run row12112Orientation.signs 21 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b1a57283b563b2636582b372b172))).map Grid.toRows)
private def box12112_14_gram253_run0 : Option (Grid 12) := box12112_14_gram253_run0Rows.map Grid.ofRows
private theorem box12112_14_gram253_run0_eq : (box12112_14_gram251_right.bind (run row12112Orientation.signs 21 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b1a57283b563b2636582b372b172)) = box12112_14_gram253_run0 := by decide +kernel

private theorem box12112_14_gram253_run : box12112_14_gram251_right.bind (run row12112Orientation.signs 21 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b1a57283b563b2636582b372b172) = box12112_14_gram253_run0 :=
  box12112_14_gram253_run0_eq

def box12112_14_gram253 : Tree 12 := .close 21 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b1a57283b563b2636582b372b172
private theorem box12112_14_gram253_checked : box12112_14_gram253.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram251_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram253_run (by decide +kernel)

def box12112_14_gram251 : Tree 12 := .split 95 0xb26372638063b37271329071869076839183b26372638063b372936271329271907186907683b26372638063b37286907683b26372638063b37271329071869076839183b26372638063b3729362713292719071869076839183b2637263b372936271329271907186907683b26372638063b3728690a194768391837183b2637263816380639362927190718690b3767683718372638163806386907683806390718690706390717683918370639362b162906286527632653261326032 2 8 (-125440880142128) box12112_14_gram252 box12112_14_gram253
private theorem box12112_14_gram251_checked : box12112_14_gram251.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram249_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram251_run box12112_14_gram251_left_eq box12112_14_gram251_right_eq box12112_14_gram252_checked box12112_14_gram253_checked

def box12112_14_gram249 : Tree 12 := .split 9 0x927172837183726381528632813251322130 3 6 (3140040204500) box12112_14_gram250 box12112_14_gram251
private theorem box12112_14_gram249_checked : box12112_14_gram249.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram241_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram249_run box12112_14_gram249_left_eq box12112_14_gram249_right_eq box12112_14_gram250_checked box12112_14_gram251_checked

def box12112_14_gram241 : Tree 12 := .split 0 0x0 2 3 (63567992933218) box12112_14_gram242 box12112_14_gram249
private theorem box12112_14_gram241_checked : box12112_14_gram241.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram237_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram241_run box12112_14_gram241_left_eq box12112_14_gram241_right_eq box12112_14_gram242_checked box12112_14_gram249_checked

def box12112_14_gram237 : Tree 12 := .split 7 0x5132867350635162653261326032 2 8 (-137029133327611) box12112_14_gram238 box12112_14_gram241
private theorem box12112_14_gram237_checked : box12112_14_gram237.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram221_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram237_run box12112_14_gram237_left_eq box12112_14_gram237_right_eq box12112_14_gram238_checked box12112_14_gram241_checked

def box12112_14_gram221 : Tree 12 := .split 2 0x72832130 3 6 (-8825760515265) box12112_14_gram222 box12112_14_gram237
theorem box12112_14_gram221_checked : box12112_14_gram221.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram173_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram221_run box12112_14_gram221_left_eq box12112_14_gram221_right_eq box12112_14_gram222_checked box12112_14_gram237_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
