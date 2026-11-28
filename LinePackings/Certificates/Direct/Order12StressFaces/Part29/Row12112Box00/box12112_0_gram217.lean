module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box00.Bounds

/-! # Gram checks for row 12112 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_0_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram167_right.bind (run row12112Orientation.signs 12 0x321021304210321021303210213032102130321072302130))).map Grid.toRows)
private def box12112_0_gram217_run0 : Option (Grid 12) := box12112_0_gram217_run0Rows.map Grid.ofRows
private theorem box12112_0_gram217_run0_eq : (box12112_0_gram167_right.bind (run row12112Orientation.signs 12 0x321021304210321021303210213032102130321072302130)) = box12112_0_gram217_run0 := by decide +kernel

private theorem box12112_0_gram217_run : box12112_0_gram167_right.bind (run row12112Orientation.signs 12 0x321021304210321021303210213032102130321072302130) = box12112_0_gram217_run0 :=
  box12112_0_gram217_run0_eq

private def box12112_0_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram217_run0 0 0 3 6 (-39113454287859) false).map Grid.toRows)
private def box12112_0_gram217_left : Option (Grid 12) := box12112_0_gram217_leftRows.map Grid.ofRows
private theorem box12112_0_gram217_left_eq : splitChild? row12112Orientation.signs box12112_0_gram217_run0 0 0 3 6 (-39113454287859) false = box12112_0_gram217_left := by decide +kernel

private def box12112_0_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram217_run0 0 0 3 6 (-39113454287859) true).map Grid.toRows)
private def box12112_0_gram217_right : Option (Grid 12) := box12112_0_gram217_rightRows.map Grid.ofRows
private theorem box12112_0_gram217_right_eq : splitChild? row12112Orientation.signs box12112_0_gram217_run0 0 0 3 6 (-39113454287859) true = box12112_0_gram217_right := by decide +kernel

private def box12112_0_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram217_left.bind (run row12112Orientation.signs 5 0x51325120506365326032))).map Grid.toRows)
private def box12112_0_gram218_run0 : Option (Grid 12) := box12112_0_gram218_run0Rows.map Grid.ofRows
private theorem box12112_0_gram218_run0_eq : (box12112_0_gram217_left.bind (run row12112Orientation.signs 5 0x51325120506365326032)) = box12112_0_gram218_run0 := by decide +kernel

private theorem box12112_0_gram218_run : box12112_0_gram217_left.bind (run row12112Orientation.signs 5 0x51325120506365326032) = box12112_0_gram218_run0 :=
  box12112_0_gram218_run0_eq

private def box12112_0_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram218_run0 0 0 2 8 (-61200558828428) false).map Grid.toRows)
private def box12112_0_gram218_left : Option (Grid 12) := box12112_0_gram218_leftRows.map Grid.ofRows
private theorem box12112_0_gram218_left_eq : splitChild? row12112Orientation.signs box12112_0_gram218_run0 0 0 2 8 (-61200558828428) false = box12112_0_gram218_left := by decide +kernel

private def box12112_0_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram218_run0 0 0 2 8 (-61200558828428) true).map Grid.toRows)
private def box12112_0_gram218_right : Option (Grid 12) := box12112_0_gram218_rightRows.map Grid.ofRows
private theorem box12112_0_gram218_right_eq : splitChild? row12112Orientation.signs box12112_0_gram218_run0 0 0 2 8 (-61200558828428) true = box12112_0_gram218_right := by decide +kernel

private def box12112_0_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram218_left.bind (run row12112Orientation.signs 4 0x9271728386328132))).map Grid.toRows)
private def box12112_0_gram219_run0 : Option (Grid 12) := box12112_0_gram219_run0Rows.map Grid.ofRows
private theorem box12112_0_gram219_run0_eq : (box12112_0_gram218_left.bind (run row12112Orientation.signs 4 0x9271728386328132)) = box12112_0_gram219_run0 := by decide +kernel

private theorem box12112_0_gram219_run : box12112_0_gram218_left.bind (run row12112Orientation.signs 4 0x9271728386328132) = box12112_0_gram219_run0 :=
  box12112_0_gram219_run0_eq

private def box12112_0_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram219_run0 0 0 3 6 (-63402647339398) false).map Grid.toRows)
private def box12112_0_gram219_left : Option (Grid 12) := box12112_0_gram219_leftRows.map Grid.ofRows
private theorem box12112_0_gram219_left_eq : splitChild? row12112Orientation.signs box12112_0_gram219_run0 0 0 3 6 (-63402647339398) false = box12112_0_gram219_left := by decide +kernel

private def box12112_0_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram219_run0 0 0 3 6 (-63402647339398) true).map Grid.toRows)
private def box12112_0_gram219_right : Option (Grid 12) := box12112_0_gram219_rightRows.map Grid.ofRows
private theorem box12112_0_gram219_right_eq : splitChild? row12112Orientation.signs box12112_0_gram219_run0 0 0 3 6 (-63402647339398) true = box12112_0_gram219_right := by decide +kernel

private def box12112_0_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram219_left.bind (run row12112Orientation.signs 9 0x928592659582956265988296956286326532))).map Grid.toRows)
private def box12112_0_gram220_run0 : Option (Grid 12) := box12112_0_gram220_run0Rows.map Grid.ofRows
private theorem box12112_0_gram220_run0_eq : (box12112_0_gram219_left.bind (run row12112Orientation.signs 9 0x928592659582956265988296956286326532)) = box12112_0_gram220_run0 := by decide +kernel

private theorem box12112_0_gram220_run : box12112_0_gram219_left.bind (run row12112Orientation.signs 9 0x928592659582956265988296956286326532) = box12112_0_gram220_run0 :=
  box12112_0_gram220_run0_eq

def box12112_0_gram220 : Tree 12 := .close 9 0x928592659582956265988296956286326532
private theorem box12112_0_gram220_checked : box12112_0_gram220.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram219_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram220_run (by decide +kernel)

private def box12112_0_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram219_right.bind (run row12112Orientation.signs 8 0x95627032927191837263936290626032))).map Grid.toRows)
private def box12112_0_gram221_run0 : Option (Grid 12) := box12112_0_gram221_run0Rows.map Grid.ofRows
private theorem box12112_0_gram221_run0_eq : (box12112_0_gram219_right.bind (run row12112Orientation.signs 8 0x95627032927191837263936290626032)) = box12112_0_gram221_run0 := by decide +kernel

private theorem box12112_0_gram221_run : box12112_0_gram219_right.bind (run row12112Orientation.signs 8 0x95627032927191837263936290626032) = box12112_0_gram221_run0 :=
  box12112_0_gram221_run0_eq

private def box12112_0_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram221_run0 0 0 2 8 (-84995899205687) false).map Grid.toRows)
private def box12112_0_gram221_left : Option (Grid 12) := box12112_0_gram221_leftRows.map Grid.ofRows
private theorem box12112_0_gram221_left_eq : splitChild? row12112Orientation.signs box12112_0_gram221_run0 0 0 2 8 (-84995899205687) false = box12112_0_gram221_left := by decide +kernel

private def box12112_0_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram221_run0 0 0 2 8 (-84995899205687) true).map Grid.toRows)
private def box12112_0_gram221_right : Option (Grid 12) := box12112_0_gram221_rightRows.map Grid.ofRows
private theorem box12112_0_gram221_right_eq : splitChild? row12112Orientation.signs box12112_0_gram221_run0 0 0 2 8 (-84995899205687) true = box12112_0_gram221_right := by decide +kernel

private def box12112_0_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram221_left.bind (run row12112Orientation.signs 3 0x829692858632))).map Grid.toRows)
private def box12112_0_gram222_run0 : Option (Grid 12) := box12112_0_gram222_run0Rows.map Grid.ofRows
private theorem box12112_0_gram222_run0_eq : (box12112_0_gram221_left.bind (run row12112Orientation.signs 3 0x829692858632)) = box12112_0_gram222_run0 := by decide +kernel

private theorem box12112_0_gram222_run : box12112_0_gram221_left.bind (run row12112Orientation.signs 3 0x829692858632) = box12112_0_gram222_run0 :=
  box12112_0_gram222_run0_eq

def box12112_0_gram222 : Tree 12 := .close 3 0x829692858632
private theorem box12112_0_gram222_checked : box12112_0_gram222.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram221_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram222_run (by decide +kernel)

private def box12112_0_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram221_right.bind (run row12112Orientation.signs 28 0x8064648380638491439140818690918290829062849192869182869092869071869086526532703290719021728371835382918281328032))).map Grid.toRows)
private def box12112_0_gram223_run0 : Option (Grid 12) := box12112_0_gram223_run0Rows.map Grid.ofRows
private theorem box12112_0_gram223_run0_eq : (box12112_0_gram221_right.bind (run row12112Orientation.signs 28 0x8064648380638491439140818690918290829062849192869182869092869071869086526532703290719021728371835382918281328032)) = box12112_0_gram223_run0 := by decide +kernel

private theorem box12112_0_gram223_run : box12112_0_gram221_right.bind (run row12112Orientation.signs 28 0x8064648380638491439140818690918290829062849192869182869092869071869086526532703290719021728371835382918281328032) = box12112_0_gram223_run0 :=
  box12112_0_gram223_run0_eq

def box12112_0_gram223 : Tree 12 := .close 28 0x8064648380638491439140818690918290829062849192869182869092869071869086526532703290719021728371835382918281328032
private theorem box12112_0_gram223_checked : box12112_0_gram223.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram221_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram223_run (by decide +kernel)

def box12112_0_gram221 : Tree 12 := .split 8 0x95627032927191837263936290626032 2 8 (-84995899205687) box12112_0_gram222 box12112_0_gram223
private theorem box12112_0_gram221_checked : box12112_0_gram221.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram219_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram221_run box12112_0_gram221_left_eq box12112_0_gram221_right_eq box12112_0_gram222_checked box12112_0_gram223_checked

def box12112_0_gram219 : Tree 12 := .split 4 0x9271728386328132 3 6 (-63402647339398) box12112_0_gram220 box12112_0_gram221
private theorem box12112_0_gram219_checked : box12112_0_gram219.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram218_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram219_run box12112_0_gram219_left_eq box12112_0_gram219_right_eq box12112_0_gram220_checked box12112_0_gram221_checked

private def box12112_0_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram218_right.bind (run row12112Orientation.signs 10 0x4320439842859375957175218421428572838132))).map Grid.toRows)
private def box12112_0_gram224_run0 : Option (Grid 12) := box12112_0_gram224_run0Rows.map Grid.ofRows
private theorem box12112_0_gram224_run0_eq : (box12112_0_gram218_right.bind (run row12112Orientation.signs 10 0x4320439842859375957175218421428572838132)) = box12112_0_gram224_run0 := by decide +kernel

private theorem box12112_0_gram224_run : box12112_0_gram218_right.bind (run row12112Orientation.signs 10 0x4320439842859375957175218421428572838132) = box12112_0_gram224_run0 :=
  box12112_0_gram224_run0_eq

def box12112_0_gram224 : Tree 12 := .close 10 0x4320439842859375957175218421428572838132
private theorem box12112_0_gram224_checked : box12112_0_gram224.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram218_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram224_run (by decide +kernel)

def box12112_0_gram218 : Tree 12 := .split 5 0x51325120506365326032 2 8 (-61200558828428) box12112_0_gram219 box12112_0_gram224
private theorem box12112_0_gram218_checked : box12112_0_gram218.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram217_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram218_run box12112_0_gram218_left_eq box12112_0_gram218_right_eq box12112_0_gram219_checked box12112_0_gram224_checked

private def box12112_0_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram217_right.bind (run row12112Orientation.signs 4 0x5132512050636032))).map Grid.toRows)
private def box12112_0_gram225_run0 : Option (Grid 12) := box12112_0_gram225_run0Rows.map Grid.ofRows
private theorem box12112_0_gram225_run0_eq : (box12112_0_gram217_right.bind (run row12112Orientation.signs 4 0x5132512050636032)) = box12112_0_gram225_run0 := by decide +kernel

private theorem box12112_0_gram225_run : box12112_0_gram217_right.bind (run row12112Orientation.signs 4 0x5132512050636032) = box12112_0_gram225_run0 :=
  box12112_0_gram225_run0_eq

private def box12112_0_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram225_run0 0 0 2 8 (-61200558828428) false).map Grid.toRows)
private def box12112_0_gram225_left : Option (Grid 12) := box12112_0_gram225_leftRows.map Grid.ofRows
private theorem box12112_0_gram225_left_eq : splitChild? row12112Orientation.signs box12112_0_gram225_run0 0 0 2 8 (-61200558828428) false = box12112_0_gram225_left := by decide +kernel

private def box12112_0_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram225_run0 0 0 2 8 (-61200558828428) true).map Grid.toRows)
private def box12112_0_gram225_right : Option (Grid 12) := box12112_0_gram225_rightRows.map Grid.ofRows
private theorem box12112_0_gram225_right_eq : splitChild? row12112Orientation.signs box12112_0_gram225_run0 0 0 2 8 (-61200558828428) true = box12112_0_gram225_right := by decide +kernel

private def box12112_0_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram225_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_0_gram226_run0 : Option (Grid 12) := box12112_0_gram226_run0Rows.map Grid.ofRows
private theorem box12112_0_gram226_run0_eq : (box12112_0_gram225_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_0_gram226_run0 := by decide +kernel

private theorem box12112_0_gram226_run : box12112_0_gram225_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_0_gram226_run0 :=
  box12112_0_gram226_run0_eq

private def box12112_0_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram226_run0 0 0 3 6 (-14824261236320) false).map Grid.toRows)
private def box12112_0_gram226_left : Option (Grid 12) := box12112_0_gram226_leftRows.map Grid.ofRows
private theorem box12112_0_gram226_left_eq : splitChild? row12112Orientation.signs box12112_0_gram226_run0 0 0 3 6 (-14824261236320) false = box12112_0_gram226_left := by decide +kernel

private def box12112_0_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram226_run0 0 0 3 6 (-14824261236320) true).map Grid.toRows)
private def box12112_0_gram226_right : Option (Grid 12) := box12112_0_gram226_rightRows.map Grid.ofRows
private theorem box12112_0_gram226_right_eq : splitChild? row12112Orientation.signs box12112_0_gram226_run0 0 0 3 6 (-14824261236320) true = box12112_0_gram226_right := by decide +kernel

private def box12112_0_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram226_left.bind (run row12112Orientation.signs 6 0x726393629062653260326130))).map Grid.toRows)
private def box12112_0_gram227_run0 : Option (Grid 12) := box12112_0_gram227_run0Rows.map Grid.ofRows
private theorem box12112_0_gram227_run0_eq : (box12112_0_gram226_left.bind (run row12112Orientation.signs 6 0x726393629062653260326130)) = box12112_0_gram227_run0 := by decide +kernel

private theorem box12112_0_gram227_run : box12112_0_gram226_left.bind (run row12112Orientation.signs 6 0x726393629062653260326130) = box12112_0_gram227_run0 :=
  box12112_0_gram227_run0_eq

private def box12112_0_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram227_run0 0 0 2 8 (-84995899205687) false).map Grid.toRows)
private def box12112_0_gram227_left : Option (Grid 12) := box12112_0_gram227_leftRows.map Grid.ofRows
private theorem box12112_0_gram227_left_eq : splitChild? row12112Orientation.signs box12112_0_gram227_run0 0 0 2 8 (-84995899205687) false = box12112_0_gram227_left := by decide +kernel

private def box12112_0_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram227_run0 0 0 2 8 (-84995899205687) true).map Grid.toRows)
private def box12112_0_gram227_right : Option (Grid 12) := box12112_0_gram227_rightRows.map Grid.ofRows
private theorem box12112_0_gram227_right_eq : splitChild? row12112Orientation.signs box12112_0_gram227_run0 0 0 2 8 (-84995899205687) true = box12112_0_gram227_right := by decide +kernel

private def box12112_0_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram227_left.bind (run row12112Orientation.signs 32 0x61946183813286906480829692868063905250329271907186909286918395829362906271327032869092867283726380638690768380638690907190218692703292717283918386328132))).map Grid.toRows)
private def box12112_0_gram228_run0 : Option (Grid 12) := box12112_0_gram228_run0Rows.map Grid.ofRows
private theorem box12112_0_gram228_run0_eq : (box12112_0_gram227_left.bind (run row12112Orientation.signs 32 0x61946183813286906480829692868063905250329271907186909286918395829362906271327032869092867283726380638690768380638690907190218692703292717283918386328132)) = box12112_0_gram228_run0 := by decide +kernel

private def box12112_0_gram228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram228_run0.bind (run row12112Orientation.signs 6 0x619461838132869064808296))).map Grid.toRows)
private def box12112_0_gram228_run32 : Option (Grid 12) := box12112_0_gram228_run32Rows.map Grid.ofRows
private theorem box12112_0_gram228_run32_eq : (box12112_0_gram228_run0.bind (run row12112Orientation.signs 6 0x619461838132869064808296)) = box12112_0_gram228_run32 := by decide +kernel

private theorem box12112_0_gram228_run : box12112_0_gram227_left.bind (run row12112Orientation.signs 38 0x61946183813286906480829692868063905250329271907186909286918395829362906271327032869092867283726380638690768380638690907190218692703292717283918386328132) = box12112_0_gram228_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x61946183813286906480829692868063905250329271907186909286918395829362906271327032869092867283726380638690768380638690907190218692703292717283918386328132 box12112_0_gram228_run0_eq (box12112_0_gram228_run32_eq)

def box12112_0_gram228 : Tree 12 := .close 38 0x61946183813286906480829692868063905250329271907186909286918395829362906271327032869092867283726380638690768380638690907190218692703292717283918386328132
private theorem box12112_0_gram228_checked : box12112_0_gram228.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram227_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram228_run (by decide +kernel)

private def box12112_0_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram227_right.bind (run row12112Orientation.signs 8 0x63106194648080638632918286528132))).map Grid.toRows)
private def box12112_0_gram229_run0 : Option (Grid 12) := box12112_0_gram229_run0Rows.map Grid.ofRows
private theorem box12112_0_gram229_run0_eq : (box12112_0_gram227_right.bind (run row12112Orientation.signs 8 0x63106194648080638632918286528132)) = box12112_0_gram229_run0 := by decide +kernel

private theorem box12112_0_gram229_run : box12112_0_gram227_right.bind (run row12112Orientation.signs 8 0x63106194648080638632918286528132) = box12112_0_gram229_run0 :=
  box12112_0_gram229_run0_eq

def box12112_0_gram229 : Tree 12 := .close 8 0x63106194648080638632918286528132
private theorem box12112_0_gram229_checked : box12112_0_gram229.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram227_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram229_run (by decide +kernel)

def box12112_0_gram227 : Tree 12 := .split 6 0x726393629062653260326130 2 8 (-84995899205687) box12112_0_gram228 box12112_0_gram229
private theorem box12112_0_gram227_checked : box12112_0_gram227.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram226_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram227_run box12112_0_gram227_left_eq box12112_0_gram227_right_eq box12112_0_gram228_checked box12112_0_gram229_checked

private def box12112_0_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram226_right.bind (run row12112Orientation.signs 6 0x906393626532613260326130))).map Grid.toRows)
private def box12112_0_gram230_run0 : Option (Grid 12) := box12112_0_gram230_run0Rows.map Grid.ofRows
private theorem box12112_0_gram230_run0_eq : (box12112_0_gram226_right.bind (run row12112Orientation.signs 6 0x906393626532613260326130)) = box12112_0_gram230_run0 := by decide +kernel

private theorem box12112_0_gram230_run : box12112_0_gram226_right.bind (run row12112Orientation.signs 6 0x906393626532613260326130) = box12112_0_gram230_run0 :=
  box12112_0_gram230_run0_eq

private def box12112_0_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram230_run0 0 0 2 8 (-84995899205687) false).map Grid.toRows)
private def box12112_0_gram230_left : Option (Grid 12) := box12112_0_gram230_leftRows.map Grid.ofRows
private theorem box12112_0_gram230_left_eq : splitChild? row12112Orientation.signs box12112_0_gram230_run0 0 0 2 8 (-84995899205687) false = box12112_0_gram230_left := by decide +kernel

private def box12112_0_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram230_run0 0 0 2 8 (-84995899205687) true).map Grid.toRows)
private def box12112_0_gram230_right : Option (Grid 12) := box12112_0_gram230_rightRows.map Grid.ofRows
private theorem box12112_0_gram230_right_eq : splitChild? row12112Orientation.signs box12112_0_gram230_run0 0 0 2 8 (-84995899205687) true = box12112_0_gram230_right := by decide +kernel

private def box12112_0_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram230_left.bind (run row12112Orientation.signs 32 0x61948063906260326031632164806194869064808063869080638690806390718690806371327032907186907283726380637032869076837263806386907683806390718690703290719021728586927032927175217283918386328132))).map Grid.toRows)
private def box12112_0_gram231_run0 : Option (Grid 12) := box12112_0_gram231_run0Rows.map Grid.ofRows
private theorem box12112_0_gram231_run0_eq : (box12112_0_gram230_left.bind (run row12112Orientation.signs 32 0x61948063906260326031632164806194869064808063869080638690806390718690806371327032907186907283726380637032869076837263806386907683806390718690703290719021728586927032927175217283918386328132)) = box12112_0_gram231_run0 := by decide +kernel

private def box12112_0_gram231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram231_run0.bind (run row12112Orientation.signs 15 0x619480639062603260316321648061948690648080638690806386908063))).map Grid.toRows)
private def box12112_0_gram231_run32 : Option (Grid 12) := box12112_0_gram231_run32Rows.map Grid.ofRows
private theorem box12112_0_gram231_run32_eq : (box12112_0_gram231_run0.bind (run row12112Orientation.signs 15 0x619480639062603260316321648061948690648080638690806386908063)) = box12112_0_gram231_run32 := by decide +kernel

private theorem box12112_0_gram231_run : box12112_0_gram230_left.bind (run row12112Orientation.signs 47 0x61948063906260326031632164806194869064808063869080638690806390718690806371327032907186907283726380637032869076837263806386907683806390718690703290719021728586927032927175217283918386328132) = box12112_0_gram231_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0x61948063906260326031632164806194869064808063869080638690806390718690806371327032907186907283726380637032869076837263806386907683806390718690703290719021728586927032927175217283918386328132 box12112_0_gram231_run0_eq (box12112_0_gram231_run32_eq)

private def box12112_0_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram231_run32 0 0 2 8 (-96893569394316) false).map Grid.toRows)
private def box12112_0_gram231_left : Option (Grid 12) := box12112_0_gram231_leftRows.map Grid.ofRows
private theorem box12112_0_gram231_left_eq : splitChild? row12112Orientation.signs box12112_0_gram231_run32 0 0 2 8 (-96893569394316) false = box12112_0_gram231_left := by decide +kernel

private def box12112_0_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram231_run32 0 0 2 8 (-96893569394316) true).map Grid.toRows)
private def box12112_0_gram231_right : Option (Grid 12) := box12112_0_gram231_rightRows.map Grid.ofRows
private theorem box12112_0_gram231_right_eq : splitChild? row12112Orientation.signs box12112_0_gram231_run32 0 0 2 8 (-96893569394316) true = box12112_0_gram231_right := by decide +kernel

private def box12112_0_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram231_left.bind (run row12112Orientation.signs 9 0x632161988163916286328132613263218690))).map Grid.toRows)
private def box12112_0_gram232_run0 : Option (Grid 12) := box12112_0_gram232_run0Rows.map Grid.ofRows
private theorem box12112_0_gram232_run0_eq : (box12112_0_gram231_left.bind (run row12112Orientation.signs 9 0x632161988163916286328132613263218690)) = box12112_0_gram232_run0 := by decide +kernel

private theorem box12112_0_gram232_run : box12112_0_gram231_left.bind (run row12112Orientation.signs 9 0x632161988163916286328132613263218690) = box12112_0_gram232_run0 :=
  box12112_0_gram232_run0_eq

def box12112_0_gram232 : Tree 12 := .close 9 0x632161988163916286328132613263218690
private theorem box12112_0_gram232_checked : box12112_0_gram232.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram231_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram232_run (by decide +kernel)

private def box12112_0_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram231_right.bind (run row12112Orientation.signs 10 0x8054846154616194658251828132613286906480))).map Grid.toRows)
private def box12112_0_gram233_run0 : Option (Grid 12) := box12112_0_gram233_run0Rows.map Grid.ofRows
private theorem box12112_0_gram233_run0_eq : (box12112_0_gram231_right.bind (run row12112Orientation.signs 10 0x8054846154616194658251828132613286906480)) = box12112_0_gram233_run0 := by decide +kernel

private theorem box12112_0_gram233_run : box12112_0_gram231_right.bind (run row12112Orientation.signs 10 0x8054846154616194658251828132613286906480) = box12112_0_gram233_run0 :=
  box12112_0_gram233_run0_eq

def box12112_0_gram233 : Tree 12 := .close 10 0x8054846154616194658251828132613286906480
private theorem box12112_0_gram233_checked : box12112_0_gram233.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram231_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram233_run (by decide +kernel)

def box12112_0_gram231 : Tree 12 := .split 47 0x61948063906260326031632164806194869064808063869080638690806390718690806371327032907186907283726380637032869076837263806386907683806390718690703290719021728586927032927175217283918386328132 2 8 (-96893569394316) box12112_0_gram232 box12112_0_gram233
private theorem box12112_0_gram231_checked : box12112_0_gram231.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram230_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram231_run box12112_0_gram231_left_eq box12112_0_gram231_right_eq box12112_0_gram232_checked box12112_0_gram233_checked

private def box12112_0_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram230_right.bind (run row12112Orientation.signs 8 0x63216194918264808063863286528132))).map Grid.toRows)
private def box12112_0_gram234_run0 : Option (Grid 12) := box12112_0_gram234_run0Rows.map Grid.ofRows
private theorem box12112_0_gram234_run0_eq : (box12112_0_gram230_right.bind (run row12112Orientation.signs 8 0x63216194918264808063863286528132)) = box12112_0_gram234_run0 := by decide +kernel

private theorem box12112_0_gram234_run : box12112_0_gram230_right.bind (run row12112Orientation.signs 8 0x63216194918264808063863286528132) = box12112_0_gram234_run0 :=
  box12112_0_gram234_run0_eq

def box12112_0_gram234 : Tree 12 := .close 8 0x63216194918264808063863286528132
private theorem box12112_0_gram234_checked : box12112_0_gram234.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram230_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram234_run (by decide +kernel)

def box12112_0_gram230 : Tree 12 := .split 6 0x906393626532613260326130 2 8 (-84995899205687) box12112_0_gram231 box12112_0_gram234
private theorem box12112_0_gram230_checked : box12112_0_gram230.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram226_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram230_run box12112_0_gram230_left_eq box12112_0_gram230_right_eq box12112_0_gram231_checked box12112_0_gram234_checked

def box12112_0_gram226 : Tree 12 := .split 2 0x92717283 3 6 (-14824261236320) box12112_0_gram227 box12112_0_gram230
private theorem box12112_0_gram226_checked : box12112_0_gram226.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram225_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram226_run box12112_0_gram226_left_eq box12112_0_gram226_right_eq box12112_0_gram227_checked box12112_0_gram230_checked

private def box12112_0_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram225_right.bind (run row12112Orientation.signs 9 0x432043984285936292718421428572838132))).map Grid.toRows)
private def box12112_0_gram235_run0 : Option (Grid 12) := box12112_0_gram235_run0Rows.map Grid.ofRows
private theorem box12112_0_gram235_run0_eq : (box12112_0_gram225_right.bind (run row12112Orientation.signs 9 0x432043984285936292718421428572838132)) = box12112_0_gram235_run0 := by decide +kernel

private theorem box12112_0_gram235_run : box12112_0_gram225_right.bind (run row12112Orientation.signs 9 0x432043984285936292718421428572838132) = box12112_0_gram235_run0 :=
  box12112_0_gram235_run0_eq

def box12112_0_gram235 : Tree 12 := .close 9 0x432043984285936292718421428572838132
private theorem box12112_0_gram235_checked : box12112_0_gram235.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram225_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram235_run (by decide +kernel)

def box12112_0_gram225 : Tree 12 := .split 4 0x5132512050636032 2 8 (-61200558828428) box12112_0_gram226 box12112_0_gram235
private theorem box12112_0_gram225_checked : box12112_0_gram225.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram217_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram225_run box12112_0_gram225_left_eq box12112_0_gram225_right_eq box12112_0_gram226_checked box12112_0_gram235_checked

def box12112_0_gram217 : Tree 12 := .split 12 0x321021304210321021303210213032102130321072302130 3 6 (-39113454287859) box12112_0_gram218 box12112_0_gram225
theorem box12112_0_gram217_checked : box12112_0_gram217.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram167_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram217_run box12112_0_gram217_left_eq box12112_0_gram217_right_eq box12112_0_gram218_checked box12112_0_gram225_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
