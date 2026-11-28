module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.Bounds

/-! # Gram checks for row 12112 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_13_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram165_right.bind (run row12112Orientation.signs 8 0x92715132512072835063653260322130))).map Grid.toRows)
private def box12112_13_gram211_run0 : Option (Grid 12) := box12112_13_gram211_run0Rows.map Grid.ofRows
private theorem box12112_13_gram211_run0_eq : (box12112_13_gram165_right.bind (run row12112Orientation.signs 8 0x92715132512072835063653260322130)) = box12112_13_gram211_run0 := by decide +kernel

private theorem box12112_13_gram211_run : box12112_13_gram165_right.bind (run row12112Orientation.signs 8 0x92715132512072835063653260322130) = box12112_13_gram211_run0 :=
  box12112_13_gram211_run0_eq

private def box12112_13_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram211_run0 0 0 3 6 (-9263717389197) false).map Grid.toRows)
private def box12112_13_gram211_left : Option (Grid 12) := box12112_13_gram211_leftRows.map Grid.ofRows
private theorem box12112_13_gram211_left_eq : splitChild? row12112Orientation.signs box12112_13_gram211_run0 0 0 3 6 (-9263717389197) false = box12112_13_gram211_left := by decide +kernel

private def box12112_13_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram211_run0 0 0 3 6 (-9263717389197) true).map Grid.toRows)
private def box12112_13_gram211_right : Option (Grid 12) := box12112_13_gram211_rightRows.map Grid.ofRows
private theorem box12112_13_gram211_right_eq : splitChild? row12112Orientation.signs box12112_13_gram211_run0 0 0 3 6 (-9263717389197) true = box12112_13_gram211_right := by decide +kernel

private def box12112_13_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram211_left.bind (run row12112Orientation.signs 3 0x726350639362))).map Grid.toRows)
private def box12112_13_gram212_run0 : Option (Grid 12) := box12112_13_gram212_run0Rows.map Grid.ofRows
private theorem box12112_13_gram212_run0_eq : (box12112_13_gram211_left.bind (run row12112Orientation.signs 3 0x726350639362)) = box12112_13_gram212_run0 := by decide +kernel

private theorem box12112_13_gram212_run : box12112_13_gram211_left.bind (run row12112Orientation.signs 3 0x726350639362) = box12112_13_gram212_run0 :=
  box12112_13_gram212_run0_eq

private def box12112_13_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram212_run0 0 0 2 8 (-136710626180801) false).map Grid.toRows)
private def box12112_13_gram212_left : Option (Grid 12) := box12112_13_gram212_leftRows.map Grid.ofRows
private theorem box12112_13_gram212_left_eq : splitChild? row12112Orientation.signs box12112_13_gram212_run0 0 0 2 8 (-136710626180801) false = box12112_13_gram212_left := by decide +kernel

private def box12112_13_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram212_run0 0 0 2 8 (-136710626180801) true).map Grid.toRows)
private def box12112_13_gram212_right : Option (Grid 12) := box12112_13_gram212_rightRows.map Grid.ofRows
private theorem box12112_13_gram212_right_eq : splitChild? row12112Orientation.signs box12112_13_gram212_run0 0 0 2 8 (-136710626180801) true = box12112_13_gram212_right := by decide +kernel

private def box12112_13_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram212_left.bind (run row12112Orientation.signs 5 0x72857521728391838132))).map Grid.toRows)
private def box12112_13_gram213_run0 : Option (Grid 12) := box12112_13_gram213_run0Rows.map Grid.ofRows
private theorem box12112_13_gram213_run0_eq : (box12112_13_gram212_left.bind (run row12112Orientation.signs 5 0x72857521728391838132)) = box12112_13_gram213_run0 := by decide +kernel

private theorem box12112_13_gram213_run : box12112_13_gram212_left.bind (run row12112Orientation.signs 5 0x72857521728391838132) = box12112_13_gram213_run0 :=
  box12112_13_gram213_run0_eq

private def box12112_13_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram213_run0 0 0 2 3 (63417132814232) false).map Grid.toRows)
private def box12112_13_gram213_left : Option (Grid 12) := box12112_13_gram213_leftRows.map Grid.ofRows
private theorem box12112_13_gram213_left_eq : splitChild? row12112Orientation.signs box12112_13_gram213_run0 0 0 2 3 (63417132814232) false = box12112_13_gram213_left := by decide +kernel

private def box12112_13_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram213_run0 0 0 2 3 (63417132814232) true).map Grid.toRows)
private def box12112_13_gram213_right : Option (Grid 12) := box12112_13_gram213_rightRows.map Grid.ofRows
private theorem box12112_13_gram213_right_eq : splitChild? row12112Orientation.signs box12112_13_gram213_run0 0 0 2 3 (63417132814232) true = box12112_13_gram213_right := by decide +kernel

private def box12112_13_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram213_left.bind (run row12112Orientation.signs 18 0x829692868692863292718296728592717521728391837183936281528632813251322130))).map Grid.toRows)
private def box12112_13_gram214_run0 : Option (Grid 12) := box12112_13_gram214_run0Rows.map Grid.ofRows
private theorem box12112_13_gram214_run0_eq : (box12112_13_gram213_left.bind (run row12112Orientation.signs 18 0x829692868692863292718296728592717521728391837183936281528632813251322130)) = box12112_13_gram214_run0 := by decide +kernel

private theorem box12112_13_gram214_run : box12112_13_gram213_left.bind (run row12112Orientation.signs 18 0x829692868692863292718296728592717521728391837183936281528632813251322130) = box12112_13_gram214_run0 :=
  box12112_13_gram214_run0_eq

def box12112_13_gram214 : Tree 12 := .close 18 0x829692868692863292718296728592717521728391837183936281528632813251322130
private theorem box12112_13_gram214_checked : box12112_13_gram214.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram213_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram214_run (by decide +kernel)

private def box12112_13_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram213_right.bind (run row12112Orientation.signs 8 0x92869285869295628632653292712130))).map Grid.toRows)
private def box12112_13_gram215_run0 : Option (Grid 12) := box12112_13_gram215_run0Rows.map Grid.ofRows
private theorem box12112_13_gram215_run0_eq : (box12112_13_gram213_right.bind (run row12112Orientation.signs 8 0x92869285869295628632653292712130)) = box12112_13_gram215_run0 := by decide +kernel

private theorem box12112_13_gram215_run : box12112_13_gram213_right.bind (run row12112Orientation.signs 8 0x92869285869295628632653292712130) = box12112_13_gram215_run0 :=
  box12112_13_gram215_run0_eq

def box12112_13_gram215 : Tree 12 := .close 8 0x92869285869295628632653292712130
private theorem box12112_13_gram215_checked : box12112_13_gram215.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram213_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram215_run (by decide +kernel)

def box12112_13_gram213 : Tree 12 := .split 5 0x72857521728391838132 2 3 (63417132814232) box12112_13_gram214 box12112_13_gram215
private theorem box12112_13_gram213_checked : box12112_13_gram213.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram212_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram213_run box12112_13_gram213_left_eq box12112_13_gram213_right_eq box12112_13_gram214_checked box12112_13_gram215_checked

private theorem box12112_13_gram216_run : box12112_13_gram212_right.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram212_right :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram212_right

private def box12112_13_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram212_right 0 0 2 3 (63417132814232) false).map Grid.toRows)
private def box12112_13_gram216_left : Option (Grid 12) := box12112_13_gram216_leftRows.map Grid.ofRows
private theorem box12112_13_gram216_left_eq : splitChild? row12112Orientation.signs box12112_13_gram212_right 0 0 2 3 (63417132814232) false = box12112_13_gram216_left := by decide +kernel

private def box12112_13_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram212_right 0 0 2 3 (63417132814232) true).map Grid.toRows)
private def box12112_13_gram216_right : Option (Grid 12) := box12112_13_gram216_rightRows.map Grid.ofRows
private theorem box12112_13_gram216_right_eq : splitChild? row12112Orientation.signs box12112_13_gram212_right 0 0 2 3 (63417132814232) true = box12112_13_gram216_right := by decide +kernel

private def box12112_13_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram216_left.bind (run row12112Orientation.signs 7 0x8652815265325132503292712130))).map Grid.toRows)
private def box12112_13_gram217_run0 : Option (Grid 12) := box12112_13_gram217_run0Rows.map Grid.ofRows
private theorem box12112_13_gram217_run0_eq : (box12112_13_gram216_left.bind (run row12112Orientation.signs 7 0x8652815265325132503292712130)) = box12112_13_gram217_run0 := by decide +kernel

private theorem box12112_13_gram217_run : box12112_13_gram216_left.bind (run row12112Orientation.signs 7 0x8652815265325132503292712130) = box12112_13_gram217_run0 :=
  box12112_13_gram217_run0_eq

private def box12112_13_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram217_run0 0 0 3 6 (-21243586937877) false).map Grid.toRows)
private def box12112_13_gram217_left : Option (Grid 12) := box12112_13_gram217_leftRows.map Grid.ofRows
private theorem box12112_13_gram217_left_eq : splitChild? row12112Orientation.signs box12112_13_gram217_run0 0 0 3 6 (-21243586937877) false = box12112_13_gram217_left := by decide +kernel

private def box12112_13_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram217_run0 0 0 3 6 (-21243586937877) true).map Grid.toRows)
private def box12112_13_gram217_right : Option (Grid 12) := box12112_13_gram217_rightRows.map Grid.ofRows
private theorem box12112_13_gram217_right_eq : splitChild? row12112Orientation.signs box12112_13_gram217_run0 0 0 3 6 (-21243586937877) true = box12112_13_gram217_right := by decide +kernel

private def box12112_13_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram217_left.bind (run row12112Orientation.signs 5 0xb2639362906261326032))).map Grid.toRows)
private def box12112_13_gram218_run0 : Option (Grid 12) := box12112_13_gram218_run0Rows.map Grid.ofRows
private theorem box12112_13_gram218_run0_eq : (box12112_13_gram217_left.bind (run row12112Orientation.signs 5 0xb2639362906261326032)) = box12112_13_gram218_run0 := by decide +kernel

private theorem box12112_13_gram218_run : box12112_13_gram217_left.bind (run row12112Orientation.signs 5 0xb2639362906261326032) = box12112_13_gram218_run0 :=
  box12112_13_gram218_run0_eq

private def box12112_13_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram218_run0 0 0 2 8 (-125100074796427) false).map Grid.toRows)
private def box12112_13_gram218_left : Option (Grid 12) := box12112_13_gram218_leftRows.map Grid.ofRows
private theorem box12112_13_gram218_left_eq : splitChild? row12112Orientation.signs box12112_13_gram218_run0 0 0 2 8 (-125100074796427) false = box12112_13_gram218_left := by decide +kernel

private def box12112_13_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram218_run0 0 0 2 8 (-125100074796427) true).map Grid.toRows)
private def box12112_13_gram218_right : Option (Grid 12) := box12112_13_gram218_rightRows.map Grid.ofRows
private theorem box12112_13_gram218_right_eq : splitChild? row12112Orientation.signs box12112_13_gram218_run0 0 0 2 8 (-125100074796427) true = box12112_13_gram218_right := by decide +kernel

private def box12112_13_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram218_left.bind (run row12112Orientation.signs 26 0x61988196918386929362927161989286816386909065958295627132927190717285706375217683728391835082805286328132))).map Grid.toRows)
private def box12112_13_gram219_run0 : Option (Grid 12) := box12112_13_gram219_run0Rows.map Grid.ofRows
private theorem box12112_13_gram219_run0_eq : (box12112_13_gram218_left.bind (run row12112Orientation.signs 26 0x61988196918386929362927161989286816386909065958295627132927190717285706375217683728391835082805286328132)) = box12112_13_gram219_run0 := by decide +kernel

private theorem box12112_13_gram219_run : box12112_13_gram218_left.bind (run row12112Orientation.signs 26 0x61988196918386929362927161989286816386909065958295627132927190717285706375217683728391835082805286328132) = box12112_13_gram219_run0 :=
  box12112_13_gram219_run0_eq

def box12112_13_gram219 : Tree 12 := .close 26 0x61988196918386929362927161989286816386909065958295627132927190717285706375217683728391835082805286328132
private theorem box12112_13_gram219_checked : box12112_13_gram219.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram218_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram219_run (by decide +kernel)

private def box12112_13_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram218_right.bind (run row12112Orientation.signs 19 0x312021b7b1a5a194b563b2639182b372653271329286b276b165768372835382518286328132))).map Grid.toRows)
private def box12112_13_gram220_run0 : Option (Grid 12) := box12112_13_gram220_run0Rows.map Grid.ofRows
private theorem box12112_13_gram220_run0_eq : (box12112_13_gram218_right.bind (run row12112Orientation.signs 19 0x312021b7b1a5a194b563b2639182b372653271329286b276b165768372835382518286328132)) = box12112_13_gram220_run0 := by decide +kernel

private theorem box12112_13_gram220_run : box12112_13_gram218_right.bind (run row12112Orientation.signs 19 0x312021b7b1a5a194b563b2639182b372653271329286b276b165768372835382518286328132) = box12112_13_gram220_run0 :=
  box12112_13_gram220_run0_eq

def box12112_13_gram220 : Tree 12 := .close 19 0x312021b7b1a5a194b563b2639182b372653271329286b276b165768372835382518286328132
private theorem box12112_13_gram220_checked : box12112_13_gram220.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram218_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram220_run (by decide +kernel)

def box12112_13_gram218 : Tree 12 := .split 5 0xb2639362906261326032 2 8 (-125100074796427) box12112_13_gram219 box12112_13_gram220
private theorem box12112_13_gram218_checked : box12112_13_gram218.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram217_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram218_run box12112_13_gram218_left_eq box12112_13_gram218_right_eq box12112_13_gram219_checked box12112_13_gram220_checked

private def box12112_13_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram217_right.bind (run row12112Orientation.signs 6 0x936290628652653261326032))).map Grid.toRows)
private def box12112_13_gram221_run0 : Option (Grid 12) := box12112_13_gram221_run0Rows.map Grid.ofRows
private theorem box12112_13_gram221_run0_eq : (box12112_13_gram217_right.bind (run row12112Orientation.signs 6 0x936290628652653261326032)) = box12112_13_gram221_run0 := by decide +kernel

private theorem box12112_13_gram221_run : box12112_13_gram217_right.bind (run row12112Orientation.signs 6 0x936290628652653261326032) = box12112_13_gram221_run0 :=
  box12112_13_gram221_run0_eq

private def box12112_13_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram221_run0 0 0 2 8 (-125100074796427) false).map Grid.toRows)
private def box12112_13_gram221_left : Option (Grid 12) := box12112_13_gram221_leftRows.map Grid.ofRows
private theorem box12112_13_gram221_left_eq : splitChild? row12112Orientation.signs box12112_13_gram221_run0 0 0 2 8 (-125100074796427) false = box12112_13_gram221_left := by decide +kernel

private def box12112_13_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram221_run0 0 0 2 8 (-125100074796427) true).map Grid.toRows)
private def box12112_13_gram221_right : Option (Grid 12) := box12112_13_gram221_rightRows.map Grid.ofRows
private theorem box12112_13_gram221_right_eq : splitChild? row12112Orientation.signs box12112_13_gram221_run0 0 0 2 8 (-125100074796427) true = box12112_13_gram221_right := by decide +kernel

private def box12112_13_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram221_left.bind (run row12112Orientation.signs 32 0x864186908490619881969086918381639362849186909286906581939183806395829362907186909286713270329271907186907283713290717285706375217683728391835082805286328132))).map Grid.toRows)
private def box12112_13_gram222_run0 : Option (Grid 12) := box12112_13_gram222_run0Rows.map Grid.ofRows
private theorem box12112_13_gram222_run0_eq : (box12112_13_gram221_left.bind (run row12112Orientation.signs 32 0x864186908490619881969086918381639362849186909286906581939183806395829362907186909286713270329271907186907283713290717285706375217683728391835082805286328132)) = box12112_13_gram222_run0 := by decide +kernel

private def box12112_13_gram222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram222_run0.bind (run row12112Orientation.signs 7 0x8641869084906198819690869183))).map Grid.toRows)
private def box12112_13_gram222_run32 : Option (Grid 12) := box12112_13_gram222_run32Rows.map Grid.ofRows
private theorem box12112_13_gram222_run32_eq : (box12112_13_gram222_run0.bind (run row12112Orientation.signs 7 0x8641869084906198819690869183)) = box12112_13_gram222_run32 := by decide +kernel

private theorem box12112_13_gram222_run : box12112_13_gram221_left.bind (run row12112Orientation.signs 39 0x864186908490619881969086918381639362849186909286906581939183806395829362907186909286713270329271907186907283713290717285706375217683728391835082805286328132) = box12112_13_gram222_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x864186908490619881969086918381639362849186909286906581939183806395829362907186909286713270329271907186907283713290717285706375217683728391835082805286328132 box12112_13_gram222_run0_eq (box12112_13_gram222_run32_eq)

def box12112_13_gram222 : Tree 12 := .close 39 0x864186908490619881969086918381639362849186909286906581939183806395829362907186909286713270329271907186907283713290717285706375217683728391835082805286328132
private theorem box12112_13_gram222_checked : box12112_13_gram222.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram221_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram222_run (by decide +kernel)

private def box12112_13_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram221_right.bind (run row12112Orientation.signs 18 0x21b7b1a5a194b563b2639182b37271329286b276b1657683728365825382518286328132))).map Grid.toRows)
private def box12112_13_gram223_run0 : Option (Grid 12) := box12112_13_gram223_run0Rows.map Grid.ofRows
private theorem box12112_13_gram223_run0_eq : (box12112_13_gram221_right.bind (run row12112Orientation.signs 18 0x21b7b1a5a194b563b2639182b37271329286b276b1657683728365825382518286328132)) = box12112_13_gram223_run0 := by decide +kernel

private theorem box12112_13_gram223_run : box12112_13_gram221_right.bind (run row12112Orientation.signs 18 0x21b7b1a5a194b563b2639182b37271329286b276b1657683728365825382518286328132) = box12112_13_gram223_run0 :=
  box12112_13_gram223_run0_eq

def box12112_13_gram223 : Tree 12 := .close 18 0x21b7b1a5a194b563b2639182b37271329286b276b1657683728365825382518286328132
private theorem box12112_13_gram223_checked : box12112_13_gram223.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram221_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram223_run (by decide +kernel)

def box12112_13_gram221 : Tree 12 := .split 6 0x936290628652653261326032 2 8 (-125100074796427) box12112_13_gram222 box12112_13_gram223
private theorem box12112_13_gram221_checked : box12112_13_gram221.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram217_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram221_run box12112_13_gram221_left_eq box12112_13_gram221_right_eq box12112_13_gram222_checked box12112_13_gram223_checked

def box12112_13_gram217 : Tree 12 := .split 7 0x8652815265325132503292712130 3 6 (-21243586937877) box12112_13_gram218 box12112_13_gram221
private theorem box12112_13_gram217_checked : box12112_13_gram217.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram216_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram217_run box12112_13_gram217_left_eq box12112_13_gram217_right_eq box12112_13_gram218_checked box12112_13_gram221_checked

private def box12112_13_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram216_right.bind (run row12112Orientation.signs 6 0x927172839183863281322130))).map Grid.toRows)
private def box12112_13_gram224_run0 : Option (Grid 12) := box12112_13_gram224_run0Rows.map Grid.ofRows
private theorem box12112_13_gram224_run0_eq : (box12112_13_gram216_right.bind (run row12112Orientation.signs 6 0x927172839183863281322130)) = box12112_13_gram224_run0 := by decide +kernel

private theorem box12112_13_gram224_run : box12112_13_gram216_right.bind (run row12112Orientation.signs 6 0x927172839183863281322130) = box12112_13_gram224_run0 :=
  box12112_13_gram224_run0_eq

private def box12112_13_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram224_run0 0 0 3 6 (-21243586937877) false).map Grid.toRows)
private def box12112_13_gram224_left : Option (Grid 12) := box12112_13_gram224_leftRows.map Grid.ofRows
private theorem box12112_13_gram224_left_eq : splitChild? row12112Orientation.signs box12112_13_gram224_run0 0 0 3 6 (-21243586937877) false = box12112_13_gram224_left := by decide +kernel

private def box12112_13_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram224_run0 0 0 3 6 (-21243586937877) true).map Grid.toRows)
private def box12112_13_gram224_right : Option (Grid 12) := box12112_13_gram224_rightRows.map Grid.ofRows
private theorem box12112_13_gram224_right_eq : splitChild? row12112Orientation.signs box12112_13_gram224_run0 0 0 3 6 (-21243586937877) true = box12112_13_gram224_right := by decide +kernel

private def box12112_13_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram224_left.bind (run row12112Orientation.signs 14 0x92868695928595829562865292716598829691839562936286326532))).map Grid.toRows)
private def box12112_13_gram225_run0 : Option (Grid 12) := box12112_13_gram225_run0Rows.map Grid.ofRows
private theorem box12112_13_gram225_run0_eq : (box12112_13_gram224_left.bind (run row12112Orientation.signs 14 0x92868695928595829562865292716598829691839562936286326532)) = box12112_13_gram225_run0 := by decide +kernel

private theorem box12112_13_gram225_run : box12112_13_gram224_left.bind (run row12112Orientation.signs 14 0x92868695928595829562865292716598829691839562936286326532) = box12112_13_gram225_run0 :=
  box12112_13_gram225_run0_eq

def box12112_13_gram225 : Tree 12 := .close 14 0x92868695928595829562865292716598829691839562936286326532
private theorem box12112_13_gram225_checked : box12112_13_gram225.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram224_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram225_run (by decide +kernel)

private def box12112_13_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram224_right.bind (run row12112Orientation.signs 19 0x6198819691838163869061989386816380638690907170639031768391838673936261326032))).map Grid.toRows)
private def box12112_13_gram226_run0 : Option (Grid 12) := box12112_13_gram226_run0Rows.map Grid.ofRows
private theorem box12112_13_gram226_run0_eq : (box12112_13_gram224_right.bind (run row12112Orientation.signs 19 0x6198819691838163869061989386816380638690907170639031768391838673936261326032)) = box12112_13_gram226_run0 := by decide +kernel

private theorem box12112_13_gram226_run : box12112_13_gram224_right.bind (run row12112Orientation.signs 19 0x6198819691838163869061989386816380638690907170639031768391838673936261326032) = box12112_13_gram226_run0 :=
  box12112_13_gram226_run0_eq

def box12112_13_gram226 : Tree 12 := .close 19 0x6198819691838163869061989386816380638690907170639031768391838673936261326032
private theorem box12112_13_gram226_checked : box12112_13_gram226.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram224_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram226_run (by decide +kernel)

def box12112_13_gram224 : Tree 12 := .split 6 0x927172839183863281322130 3 6 (-21243586937877) box12112_13_gram225 box12112_13_gram226
private theorem box12112_13_gram224_checked : box12112_13_gram224.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram216_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram224_run box12112_13_gram224_left_eq box12112_13_gram224_right_eq box12112_13_gram225_checked box12112_13_gram226_checked

def box12112_13_gram216 : Tree 12 := .split 0 0x0 2 3 (63417132814232) box12112_13_gram217 box12112_13_gram224
private theorem box12112_13_gram216_checked : box12112_13_gram216.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram212_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram216_run box12112_13_gram216_left_eq box12112_13_gram216_right_eq box12112_13_gram217_checked box12112_13_gram224_checked

def box12112_13_gram212 : Tree 12 := .split 3 0x726350639362 2 8 (-136710626180801) box12112_13_gram213 box12112_13_gram216
private theorem box12112_13_gram212_checked : box12112_13_gram212.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram211_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram212_run box12112_13_gram212_left_eq box12112_13_gram212_right_eq box12112_13_gram213_checked box12112_13_gram216_checked

private def box12112_13_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram211_right.bind (run row12112Orientation.signs 2 0x86735063))).map Grid.toRows)
private def box12112_13_gram227_run0 : Option (Grid 12) := box12112_13_gram227_run0Rows.map Grid.ofRows
private theorem box12112_13_gram227_run0_eq : (box12112_13_gram211_right.bind (run row12112Orientation.signs 2 0x86735063)) = box12112_13_gram227_run0 := by decide +kernel

private theorem box12112_13_gram227_run : box12112_13_gram211_right.bind (run row12112Orientation.signs 2 0x86735063) = box12112_13_gram227_run0 :=
  box12112_13_gram227_run0_eq

private def box12112_13_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram227_run0 0 0 2 8 (-136710626180801) false).map Grid.toRows)
private def box12112_13_gram227_left : Option (Grid 12) := box12112_13_gram227_leftRows.map Grid.ofRows
private theorem box12112_13_gram227_left_eq : splitChild? row12112Orientation.signs box12112_13_gram227_run0 0 0 2 8 (-136710626180801) false = box12112_13_gram227_left := by decide +kernel

private def box12112_13_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram227_run0 0 0 2 8 (-136710626180801) true).map Grid.toRows)
private def box12112_13_gram227_right : Option (Grid 12) := box12112_13_gram227_rightRows.map Grid.ofRows
private theorem box12112_13_gram227_right_eq : splitChild? row12112Orientation.signs box12112_13_gram227_run0 0 0 2 8 (-136710626180801) true = box12112_13_gram227_right := by decide +kernel

private def box12112_13_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram227_left.bind (run row12112Orientation.signs 3 0x728575217283))).map Grid.toRows)
private def box12112_13_gram228_run0 : Option (Grid 12) := box12112_13_gram228_run0Rows.map Grid.ofRows
private theorem box12112_13_gram228_run0_eq : (box12112_13_gram227_left.bind (run row12112Orientation.signs 3 0x728575217283)) = box12112_13_gram228_run0 := by decide +kernel

private theorem box12112_13_gram228_run : box12112_13_gram227_left.bind (run row12112Orientation.signs 3 0x728575217283) = box12112_13_gram228_run0 :=
  box12112_13_gram228_run0_eq

private def box12112_13_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram228_run0 0 0 2 3 (63417132814232) false).map Grid.toRows)
private def box12112_13_gram228_left : Option (Grid 12) := box12112_13_gram228_leftRows.map Grid.ofRows
private theorem box12112_13_gram228_left_eq : splitChild? row12112Orientation.signs box12112_13_gram228_run0 0 0 2 3 (63417132814232) false = box12112_13_gram228_left := by decide +kernel

private def box12112_13_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram228_run0 0 0 2 3 (63417132814232) true).map Grid.toRows)
private def box12112_13_gram228_right : Option (Grid 12) := box12112_13_gram228_rightRows.map Grid.ofRows
private theorem box12112_13_gram228_right_eq : splitChild? row12112Orientation.signs box12112_13_gram228_run0 0 0 2 3 (63417132814232) true = box12112_13_gram228_right := by decide +kernel

private def box12112_13_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram228_left.bind (run row12112Orientation.signs 32 0x8641819661948163869084906480908684919071869091839362906292868690867390717632713270324031728543917521728391837183936290628152805286328132613251326032503292712130))).map Grid.toRows)
private def box12112_13_gram229_run0 : Option (Grid 12) := box12112_13_gram229_run0Rows.map Grid.ofRows
private theorem box12112_13_gram229_run0_eq : (box12112_13_gram228_left.bind (run row12112Orientation.signs 32 0x8641819661948163869084906480908684919071869091839362906292868690867390717632713270324031728543917521728391837183936290628152805286328132613251326032503292712130)) = box12112_13_gram229_run0 := by decide +kernel

private def box12112_13_gram229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram229_run0.bind (run row12112Orientation.signs 8 0x86418196619481638690849064809086))).map Grid.toRows)
private def box12112_13_gram229_run32 : Option (Grid 12) := box12112_13_gram229_run32Rows.map Grid.ofRows
private theorem box12112_13_gram229_run32_eq : (box12112_13_gram229_run0.bind (run row12112Orientation.signs 8 0x86418196619481638690849064809086)) = box12112_13_gram229_run32 := by decide +kernel

private theorem box12112_13_gram229_run : box12112_13_gram228_left.bind (run row12112Orientation.signs 40 0x8641819661948163869084906480908684919071869091839362906292868690867390717632713270324031728543917521728391837183936290628152805286328132613251326032503292712130) = box12112_13_gram229_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x8641819661948163869084906480908684919071869091839362906292868690867390717632713270324031728543917521728391837183936290628152805286328132613251326032503292712130 box12112_13_gram229_run0_eq (box12112_13_gram229_run32_eq)

def box12112_13_gram229 : Tree 12 := .close 40 0x8641819661948163869084906480908684919071869091839362906292868690867390717632713270324031728543917521728391837183936290628152805286328132613251326032503292712130
private theorem box12112_13_gram229_checked : box12112_13_gram229.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram228_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram229_run (by decide +kernel)

private def box12112_13_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram228_right.bind (run row12112Orientation.signs 5 0x82969286863292712130))).map Grid.toRows)
private def box12112_13_gram230_run0 : Option (Grid 12) := box12112_13_gram230_run0Rows.map Grid.ofRows
private theorem box12112_13_gram230_run0_eq : (box12112_13_gram228_right.bind (run row12112Orientation.signs 5 0x82969286863292712130)) = box12112_13_gram230_run0 := by decide +kernel

private theorem box12112_13_gram230_run : box12112_13_gram228_right.bind (run row12112Orientation.signs 5 0x82969286863292712130) = box12112_13_gram230_run0 :=
  box12112_13_gram230_run0_eq

def box12112_13_gram230 : Tree 12 := .close 5 0x82969286863292712130
private theorem box12112_13_gram230_checked : box12112_13_gram230.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram228_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram230_run (by decide +kernel)

def box12112_13_gram228 : Tree 12 := .split 3 0x728575217283 2 3 (63417132814232) box12112_13_gram229 box12112_13_gram230
private theorem box12112_13_gram228_checked : box12112_13_gram228.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram227_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram228_run box12112_13_gram228_left_eq box12112_13_gram228_right_eq box12112_13_gram229_checked box12112_13_gram230_checked

private theorem box12112_13_gram231_run : box12112_13_gram227_right.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram227_right :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram227_right

private def box12112_13_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram227_right 0 0 2 3 (63417132814232) false).map Grid.toRows)
private def box12112_13_gram231_left : Option (Grid 12) := box12112_13_gram231_leftRows.map Grid.ofRows
private theorem box12112_13_gram231_left_eq : splitChild? row12112Orientation.signs box12112_13_gram227_right 0 0 2 3 (63417132814232) false = box12112_13_gram231_left := by decide +kernel

private def box12112_13_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram227_right 0 0 2 3 (63417132814232) true).map Grid.toRows)
private def box12112_13_gram231_right : Option (Grid 12) := box12112_13_gram231_rightRows.map Grid.ofRows
private theorem box12112_13_gram231_right_eq : splitChild? row12112Orientation.signs box12112_13_gram227_right 0 0 2 3 (63417132814232) true = box12112_13_gram231_right := by decide +kernel

private def box12112_13_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram231_left.bind (run row12112Orientation.signs 11 0x927175217285b1657283865281526532613251322130))).map Grid.toRows)
private def box12112_13_gram232_run0 : Option (Grid 12) := box12112_13_gram232_run0Rows.map Grid.ofRows
private theorem box12112_13_gram232_run0_eq : (box12112_13_gram231_left.bind (run row12112Orientation.signs 11 0x927175217285b1657283865281526532613251322130)) = box12112_13_gram232_run0 := by decide +kernel

private theorem box12112_13_gram232_run : box12112_13_gram231_left.bind (run row12112Orientation.signs 11 0x927175217285b1657283865281526532613251322130) = box12112_13_gram232_run0 :=
  box12112_13_gram232_run0_eq

private def box12112_13_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram232_run0 0 0 3 6 (2716152159483) false).map Grid.toRows)
private def box12112_13_gram232_left : Option (Grid 12) := box12112_13_gram232_leftRows.map Grid.ofRows
private theorem box12112_13_gram232_left_eq : splitChild? row12112Orientation.signs box12112_13_gram232_run0 0 0 3 6 (2716152159483) false = box12112_13_gram232_left := by decide +kernel

private def box12112_13_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram232_run0 0 0 3 6 (2716152159483) true).map Grid.toRows)
private def box12112_13_gram232_right : Option (Grid 12) := box12112_13_gram232_rightRows.map Grid.ofRows
private theorem box12112_13_gram232_right_eq : splitChild? row12112Orientation.signs box12112_13_gram232_run0 0 0 3 6 (2716152159483) true = box12112_13_gram232_right := by decide +kernel

private def box12112_13_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram232_left.bind (run row12112Orientation.signs 5 0x7285b063936265326032))).map Grid.toRows)
private def box12112_13_gram233_run0 : Option (Grid 12) := box12112_13_gram233_run0Rows.map Grid.ofRows
private theorem box12112_13_gram233_run0_eq : (box12112_13_gram232_left.bind (run row12112Orientation.signs 5 0x7285b063936265326032)) = box12112_13_gram233_run0 := by decide +kernel

private theorem box12112_13_gram233_run : box12112_13_gram232_left.bind (run row12112Orientation.signs 5 0x7285b063936265326032) = box12112_13_gram233_run0 :=
  box12112_13_gram233_run0_eq

private def box12112_13_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram233_run0 0 0 2 8 (-125100074796427) false).map Grid.toRows)
private def box12112_13_gram233_left : Option (Grid 12) := box12112_13_gram233_leftRows.map Grid.ofRows
private theorem box12112_13_gram233_left_eq : splitChild? row12112Orientation.signs box12112_13_gram233_run0 0 0 2 8 (-125100074796427) false = box12112_13_gram233_left := by decide +kernel

private def box12112_13_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram233_run0 0 0 2 8 (-125100074796427) true).map Grid.toRows)
private def box12112_13_gram233_right : Option (Grid 12) := box12112_13_gram233_rightRows.map Grid.ofRows
private theorem box12112_13_gram233_right_eq : splitChild? row12112Orientation.signs box12112_13_gram233_run0 0 0 2 8 (-125100074796427) true = box12112_13_gram233_right := by decide +kernel

private def box12112_13_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram233_left.bind (run row12112Orientation.signs 25 0x321021b7b1a5b563b263b372b321b1a5b563b263b372b263b37271327283b263b38772857521b860a1947283918386328132))).map Grid.toRows)
private def box12112_13_gram234_run0 : Option (Grid 12) := box12112_13_gram234_run0Rows.map Grid.ofRows
private theorem box12112_13_gram234_run0_eq : (box12112_13_gram233_left.bind (run row12112Orientation.signs 25 0x321021b7b1a5b563b263b372b321b1a5b563b263b372b263b37271327283b263b38772857521b860a1947283918386328132)) = box12112_13_gram234_run0 := by decide +kernel

private theorem box12112_13_gram234_run : box12112_13_gram233_left.bind (run row12112Orientation.signs 25 0x321021b7b1a5b563b263b372b321b1a5b563b263b372b263b37271327283b263b38772857521b860a1947283918386328132) = box12112_13_gram234_run0 :=
  box12112_13_gram234_run0_eq

def box12112_13_gram234 : Tree 12 := .close 25 0x321021b7b1a5b563b263b372b321b1a5b563b263b372b263b37271327283b263b38772857521b860a1947283918386328132
private theorem box12112_13_gram234_checked : box12112_13_gram234.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram233_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram234_run (by decide +kernel)

private def box12112_13_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram233_right.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b3727132b276a1947683728365829182518286328132))).map Grid.toRows)
private def box12112_13_gram235_run0 : Option (Grid 12) := box12112_13_gram235_run0Rows.map Grid.ofRows
private theorem box12112_13_gram235_run0_eq : (box12112_13_gram233_right.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b3727132b276a1947683728365829182518286328132)) = box12112_13_gram235_run0 := by decide +kernel

private theorem box12112_13_gram235_run : box12112_13_gram233_right.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b3727132b276a1947683728365829182518286328132) = box12112_13_gram235_run0 :=
  box12112_13_gram235_run0_eq

def box12112_13_gram235 : Tree 12 := .close 15 0x21b7b1a5b563b263b3727132b276a1947683728365829182518286328132
private theorem box12112_13_gram235_checked : box12112_13_gram235.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram233_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram235_run (by decide +kernel)

def box12112_13_gram233 : Tree 12 := .split 5 0x7285b063936265326032 2 8 (-125100074796427) box12112_13_gram234 box12112_13_gram235
private theorem box12112_13_gram233_checked : box12112_13_gram233.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram232_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram233_run box12112_13_gram233_left_eq box12112_13_gram233_right_eq box12112_13_gram234_checked box12112_13_gram235_checked

private def box12112_13_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram232_right.bind (run row12112Orientation.signs 2 0x72856532))).map Grid.toRows)
private def box12112_13_gram236_run0 : Option (Grid 12) := box12112_13_gram236_run0Rows.map Grid.ofRows
private theorem box12112_13_gram236_run0_eq : (box12112_13_gram232_right.bind (run row12112Orientation.signs 2 0x72856532)) = box12112_13_gram236_run0 := by decide +kernel

private theorem box12112_13_gram236_run : box12112_13_gram232_right.bind (run row12112Orientation.signs 2 0x72856532) = box12112_13_gram236_run0 :=
  box12112_13_gram236_run0_eq

private def box12112_13_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram236_run0 0 0 2 8 (-125100074796427) false).map Grid.toRows)
private def box12112_13_gram236_left : Option (Grid 12) := box12112_13_gram236_leftRows.map Grid.ofRows
private theorem box12112_13_gram236_left_eq : splitChild? row12112Orientation.signs box12112_13_gram236_run0 0 0 2 8 (-125100074796427) false = box12112_13_gram236_left := by decide +kernel

private def box12112_13_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram236_run0 0 0 2 8 (-125100074796427) true).map Grid.toRows)
private def box12112_13_gram236_right : Option (Grid 12) := box12112_13_gram236_rightRows.map Grid.ofRows
private theorem box12112_13_gram236_right_eq : splitChild? row12112Orientation.signs box12112_13_gram236_run0 0 0 2 8 (-125100074796427) true = box12112_13_gram236_right := by decide +kernel

private def box12112_13_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram236_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a1949183b563b263b372b263b372936271327283b2637285752172838132))).map Grid.toRows)
private def box12112_13_gram237_run0 : Option (Grid 12) := box12112_13_gram237_run0Rows.map Grid.ofRows
private theorem box12112_13_gram237_run0_eq : (box12112_13_gram236_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a1949183b563b263b372b263b372936271327283b2637285752172838132)) = box12112_13_gram237_run0 := by decide +kernel

private theorem box12112_13_gram237_run : box12112_13_gram236_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a1949183b563b263b372b263b372936271327283b2637285752172838132) = box12112_13_gram237_run0 :=
  box12112_13_gram237_run0_eq

def box12112_13_gram237 : Tree 12 := .close 17 0x21b7b1a5a1949183b563b263b372b263b372936271327283b2637285752172838132
private theorem box12112_13_gram237_checked : box12112_13_gram237.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram236_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram237_run (by decide +kernel)

private def box12112_13_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram236_right.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b372b276a1947683728371839182518286328132))).map Grid.toRows)
private def box12112_13_gram238_run0 : Option (Grid 12) := box12112_13_gram238_run0Rows.map Grid.ofRows
private theorem box12112_13_gram238_run0_eq : (box12112_13_gram236_right.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b372b276a1947683728371839182518286328132)) = box12112_13_gram238_run0 := by decide +kernel

private theorem box12112_13_gram238_run : box12112_13_gram236_right.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b372b276a1947683728371839182518286328132) = box12112_13_gram238_run0 :=
  box12112_13_gram238_run0_eq

def box12112_13_gram238 : Tree 12 := .close 14 0x21b7b1a5b563b263b372b276a1947683728371839182518286328132
private theorem box12112_13_gram238_checked : box12112_13_gram238.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram236_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram238_run (by decide +kernel)

def box12112_13_gram236 : Tree 12 := .split 2 0x72856532 2 8 (-125100074796427) box12112_13_gram237 box12112_13_gram238
private theorem box12112_13_gram236_checked : box12112_13_gram236.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram232_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram236_run box12112_13_gram236_left_eq box12112_13_gram236_right_eq box12112_13_gram237_checked box12112_13_gram238_checked

def box12112_13_gram232 : Tree 12 := .split 11 0x927175217285b1657283865281526532613251322130 3 6 (2716152159483) box12112_13_gram233 box12112_13_gram236
private theorem box12112_13_gram232_checked : box12112_13_gram232.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram231_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram232_run box12112_13_gram232_left_eq box12112_13_gram232_right_eq box12112_13_gram233_checked box12112_13_gram236_checked

private def box12112_13_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram231_right.bind (run row12112Orientation.signs 6 0x927172838632813251322130))).map Grid.toRows)
private def box12112_13_gram239_run0 : Option (Grid 12) := box12112_13_gram239_run0Rows.map Grid.ofRows
private theorem box12112_13_gram239_run0_eq : (box12112_13_gram231_right.bind (run row12112Orientation.signs 6 0x927172838632813251322130)) = box12112_13_gram239_run0 := by decide +kernel

private theorem box12112_13_gram239_run : box12112_13_gram231_right.bind (run row12112Orientation.signs 6 0x927172838632813251322130) = box12112_13_gram239_run0 :=
  box12112_13_gram239_run0_eq

private def box12112_13_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram239_run0 0 0 3 6 (2716152159483) false).map Grid.toRows)
private def box12112_13_gram239_left : Option (Grid 12) := box12112_13_gram239_leftRows.map Grid.ofRows
private theorem box12112_13_gram239_left_eq : splitChild? row12112Orientation.signs box12112_13_gram239_run0 0 0 3 6 (2716152159483) false = box12112_13_gram239_left := by decide +kernel

private def box12112_13_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram239_run0 0 0 3 6 (2716152159483) true).map Grid.toRows)
private def box12112_13_gram239_right : Option (Grid 12) := box12112_13_gram239_rightRows.map Grid.ofRows
private theorem box12112_13_gram239_right_eq : splitChild? row12112Orientation.signs box12112_13_gram239_run0 0 0 3 6 (2716152159483) true = box12112_13_gram239_right := by decide +kernel

private def box12112_13_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram239_left.bind (run row12112Orientation.signs 32 0x9164649164816480619891838163806393628491927186909286918372638163806393629062927190718690928671838163806386908673907170637683918393629062863261326032))).map Grid.toRows)
private def box12112_13_gram240_run0 : Option (Grid 12) := box12112_13_gram240_run0Rows.map Grid.ofRows
private theorem box12112_13_gram240_run0_eq : (box12112_13_gram239_left.bind (run row12112Orientation.signs 32 0x9164649164816480619891838163806393628491927186909286918372638163806393629062927190718690928671838163806386908673907170637683918393629062863261326032)) = box12112_13_gram240_run0 := by decide +kernel

private def box12112_13_gram240_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram240_run0.bind (run row12112Orientation.signs 5 0x91646491648164806198))).map Grid.toRows)
private def box12112_13_gram240_run32 : Option (Grid 12) := box12112_13_gram240_run32Rows.map Grid.ofRows
private theorem box12112_13_gram240_run32_eq : (box12112_13_gram240_run0.bind (run row12112Orientation.signs 5 0x91646491648164806198)) = box12112_13_gram240_run32 := by decide +kernel

private theorem box12112_13_gram240_run : box12112_13_gram239_left.bind (run row12112Orientation.signs 37 0x9164649164816480619891838163806393628491927186909286918372638163806393629062927190718690928671838163806386908673907170637683918393629062863261326032) = box12112_13_gram240_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x9164649164816480619891838163806393628491927186909286918372638163806393629062927190718690928671838163806386908673907170637683918393629062863261326032 box12112_13_gram240_run0_eq (box12112_13_gram240_run32_eq)

def box12112_13_gram240 : Tree 12 := .close 37 0x9164649164816480619891838163806393628491927186909286918372638163806393629062927190718690928671838163806386908673907170637683918393629062863261326032
private theorem box12112_13_gram240_checked : box12112_13_gram240.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram239_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram240_run (by decide +kernel)

private def box12112_13_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram239_right.bind (run row12112Orientation.signs 32 0xa1949183a1b2b1a2a1528152a2b1a251a94151bab1a59183b563b263b372b1729362a1527132a2b1b321b1a5b563b2637263b372b172a1527132a2b19271b1a57683b563b2637263b372b172713286907683b26372638063b372907186907683b26372638063b372713290718690a19476839183b26372638063b37293627132927190718690768391837183b2637263816380639362927190718690b37676839183718372638163806393629271907186907683718372638163806390718690706390717683918370639362b162906286527632653261326032))).map Grid.toRows)
private def box12112_13_gram241_run0 : Option (Grid 12) := box12112_13_gram241_run0Rows.map Grid.ofRows
private theorem box12112_13_gram241_run0_eq : (box12112_13_gram239_right.bind (run row12112Orientation.signs 32 0xa1949183a1b2b1a2a1528152a2b1a251a94151bab1a59183b563b263b372b1729362a1527132a2b1b321b1a5b563b2637263b372b172a1527132a2b19271b1a57683b563b2637263b372b172713286907683b26372638063b372907186907683b26372638063b372713290718690a19476839183b26372638063b37293627132927190718690768391837183b2637263816380639362927190718690b37676839183718372638163806393629271907186907683718372638163806390718690706390717683918370639362b162906286527632653261326032)) = box12112_13_gram241_run0 := by decide +kernel

private def box12112_13_gram241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram241_run0.bind (run row12112Orientation.signs 32 0xa1949183a1b2b1a2a1528152a2b1a251a94151bab1a59183b563b263b372b1729362a1527132a2b1b321b1a5b563b2637263b372b172a1527132a2b19271b1a57683b563b2637263b372b172713286907683b26372638063b372907186907683b26372638063b372713290718690a19476839183b26372638063b37293627132927190718690768391837183b263726381638063936292719071))).map Grid.toRows)
private def box12112_13_gram241_run32 : Option (Grid 12) := box12112_13_gram241_run32Rows.map Grid.ofRows
private theorem box12112_13_gram241_run32_eq : (box12112_13_gram241_run0.bind (run row12112Orientation.signs 32 0xa1949183a1b2b1a2a1528152a2b1a251a94151bab1a59183b563b263b372b1729362a1527132a2b1b321b1a5b563b2637263b372b172a1527132a2b19271b1a57683b563b2637263b372b172713286907683b26372638063b372907186907683b26372638063b372713290718690a19476839183b26372638063b37293627132927190718690768391837183b263726381638063936292719071)) = box12112_13_gram241_run32 := by decide +kernel

private def box12112_13_gram241_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram241_run32.bind (run row12112Orientation.signs 32 0xa1949183a1b2b1a2a1528152a2b1a251a94151bab1a59183b563b263b372b1729362a1527132a2b1b321b1a5b563b2637263b372b172a1527132a2b19271b1a57683b563b2637263b372b172713286907683b26372638063b372))).map Grid.toRows)
private def box12112_13_gram241_run64 : Option (Grid 12) := box12112_13_gram241_run64Rows.map Grid.ofRows
private theorem box12112_13_gram241_run64_eq : (box12112_13_gram241_run32.bind (run row12112Orientation.signs 32 0xa1949183a1b2b1a2a1528152a2b1a251a94151bab1a59183b563b263b372b1729362a1527132a2b1b321b1a5b563b2637263b372b172a1527132a2b19271b1a57683b563b2637263b372b172713286907683b26372638063b372)) = box12112_13_gram241_run64 := by decide +kernel

private def box12112_13_gram241_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram241_run64.bind (run row12112Orientation.signs 13 0xa1949183a1b2b1a2a1528152a2b1a251a94151bab1a59183b563))).map Grid.toRows)
private def box12112_13_gram241_run96 : Option (Grid 12) := box12112_13_gram241_run96Rows.map Grid.ofRows
private theorem box12112_13_gram241_run96_eq : (box12112_13_gram241_run64.bind (run row12112Orientation.signs 13 0xa1949183a1b2b1a2a1528152a2b1a251a94151bab1a59183b563)) = box12112_13_gram241_run96 := by decide +kernel

private theorem box12112_13_gram241_run : box12112_13_gram239_right.bind (run row12112Orientation.signs 109 0xa1949183a1b2b1a2a1528152a2b1a251a94151bab1a59183b563b263b372b1729362a1527132a2b1b321b1a5b563b2637263b372b172a1527132a2b19271b1a57683b563b2637263b372b172713286907683b26372638063b372907186907683b26372638063b372713290718690a19476839183b26372638063b37293627132927190718690768391837183b2637263816380639362927190718690b37676839183718372638163806393629271907186907683718372638163806390718690706390717683918370639362b162906286527632653261326032) = box12112_13_gram241_run96 :=
  run_from_eq row12112Orientation.signs 32 77 0xa1949183a1b2b1a2a1528152a2b1a251a94151bab1a59183b563b263b372b1729362a1527132a2b1b321b1a5b563b2637263b372b172a1527132a2b19271b1a57683b563b2637263b372b172713286907683b26372638063b372907186907683b26372638063b372713290718690a19476839183b26372638063b37293627132927190718690768391837183b2637263816380639362927190718690b37676839183718372638163806393629271907186907683718372638163806390718690706390717683918370639362b162906286527632653261326032 box12112_13_gram241_run0_eq (run_from_eq row12112Orientation.signs 32 45 0xa1949183a1b2b1a2a1528152a2b1a251a94151bab1a59183b563b263b372b1729362a1527132a2b1b321b1a5b563b2637263b372b172a1527132a2b19271b1a57683b563b2637263b372b172713286907683b26372638063b372907186907683b26372638063b372713290718690a19476839183b26372638063b37293627132927190718690768391837183b263726381638063936292719071 box12112_13_gram241_run32_eq (run_from_eq row12112Orientation.signs 32 13 0xa1949183a1b2b1a2a1528152a2b1a251a94151bab1a59183b563b263b372b1729362a1527132a2b1b321b1a5b563b2637263b372b172a1527132a2b19271b1a57683b563b2637263b372b172713286907683b26372638063b372 box12112_13_gram241_run64_eq (box12112_13_gram241_run96_eq)))

def box12112_13_gram241 : Tree 12 := .close 109 0xa1949183a1b2b1a2a1528152a2b1a251a94151bab1a59183b563b263b372b1729362a1527132a2b1b321b1a5b563b2637263b372b172a1527132a2b19271b1a57683b563b2637263b372b172713286907683b26372638063b372907186907683b26372638063b372713290718690a19476839183b26372638063b37293627132927190718690768391837183b2637263816380639362927190718690b37676839183718372638163806393629271907186907683718372638163806390718690706390717683918370639362b162906286527632653261326032
private theorem box12112_13_gram241_checked : box12112_13_gram241.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram239_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram241_run (by decide +kernel)

def box12112_13_gram239 : Tree 12 := .split 6 0x927172838632813251322130 3 6 (2716152159483) box12112_13_gram240 box12112_13_gram241
private theorem box12112_13_gram239_checked : box12112_13_gram239.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram231_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram239_run box12112_13_gram239_left_eq box12112_13_gram239_right_eq box12112_13_gram240_checked box12112_13_gram241_checked

def box12112_13_gram231 : Tree 12 := .split 0 0x0 2 3 (63417132814232) box12112_13_gram232 box12112_13_gram239
private theorem box12112_13_gram231_checked : box12112_13_gram231.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram227_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram231_run box12112_13_gram231_left_eq box12112_13_gram231_right_eq box12112_13_gram232_checked box12112_13_gram239_checked

def box12112_13_gram227 : Tree 12 := .split 2 0x86735063 2 8 (-136710626180801) box12112_13_gram228 box12112_13_gram231
private theorem box12112_13_gram227_checked : box12112_13_gram227.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram211_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram227_run box12112_13_gram227_left_eq box12112_13_gram227_right_eq box12112_13_gram228_checked box12112_13_gram231_checked

def box12112_13_gram211 : Tree 12 := .split 8 0x92715132512072835063653260322130 3 6 (-9263717389197) box12112_13_gram212 box12112_13_gram227
theorem box12112_13_gram211_checked : box12112_13_gram211.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram165_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram211_run box12112_13_gram211_left_eq box12112_13_gram211_right_eq box12112_13_gram212_checked box12112_13_gram227_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
