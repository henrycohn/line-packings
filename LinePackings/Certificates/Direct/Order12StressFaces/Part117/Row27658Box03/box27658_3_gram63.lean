module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box03.Bounds

/-! # Gram checks for row 27658 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_3_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram62_left.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
private def box27658_3_gram63_run0 : Option (Grid 12) := box27658_3_gram63_run0Rows.map Grid.ofRows
private theorem box27658_3_gram63_run0_eq : (box27658_3_gram62_left.bind (run row27658Orientation.signs 1 0x8071)) = box27658_3_gram63_run0 := by decide +kernel

private theorem box27658_3_gram63_run : box27658_3_gram62_left.bind (run row27658Orientation.signs 1 0x8071) = box27658_3_gram63_run0 :=
  box27658_3_gram63_run0_eq

private def box27658_3_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram63_run0 0 0 0 7 (99269610860842) false).map Grid.toRows)
private def box27658_3_gram63_left : Option (Grid 12) := box27658_3_gram63_leftRows.map Grid.ofRows
private theorem box27658_3_gram63_left_eq : splitChild? row27658Orientation.signs box27658_3_gram63_run0 0 0 0 7 (99269610860842) false = box27658_3_gram63_left := by decide +kernel

private def box27658_3_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram63_run0 0 0 0 7 (99269610860842) true).map Grid.toRows)
private def box27658_3_gram63_right : Option (Grid 12) := box27658_3_gram63_rightRows.map Grid.ofRows
private theorem box27658_3_gram63_right_eq : splitChild? row27658Orientation.signs box27658_3_gram63_run0 0 0 0 7 (99269610860842) true = box27658_3_gram63_right := by decide +kernel

private theorem box27658_3_gram64_run : box27658_3_gram63_left.bind (run row27658Orientation.signs 0 0x0) = box27658_3_gram63_left :=
  run_from_zero row27658Orientation.signs 0 box27658_3_gram63_left

private def box27658_3_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram63_left 0 0 1 7 (-92967414384707) false).map Grid.toRows)
private def box27658_3_gram64_left : Option (Grid 12) := box27658_3_gram64_leftRows.map Grid.ofRows
private theorem box27658_3_gram64_left_eq : splitChild? row27658Orientation.signs box27658_3_gram63_left 0 0 1 7 (-92967414384707) false = box27658_3_gram64_left := by decide +kernel

private def box27658_3_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram63_left 0 0 1 7 (-92967414384707) true).map Grid.toRows)
private def box27658_3_gram64_right : Option (Grid 12) := box27658_3_gram64_rightRows.map Grid.ofRows
private theorem box27658_3_gram64_right_eq : splitChild? row27658Orientation.signs box27658_3_gram63_left 0 0 1 7 (-92967414384707) true = box27658_3_gram64_right := by decide +kernel

private def box27658_3_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram64_left.bind (run row27658Orientation.signs 9 0xb38442535471437180715071437032707310))).map Grid.toRows)
private def box27658_3_gram65_run0 : Option (Grid 12) := box27658_3_gram65_run0Rows.map Grid.ofRows
private theorem box27658_3_gram65_run0_eq : (box27658_3_gram64_left.bind (run row27658Orientation.signs 9 0xb38442535471437180715071437032707310)) = box27658_3_gram65_run0 := by decide +kernel

private theorem box27658_3_gram65_run : box27658_3_gram64_left.bind (run row27658Orientation.signs 9 0xb38442535471437180715071437032707310) = box27658_3_gram65_run0 :=
  box27658_3_gram65_run0_eq

private def box27658_3_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram65_run0 0 0 0 7 (93380943310542) false).map Grid.toRows)
private def box27658_3_gram65_left : Option (Grid 12) := box27658_3_gram65_leftRows.map Grid.ofRows
private theorem box27658_3_gram65_left_eq : splitChild? row27658Orientation.signs box27658_3_gram65_run0 0 0 0 7 (93380943310542) false = box27658_3_gram65_left := by decide +kernel

private def box27658_3_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram65_run0 0 0 0 7 (93380943310542) true).map Grid.toRows)
private def box27658_3_gram65_right : Option (Grid 12) := box27658_3_gram65_rightRows.map Grid.ofRows
private theorem box27658_3_gram65_right_eq : splitChild? row27658Orientation.signs box27658_3_gram65_run0 0 0 0 7 (93380943310542) true = box27658_3_gram65_right := by decide +kernel

private def box27658_3_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram65_left.bind (run row27658Orientation.signs 32 0x63525261615065ba6097b5a6b621b54065bab296b6a5b284b184b084925365326132b281527150715341b690b29084704370927082704270b17021709740b54095402130b0845074b08380736073617276324371407132707310))).map Grid.toRows)
private def box27658_3_gram66_run0 : Option (Grid 12) := box27658_3_gram66_run0Rows.map Grid.ofRows
private theorem box27658_3_gram66_run0_eq : (box27658_3_gram65_left.bind (run row27658Orientation.signs 32 0x63525261615065ba6097b5a6b621b54065bab296b6a5b284b184b084925365326132b281527150715341b690b29084704370927082704270b17021709740b54095402130b0845074b08380736073617276324371407132707310)) = box27658_3_gram66_run0 := by decide +kernel

private def box27658_3_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram66_run0.bind (run row27658Orientation.signs 13 0x63525261615065ba6097b5a6b621b54065bab296b6a5b284b184))).map Grid.toRows)
private def box27658_3_gram66_run32 : Option (Grid 12) := box27658_3_gram66_run32Rows.map Grid.ofRows
private theorem box27658_3_gram66_run32_eq : (box27658_3_gram66_run0.bind (run row27658Orientation.signs 13 0x63525261615065ba6097b5a6b621b54065bab296b6a5b284b184)) = box27658_3_gram66_run32 := by decide +kernel

private theorem box27658_3_gram66_run : box27658_3_gram65_left.bind (run row27658Orientation.signs 45 0x63525261615065ba6097b5a6b621b54065bab296b6a5b284b184b084925365326132b281527150715341b690b29084704370927082704270b17021709740b54095402130b0845074b08380736073617276324371407132707310) = box27658_3_gram66_run32 :=
  run_from_eq row27658Orientation.signs 32 13 0x63525261615065ba6097b5a6b621b54065bab296b6a5b284b184b084925365326132b281527150715341b690b29084704370927082704270b17021709740b54095402130b0845074b08380736073617276324371407132707310 box27658_3_gram66_run0_eq (box27658_3_gram66_run32_eq)

def box27658_3_gram66 : Tree 12 := .close 45 0x63525261615065ba6097b5a6b621b54065bab296b6a5b284b184b084925365326132b281527150715341b690b29084704370927082704270b17021709740b54095402130b0845074b08380736073617276324371407132707310
private theorem box27658_3_gram66_checked : box27658_3_gram66.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram65_left = true :=
  Tree.checkToFrom_close_eq box27658_3_gram66_run (by decide +kernel)

private def box27658_3_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram65_right.bind (run row27658Orientation.signs 16 0x954090535341974095402130b384b08361727632437180715071407132707310))).map Grid.toRows)
private def box27658_3_gram67_run0 : Option (Grid 12) := box27658_3_gram67_run0Rows.map Grid.ofRows
private theorem box27658_3_gram67_run0_eq : (box27658_3_gram65_right.bind (run row27658Orientation.signs 16 0x954090535341974095402130b384b08361727632437180715071407132707310)) = box27658_3_gram67_run0 := by decide +kernel

private theorem box27658_3_gram67_run : box27658_3_gram65_right.bind (run row27658Orientation.signs 16 0x954090535341974095402130b384b08361727632437180715071407132707310) = box27658_3_gram67_run0 :=
  box27658_3_gram67_run0_eq

private def box27658_3_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram67_run0 0 0 1 7 (-98405925043855) false).map Grid.toRows)
private def box27658_3_gram67_left : Option (Grid 12) := box27658_3_gram67_leftRows.map Grid.ofRows
private theorem box27658_3_gram67_left_eq : splitChild? row27658Orientation.signs box27658_3_gram67_run0 0 0 1 7 (-98405925043855) false = box27658_3_gram67_left := by decide +kernel

private def box27658_3_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram67_run0 0 0 1 7 (-98405925043855) true).map Grid.toRows)
private def box27658_3_gram67_right : Option (Grid 12) := box27658_3_gram67_rightRows.map Grid.ofRows
private theorem box27658_3_gram67_right_eq : splitChild? row27658Orientation.signs box27658_3_gram67_run0 0 0 1 7 (-98405925043855) true = box27658_3_gram67_right := by decide +kernel

private def box27658_3_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram67_left.bind (run row27658Orientation.signs 32 0x52a6a253a3b9a9b6b376b6a5b59365325341b740954065bab584b384b084b593807350739053763285718471547143715271807150714071a35153414370327021707310))).map Grid.toRows)
private def box27658_3_gram68_run0 : Option (Grid 12) := box27658_3_gram68_run0Rows.map Grid.ofRows
private theorem box27658_3_gram68_run0_eq : (box27658_3_gram67_left.bind (run row27658Orientation.signs 32 0x52a6a253a3b9a9b6b376b6a5b59365325341b740954065bab584b384b084b593807350739053763285718471547143715271807150714071a35153414370327021707310)) = box27658_3_gram68_run0 := by decide +kernel

private def box27658_3_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram68_run0.bind (run row27658Orientation.signs 2 0x52a6a253))).map Grid.toRows)
private def box27658_3_gram68_run32 : Option (Grid 12) := box27658_3_gram68_run32Rows.map Grid.ofRows
private theorem box27658_3_gram68_run32_eq : (box27658_3_gram68_run0.bind (run row27658Orientation.signs 2 0x52a6a253)) = box27658_3_gram68_run32 := by decide +kernel

private theorem box27658_3_gram68_run : box27658_3_gram67_left.bind (run row27658Orientation.signs 34 0x52a6a253a3b9a9b6b376b6a5b59365325341b740954065bab584b384b084b593807350739053763285718471547143715271807150714071a35153414370327021707310) = box27658_3_gram68_run32 :=
  run_from_eq row27658Orientation.signs 32 2 0x52a6a253a3b9a9b6b376b6a5b59365325341b740954065bab584b384b084b593807350739053763285718471547143715271807150714071a35153414370327021707310 box27658_3_gram68_run0_eq (box27658_3_gram68_run32_eq)

def box27658_3_gram68 : Tree 12 := .close 34 0x52a6a253a3b9a9b6b376b6a5b59365325341b740954065bab584b384b084b593807350739053763285718471547143715271807150714071a35153414370327021707310
private theorem box27658_3_gram68_checked : box27658_3_gram68.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram67_left = true :=
  Tree.checkToFrom_close_eq box27658_3_gram68_run (by decide +kernel)

private def box27658_3_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram67_right.bind (run row27658Orientation.signs 28 0x21b8b296b176b6a592536532b6708270b740b54095406097b084b19380736073914376326132847154714371527150714071327021707310))).map Grid.toRows)
private def box27658_3_gram69_run0 : Option (Grid 12) := box27658_3_gram69_run0Rows.map Grid.ofRows
private theorem box27658_3_gram69_run0_eq : (box27658_3_gram67_right.bind (run row27658Orientation.signs 28 0x21b8b296b176b6a592536532b6708270b740b54095406097b084b19380736073914376326132847154714371527150714071327021707310)) = box27658_3_gram69_run0 := by decide +kernel

private theorem box27658_3_gram69_run : box27658_3_gram67_right.bind (run row27658Orientation.signs 28 0x21b8b296b176b6a592536532b6708270b740b54095406097b084b19380736073914376326132847154714371527150714071327021707310) = box27658_3_gram69_run0 :=
  box27658_3_gram69_run0_eq

def box27658_3_gram69 : Tree 12 := .close 28 0x21b8b296b176b6a592536532b6708270b740b54095406097b084b19380736073914376326132847154714371527150714071327021707310
private theorem box27658_3_gram69_checked : box27658_3_gram69.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram67_right = true :=
  Tree.checkToFrom_close_eq box27658_3_gram69_run (by decide +kernel)

def box27658_3_gram67 : Tree 12 := .split 16 0x954090535341974095402130b384b08361727632437180715071407132707310 1 7 (-98405925043855) box27658_3_gram68 box27658_3_gram69
private theorem box27658_3_gram67_checked : box27658_3_gram67.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram65_right = true :=
  Tree.checkToFrom_split_eq box27658_3_gram67_run box27658_3_gram67_left_eq box27658_3_gram67_right_eq box27658_3_gram68_checked box27658_3_gram69_checked

def box27658_3_gram65 : Tree 12 := .split 9 0xb38442535471437180715071437032707310 0 7 (93380943310542) box27658_3_gram66 box27658_3_gram67
private theorem box27658_3_gram65_checked : box27658_3_gram65.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram64_left = true :=
  Tree.checkToFrom_split_eq box27658_3_gram65_run box27658_3_gram65_left_eq box27658_3_gram65_right_eq box27658_3_gram66_checked box27658_3_gram67_checked

private def box27658_3_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram64_right.bind (run row27658Orientation.signs 32 0x6197b296b28491749253b69092709740b5409540b0844051532160737632b2818271527142715071b290927021709740b1402130b0845074b08380737653425354714371407132707310))).map Grid.toRows)
private def box27658_3_gram70_run0 : Option (Grid 12) := box27658_3_gram70_run0Rows.map Grid.ofRows
private theorem box27658_3_gram70_run0_eq : (box27658_3_gram64_right.bind (run row27658Orientation.signs 32 0x6197b296b28491749253b69092709740b5409540b0844051532160737632b2818271527142715071b290927021709740b1402130b0845074b08380737653425354714371407132707310)) = box27658_3_gram70_run0 := by decide +kernel

private def box27658_3_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram70_run0.bind (run row27658Orientation.signs 5 0x6197b296b28491749253))).map Grid.toRows)
private def box27658_3_gram70_run32 : Option (Grid 12) := box27658_3_gram70_run32Rows.map Grid.ofRows
private theorem box27658_3_gram70_run32_eq : (box27658_3_gram70_run0.bind (run row27658Orientation.signs 5 0x6197b296b28491749253)) = box27658_3_gram70_run32 := by decide +kernel

private theorem box27658_3_gram70_run : box27658_3_gram64_right.bind (run row27658Orientation.signs 37 0x6197b296b28491749253b69092709740b5409540b0844051532160737632b2818271527142715071b290927021709740b1402130b0845074b08380737653425354714371407132707310) = box27658_3_gram70_run32 :=
  run_from_eq row27658Orientation.signs 32 5 0x6197b296b28491749253b69092709740b5409540b0844051532160737632b2818271527142715071b290927021709740b1402130b0845074b08380737653425354714371407132707310 box27658_3_gram70_run0_eq (box27658_3_gram70_run32_eq)

private def box27658_3_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram70_run32 0 0 0 7 (93380943310542) false).map Grid.toRows)
private def box27658_3_gram70_left : Option (Grid 12) := box27658_3_gram70_leftRows.map Grid.ofRows
private theorem box27658_3_gram70_left_eq : splitChild? row27658Orientation.signs box27658_3_gram70_run32 0 0 0 7 (93380943310542) false = box27658_3_gram70_left := by decide +kernel

private def box27658_3_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram70_run32 0 0 0 7 (93380943310542) true).map Grid.toRows)
private def box27658_3_gram70_right : Option (Grid 12) := box27658_3_gram70_rightRows.map Grid.ofRows
private theorem box27658_3_gram70_right_eq : splitChild? row27658Orientation.signs box27658_3_gram70_run32 0 0 0 7 (93380943310542) true = box27658_3_gram70_right := by decide +kernel

private def box27658_3_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram70_left.bind (run row27658Orientation.signs 29 0x21b8b296b6a59253b15265328132b621b52153218270954065bab296b284b18480739253813261328271527150714071b6213270b17021707310))).map Grid.toRows)
private def box27658_3_gram71_run0 : Option (Grid 12) := box27658_3_gram71_run0Rows.map Grid.ofRows
private theorem box27658_3_gram71_run0_eq : (box27658_3_gram70_left.bind (run row27658Orientation.signs 29 0x21b8b296b6a59253b15265328132b621b52153218270954065bab296b284b18480739253813261328271527150714071b6213270b17021707310)) = box27658_3_gram71_run0 := by decide +kernel

private theorem box27658_3_gram71_run : box27658_3_gram70_left.bind (run row27658Orientation.signs 29 0x21b8b296b6a59253b15265328132b621b52153218270954065bab296b284b18480739253813261328271527150714071b6213270b17021707310) = box27658_3_gram71_run0 :=
  box27658_3_gram71_run0_eq

def box27658_3_gram71 : Tree 12 := .close 29 0x21b8b296b6a59253b15265328132b621b52153218270954065bab296b284b18480739253813261328271527150714071b6213270b17021707310
private theorem box27658_3_gram71_checked : box27658_3_gram71.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram70_left = true :=
  Tree.checkToFrom_close_eq box27658_3_gram71_run (by decide +kernel)

private def box27658_3_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram70_right.bind (run row27658Orientation.signs 32 0x21b8b296b6a59253b15265328132b6218270b540954065bab296b284b184b08480739253813261325271807150714071b6215321827042703270b17021707310))).map Grid.toRows)
private def box27658_3_gram72_run0 : Option (Grid 12) := box27658_3_gram72_run0Rows.map Grid.ofRows
private theorem box27658_3_gram72_run0_eq : (box27658_3_gram70_right.bind (run row27658Orientation.signs 32 0x21b8b296b6a59253b15265328132b6218270b540954065bab296b284b184b08480739253813261325271807150714071b6215321827042703270b17021707310)) = box27658_3_gram72_run0 := by decide +kernel

private theorem box27658_3_gram72_run : box27658_3_gram70_right.bind (run row27658Orientation.signs 32 0x21b8b296b6a59253b15265328132b6218270b540954065bab296b284b184b08480739253813261325271807150714071b6215321827042703270b17021707310) = box27658_3_gram72_run0 :=
  box27658_3_gram72_run0_eq

def box27658_3_gram72 : Tree 12 := .close 32 0x21b8b296b6a59253b15265328132b6218270b540954065bab296b284b184b08480739253813261325271807150714071b6215321827042703270b17021707310
private theorem box27658_3_gram72_checked : box27658_3_gram72.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram70_right = true :=
  Tree.checkToFrom_close_eq box27658_3_gram72_run (by decide +kernel)

def box27658_3_gram70 : Tree 12 := .split 37 0x6197b296b28491749253b69092709740b5409540b0844051532160737632b2818271527142715071b290927021709740b1402130b0845074b08380737653425354714371407132707310 0 7 (93380943310542) box27658_3_gram71 box27658_3_gram72
private theorem box27658_3_gram70_checked : box27658_3_gram70.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram64_right = true :=
  Tree.checkToFrom_split_eq box27658_3_gram70_run box27658_3_gram70_left_eq box27658_3_gram70_right_eq box27658_3_gram71_checked box27658_3_gram72_checked

def box27658_3_gram64 : Tree 12 := .split 0 0x0 1 7 (-92967414384707) box27658_3_gram65 box27658_3_gram70
private theorem box27658_3_gram64_checked : box27658_3_gram64.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram63_left = true :=
  Tree.checkToFrom_split_eq box27658_3_gram64_run box27658_3_gram64_left_eq box27658_3_gram64_right_eq box27658_3_gram65_checked box27658_3_gram70_checked

private def box27658_3_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram63_right.bind (run row27658Orientation.signs 3 0x435080715071))).map Grid.toRows)
private def box27658_3_gram73_run0 : Option (Grid 12) := box27658_3_gram73_run0Rows.map Grid.ofRows
private theorem box27658_3_gram73_run0_eq : (box27658_3_gram63_right.bind (run row27658Orientation.signs 3 0x435080715071)) = box27658_3_gram73_run0 := by decide +kernel

private theorem box27658_3_gram73_run : box27658_3_gram63_right.bind (run row27658Orientation.signs 3 0x435080715071) = box27658_3_gram73_run0 :=
  box27658_3_gram73_run0_eq

private def box27658_3_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram73_run0 0 0 1 7 (-92967414384707) false).map Grid.toRows)
private def box27658_3_gram73_left : Option (Grid 12) := box27658_3_gram73_leftRows.map Grid.ofRows
private theorem box27658_3_gram73_left_eq : splitChild? row27658Orientation.signs box27658_3_gram73_run0 0 0 1 7 (-92967414384707) false = box27658_3_gram73_left := by decide +kernel

private def box27658_3_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram73_run0 0 0 1 7 (-92967414384707) true).map Grid.toRows)
private def box27658_3_gram73_right : Option (Grid 12) := box27658_3_gram73_rightRows.map Grid.ofRows
private theorem box27658_3_gram73_right_eq : splitChild? row27658Orientation.signs box27658_3_gram73_run0 0 0 1 7 (-92967414384707) true = box27658_3_gram73_right := by decide +kernel

private def box27658_3_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram73_left.bind (run row27658Orientation.signs 10 0xb083534140319540b38454714371507143707310))).map Grid.toRows)
private def box27658_3_gram74_run0 : Option (Grid 12) := box27658_3_gram74_run0Rows.map Grid.ofRows
private theorem box27658_3_gram74_run0_eq : (box27658_3_gram73_left.bind (run row27658Orientation.signs 10 0xb083534140319540b38454714371507143707310)) = box27658_3_gram74_run0 := by decide +kernel

private theorem box27658_3_gram74_run : box27658_3_gram73_left.bind (run row27658Orientation.signs 10 0xb083534140319540b38454714371507143707310) = box27658_3_gram74_run0 :=
  box27658_3_gram74_run0_eq

private def box27658_3_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram74_run0 0 0 0 7 (105158278411142) false).map Grid.toRows)
private def box27658_3_gram74_left : Option (Grid 12) := box27658_3_gram74_leftRows.map Grid.ofRows
private theorem box27658_3_gram74_left_eq : splitChild? row27658Orientation.signs box27658_3_gram74_run0 0 0 0 7 (105158278411142) false = box27658_3_gram74_left := by decide +kernel

private def box27658_3_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram74_run0 0 0 0 7 (105158278411142) true).map Grid.toRows)
private def box27658_3_gram74_right : Option (Grid 12) := box27658_3_gram74_rightRows.map Grid.ofRows
private theorem box27658_3_gram74_right_eq : splitChild? row27658Orientation.signs box27658_3_gram74_run0 0 0 0 7 (105158278411142) true = box27658_3_gram74_right := by decide +kernel

private def box27658_3_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram74_left.bind (run row27658Orientation.signs 18 0x65bab593974095409053954050739053534140319540b384617386727632437132707310))).map Grid.toRows)
private def box27658_3_gram75_run0 : Option (Grid 12) := box27658_3_gram75_run0Rows.map Grid.ofRows
private theorem box27658_3_gram75_run0_eq : (box27658_3_gram74_left.bind (run row27658Orientation.signs 18 0x65bab593974095409053954050739053534140319540b384617386727632437132707310)) = box27658_3_gram75_run0 := by decide +kernel

private theorem box27658_3_gram75_run : box27658_3_gram74_left.bind (run row27658Orientation.signs 18 0x65bab593974095409053954050739053534140319540b384617386727632437132707310) = box27658_3_gram75_run0 :=
  box27658_3_gram75_run0_eq

private def box27658_3_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram75_run0 0 0 1 7 (-98405925043855) false).map Grid.toRows)
private def box27658_3_gram75_left : Option (Grid 12) := box27658_3_gram75_leftRows.map Grid.ofRows
private theorem box27658_3_gram75_left_eq : splitChild? row27658Orientation.signs box27658_3_gram75_run0 0 0 1 7 (-98405925043855) false = box27658_3_gram75_left := by decide +kernel

private def box27658_3_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram75_run0 0 0 1 7 (-98405925043855) true).map Grid.toRows)
private def box27658_3_gram75_right : Option (Grid 12) := box27658_3_gram75_rightRows.map Grid.ofRows
private theorem box27658_3_gram75_right_eq : splitChild? row27658Orientation.signs box27658_3_gram75_run0 0 0 1 7 (-98405925043855) true = box27658_3_gram75_right := by decide +kernel

private def box27658_3_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram75_left.bind (run row27658Orientation.signs 32 0xa263a253a352a321a3b9a9b6a296b376b6a5a1652174b5935273b76392536532a35153414270b7409540a9b6b6a5a165b384b0846573527361739053a15276326132847154714371507140714231327021707310))).map Grid.toRows)
private def box27658_3_gram76_run0 : Option (Grid 12) := box27658_3_gram76_run0Rows.map Grid.ofRows
private theorem box27658_3_gram76_run0_eq : (box27658_3_gram75_left.bind (run row27658Orientation.signs 32 0xa263a253a352a321a3b9a9b6a296b376b6a5a1652174b5935273b76392536532a35153414270b7409540a9b6b6a5a165b384b0846573527361739053a15276326132847154714371507140714231327021707310)) = box27658_3_gram76_run0 := by decide +kernel

private def box27658_3_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram76_run0.bind (run row27658Orientation.signs 10 0xa263a253a352a321a3b9a9b6a296b376b6a5a165))).map Grid.toRows)
private def box27658_3_gram76_run32 : Option (Grid 12) := box27658_3_gram76_run32Rows.map Grid.ofRows
private theorem box27658_3_gram76_run32_eq : (box27658_3_gram76_run0.bind (run row27658Orientation.signs 10 0xa263a253a352a321a3b9a9b6a296b376b6a5a165)) = box27658_3_gram76_run32 := by decide +kernel

private theorem box27658_3_gram76_run : box27658_3_gram75_left.bind (run row27658Orientation.signs 42 0xa263a253a352a321a3b9a9b6a296b376b6a5a1652174b5935273b76392536532a35153414270b7409540a9b6b6a5a165b384b0846573527361739053a15276326132847154714371507140714231327021707310) = box27658_3_gram76_run32 :=
  run_from_eq row27658Orientation.signs 32 10 0xa263a253a352a321a3b9a9b6a296b376b6a5a1652174b5935273b76392536532a35153414270b7409540a9b6b6a5a165b384b0846573527361739053a15276326132847154714371507140714231327021707310 box27658_3_gram76_run0_eq (box27658_3_gram76_run32_eq)

def box27658_3_gram76 : Tree 12 := .close 42 0xa263a253a352a321a3b9a9b6a296b376b6a5a1652174b5935273b76392536532a35153414270b7409540a9b6b6a5a165b384b0846573527361739053a15276326132847154714371507140714231327021707310
private theorem box27658_3_gram76_checked : box27658_3_gram76.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram75_left = true :=
  Tree.checkToFrom_close_eq box27658_3_gram76_run (by decide +kernel)

private def box27658_3_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram75_right.bind (run row27658Orientation.signs 32 0xb186b176b6a5b593b783b352b261b6218621954065ba86b961b9b296b6a59174b5939253905365326132b281b6718271527150715341b290987092702170b740974095402130b384b184b084b193917361738073507376328471547143715071407132707310))).map Grid.toRows)
private def box27658_3_gram77_run0 : Option (Grid 12) := box27658_3_gram77_run0Rows.map Grid.ofRows
private theorem box27658_3_gram77_run0_eq : (box27658_3_gram75_right.bind (run row27658Orientation.signs 32 0xb186b176b6a5b593b783b352b261b6218621954065ba86b961b9b296b6a59174b5939253905365326132b281b6718271527150715341b290987092702170b740974095402130b384b184b084b193917361738073507376328471547143715071407132707310)) = box27658_3_gram77_run0 := by decide +kernel

private def box27658_3_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram77_run0.bind (run row27658Orientation.signs 19 0xb186b176b6a5b593b783b352b261b6218621954065ba86b961b9b296b6a59174b59392539053))).map Grid.toRows)
private def box27658_3_gram77_run32 : Option (Grid 12) := box27658_3_gram77_run32Rows.map Grid.ofRows
private theorem box27658_3_gram77_run32_eq : (box27658_3_gram77_run0.bind (run row27658Orientation.signs 19 0xb186b176b6a5b593b783b352b261b6218621954065ba86b961b9b296b6a59174b59392539053)) = box27658_3_gram77_run32 := by decide +kernel

private theorem box27658_3_gram77_run : box27658_3_gram75_right.bind (run row27658Orientation.signs 51 0xb186b176b6a5b593b783b352b261b6218621954065ba86b961b9b296b6a59174b5939253905365326132b281b6718271527150715341b290987092702170b740974095402130b384b184b084b193917361738073507376328471547143715071407132707310) = box27658_3_gram77_run32 :=
  run_from_eq row27658Orientation.signs 32 19 0xb186b176b6a5b593b783b352b261b6218621954065ba86b961b9b296b6a59174b5939253905365326132b281b6718271527150715341b290987092702170b740974095402130b384b184b084b193917361738073507376328471547143715071407132707310 box27658_3_gram77_run0_eq (box27658_3_gram77_run32_eq)

def box27658_3_gram77 : Tree 12 := .close 51 0xb186b176b6a5b593b783b352b261b6218621954065ba86b961b9b296b6a59174b5939253905365326132b281b6718271527150715341b290987092702170b740974095402130b384b184b084b193917361738073507376328471547143715071407132707310
private theorem box27658_3_gram77_checked : box27658_3_gram77.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram75_right = true :=
  Tree.checkToFrom_close_eq box27658_3_gram77_run (by decide +kernel)

def box27658_3_gram75 : Tree 12 := .split 18 0x65bab593974095409053954050739053534140319540b384617386727632437132707310 1 7 (-98405925043855) box27658_3_gram76 box27658_3_gram77
private theorem box27658_3_gram75_checked : box27658_3_gram75.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram74_left = true :=
  Tree.checkToFrom_split_eq box27658_3_gram75_run box27658_3_gram75_left_eq box27658_3_gram75_right_eq box27658_3_gram76_checked box27658_3_gram77_checked

private def box27658_3_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram74_right.bind (run row27658Orientation.signs 32 0x327676a573a563a5a76565a3a763a753a352a351a3b9a9b6a296b6a5a165b59392536532954065baa9b6b6a5b593527390536532534140319540b384527361735073905376324371507132707310))).map Grid.toRows)
private def box27658_3_gram78_run0 : Option (Grid 12) := box27658_3_gram78_run0Rows.map Grid.ofRows
private theorem box27658_3_gram78_run0_eq : (box27658_3_gram74_right.bind (run row27658Orientation.signs 32 0x327676a573a563a5a76565a3a763a753a352a351a3b9a9b6a296b6a5a165b59392536532954065baa9b6b6a5b593527390536532534140319540b384527361735073905376324371507132707310)) = box27658_3_gram78_run0 := by decide +kernel

private def box27658_3_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram78_run0.bind (run row27658Orientation.signs 7 0x327676a573a563a5a76565a3a763))).map Grid.toRows)
private def box27658_3_gram78_run32 : Option (Grid 12) := box27658_3_gram78_run32Rows.map Grid.ofRows
private theorem box27658_3_gram78_run32_eq : (box27658_3_gram78_run0.bind (run row27658Orientation.signs 7 0x327676a573a563a5a76565a3a763)) = box27658_3_gram78_run32 := by decide +kernel

private theorem box27658_3_gram78_run : box27658_3_gram74_right.bind (run row27658Orientation.signs 39 0x327676a573a563a5a76565a3a763a753a352a351a3b9a9b6a296b6a5a165b59392536532954065baa9b6b6a5b593527390536532534140319540b384527361735073905376324371507132707310) = box27658_3_gram78_run32 :=
  run_from_eq row27658Orientation.signs 32 7 0x327676a573a563a5a76565a3a763a753a352a351a3b9a9b6a296b6a5a165b59392536532954065baa9b6b6a5b593527390536532534140319540b384527361735073905376324371507132707310 box27658_3_gram78_run0_eq (box27658_3_gram78_run32_eq)

def box27658_3_gram78 : Tree 12 := .close 39 0x327676a573a563a5a76565a3a763a753a352a351a3b9a9b6a296b6a5a165b59392536532954065baa9b6b6a5b593527390536532534140319540b384527361735073905376324371507132707310
private theorem box27658_3_gram78_checked : box27658_3_gram78.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram74_right = true :=
  Tree.checkToFrom_close_eq box27658_3_gram78_run (by decide +kernel)

def box27658_3_gram74 : Tree 12 := .split 10 0xb083534140319540b38454714371507143707310 0 7 (105158278411142) box27658_3_gram75 box27658_3_gram78
private theorem box27658_3_gram74_checked : box27658_3_gram74.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram73_left = true :=
  Tree.checkToFrom_split_eq box27658_3_gram74_run box27658_3_gram74_left_eq box27658_3_gram74_right_eq box27658_3_gram75_checked box27658_3_gram78_checked

private def box27658_3_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram73_right.bind (run row27658Orientation.signs 3 0x435054715071))).map Grid.toRows)
private def box27658_3_gram79_run0 : Option (Grid 12) := box27658_3_gram79_run0Rows.map Grid.ofRows
private theorem box27658_3_gram79_run0_eq : (box27658_3_gram73_right.bind (run row27658Orientation.signs 3 0x435054715071)) = box27658_3_gram79_run0 := by decide +kernel

private theorem box27658_3_gram79_run : box27658_3_gram73_right.bind (run row27658Orientation.signs 3 0x435054715071) = box27658_3_gram79_run0 :=
  box27658_3_gram79_run0_eq

private def box27658_3_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram79_run0 0 0 0 7 (105158278411142) false).map Grid.toRows)
private def box27658_3_gram79_left : Option (Grid 12) := box27658_3_gram79_leftRows.map Grid.ofRows
private theorem box27658_3_gram79_left_eq : splitChild? row27658Orientation.signs box27658_3_gram79_run0 0 0 0 7 (105158278411142) false = box27658_3_gram79_left := by decide +kernel

private def box27658_3_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram79_run0 0 0 0 7 (105158278411142) true).map Grid.toRows)
private def box27658_3_gram79_right : Option (Grid 12) := box27658_3_gram79_rightRows.map Grid.ofRows
private theorem box27658_3_gram79_right_eq : splitChild? row27658Orientation.signs box27658_3_gram79_run0 0 0 0 7 (105158278411142) true = box27658_3_gram79_right := by decide +kernel

private def box27658_3_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram79_left.bind (run row27658Orientation.signs 32 0x21b8b296b176b6a5925361526532b6215321954065bab296b284b184b6736132b2815271b290927082704270b1702170b7409740b5402130b384b0845074b0838073617276324371407132707310))).map Grid.toRows)
private def box27658_3_gram80_run0 : Option (Grid 12) := box27658_3_gram80_run0Rows.map Grid.ofRows
private theorem box27658_3_gram80_run0_eq : (box27658_3_gram79_left.bind (run row27658Orientation.signs 32 0x21b8b296b176b6a5925361526532b6215321954065bab296b284b184b6736132b2815271b290927082704270b1702170b7409740b5402130b384b0845074b0838073617276324371407132707310)) = box27658_3_gram80_run0 := by decide +kernel

private def box27658_3_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram80_run0.bind (run row27658Orientation.signs 7 0x21b8b296b176b6a5925361526532))).map Grid.toRows)
private def box27658_3_gram80_run32 : Option (Grid 12) := box27658_3_gram80_run32Rows.map Grid.ofRows
private theorem box27658_3_gram80_run32_eq : (box27658_3_gram80_run0.bind (run row27658Orientation.signs 7 0x21b8b296b176b6a5925361526532)) = box27658_3_gram80_run32 := by decide +kernel

private theorem box27658_3_gram80_run : box27658_3_gram79_left.bind (run row27658Orientation.signs 39 0x21b8b296b176b6a5925361526532b6215321954065bab296b284b184b6736132b2815271b290927082704270b1702170b7409740b5402130b384b0845074b0838073617276324371407132707310) = box27658_3_gram80_run32 :=
  run_from_eq row27658Orientation.signs 32 7 0x21b8b296b176b6a5925361526532b6215321954065bab296b284b184b6736132b2815271b290927082704270b1702170b7409740b5402130b384b0845074b0838073617276324371407132707310 box27658_3_gram80_run0_eq (box27658_3_gram80_run32_eq)

def box27658_3_gram80 : Tree 12 := .close 39 0x21b8b296b176b6a5925361526532b6215321954065bab296b284b184b6736132b2815271b290927082704270b1702170b7409740b5402130b384b0845074b0838073617276324371407132707310
private theorem box27658_3_gram80_checked : box27658_3_gram80.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram79_left = true :=
  Tree.checkToFrom_close_eq box27658_3_gram80_run (by decide +kernel)

private def box27658_3_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram79_right.bind (run row27658Orientation.signs 20 0x9174974090539540905395405074b0834071534140312130b3844253615265324371507132707310))).map Grid.toRows)
private def box27658_3_gram81_run0 : Option (Grid 12) := box27658_3_gram81_run0Rows.map Grid.ofRows
private theorem box27658_3_gram81_run0_eq : (box27658_3_gram79_right.bind (run row27658Orientation.signs 20 0x9174974090539540905395405074b0834071534140312130b3844253615265324371507132707310)) = box27658_3_gram81_run0 := by decide +kernel

private theorem box27658_3_gram81_run : box27658_3_gram79_right.bind (run row27658Orientation.signs 20 0x9174974090539540905395405074b0834071534140312130b3844253615265324371507132707310) = box27658_3_gram81_run0 :=
  box27658_3_gram81_run0_eq

private def box27658_3_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram81_run0 0 0 1 7 (-87528903725560) false).map Grid.toRows)
private def box27658_3_gram81_left : Option (Grid 12) := box27658_3_gram81_leftRows.map Grid.ofRows
private theorem box27658_3_gram81_left_eq : splitChild? row27658Orientation.signs box27658_3_gram81_run0 0 0 1 7 (-87528903725560) false = box27658_3_gram81_left := by decide +kernel

private def box27658_3_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_3_gram81_run0 0 0 1 7 (-87528903725560) true).map Grid.toRows)
private def box27658_3_gram81_right : Option (Grid 12) := box27658_3_gram81_rightRows.map Grid.ofRows
private theorem box27658_3_gram81_right_eq : splitChild? row27658Orientation.signs box27658_3_gram81_run0 0 0 1 7 (-87528903725560) true = box27658_3_gram81_right := by decide +kernel

private def box27658_3_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram81_left.bind (run row27658Orientation.signs 32 0xb2a5a265b2846532b28182715271217065ba2174b593b6715341b29092704270b7409540b384b184b084b193917361738073905376328471547143715071407132707310))).map Grid.toRows)
private def box27658_3_gram82_run0 : Option (Grid 12) := box27658_3_gram82_run0Rows.map Grid.ofRows
private theorem box27658_3_gram82_run0_eq : (box27658_3_gram81_left.bind (run row27658Orientation.signs 32 0xb2a5a265b2846532b28182715271217065ba2174b593b6715341b29092704270b7409540b384b184b084b193917361738073905376328471547143715071407132707310)) = box27658_3_gram82_run0 := by decide +kernel

private def box27658_3_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram82_run0.bind (run row27658Orientation.signs 2 0xb2a5a265))).map Grid.toRows)
private def box27658_3_gram82_run32 : Option (Grid 12) := box27658_3_gram82_run32Rows.map Grid.ofRows
private theorem box27658_3_gram82_run32_eq : (box27658_3_gram82_run0.bind (run row27658Orientation.signs 2 0xb2a5a265)) = box27658_3_gram82_run32 := by decide +kernel

private theorem box27658_3_gram82_run : box27658_3_gram81_left.bind (run row27658Orientation.signs 34 0xb2a5a265b2846532b28182715271217065ba2174b593b6715341b29092704270b7409540b384b184b084b193917361738073905376328471547143715071407132707310) = box27658_3_gram82_run32 :=
  run_from_eq row27658Orientation.signs 32 2 0xb2a5a265b2846532b28182715271217065ba2174b593b6715341b29092704270b7409540b384b184b084b193917361738073905376328471547143715071407132707310 box27658_3_gram82_run0_eq (box27658_3_gram82_run32_eq)

def box27658_3_gram82 : Tree 12 := .close 34 0xb2a5a265b2846532b28182715271217065ba2174b593b6715341b29092704270b7409540b384b184b084b193917361738073905376328471547143715071407132707310
private theorem box27658_3_gram82_checked : box27658_3_gram82.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram81_left = true :=
  Tree.checkToFrom_close_eq box27658_3_gram82_run (by decide +kernel)

private def box27658_3_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_3_gram81_right.bind (run row27658Orientation.signs 26 0x21b8b296b176b6a5b67392536532813253418270b170b740b5409540b08480737632613284715471437182715271327021707310))).map Grid.toRows)
private def box27658_3_gram83_run0 : Option (Grid 12) := box27658_3_gram83_run0Rows.map Grid.ofRows
private theorem box27658_3_gram83_run0_eq : (box27658_3_gram81_right.bind (run row27658Orientation.signs 26 0x21b8b296b176b6a5b67392536532813253418270b170b740b5409540b08480737632613284715471437182715271327021707310)) = box27658_3_gram83_run0 := by decide +kernel

private theorem box27658_3_gram83_run : box27658_3_gram81_right.bind (run row27658Orientation.signs 26 0x21b8b296b176b6a5b67392536532813253418270b170b740b5409540b08480737632613284715471437182715271327021707310) = box27658_3_gram83_run0 :=
  box27658_3_gram83_run0_eq

def box27658_3_gram83 : Tree 12 := .close 26 0x21b8b296b176b6a5b67392536532813253418270b170b740b5409540b08480737632613284715471437182715271327021707310
private theorem box27658_3_gram83_checked : box27658_3_gram83.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram81_right = true :=
  Tree.checkToFrom_close_eq box27658_3_gram83_run (by decide +kernel)

def box27658_3_gram81 : Tree 12 := .split 20 0x9174974090539540905395405074b0834071534140312130b3844253615265324371507132707310 1 7 (-87528903725560) box27658_3_gram82 box27658_3_gram83
private theorem box27658_3_gram81_checked : box27658_3_gram81.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram79_right = true :=
  Tree.checkToFrom_split_eq box27658_3_gram81_run box27658_3_gram81_left_eq box27658_3_gram81_right_eq box27658_3_gram82_checked box27658_3_gram83_checked

def box27658_3_gram79 : Tree 12 := .split 3 0x435054715071 0 7 (105158278411142) box27658_3_gram80 box27658_3_gram81
private theorem box27658_3_gram79_checked : box27658_3_gram79.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram73_right = true :=
  Tree.checkToFrom_split_eq box27658_3_gram79_run box27658_3_gram79_left_eq box27658_3_gram79_right_eq box27658_3_gram80_checked box27658_3_gram81_checked

def box27658_3_gram73 : Tree 12 := .split 3 0x435080715071 1 7 (-92967414384707) box27658_3_gram74 box27658_3_gram79
private theorem box27658_3_gram73_checked : box27658_3_gram73.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram63_right = true :=
  Tree.checkToFrom_split_eq box27658_3_gram73_run box27658_3_gram73_left_eq box27658_3_gram73_right_eq box27658_3_gram74_checked box27658_3_gram79_checked

def box27658_3_gram63 : Tree 12 := .split 1 0x8071 0 7 (99269610860842) box27658_3_gram64 box27658_3_gram73
theorem box27658_3_gram63_checked : box27658_3_gram63.checkToFrom row27658Orientation.signs (fun _ => false) box27658_3_gram62_left = true :=
  Tree.checkToFrom_split_eq box27658_3_gram63_run box27658_3_gram63_left_eq box27658_3_gram63_right_eq box27658_3_gram64_checked box27658_3_gram73_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
