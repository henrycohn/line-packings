module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box13.Bounds

/-! # Gram checks for row 27658 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram57_right.bind (run row27658Orientation.signs 4 0x2130437032707310))).map Grid.toRows)
private def box27658_13_gram69_run0 : Option (Grid 12) := box27658_13_gram69_run0Rows.map Grid.ofRows
private theorem box27658_13_gram69_run0_eq : (box27658_13_gram57_right.bind (run row27658Orientation.signs 4 0x2130437032707310)) = box27658_13_gram69_run0 := by decide +kernel

private theorem box27658_13_gram69_run : box27658_13_gram57_right.bind (run row27658Orientation.signs 4 0x2130437032707310) = box27658_13_gram69_run0 :=
  box27658_13_gram69_run0_eq

private def box27658_13_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram69_run0 0 0 1 7 (-109739690435162) false).map Grid.toRows)
private def box27658_13_gram69_left : Option (Grid 12) := box27658_13_gram69_leftRows.map Grid.ofRows
private theorem box27658_13_gram69_left_eq : splitChild? row27658Orientation.signs box27658_13_gram69_run0 0 0 1 7 (-109739690435162) false = box27658_13_gram69_left := by decide +kernel

private def box27658_13_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram69_run0 0 0 1 7 (-109739690435162) true).map Grid.toRows)
private def box27658_13_gram69_right : Option (Grid 12) := box27658_13_gram69_rightRows.map Grid.ofRows
private theorem box27658_13_gram69_right_eq : splitChild? row27658Orientation.signs box27658_13_gram69_run0 0 0 1 7 (-109739690435162) true = box27658_13_gram69_right := by decide +kernel

private def box27658_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram69_left.bind (run row27658Orientation.signs 28 0xb5939053b2819540b19391739053b290927097409540b0835073905340515341504140319540b38482732173547143718271507132707310))).map Grid.toRows)
private def box27658_13_gram70_run0 : Option (Grid 12) := box27658_13_gram70_run0Rows.map Grid.ofRows
private theorem box27658_13_gram70_run0_eq : (box27658_13_gram69_left.bind (run row27658Orientation.signs 28 0xb5939053b2819540b19391739053b290927097409540b0835073905340515341504140319540b38482732173547143718271507132707310)) = box27658_13_gram70_run0 := by decide +kernel

private theorem box27658_13_gram70_run : box27658_13_gram69_left.bind (run row27658Orientation.signs 28 0xb5939053b2819540b19391739053b290927097409540b0835073905340515341504140319540b38482732173547143718271507132707310) = box27658_13_gram70_run0 :=
  box27658_13_gram70_run0_eq

private def box27658_13_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram70_run0 0 0 0 7 (86893680194448) false).map Grid.toRows)
private def box27658_13_gram70_left : Option (Grid 12) := box27658_13_gram70_leftRows.map Grid.ofRows
private theorem box27658_13_gram70_left_eq : splitChild? row27658Orientation.signs box27658_13_gram70_run0 0 0 0 7 (86893680194448) false = box27658_13_gram70_left := by decide +kernel

private def box27658_13_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram70_run0 0 0 0 7 (86893680194448) true).map Grid.toRows)
private def box27658_13_gram70_right : Option (Grid 12) := box27658_13_gram70_rightRows.map Grid.ofRows
private theorem box27658_13_gram70_right_eq : splitChild? row27658Orientation.signs box27658_13_gram70_run0 0 0 0 7 (86893680194448) true = box27658_13_gram70_right := by decide +kernel

private def box27658_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram70_left.bind (run row27658Orientation.signs 32 0x54939563635265ba6397b5937653b6219740954065ba6397b296b593b193527361735073905376326132b28153414031b621954021306397b296b6a59174b1936573827391736173507392537632653261324371327097407310))).map Grid.toRows)
private def box27658_13_gram71_run0 : Option (Grid 12) := box27658_13_gram71_run0Rows.map Grid.ofRows
private theorem box27658_13_gram71_run0_eq : (box27658_13_gram70_left.bind (run row27658Orientation.signs 32 0x54939563635265ba6397b5937653b6219740954065ba6397b296b593b193527361735073905376326132b28153414031b621954021306397b296b6a59174b1936573827391736173507392537632653261324371327097407310)) = box27658_13_gram71_run0 := by decide +kernel

private def box27658_13_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram71_run0.bind (run row27658Orientation.signs 13 0x54939563635265ba6397b5937653b6219740954065ba6397b296))).map Grid.toRows)
private def box27658_13_gram71_run32 : Option (Grid 12) := box27658_13_gram71_run32Rows.map Grid.ofRows
private theorem box27658_13_gram71_run32_eq : (box27658_13_gram71_run0.bind (run row27658Orientation.signs 13 0x54939563635265ba6397b5937653b6219740954065ba6397b296)) = box27658_13_gram71_run32 := by decide +kernel

private theorem box27658_13_gram71_run : box27658_13_gram70_left.bind (run row27658Orientation.signs 45 0x54939563635265ba6397b5937653b6219740954065ba6397b296b593b193527361735073905376326132b28153414031b621954021306397b296b6a59174b1936573827391736173507392537632653261324371327097407310) = box27658_13_gram71_run32 :=
  run_from_eq row27658Orientation.signs 32 13 0x54939563635265ba6397b5937653b6219740954065ba6397b296b593b193527361735073905376326132b28153414031b621954021306397b296b6a59174b1936573827391736173507392537632653261324371327097407310 box27658_13_gram71_run0_eq (box27658_13_gram71_run32_eq)

def box27658_13_gram71 : Tree 12 := .close 45 0x54939563635265ba6397b5937653b6219740954065ba6397b296b593b193527361735073905376326132b28153414031b621954021306397b296b6a59174b1936573827391736173507392537632653261324371327097407310
private theorem box27658_13_gram71_checked : box27658_13_gram71.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram70_left = true :=
  Tree.checkToFrom_close_eq box27658_13_gram71_run (by decide +kernel)

private def box27658_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram70_right.bind (run row27658Orientation.signs 30 0x9653956263526532534192709740954065ba6397b6a5b695b59395736573527390735073763265325471437150714071534143703270974071307310))).map Grid.toRows)
private def box27658_13_gram72_run0 : Option (Grid 12) := box27658_13_gram72_run0Rows.map Grid.ofRows
private theorem box27658_13_gram72_run0_eq : (box27658_13_gram70_right.bind (run row27658Orientation.signs 30 0x9653956263526532534192709740954065ba6397b6a5b695b59395736573527390735073763265325471437150714071534143703270974071307310)) = box27658_13_gram72_run0 := by decide +kernel

private theorem box27658_13_gram72_run : box27658_13_gram70_right.bind (run row27658Orientation.signs 30 0x9653956263526532534192709740954065ba6397b6a5b695b59395736573527390735073763265325471437150714071534143703270974071307310) = box27658_13_gram72_run0 :=
  box27658_13_gram72_run0_eq

def box27658_13_gram72 : Tree 12 := .close 30 0x9653956263526532534192709740954065ba6397b6a5b695b59395736573527390735073763265325471437150714071534143703270974071307310
private theorem box27658_13_gram72_checked : box27658_13_gram72.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram70_right = true :=
  Tree.checkToFrom_close_eq box27658_13_gram72_run (by decide +kernel)

def box27658_13_gram70 : Tree 12 := .split 28 0xb5939053b2819540b19391739053b290927097409540b0835073905340515341504140319540b38482732173547143718271507132707310 0 7 (86893680194448) box27658_13_gram71 box27658_13_gram72
private theorem box27658_13_gram70_checked : box27658_13_gram70.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram69_left = true :=
  Tree.checkToFrom_split_eq box27658_13_gram70_run box27658_13_gram70_left_eq box27658_13_gram70_right_eq box27658_13_gram71_checked box27658_13_gram72_checked

private def box27658_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram69_right.bind (run row27658Orientation.signs 14 0x9053954090539540b08350739053534140319540b384547143715071))).map Grid.toRows)
private def box27658_13_gram73_run0 : Option (Grid 12) := box27658_13_gram73_run0Rows.map Grid.ofRows
private theorem box27658_13_gram73_run0_eq : (box27658_13_gram69_right.bind (run row27658Orientation.signs 14 0x9053954090539540b08350739053534140319540b384547143715071)) = box27658_13_gram73_run0 := by decide +kernel

private theorem box27658_13_gram73_run : box27658_13_gram69_right.bind (run row27658Orientation.signs 14 0x9053954090539540b08350739053534140319540b384547143715071) = box27658_13_gram73_run0 :=
  box27658_13_gram73_run0_eq

private def box27658_13_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram73_run0 0 0 0 7 (86893680194448) false).map Grid.toRows)
private def box27658_13_gram73_left : Option (Grid 12) := box27658_13_gram73_leftRows.map Grid.ofRows
private theorem box27658_13_gram73_left_eq : splitChild? row27658Orientation.signs box27658_13_gram73_run0 0 0 0 7 (86893680194448) false = box27658_13_gram73_left := by decide +kernel

private def box27658_13_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram73_run0 0 0 0 7 (86893680194448) true).map Grid.toRows)
private def box27658_13_gram73_right : Option (Grid 12) := box27658_13_gram73_rightRows.map Grid.ofRows
private theorem box27658_13_gram73_right_eq : splitChild? row27658Orientation.signs box27658_13_gram73_run0 0 0 0 7 (86893680194448) true = box27658_13_gram73_right := by decide +kernel

private def box27658_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram73_left.bind (run row27658Orientation.signs 17 0x95409174b193917397409053405153419540b384437150714071b290927097407310))).map Grid.toRows)
private def box27658_13_gram74_run0 : Option (Grid 12) := box27658_13_gram74_run0Rows.map Grid.ofRows
private theorem box27658_13_gram74_run0_eq : (box27658_13_gram73_left.bind (run row27658Orientation.signs 17 0x95409174b193917397409053405153419540b384437150714071b290927097407310)) = box27658_13_gram74_run0 := by decide +kernel

private theorem box27658_13_gram74_run : box27658_13_gram73_left.bind (run row27658Orientation.signs 17 0x95409174b193917397409053405153419540b384437150714071b290927097407310) = box27658_13_gram74_run0 :=
  box27658_13_gram74_run0_eq

private def box27658_13_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram74_run0 0 0 1 7 (-107004443824068) false).map Grid.toRows)
private def box27658_13_gram74_left : Option (Grid 12) := box27658_13_gram74_leftRows.map Grid.ofRows
private theorem box27658_13_gram74_left_eq : splitChild? row27658Orientation.signs box27658_13_gram74_run0 0 0 1 7 (-107004443824068) false = box27658_13_gram74_left := by decide +kernel

private def box27658_13_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram74_run0 0 0 1 7 (-107004443824068) true).map Grid.toRows)
private def box27658_13_gram74_right : Option (Grid 12) := box27658_13_gram74_rightRows.map Grid.ofRows
private theorem box27658_13_gram74_right_eq : splitChild? row27658Orientation.signs box27658_13_gram74_run0 0 0 1 7 (-107004443824068) true = box27658_13_gram74_right := by decide +kernel

private def box27658_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram74_left.bind (run row27658Orientation.signs 32 0x659395636352954065bab6a56395b5939053b621954065bab296b6a5b593b193917390536532b281405153414031b62197409540b384b184b193917390536132b2818471547143718271527150714071327021707310))).map Grid.toRows)
private def box27658_13_gram75_run0 : Option (Grid 12) := box27658_13_gram75_run0Rows.map Grid.ofRows
private theorem box27658_13_gram75_run0_eq : (box27658_13_gram74_left.bind (run row27658Orientation.signs 32 0x659395636352954065bab6a56395b5939053b621954065bab296b6a5b593b193917390536532b281405153414031b62197409540b384b184b193917390536132b2818471547143718271527150714071327021707310)) = box27658_13_gram75_run0 := by decide +kernel

private def box27658_13_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram75_run0.bind (run row27658Orientation.signs 11 0x659395636352954065bab6a56395b5939053b6219540))).map Grid.toRows)
private def box27658_13_gram75_run32 : Option (Grid 12) := box27658_13_gram75_run32Rows.map Grid.ofRows
private theorem box27658_13_gram75_run32_eq : (box27658_13_gram75_run0.bind (run row27658Orientation.signs 11 0x659395636352954065bab6a56395b5939053b6219540)) = box27658_13_gram75_run32 := by decide +kernel

private theorem box27658_13_gram75_run : box27658_13_gram74_left.bind (run row27658Orientation.signs 43 0x659395636352954065bab6a56395b5939053b621954065bab296b6a5b593b193917390536532b281405153414031b62197409540b384b184b193917390536132b2818471547143718271527150714071327021707310) = box27658_13_gram75_run32 :=
  run_from_eq row27658Orientation.signs 32 11 0x659395636352954065bab6a56395b5939053b621954065bab296b6a5b593b193917390536532b281405153414031b62197409540b384b184b193917390536132b2818471547143718271527150714071327021707310 box27658_13_gram75_run0_eq (box27658_13_gram75_run32_eq)

def box27658_13_gram75 : Tree 12 := .close 43 0x659395636352954065bab6a56395b5939053b621954065bab296b6a5b593b193917390536532b281405153414031b62197409540b384b184b193917390536132b2818471547143718271527150714071327021707310
private theorem box27658_13_gram75_checked : box27658_13_gram75.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram74_left = true :=
  Tree.checkToFrom_close_eq box27658_13_gram75_run (by decide +kernel)

private def box27658_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram74_right.bind (run row27658Orientation.signs 32 0x965395626352653265bab6a56395b593b621954065bab296b6a5b593b1939173925390535341b621974095409140b384b184b19365326132b28184715471437182715271507140713270917021707310))).map Grid.toRows)
private def box27658_13_gram76_run0 : Option (Grid 12) := box27658_13_gram76_run0Rows.map Grid.ofRows
private theorem box27658_13_gram76_run0_eq : (box27658_13_gram74_right.bind (run row27658Orientation.signs 32 0x965395626352653265bab6a56395b593b621954065bab296b6a5b593b1939173925390535341b621974095409140b384b184b19365326132b28184715471437182715271507140713270917021707310)) = box27658_13_gram76_run0 := by decide +kernel

private def box27658_13_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram76_run0.bind (run row27658Orientation.signs 8 0x965395626352653265bab6a56395b593))).map Grid.toRows)
private def box27658_13_gram76_run32 : Option (Grid 12) := box27658_13_gram76_run32Rows.map Grid.ofRows
private theorem box27658_13_gram76_run32_eq : (box27658_13_gram76_run0.bind (run row27658Orientation.signs 8 0x965395626352653265bab6a56395b593)) = box27658_13_gram76_run32 := by decide +kernel

private theorem box27658_13_gram76_run : box27658_13_gram74_right.bind (run row27658Orientation.signs 40 0x965395626352653265bab6a56395b593b621954065bab296b6a5b593b1939173925390535341b621974095409140b384b184b19365326132b28184715471437182715271507140713270917021707310) = box27658_13_gram76_run32 :=
  run_from_eq row27658Orientation.signs 32 8 0x965395626352653265bab6a56395b593b621954065bab296b6a5b593b1939173925390535341b621974095409140b384b184b19365326132b28184715471437182715271507140713270917021707310 box27658_13_gram76_run0_eq (box27658_13_gram76_run32_eq)

def box27658_13_gram76 : Tree 12 := .close 40 0x965395626352653265bab6a56395b593b621954065bab296b6a5b593b1939173925390535341b621974095409140b384b184b19365326132b28184715471437182715271507140713270917021707310
private theorem box27658_13_gram76_checked : box27658_13_gram76.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram74_right = true :=
  Tree.checkToFrom_close_eq box27658_13_gram76_run (by decide +kernel)

def box27658_13_gram74 : Tree 12 := .split 17 0x95409174b193917397409053405153419540b384437150714071b290927097407310 1 7 (-107004443824068) box27658_13_gram75 box27658_13_gram76
private theorem box27658_13_gram74_checked : box27658_13_gram74.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram73_left = true :=
  Tree.checkToFrom_split_eq box27658_13_gram74_run box27658_13_gram74_left_eq box27658_13_gram74_right_eq box27658_13_gram75_checked box27658_13_gram76_checked

private def box27658_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram73_right.bind (run row27658Orientation.signs 32 0xb2a5b253b5a2b3a2a352b281a3b9b1a7a796a296b7a5b2a5a175a763a953a753a952a352a3b9a296b7909270a950974095409053a052a26565bab593b193b6219540b296b6a5b6959174b593b193917392539053b28197409540914065bab6a5b695b593b193b0836573527391735073905353414031974095402130b3849174827361738073507390537632653261324371507153414031b29043709270327097407310))).map Grid.toRows)
private def box27658_13_gram77_run0 : Option (Grid 12) := box27658_13_gram77_run0Rows.map Grid.ofRows
private theorem box27658_13_gram77_run0_eq : (box27658_13_gram73_right.bind (run row27658Orientation.signs 32 0xb2a5b253b5a2b3a2a352b281a3b9b1a7a796a296b7a5b2a5a175a763a953a753a952a352a3b9a296b7909270a950974095409053a052a26565bab593b193b6219540b296b6a5b6959174b593b193917392539053b28197409540914065bab6a5b695b593b193b0836573527391735073905353414031974095402130b3849174827361738073507390537632653261324371507153414031b29043709270327097407310)) = box27658_13_gram77_run0 := by decide +kernel

private def box27658_13_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram77_run0.bind (run row27658Orientation.signs 32 0xb2a5b253b5a2b3a2a352b281a3b9b1a7a796a296b7a5b2a5a175a763a953a753a952a352a3b9a296b7909270a950974095409053a052a26565bab593b193b6219540b296b6a5b6959174b593b193917392539053b28197409540914065bab6a5b695b593))).map Grid.toRows)
private def box27658_13_gram77_run32 : Option (Grid 12) := box27658_13_gram77_run32Rows.map Grid.ofRows
private theorem box27658_13_gram77_run32_eq : (box27658_13_gram77_run0.bind (run row27658Orientation.signs 32 0xb2a5b253b5a2b3a2a352b281a3b9b1a7a796a296b7a5b2a5a175a763a953a753a952a352a3b9a296b7909270a950974095409053a052a26565bab593b193b6219540b296b6a5b6959174b593b193917392539053b28197409540914065bab6a5b695b593)) = box27658_13_gram77_run32 := by decide +kernel

private def box27658_13_gram77_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram77_run32.bind (run row27658Orientation.signs 18 0xb2a5b253b5a2b3a2a352b281a3b9b1a7a796a296b7a5b2a5a175a763a953a753a952a352))).map Grid.toRows)
private def box27658_13_gram77_run64 : Option (Grid 12) := box27658_13_gram77_run64Rows.map Grid.ofRows
private theorem box27658_13_gram77_run64_eq : (box27658_13_gram77_run32.bind (run row27658Orientation.signs 18 0xb2a5b253b5a2b3a2a352b281a3b9b1a7a796a296b7a5b2a5a175a763a953a753a952a352)) = box27658_13_gram77_run64 := by decide +kernel

private theorem box27658_13_gram77_run : box27658_13_gram73_right.bind (run row27658Orientation.signs 82 0xb2a5b253b5a2b3a2a352b281a3b9b1a7a796a296b7a5b2a5a175a763a953a753a952a352a3b9a296b7909270a950974095409053a052a26565bab593b193b6219540b296b6a5b6959174b593b193917392539053b28197409540914065bab6a5b695b593b193b0836573527391735073905353414031974095402130b3849174827361738073507390537632653261324371507153414031b29043709270327097407310) = box27658_13_gram77_run64 :=
  run_from_eq row27658Orientation.signs 32 50 0xb2a5b253b5a2b3a2a352b281a3b9b1a7a796a296b7a5b2a5a175a763a953a753a952a352a3b9a296b7909270a950974095409053a052a26565bab593b193b6219540b296b6a5b6959174b593b193917392539053b28197409540914065bab6a5b695b593b193b0836573527391735073905353414031974095402130b3849174827361738073507390537632653261324371507153414031b29043709270327097407310 box27658_13_gram77_run0_eq (run_from_eq row27658Orientation.signs 32 18 0xb2a5b253b5a2b3a2a352b281a3b9b1a7a796a296b7a5b2a5a175a763a953a753a952a352a3b9a296b7909270a950974095409053a052a26565bab593b193b6219540b296b6a5b6959174b593b193917392539053b28197409540914065bab6a5b695b593 box27658_13_gram77_run32_eq (box27658_13_gram77_run64_eq))

def box27658_13_gram77 : Tree 12 := .close 82 0xb2a5b253b5a2b3a2a352b281a3b9b1a7a796a296b7a5b2a5a175a763a953a753a952a352a3b9a296b7909270a950974095409053a052a26565bab593b193b6219540b296b6a5b6959174b593b193917392539053b28197409540914065bab6a5b695b593b193b0836573527391735073905353414031974095402130b3849174827361738073507390537632653261324371507153414031b29043709270327097407310
private theorem box27658_13_gram77_checked : box27658_13_gram77.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram73_right = true :=
  Tree.checkToFrom_close_eq box27658_13_gram77_run (by decide +kernel)

def box27658_13_gram73 : Tree 12 := .split 14 0x9053954090539540b08350739053534140319540b384547143715071 0 7 (86893680194448) box27658_13_gram74 box27658_13_gram77
private theorem box27658_13_gram73_checked : box27658_13_gram73.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram69_right = true :=
  Tree.checkToFrom_split_eq box27658_13_gram73_run box27658_13_gram73_left_eq box27658_13_gram73_right_eq box27658_13_gram74_checked box27658_13_gram77_checked

def box27658_13_gram69 : Tree 12 := .split 4 0x2130437032707310 1 7 (-109739690435162) box27658_13_gram70 box27658_13_gram73
theorem box27658_13_gram69_checked : box27658_13_gram69.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram57_right = true :=
  Tree.checkToFrom_split_eq box27658_13_gram69_run box27658_13_gram69_left_eq box27658_13_gram69_right_eq box27658_13_gram70_checked box27658_13_gram73_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
