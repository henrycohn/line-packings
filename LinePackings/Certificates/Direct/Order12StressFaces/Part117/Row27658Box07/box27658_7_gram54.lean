module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box07.Bounds

/-! # Gram checks for row 27658 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27658_7_gram54_run : box27658_7_gram53_left.bind (run row27658Orientation.signs 0 0x0) = box27658_7_gram53_left :=
  run_from_zero row27658Orientation.signs 0 box27658_7_gram53_left

private def box27658_7_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram53_left 0 0 1 7 (-102345187875804) false).map Grid.toRows)
private def box27658_7_gram54_left : Option (Grid 12) := box27658_7_gram54_leftRows.map Grid.ofRows
private theorem box27658_7_gram54_left_eq : splitChild? row27658Orientation.signs box27658_7_gram53_left 0 0 1 7 (-102345187875804) false = box27658_7_gram54_left := by decide +kernel

private def box27658_7_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram53_left 0 0 1 7 (-102345187875804) true).map Grid.toRows)
private def box27658_7_gram54_right : Option (Grid 12) := box27658_7_gram54_rightRows.map Grid.ofRows
private theorem box27658_7_gram54_right_eq : splitChild? row27658Orientation.signs box27658_7_gram53_left 0 0 1 7 (-102345187875804) true = box27658_7_gram54_right := by decide +kernel

private def box27658_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram54_left.bind (run row27658Orientation.signs 4 0xb384435054718071))).map Grid.toRows)
private def box27658_7_gram55_run0 : Option (Grid 12) := box27658_7_gram55_run0Rows.map Grid.ofRows
private theorem box27658_7_gram55_run0_eq : (box27658_7_gram54_left.bind (run row27658Orientation.signs 4 0xb384435054718071)) = box27658_7_gram55_run0 := by decide +kernel

private theorem box27658_7_gram55_run : box27658_7_gram54_left.bind (run row27658Orientation.signs 4 0xb384435054718071) = box27658_7_gram55_run0 :=
  box27658_7_gram55_run0_eq

private def box27658_7_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram55_run0 0 0 0 7 (78672653416310) false).map Grid.toRows)
private def box27658_7_gram55_left : Option (Grid 12) := box27658_7_gram55_leftRows.map Grid.ofRows
private theorem box27658_7_gram55_left_eq : splitChild? row27658Orientation.signs box27658_7_gram55_run0 0 0 0 7 (78672653416310) false = box27658_7_gram55_left := by decide +kernel

private def box27658_7_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram55_run0 0 0 0 7 (78672653416310) true).map Grid.toRows)
private def box27658_7_gram55_right : Option (Grid 12) := box27658_7_gram55_rightRows.map Grid.ofRows
private theorem box27658_7_gram55_right_eq : splitChild? row27658Orientation.signs box27658_7_gram55_run0 0 0 0 7 (78672653416310) true = box27658_7_gram55_right := by decide +kernel

private def box27658_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram55_left.bind (run row27658Orientation.signs 12 0x4051321050712170974021305074b0838073407132707310))).map Grid.toRows)
private def box27658_7_gram56_run0 : Option (Grid 12) := box27658_7_gram56_run0Rows.map Grid.ofRows
private theorem box27658_7_gram56_run0_eq : (box27658_7_gram55_left.bind (run row27658Orientation.signs 12 0x4051321050712170974021305074b0838073407132707310)) = box27658_7_gram56_run0 := by decide +kernel

private theorem box27658_7_gram56_run : box27658_7_gram55_left.bind (run row27658Orientation.signs 12 0x4051321050712170974021305074b0838073407132707310) = box27658_7_gram56_run0 :=
  box27658_7_gram56_run0_eq

private def box27658_7_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram56_run0 0 0 1 7 (-108145086904591) false).map Grid.toRows)
private def box27658_7_gram56_left : Option (Grid 12) := box27658_7_gram56_leftRows.map Grid.ofRows
private theorem box27658_7_gram56_left_eq : splitChild? row27658Orientation.signs box27658_7_gram56_run0 0 0 1 7 (-108145086904591) false = box27658_7_gram56_left := by decide +kernel

private def box27658_7_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram56_run0 0 0 1 7 (-108145086904591) true).map Grid.toRows)
private def box27658_7_gram56_right : Option (Grid 12) := box27658_7_gram56_rightRows.map Grid.ofRows
private theorem box27658_7_gram56_right_eq : splitChild? row27658Orientation.signs box27658_7_gram56_run0 0 0 1 7 (-108145086904591) true = box27658_7_gram56_right := by decide +kernel

private def box27658_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram56_left.bind (run row27658Orientation.signs 32 0x65bab296b621b296b62192706197b2969174b5939053b621974095406197b281b384b1849174b1939053915253414370927097409540914090536132425140515341b2909270954061203210b384b08490738073607376328471547182715271807150715021437021707310))).map Grid.toRows)
private def box27658_7_gram57_run0 : Option (Grid 12) := box27658_7_gram57_run0Rows.map Grid.ofRows
private theorem box27658_7_gram57_run0_eq : (box27658_7_gram56_left.bind (run row27658Orientation.signs 32 0x65bab296b621b296b62192706197b2969174b5939053b621974095406197b281b384b1849174b1939053915253414370927097409540914090536132425140515341b2909270954061203210b384b08490738073607376328471547182715271807150715021437021707310)) = box27658_7_gram57_run0 := by decide +kernel

private def box27658_7_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram57_run0.bind (run row27658Orientation.signs 22 0x65bab296b621b296b62192706197b2969174b5939053b621974095406197b281b384b1849174b19390539152))).map Grid.toRows)
private def box27658_7_gram57_run32 : Option (Grid 12) := box27658_7_gram57_run32Rows.map Grid.ofRows
private theorem box27658_7_gram57_run32_eq : (box27658_7_gram57_run0.bind (run row27658Orientation.signs 22 0x65bab296b621b296b62192706197b2969174b5939053b621974095406197b281b384b1849174b19390539152)) = box27658_7_gram57_run32 := by decide +kernel

private theorem box27658_7_gram57_run : box27658_7_gram56_left.bind (run row27658Orientation.signs 54 0x65bab296b621b296b62192706197b2969174b5939053b621974095406197b281b384b1849174b1939053915253414370927097409540914090536132425140515341b2909270954061203210b384b08490738073607376328471547182715271807150715021437021707310) = box27658_7_gram57_run32 :=
  run_from_eq row27658Orientation.signs 32 22 0x65bab296b621b296b62192706197b2969174b5939053b621974095406197b281b384b1849174b1939053915253414370927097409540914090536132425140515341b2909270954061203210b384b08490738073607376328471547182715271807150715021437021707310 box27658_7_gram57_run0_eq (box27658_7_gram57_run32_eq)

private def box27658_7_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram57_run32 0 0 0 7 (72920048221957) false).map Grid.toRows)
private def box27658_7_gram57_left : Option (Grid 12) := box27658_7_gram57_leftRows.map Grid.ofRows
private theorem box27658_7_gram57_left_eq : splitChild? row27658Orientation.signs box27658_7_gram57_run32 0 0 0 7 (72920048221957) false = box27658_7_gram57_left := by decide +kernel

private def box27658_7_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram57_run32 0 0 0 7 (72920048221957) true).map Grid.toRows)
private def box27658_7_gram57_right : Option (Grid 12) := box27658_7_gram57_rightRows.map Grid.ofRows
private theorem box27658_7_gram57_right_eq : splitChild? row27658Orientation.signs box27658_7_gram57_run32 0 0 0 7 (72920048221957) true = box27658_7_gram57_right := by decide +kernel

private def box27658_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram57_left.bind (run row27658Orientation.signs 32 0x65bab5a6b6a5b584653285718541b6218470321065bab296b284b184b59381939873827391738073613252715341b6219870847043709270427032709170217097407310))).map Grid.toRows)
private def box27658_7_gram58_run0 : Option (Grid 12) := box27658_7_gram58_run0Rows.map Grid.ofRows
private theorem box27658_7_gram58_run0_eq : (box27658_7_gram57_left.bind (run row27658Orientation.signs 32 0x65bab5a6b6a5b584653285718541b6218470321065bab296b284b184b59381939873827391738073613252715341b6219870847043709270427032709170217097407310)) = box27658_7_gram58_run0 := by decide +kernel

private def box27658_7_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram58_run0.bind (run row27658Orientation.signs 2 0x65bab5a6))).map Grid.toRows)
private def box27658_7_gram58_run32 : Option (Grid 12) := box27658_7_gram58_run32Rows.map Grid.ofRows
private theorem box27658_7_gram58_run32_eq : (box27658_7_gram58_run0.bind (run row27658Orientation.signs 2 0x65bab5a6)) = box27658_7_gram58_run32 := by decide +kernel

private theorem box27658_7_gram58_run : box27658_7_gram57_left.bind (run row27658Orientation.signs 34 0x65bab5a6b6a5b584653285718541b6218470321065bab296b284b184b59381939873827391738073613252715341b6219870847043709270427032709170217097407310) = box27658_7_gram58_run32 :=
  run_from_eq row27658Orientation.signs 32 2 0x65bab5a6b6a5b584653285718541b6218470321065bab296b284b184b59381939873827391738073613252715341b6219870847043709270427032709170217097407310 box27658_7_gram58_run0_eq (box27658_7_gram58_run32_eq)

def box27658_7_gram58 : Tree 12 := .close 34 0x65bab5a6b6a5b584653285718541b6218470321065bab296b284b184b59381939873827391738073613252715341b6219870847043709270427032709170217097407310
private theorem box27658_7_gram58_checked : box27658_7_gram58.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram57_left = true :=
  Tree.checkToFrom_close_eq box27658_7_gram58_run (by decide +kernel)

private def box27658_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram57_right.bind (run row27658Orientation.signs 32 0x21b6b6a5b284b184b5938193b352b1526152653261324251b62198708470827098409740954065ba6397b296b6a5b2849174b5938273907380739253763265326132b28182715271807150715341b6214370927042703270217097407310))).map Grid.toRows)
private def box27658_7_gram59_run0 : Option (Grid 12) := box27658_7_gram59_run0Rows.map Grid.ofRows
private theorem box27658_7_gram59_run0_eq : (box27658_7_gram57_right.bind (run row27658Orientation.signs 32 0x21b6b6a5b284b184b5938193b352b1526152653261324251b62198708470827098409740954065ba6397b296b6a5b2849174b5938273907380739253763265326132b28182715271807150715341b6214370927042703270217097407310)) = box27658_7_gram59_run0 := by decide +kernel

private def box27658_7_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram59_run0.bind (run row27658Orientation.signs 15 0x21b6b6a5b284b184b5938193b352b1526152653261324251b62198708470))).map Grid.toRows)
private def box27658_7_gram59_run32 : Option (Grid 12) := box27658_7_gram59_run32Rows.map Grid.ofRows
private theorem box27658_7_gram59_run32_eq : (box27658_7_gram59_run0.bind (run row27658Orientation.signs 15 0x21b6b6a5b284b184b5938193b352b1526152653261324251b62198708470)) = box27658_7_gram59_run32 := by decide +kernel

private theorem box27658_7_gram59_run : box27658_7_gram57_right.bind (run row27658Orientation.signs 47 0x21b6b6a5b284b184b5938193b352b1526152653261324251b62198708470827098409740954065ba6397b296b6a5b2849174b5938273907380739253763265326132b28182715271807150715341b6214370927042703270217097407310) = box27658_7_gram59_run32 :=
  run_from_eq row27658Orientation.signs 32 15 0x21b6b6a5b284b184b5938193b352b1526152653261324251b62198708470827098409740954065ba6397b296b6a5b2849174b5938273907380739253763265326132b28182715271807150715341b6214370927042703270217097407310 box27658_7_gram59_run0_eq (box27658_7_gram59_run32_eq)

def box27658_7_gram59 : Tree 12 := .close 47 0x21b6b6a5b284b184b5938193b352b1526152653261324251b62198708470827098409740954065ba6397b296b6a5b2849174b5938273907380739253763265326132b28182715271807150715341b6214370927042703270217097407310
private theorem box27658_7_gram59_checked : box27658_7_gram59.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram57_right = true :=
  Tree.checkToFrom_close_eq box27658_7_gram59_run (by decide +kernel)

def box27658_7_gram57 : Tree 12 := .split 54 0x65bab296b621b296b62192706197b2969174b5939053b621974095406197b281b384b1849174b1939053915253414370927097409540914090536132425140515341b2909270954061203210b384b08490738073607376328471547182715271807150715021437021707310 0 7 (72920048221957) box27658_7_gram58 box27658_7_gram59
private theorem box27658_7_gram57_checked : box27658_7_gram57.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram56_left = true :=
  Tree.checkToFrom_split_eq box27658_7_gram57_run box27658_7_gram57_left_eq box27658_7_gram57_right_eq box27658_7_gram58_checked box27658_7_gram59_checked

private def box27658_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram56_right.bind (run row27658Orientation.signs 32 0x956395626352954065bab621b296b284b18481939253905391526132b281425140515341b690b2909870847092708270b1709170435098409740b54095406120b0848073607376328471547143715271507140715021327021707310))).map Grid.toRows)
private def box27658_7_gram60_run0 : Option (Grid 12) := box27658_7_gram60_run0Rows.map Grid.ofRows
private theorem box27658_7_gram60_run0_eq : (box27658_7_gram56_right.bind (run row27658Orientation.signs 32 0x956395626352954065bab621b296b284b18481939253905391526132b281425140515341b690b2909870847092708270b1709170435098409740b54095406120b0848073607376328471547143715271507140715021327021707310)) = box27658_7_gram60_run0 := by decide +kernel

private def box27658_7_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram60_run0.bind (run row27658Orientation.signs 14 0x956395626352954065bab621b296b284b18481939253905391526132))).map Grid.toRows)
private def box27658_7_gram60_run32 : Option (Grid 12) := box27658_7_gram60_run32Rows.map Grid.ofRows
private theorem box27658_7_gram60_run32_eq : (box27658_7_gram60_run0.bind (run row27658Orientation.signs 14 0x956395626352954065bab621b296b284b18481939253905391526132)) = box27658_7_gram60_run32 := by decide +kernel

private theorem box27658_7_gram60_run : box27658_7_gram56_right.bind (run row27658Orientation.signs 46 0x956395626352954065bab621b296b284b18481939253905391526132b281425140515341b690b2909870847092708270b1709170435098409740b54095406120b0848073607376328471547143715271507140715021327021707310) = box27658_7_gram60_run32 :=
  run_from_eq row27658Orientation.signs 32 14 0x956395626352954065bab621b296b284b18481939253905391526132b281425140515341b690b2909870847092708270b1709170435098409740b54095406120b0848073607376328471547143715271507140715021327021707310 box27658_7_gram60_run0_eq (box27658_7_gram60_run32_eq)

def box27658_7_gram60 : Tree 12 := .close 46 0x956395626352954065bab621b296b284b18481939253905391526132b281425140515341b690b2909870847092708270b1709170435098409740b54095406120b0848073607376328471547143715271507140715021327021707310
private theorem box27658_7_gram60_checked : box27658_7_gram60.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram56_right = true :=
  Tree.checkToFrom_close_eq box27658_7_gram60_run (by decide +kernel)

def box27658_7_gram56 : Tree 12 := .split 12 0x4051321050712170974021305074b0838073407132707310 1 7 (-108145086904591) box27658_7_gram57 box27658_7_gram60
private theorem box27658_7_gram56_checked : box27658_7_gram56.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram55_left = true :=
  Tree.checkToFrom_split_eq box27658_7_gram56_run box27658_7_gram56_left_eq box27658_7_gram56_right_eq box27658_7_gram57_checked box27658_7_gram60_checked

private def box27658_7_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram55_right.bind (run row27658Orientation.signs 5 0xb083b384807143707310))).map Grid.toRows)
private def box27658_7_gram61_run0 : Option (Grid 12) := box27658_7_gram61_run0Rows.map Grid.ofRows
private theorem box27658_7_gram61_run0_eq : (box27658_7_gram55_right.bind (run row27658Orientation.signs 5 0xb083b384807143707310)) = box27658_7_gram61_run0 := by decide +kernel

private theorem box27658_7_gram61_run : box27658_7_gram55_right.bind (run row27658Orientation.signs 5 0xb083b384807143707310) = box27658_7_gram61_run0 :=
  box27658_7_gram61_run0_eq

private def box27658_7_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram61_run0 0 0 1 7 (-108145086904591) false).map Grid.toRows)
private def box27658_7_gram61_left : Option (Grid 12) := box27658_7_gram61_leftRows.map Grid.ofRows
private theorem box27658_7_gram61_left_eq : splitChild? row27658Orientation.signs box27658_7_gram61_run0 0 0 1 7 (-108145086904591) false = box27658_7_gram61_left := by decide +kernel

private def box27658_7_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram61_run0 0 0 1 7 (-108145086904591) true).map Grid.toRows)
private def box27658_7_gram61_right : Option (Grid 12) := box27658_7_gram61_rightRows.map Grid.ofRows
private theorem box27658_7_gram61_right_eq : splitChild? row27658Orientation.signs box27658_7_gram61_run0 0 0 1 7 (-108145086904591) true = box27658_7_gram61_right := by decide +kernel

private def box27658_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram61_left.bind (run row27658Orientation.signs 26 0x65bab59390539540b1842174b19391539053427095409140b08442515341504140312130b3848073847154714371507132707310))).map Grid.toRows)
private def box27658_7_gram62_run0 : Option (Grid 12) := box27658_7_gram62_run0Rows.map Grid.ofRows
private theorem box27658_7_gram62_run0_eq : (box27658_7_gram61_left.bind (run row27658Orientation.signs 26 0x65bab59390539540b1842174b19391539053427095409140b08442515341504140312130b3848073847154714371507132707310)) = box27658_7_gram62_run0 := by decide +kernel

private theorem box27658_7_gram62_run : box27658_7_gram61_left.bind (run row27658Orientation.signs 26 0x65bab59390539540b1842174b19391539053427095409140b08442515341504140312130b3848073847154714371507132707310) = box27658_7_gram62_run0 :=
  box27658_7_gram62_run0_eq

private def box27658_7_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram62_run0 0 0 0 7 (84425258610663) false).map Grid.toRows)
private def box27658_7_gram62_left : Option (Grid 12) := box27658_7_gram62_leftRows.map Grid.ofRows
private theorem box27658_7_gram62_left_eq : splitChild? row27658Orientation.signs box27658_7_gram62_run0 0 0 0 7 (84425258610663) false = box27658_7_gram62_left := by decide +kernel

private def box27658_7_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram62_run0 0 0 0 7 (84425258610663) true).map Grid.toRows)
private def box27658_7_gram62_right : Option (Grid 12) := box27658_7_gram62_rightRows.map Grid.ofRows
private theorem box27658_7_gram62_right_eq : splitChild? row27658Orientation.signs box27658_7_gram62_run0 0 0 0 7 (84425258610663) true = box27658_7_gram62_right := by decide +kernel

private def box27658_7_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram62_left.bind (run row27658Orientation.signs 32 0xb1a2b182a152b13282b1b281a261b2a5a265a165b593b352b1526152954065bab296b6a5b5939253905365325341b621927097409540b296b6a5b38465326132b28143718271527150714071b29092703270217097407310))).map Grid.toRows)
private def box27658_7_gram63_run0 : Option (Grid 12) := box27658_7_gram63_run0Rows.map Grid.ofRows
private theorem box27658_7_gram63_run0_eq : (box27658_7_gram62_left.bind (run row27658Orientation.signs 32 0xb1a2b182a152b13282b1b281a261b2a5a265a165b593b352b1526152954065bab296b6a5b5939253905365325341b621927097409540b296b6a5b38465326132b28143718271527150714071b29092703270217097407310)) = box27658_7_gram63_run0 := by decide +kernel

private def box27658_7_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram63_run0.bind (run row27658Orientation.signs 12 0xb1a2b182a152b13282b1b281a261b2a5a265a165b593b352))).map Grid.toRows)
private def box27658_7_gram63_run32 : Option (Grid 12) := box27658_7_gram63_run32Rows.map Grid.ofRows
private theorem box27658_7_gram63_run32_eq : (box27658_7_gram63_run0.bind (run row27658Orientation.signs 12 0xb1a2b182a152b13282b1b281a261b2a5a265a165b593b352)) = box27658_7_gram63_run32 := by decide +kernel

private theorem box27658_7_gram63_run : box27658_7_gram62_left.bind (run row27658Orientation.signs 44 0xb1a2b182a152b13282b1b281a261b2a5a265a165b593b352b1526152954065bab296b6a5b5939253905365325341b621927097409540b296b6a5b38465326132b28143718271527150714071b29092703270217097407310) = box27658_7_gram63_run32 :=
  run_from_eq row27658Orientation.signs 32 12 0xb1a2b182a152b13282b1b281a261b2a5a265a165b593b352b1526152954065bab296b6a5b5939253905365325341b621927097409540b296b6a5b38465326132b28143718271527150714071b29092703270217097407310 box27658_7_gram63_run0_eq (box27658_7_gram63_run32_eq)

def box27658_7_gram63 : Tree 12 := .close 44 0xb1a2b182a152b13282b1b281a261b2a5a265a165b593b352b1526152954065bab296b6a5b5939253905365325341b621927097409540b296b6a5b38465326132b28143718271527150714071b29092703270217097407310
private theorem box27658_7_gram63_checked : box27658_7_gram63.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram62_left = true :=
  Tree.checkToFrom_close_eq box27658_7_gram63_run (by decide +kernel)

private def box27658_7_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram62_right.bind (run row27658Orientation.signs 17 0x52a6a253a3b9a9b6b6a5b593653253419540b3845273507390534371507132707310))).map Grid.toRows)
private def box27658_7_gram64_run0 : Option (Grid 12) := box27658_7_gram64_run0Rows.map Grid.ofRows
private theorem box27658_7_gram64_run0_eq : (box27658_7_gram62_right.bind (run row27658Orientation.signs 17 0x52a6a253a3b9a9b6b6a5b593653253419540b3845273507390534371507132707310)) = box27658_7_gram64_run0 := by decide +kernel

private theorem box27658_7_gram64_run : box27658_7_gram62_right.bind (run row27658Orientation.signs 17 0x52a6a253a3b9a9b6b6a5b593653253419540b3845273507390534371507132707310) = box27658_7_gram64_run0 :=
  box27658_7_gram64_run0_eq

def box27658_7_gram64 : Tree 12 := .close 17 0x52a6a253a3b9a9b6b6a5b593653253419540b3845273507390534371507132707310
private theorem box27658_7_gram64_checked : box27658_7_gram64.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram62_right = true :=
  Tree.checkToFrom_close_eq box27658_7_gram64_run (by decide +kernel)

def box27658_7_gram62 : Tree 12 := .split 26 0x65bab59390539540b1842174b19391539053427095409140b08442515341504140312130b3848073847154714371507132707310 0 7 (84425258610663) box27658_7_gram63 box27658_7_gram64
private theorem box27658_7_gram62_checked : box27658_7_gram62.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram61_left = true :=
  Tree.checkToFrom_split_eq box27658_7_gram62_run box27658_7_gram62_left_eq box27658_7_gram62_right_eq box27658_7_gram63_checked box27658_7_gram64_checked

private def box27658_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram61_right.bind (run row27658Orientation.signs 30 0xb184b19390539152b290927097409540914090534251405195409053527150715341217095402130b384b08450748073847154714371407132707310))).map Grid.toRows)
private def box27658_7_gram65_run0 : Option (Grid 12) := box27658_7_gram65_run0Rows.map Grid.ofRows
private theorem box27658_7_gram65_run0_eq : (box27658_7_gram61_right.bind (run row27658Orientation.signs 30 0xb184b19390539152b290927097409540914090534251405195409053527150715341217095402130b384b08450748073847154714371407132707310)) = box27658_7_gram65_run0 := by decide +kernel

private theorem box27658_7_gram65_run : box27658_7_gram61_right.bind (run row27658Orientation.signs 30 0xb184b19390539152b290927097409540914090534251405195409053527150715341217095402130b384b08450748073847154714371407132707310) = box27658_7_gram65_run0 :=
  box27658_7_gram65_run0_eq

private def box27658_7_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram65_run0 0 0 0 7 (84425258610663) false).map Grid.toRows)
private def box27658_7_gram65_left : Option (Grid 12) := box27658_7_gram65_leftRows.map Grid.ofRows
private theorem box27658_7_gram65_left_eq : splitChild? row27658Orientation.signs box27658_7_gram65_run0 0 0 0 7 (84425258610663) false = box27658_7_gram65_left := by decide +kernel

private def box27658_7_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram65_run0 0 0 0 7 (84425258610663) true).map Grid.toRows)
private def box27658_7_gram65_right : Option (Grid 12) := box27658_7_gram65_rightRows.map Grid.ofRows
private theorem box27658_7_gram65_right_eq : splitChild? row27658Orientation.signs box27658_7_gram65_run0 0 0 0 7 (84425258610663) true = box27658_7_gram65_right := by decide +kernel

private def box27658_7_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram65_left.bind (run row27658Orientation.signs 27 0x956292709740954065ba905340515341b621b5409540b296b284b0848273807392536132b28143718271527142715071327021707310))).map Grid.toRows)
private def box27658_7_gram66_run0 : Option (Grid 12) := box27658_7_gram66_run0Rows.map Grid.ofRows
private theorem box27658_7_gram66_run0_eq : (box27658_7_gram65_left.bind (run row27658Orientation.signs 27 0x956292709740954065ba905340515341b621b5409540b296b284b0848273807392536132b28143718271527142715071327021707310)) = box27658_7_gram66_run0 := by decide +kernel

private theorem box27658_7_gram66_run : box27658_7_gram65_left.bind (run row27658Orientation.signs 27 0x956292709740954065ba905340515341b621b5409540b296b284b0848273807392536132b28143718271527142715071327021707310) = box27658_7_gram66_run0 :=
  box27658_7_gram66_run0_eq

def box27658_7_gram66 : Tree 12 := .close 27 0x956292709740954065ba905340515341b621b5409540b296b284b0848273807392536132b28143718271527142715071327021707310
private theorem box27658_7_gram66_checked : box27658_7_gram66.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram65_left = true :=
  Tree.checkToFrom_close_eq box27658_7_gram66_run (by decide +kernel)

private def box27658_7_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram65_right.bind (run row27658Orientation.signs 32 0x3295926595636352954065bab59390535341b6219540b296b6a5b384b284b5939253905365326132b2814371827152715071425153414370927042703270217097407310))).map Grid.toRows)
private def box27658_7_gram67_run0 : Option (Grid 12) := box27658_7_gram67_run0Rows.map Grid.ofRows
private theorem box27658_7_gram67_run0_eq : (box27658_7_gram65_right.bind (run row27658Orientation.signs 32 0x3295926595636352954065bab59390535341b6219540b296b6a5b384b284b5939253905365326132b2814371827152715071425153414370927042703270217097407310)) = box27658_7_gram67_run0 := by decide +kernel

private def box27658_7_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram67_run0.bind (run row27658Orientation.signs 2 0x32959265))).map Grid.toRows)
private def box27658_7_gram67_run32 : Option (Grid 12) := box27658_7_gram67_run32Rows.map Grid.ofRows
private theorem box27658_7_gram67_run32_eq : (box27658_7_gram67_run0.bind (run row27658Orientation.signs 2 0x32959265)) = box27658_7_gram67_run32 := by decide +kernel

private theorem box27658_7_gram67_run : box27658_7_gram65_right.bind (run row27658Orientation.signs 34 0x3295926595636352954065bab59390535341b6219540b296b6a5b384b284b5939253905365326132b2814371827152715071425153414370927042703270217097407310) = box27658_7_gram67_run32 :=
  run_from_eq row27658Orientation.signs 32 2 0x3295926595636352954065bab59390535341b6219540b296b6a5b384b284b5939253905365326132b2814371827152715071425153414370927042703270217097407310 box27658_7_gram67_run0_eq (box27658_7_gram67_run32_eq)

def box27658_7_gram67 : Tree 12 := .close 34 0x3295926595636352954065bab59390535341b6219540b296b6a5b384b284b5939253905365326132b2814371827152715071425153414370927042703270217097407310
private theorem box27658_7_gram67_checked : box27658_7_gram67.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram65_right = true :=
  Tree.checkToFrom_close_eq box27658_7_gram67_run (by decide +kernel)

def box27658_7_gram65 : Tree 12 := .split 30 0xb184b19390539152b290927097409540914090534251405195409053527150715341217095402130b384b08450748073847154714371407132707310 0 7 (84425258610663) box27658_7_gram66 box27658_7_gram67
private theorem box27658_7_gram65_checked : box27658_7_gram65.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram61_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram65_run box27658_7_gram65_left_eq box27658_7_gram65_right_eq box27658_7_gram66_checked box27658_7_gram67_checked

def box27658_7_gram61 : Tree 12 := .split 5 0xb083b384807143707310 1 7 (-108145086904591) box27658_7_gram62 box27658_7_gram65
private theorem box27658_7_gram61_checked : box27658_7_gram61.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram55_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram61_run box27658_7_gram61_left_eq box27658_7_gram61_right_eq box27658_7_gram62_checked box27658_7_gram65_checked

def box27658_7_gram55 : Tree 12 := .split 4 0xb384435054718071 0 7 (78672653416310) box27658_7_gram56 box27658_7_gram61
private theorem box27658_7_gram55_checked : box27658_7_gram55.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram54_left = true :=
  Tree.checkToFrom_split_eq box27658_7_gram55_run box27658_7_gram55_left_eq box27658_7_gram55_right_eq box27658_7_gram56_checked box27658_7_gram61_checked

private def box27658_7_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram54_right.bind (run row27658Orientation.signs 9 0x213032104251213050745471407132707310))).map Grid.toRows)
private def box27658_7_gram68_run0 : Option (Grid 12) := box27658_7_gram68_run0Rows.map Grid.ofRows
private theorem box27658_7_gram68_run0_eq : (box27658_7_gram54_right.bind (run row27658Orientation.signs 9 0x213032104251213050745471407132707310)) = box27658_7_gram68_run0 := by decide +kernel

private theorem box27658_7_gram68_run : box27658_7_gram54_right.bind (run row27658Orientation.signs 9 0x213032104251213050745471407132707310) = box27658_7_gram68_run0 :=
  box27658_7_gram68_run0_eq

private def box27658_7_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram68_run0 0 0 0 7 (78672653416310) false).map Grid.toRows)
private def box27658_7_gram68_left : Option (Grid 12) := box27658_7_gram68_leftRows.map Grid.ofRows
private theorem box27658_7_gram68_left_eq : splitChild? row27658Orientation.signs box27658_7_gram68_run0 0 0 0 7 (78672653416310) false = box27658_7_gram68_left := by decide +kernel

private def box27658_7_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram68_run0 0 0 0 7 (78672653416310) true).map Grid.toRows)
private def box27658_7_gram68_right : Option (Grid 12) := box27658_7_gram68_rightRows.map Grid.ofRows
private theorem box27658_7_gram68_right_eq : splitChild? row27658Orientation.signs box27658_7_gram68_run0 0 0 0 7 (78672653416310) true = box27658_7_gram68_right := by decide +kernel

private def box27658_7_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram68_left.bind (run row27658Orientation.signs 32 0xb2a1b2818271a2612130321021b8b187b1a6b796b296b6a5769532959265a165659395638163925395626352615261325271b62186217621b521954021305310321065ba86b9b296b284b18481939253615261325271b6215021987084708270427098409740b540954021305310321065bab296b0a5b184b0848073a0524051b62150218470b170b540213073203210b296b284b184b084807392536132b2815271405195415021b690b2908470927082704270b17091702130732053103210b084b083807360528271507140713270217097407310))).map Grid.toRows)
private def box27658_7_gram69_run0 : Option (Grid 12) := box27658_7_gram69_run0Rows.map Grid.ofRows
private theorem box27658_7_gram69_run0_eq : (box27658_7_gram68_left.bind (run row27658Orientation.signs 32 0xb2a1b2818271a2612130321021b8b187b1a6b796b296b6a5769532959265a165659395638163925395626352615261325271b62186217621b521954021305310321065ba86b9b296b284b18481939253615261325271b6215021987084708270427098409740b540954021305310321065bab296b0a5b184b0848073a0524051b62150218470b170b540213073203210b296b284b184b084807392536132b2815271405195415021b690b2908470927082704270b17091702130732053103210b084b083807360528271507140713270217097407310)) = box27658_7_gram69_run0 := by decide +kernel

private def box27658_7_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram69_run0.bind (run row27658Orientation.signs 32 0xb2a1b2818271a2612130321021b8b187b1a6b796b296b6a5769532959265a165659395638163925395626352615261325271b62186217621b521954021305310321065ba86b9b296b284b18481939253615261325271b6215021987084708270427098409740b540954021305310321065bab296b0a5b184b0848073a0524051b62150218470b170b540213073203210b296b284b184))).map Grid.toRows)
private def box27658_7_gram69_run32 : Option (Grid 12) := box27658_7_gram69_run32Rows.map Grid.ofRows
private theorem box27658_7_gram69_run32_eq : (box27658_7_gram69_run0.bind (run row27658Orientation.signs 32 0xb2a1b2818271a2612130321021b8b187b1a6b796b296b6a5769532959265a165659395638163925395626352615261325271b62186217621b521954021305310321065ba86b9b296b284b18481939253615261325271b6215021987084708270427098409740b540954021305310321065bab296b0a5b184b0848073a0524051b62150218470b170b540213073203210b296b284b184)) = box27658_7_gram69_run32 := by decide +kernel

private def box27658_7_gram69_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram69_run32.bind (run row27658Orientation.signs 32 0xb2a1b2818271a2612130321021b8b187b1a6b796b296b6a5769532959265a165659395638163925395626352615261325271b62186217621b521954021305310321065ba86b9b296b284b18481939253615261325271))).map Grid.toRows)
private def box27658_7_gram69_run64 : Option (Grid 12) := box27658_7_gram69_run64Rows.map Grid.ofRows
private theorem box27658_7_gram69_run64_eq : (box27658_7_gram69_run32.bind (run row27658Orientation.signs 32 0xb2a1b2818271a2612130321021b8b187b1a6b796b296b6a5769532959265a165659395638163925395626352615261325271b62186217621b521954021305310321065ba86b9b296b284b18481939253615261325271)) = box27658_7_gram69_run64 := by decide +kernel

private def box27658_7_gram69_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram69_run64.bind (run row27658Orientation.signs 11 0xb2a1b2818271a2612130321021b8b187b1a6b796b296))).map Grid.toRows)
private def box27658_7_gram69_run96 : Option (Grid 12) := box27658_7_gram69_run96Rows.map Grid.ofRows
private theorem box27658_7_gram69_run96_eq : (box27658_7_gram69_run64.bind (run row27658Orientation.signs 11 0xb2a1b2818271a2612130321021b8b187b1a6b796b296)) = box27658_7_gram69_run96 := by decide +kernel

private theorem box27658_7_gram69_run : box27658_7_gram68_left.bind (run row27658Orientation.signs 107 0xb2a1b2818271a2612130321021b8b187b1a6b796b296b6a5769532959265a165659395638163925395626352615261325271b62186217621b521954021305310321065ba86b9b296b284b18481939253615261325271b6215021987084708270427098409740b540954021305310321065bab296b0a5b184b0848073a0524051b62150218470b170b540213073203210b296b284b184b084807392536132b2815271405195415021b690b2908470927082704270b17091702130732053103210b084b083807360528271507140713270217097407310) = box27658_7_gram69_run96 :=
  run_from_eq row27658Orientation.signs 32 75 0xb2a1b2818271a2612130321021b8b187b1a6b796b296b6a5769532959265a165659395638163925395626352615261325271b62186217621b521954021305310321065ba86b9b296b284b18481939253615261325271b6215021987084708270427098409740b540954021305310321065bab296b0a5b184b0848073a0524051b62150218470b170b540213073203210b296b284b184b084807392536132b2815271405195415021b690b2908470927082704270b17091702130732053103210b084b083807360528271507140713270217097407310 box27658_7_gram69_run0_eq (run_from_eq row27658Orientation.signs 32 43 0xb2a1b2818271a2612130321021b8b187b1a6b796b296b6a5769532959265a165659395638163925395626352615261325271b62186217621b521954021305310321065ba86b9b296b284b18481939253615261325271b6215021987084708270427098409740b540954021305310321065bab296b0a5b184b0848073a0524051b62150218470b170b540213073203210b296b284b184 box27658_7_gram69_run32_eq (run_from_eq row27658Orientation.signs 32 11 0xb2a1b2818271a2612130321021b8b187b1a6b796b296b6a5769532959265a165659395638163925395626352615261325271b62186217621b521954021305310321065ba86b9b296b284b18481939253615261325271 box27658_7_gram69_run64_eq (box27658_7_gram69_run96_eq)))

def box27658_7_gram69 : Tree 12 := .close 107 0xb2a1b2818271a2612130321021b8b187b1a6b796b296b6a5769532959265a165659395638163925395626352615261325271b62186217621b521954021305310321065ba86b9b296b284b18481939253615261325271b6215021987084708270427098409740b540954021305310321065bab296b0a5b184b0848073a0524051b62150218470b170b540213073203210b296b284b184b084807392536132b2815271405195415021b690b2908470927082704270b17091702130732053103210b084b083807360528271507140713270217097407310
private theorem box27658_7_gram69_checked : box27658_7_gram69.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram68_left = true :=
  Tree.checkToFrom_close_eq box27658_7_gram69_run (by decide +kernel)

private def box27658_7_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram68_right.bind (run row27658Orientation.signs 10 0xb2909270b170b084b08380738072827197407310))).map Grid.toRows)
private def box27658_7_gram70_run0 : Option (Grid 12) := box27658_7_gram70_run0Rows.map Grid.ofRows
private theorem box27658_7_gram70_run0_eq : (box27658_7_gram68_right.bind (run row27658Orientation.signs 10 0xb2909270b170b084b08380738072827197407310)) = box27658_7_gram70_run0 := by decide +kernel

private theorem box27658_7_gram70_run : box27658_7_gram68_right.bind (run row27658Orientation.signs 10 0xb2909270b170b084b08380738072827197407310) = box27658_7_gram70_run0 :=
  box27658_7_gram70_run0_eq

private def box27658_7_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram70_run0 0 0 1 7 (-96545288847017) false).map Grid.toRows)
private def box27658_7_gram70_left : Option (Grid 12) := box27658_7_gram70_leftRows.map Grid.ofRows
private theorem box27658_7_gram70_left_eq : splitChild? row27658Orientation.signs box27658_7_gram70_run0 0 0 1 7 (-96545288847017) false = box27658_7_gram70_left := by decide +kernel

private def box27658_7_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram70_run0 0 0 1 7 (-96545288847017) true).map Grid.toRows)
private def box27658_7_gram70_right : Option (Grid 12) := box27658_7_gram70_rightRows.map Grid.ofRows
private theorem box27658_7_gram70_right_eq : splitChild? row27658Orientation.signs box27658_7_gram70_run0 0 0 1 7 (-96545288847017) true = box27658_7_gram70_right := by decide +kernel

private def box27658_7_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram70_left.bind (run row27658Orientation.signs 32 0xb2a5a265b284b593659395639562b352635284718271954065bab2969265b621b54065ba6197b2969175b284b184b084917481939253905384718271b62198709270974095406197b2969175b1849174819392539053b15291529870927097409540b2849174905342709740b5409540b0849053653242514051534182704350954080737632b281847154714371827152718071507140713270b17021707310))).map Grid.toRows)
private def box27658_7_gram71_run0 : Option (Grid 12) := box27658_7_gram71_run0Rows.map Grid.ofRows
private theorem box27658_7_gram71_run0_eq : (box27658_7_gram70_left.bind (run row27658Orientation.signs 32 0xb2a5a265b284b593659395639562b352635284718271954065bab2969265b621b54065ba6197b2969175b284b184b084917481939253905384718271b62198709270974095406197b2969175b1849174819392539053b15291529870927097409540b2849174905342709740b5409540b0849053653242514051534182704350954080737632b281847154714371827152718071507140713270b17021707310)) = box27658_7_gram71_run0 := by decide +kernel

private def box27658_7_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram71_run0.bind (run row27658Orientation.signs 32 0xb2a5a265b284b593659395639562b352635284718271954065bab2969265b621b54065ba6197b2969175b284b184b084917481939253905384718271b62198709270974095406197b2969175b1849174819392539053b1529152987092709740))).map Grid.toRows)
private def box27658_7_gram71_run32 : Option (Grid 12) := box27658_7_gram71_run32Rows.map Grid.ofRows
private theorem box27658_7_gram71_run32_eq : (box27658_7_gram71_run0.bind (run row27658Orientation.signs 32 0xb2a5a265b284b593659395639562b352635284718271954065bab2969265b621b54065ba6197b2969175b284b184b084917481939253905384718271b62198709270974095406197b2969175b1849174819392539053b1529152987092709740)) = box27658_7_gram71_run32 := by decide +kernel

private def box27658_7_gram71_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram71_run32.bind (run row27658Orientation.signs 16 0xb2a5a265b284b593659395639562b352635284718271954065bab2969265b621))).map Grid.toRows)
private def box27658_7_gram71_run64 : Option (Grid 12) := box27658_7_gram71_run64Rows.map Grid.ofRows
private theorem box27658_7_gram71_run64_eq : (box27658_7_gram71_run32.bind (run row27658Orientation.signs 16 0xb2a5a265b284b593659395639562b352635284718271954065bab2969265b621)) = box27658_7_gram71_run64 := by decide +kernel

private theorem box27658_7_gram71_run : box27658_7_gram70_left.bind (run row27658Orientation.signs 80 0xb2a5a265b284b593659395639562b352635284718271954065bab2969265b621b54065ba6197b2969175b284b184b084917481939253905384718271b62198709270974095406197b2969175b1849174819392539053b15291529870927097409540b2849174905342709740b5409540b0849053653242514051534182704350954080737632b281847154714371827152718071507140713270b17021707310) = box27658_7_gram71_run64 :=
  run_from_eq row27658Orientation.signs 32 48 0xb2a5a265b284b593659395639562b352635284718271954065bab2969265b621b54065ba6197b2969175b284b184b084917481939253905384718271b62198709270974095406197b2969175b1849174819392539053b15291529870927097409540b2849174905342709740b5409540b0849053653242514051534182704350954080737632b281847154714371827152718071507140713270b17021707310 box27658_7_gram71_run0_eq (run_from_eq row27658Orientation.signs 32 16 0xb2a5a265b284b593659395639562b352635284718271954065bab2969265b621b54065ba6197b2969175b284b184b084917481939253905384718271b62198709270974095406197b2969175b1849174819392539053b1529152987092709740 box27658_7_gram71_run32_eq (box27658_7_gram71_run64_eq))

def box27658_7_gram71 : Tree 12 := .close 80 0xb2a5a265b284b593659395639562b352635284718271954065bab2969265b621b54065ba6197b2969175b284b184b084917481939253905384718271b62198709270974095406197b2969175b1849174819392539053b15291529870927097409540b2849174905342709740b5409540b0849053653242514051534182704350954080737632b281847154714371827152718071507140713270b17021707310
private theorem box27658_7_gram71_checked : box27658_7_gram71.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram70_left = true :=
  Tree.checkToFrom_close_eq box27658_7_gram71_run (by decide +kernel)

private def box27658_7_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram70_right.bind (run row27658Orientation.signs 32 0xb2a5a2656593956395626352954065ba9053b621b5409540b296b284b184b0849253613240515321b6908270b170954061203210b084807360737632b2818471547182715271427180715071327021707310))).map Grid.toRows)
private def box27658_7_gram72_run0 : Option (Grid 12) := box27658_7_gram72_run0Rows.map Grid.ofRows
private theorem box27658_7_gram72_run0_eq : (box27658_7_gram70_right.bind (run row27658Orientation.signs 32 0xb2a5a2656593956395626352954065ba9053b621b5409540b296b284b184b0849253613240515321b6908270b170954061203210b084807360737632b2818471547182715271427180715071327021707310)) = box27658_7_gram72_run0 := by decide +kernel

private def box27658_7_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram72_run0.bind (run row27658Orientation.signs 9 0xb2a5a2656593956395626352954065ba9053))).map Grid.toRows)
private def box27658_7_gram72_run32 : Option (Grid 12) := box27658_7_gram72_run32Rows.map Grid.ofRows
private theorem box27658_7_gram72_run32_eq : (box27658_7_gram72_run0.bind (run row27658Orientation.signs 9 0xb2a5a2656593956395626352954065ba9053)) = box27658_7_gram72_run32 := by decide +kernel

private theorem box27658_7_gram72_run : box27658_7_gram70_right.bind (run row27658Orientation.signs 41 0xb2a5a2656593956395626352954065ba9053b621b5409540b296b284b184b0849253613240515321b6908270b170954061203210b084807360737632b2818471547182715271427180715071327021707310) = box27658_7_gram72_run32 :=
  run_from_eq row27658Orientation.signs 32 9 0xb2a5a2656593956395626352954065ba9053b621b5409540b296b284b184b0849253613240515321b6908270b170954061203210b084807360737632b2818471547182715271427180715071327021707310 box27658_7_gram72_run0_eq (box27658_7_gram72_run32_eq)

def box27658_7_gram72 : Tree 12 := .close 41 0xb2a5a2656593956395626352954065ba9053b621b5409540b296b284b184b0849253613240515321b6908270b170954061203210b084807360737632b2818471547182715271427180715071327021707310
private theorem box27658_7_gram72_checked : box27658_7_gram72.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram70_right = true :=
  Tree.checkToFrom_close_eq box27658_7_gram72_run (by decide +kernel)

def box27658_7_gram70 : Tree 12 := .split 10 0xb2909270b170b084b08380738072827197407310 1 7 (-96545288847017) box27658_7_gram71 box27658_7_gram72
private theorem box27658_7_gram70_checked : box27658_7_gram70.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram68_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram70_run box27658_7_gram70_left_eq box27658_7_gram70_right_eq box27658_7_gram71_checked box27658_7_gram72_checked

def box27658_7_gram68 : Tree 12 := .split 9 0x213032104251213050745471407132707310 0 7 (78672653416310) box27658_7_gram69 box27658_7_gram70
private theorem box27658_7_gram68_checked : box27658_7_gram68.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram54_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram68_run box27658_7_gram68_left_eq box27658_7_gram68_right_eq box27658_7_gram69_checked box27658_7_gram70_checked

def box27658_7_gram54 : Tree 12 := .split 0 0x0 1 7 (-102345187875804) box27658_7_gram55 box27658_7_gram68
theorem box27658_7_gram54_checked : box27658_7_gram54.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram53_left = true :=
  Tree.checkToFrom_split_eq box27658_7_gram54_run box27658_7_gram54_left_eq box27658_7_gram54_right_eq box27658_7_gram55_checked box27658_7_gram68_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
