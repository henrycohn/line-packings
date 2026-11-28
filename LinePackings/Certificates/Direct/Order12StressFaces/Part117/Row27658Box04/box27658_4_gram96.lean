module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box04.Bounds

/-! # Gram checks for row 27658 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_4_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram70_right.bind (run row27658Orientation.signs 7 0x85412130b3975471327097307310))).map Grid.toRows)
private def box27658_4_gram96_run0 : Option (Grid 12) := box27658_4_gram96_run0Rows.map Grid.ofRows
private theorem box27658_4_gram96_run0_eq : (box27658_4_gram70_right.bind (run row27658Orientation.signs 7 0x85412130b3975471327097307310)) = box27658_4_gram96_run0 := by decide +kernel

private theorem box27658_4_gram96_run : box27658_4_gram70_right.bind (run row27658Orientation.signs 7 0x85412130b3975471327097307310) = box27658_4_gram96_run0 :=
  box27658_4_gram96_run0_eq

private def box27658_4_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram96_run0 0 0 0 7 (100036868628963) false).map Grid.toRows)
private def box27658_4_gram96_left : Option (Grid 12) := box27658_4_gram96_leftRows.map Grid.ofRows
private theorem box27658_4_gram96_left_eq : splitChild? row27658Orientation.signs box27658_4_gram96_run0 0 0 0 7 (100036868628963) false = box27658_4_gram96_left := by decide +kernel

private def box27658_4_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram96_run0 0 0 0 7 (100036868628963) true).map Grid.toRows)
private def box27658_4_gram96_right : Option (Grid 12) := box27658_4_gram96_rightRows.map Grid.ofRows
private theorem box27658_4_gram96_right_eq : splitChild? row27658Orientation.signs box27658_4_gram96_run0 0 0 0 7 (100036868628963) true = box27658_4_gram96_right := by decide +kernel

private def box27658_4_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram96_left.bind (run row27658Orientation.signs 32 0xb296b69061976097b28492319270427091709740b08440517632b28150717621b2909270b17032105087b084b0838073765361328271425150213270217097407310))).map Grid.toRows)
private def box27658_4_gram97_run0 : Option (Grid 12) := box27658_4_gram97_run0Rows.map Grid.ofRows
private theorem box27658_4_gram97_run0_eq : (box27658_4_gram96_left.bind (run row27658Orientation.signs 32 0xb296b69061976097b28492319270427091709740b08440517632b28150717621b2909270b17032105087b084b0838073765361328271425150213270217097407310)) = box27658_4_gram97_run0 := by decide +kernel

private def box27658_4_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram97_run0.bind (run row27658Orientation.signs 1 0xb296))).map Grid.toRows)
private def box27658_4_gram97_run32 : Option (Grid 12) := box27658_4_gram97_run32Rows.map Grid.ofRows
private theorem box27658_4_gram97_run32_eq : (box27658_4_gram97_run0.bind (run row27658Orientation.signs 1 0xb296)) = box27658_4_gram97_run32 := by decide +kernel

private theorem box27658_4_gram97_run : box27658_4_gram96_left.bind (run row27658Orientation.signs 33 0xb296b69061976097b28492319270427091709740b08440517632b28150717621b2909270b17032105087b084b0838073765361328271425150213270217097407310) = box27658_4_gram97_run32 :=
  run_from_eq row27658Orientation.signs 32 1 0xb296b69061976097b28492319270427091709740b08440517632b28150717621b2909270b17032105087b084b0838073765361328271425150213270217097407310 box27658_4_gram97_run0_eq (box27658_4_gram97_run32_eq)

private def box27658_4_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram97_run32 0 0 1 7 (-71521921273748) false).map Grid.toRows)
private def box27658_4_gram97_left : Option (Grid 12) := box27658_4_gram97_leftRows.map Grid.ofRows
private theorem box27658_4_gram97_left_eq : splitChild? row27658Orientation.signs box27658_4_gram97_run32 0 0 1 7 (-71521921273748) false = box27658_4_gram97_left := by decide +kernel

private def box27658_4_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram97_run32 0 0 1 7 (-71521921273748) true).map Grid.toRows)
private def box27658_4_gram97_right : Option (Grid 12) := box27658_4_gram97_rightRows.map Grid.ofRows
private theorem box27658_4_gram97_right_eq : splitChild? row27658Orientation.signs box27658_4_gram97_run32 0 0 1 7 (-71521921273748) true = box27658_4_gram97_right := by decide +kernel

private def box27658_4_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram97_left.bind (run row27658Orientation.signs 32 0x312032b821b8b397b387b796b296926576838163925395626352b1526152b6218621762165ba86b9b296b1526152b621b52165ba6197b296b18492536132b621532198709270b170917098409740b54095403210b296b284b0848073613254718271527142718071507140719231b621b17021707310))).map Grid.toRows)
private def box27658_4_gram98_run0 : Option (Grid 12) := box27658_4_gram98_run0Rows.map Grid.ofRows
private theorem box27658_4_gram98_run0_eq : (box27658_4_gram97_left.bind (run row27658Orientation.signs 32 0x312032b821b8b397b387b796b296926576838163925395626352b1526152b6218621762165ba86b9b296b1526152b621b52165ba6197b296b18492536132b621532198709270b170917098409740b54095403210b296b284b0848073613254718271527142718071507140719231b621b17021707310)) = box27658_4_gram98_run0 := by decide +kernel

private def box27658_4_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram98_run0.bind (run row27658Orientation.signs 27 0x312032b821b8b397b387b796b296926576838163925395626352b1526152b6218621762165ba86b9b296b1526152b621b52165ba6197))).map Grid.toRows)
private def box27658_4_gram98_run32 : Option (Grid 12) := box27658_4_gram98_run32Rows.map Grid.ofRows
private theorem box27658_4_gram98_run32_eq : (box27658_4_gram98_run0.bind (run row27658Orientation.signs 27 0x312032b821b8b397b387b796b296926576838163925395626352b1526152b6218621762165ba86b9b296b1526152b621b52165ba6197)) = box27658_4_gram98_run32 := by decide +kernel

private theorem box27658_4_gram98_run : box27658_4_gram97_left.bind (run row27658Orientation.signs 59 0x312032b821b8b397b387b796b296926576838163925395626352b1526152b6218621762165ba86b9b296b1526152b621b52165ba6197b296b18492536132b621532198709270b170917098409740b54095403210b296b284b0848073613254718271527142718071507140719231b621b17021707310) = box27658_4_gram98_run32 :=
  run_from_eq row27658Orientation.signs 32 27 0x312032b821b8b397b387b796b296926576838163925395626352b1526152b6218621762165ba86b9b296b1526152b621b52165ba6197b296b18492536132b621532198709270b170917098409740b54095403210b296b284b0848073613254718271527142718071507140719231b621b17021707310 box27658_4_gram98_run0_eq (box27658_4_gram98_run32_eq)

def box27658_4_gram98 : Tree 12 := .close 59 0x312032b821b8b397b387b796b296926576838163925395626352b1526152b6218621762165ba86b9b296b1526152b621b52165ba6197b296b18492536132b621532198709270b170917098409740b54095403210b296b284b0848073613254718271527142718071507140719231b621b17021707310
private theorem box27658_4_gram98_checked : box27658_4_gram98.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram97_left = true :=
  Tree.checkToFrom_close_eq box27658_4_gram98_run (by decide +kernel)

private def box27658_4_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram97_right.bind (run row27658Orientation.signs 22 0x32b8b397b387b796b29692838271b6217621b1709840b7403210b284b0848073813261328271327021707310))).map Grid.toRows)
private def box27658_4_gram99_run0 : Option (Grid 12) := box27658_4_gram99_run0Rows.map Grid.ofRows
private theorem box27658_4_gram99_run0_eq : (box27658_4_gram97_right.bind (run row27658Orientation.signs 22 0x32b8b397b387b796b29692838271b6217621b1709840b7403210b284b0848073813261328271327021707310)) = box27658_4_gram99_run0 := by decide +kernel

private theorem box27658_4_gram99_run : box27658_4_gram97_right.bind (run row27658Orientation.signs 22 0x32b8b397b387b796b29692838271b6217621b1709840b7403210b284b0848073813261328271327021707310) = box27658_4_gram99_run0 :=
  box27658_4_gram99_run0_eq

def box27658_4_gram99 : Tree 12 := .close 22 0x32b8b397b387b796b29692838271b6217621b1709840b7403210b284b0848073813261328271327021707310
private theorem box27658_4_gram99_checked : box27658_4_gram99.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram97_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram99_run (by decide +kernel)

def box27658_4_gram97 : Tree 12 := .split 33 0xb296b69061976097b28492319270427091709740b08440517632b28150717621b2909270b17032105087b084b0838073765361328271425150213270217097407310 1 7 (-71521921273748) box27658_4_gram98 box27658_4_gram99
private theorem box27658_4_gram97_checked : box27658_4_gram97.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram96_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram97_run box27658_4_gram97_left_eq box27658_4_gram97_right_eq box27658_4_gram98_checked box27658_4_gram99_checked

private def box27658_4_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram96_right.bind (run row27658Orientation.signs 14 0x61324251b29021702130b084b0838073765380719270327097407310))).map Grid.toRows)
private def box27658_4_gram100_run0 : Option (Grid 12) := box27658_4_gram100_run0Rows.map Grid.ofRows
private theorem box27658_4_gram100_run0_eq : (box27658_4_gram96_right.bind (run row27658Orientation.signs 14 0x61324251b29021702130b084b0838073765380719270327097407310)) = box27658_4_gram100_run0 := by decide +kernel

private theorem box27658_4_gram100_run : box27658_4_gram96_right.bind (run row27658Orientation.signs 14 0x61324251b29021702130b084b0838073765380719270327097407310) = box27658_4_gram100_run0 :=
  box27658_4_gram100_run0_eq

private def box27658_4_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram100_run0 0 0 1 7 (-71521921273748) false).map Grid.toRows)
private def box27658_4_gram100_left : Option (Grid 12) := box27658_4_gram100_leftRows.map Grid.ofRows
private theorem box27658_4_gram100_left_eq : splitChild? row27658Orientation.signs box27658_4_gram100_run0 0 0 1 7 (-71521921273748) false = box27658_4_gram100_left := by decide +kernel

private def box27658_4_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram100_run0 0 0 1 7 (-71521921273748) true).map Grid.toRows)
private def box27658_4_gram100_right : Option (Grid 12) := box27658_4_gram100_rightRows.map Grid.ofRows
private theorem box27658_4_gram100_right_eq : splitChild? row27658Orientation.signs box27658_4_gram100_run0 0 0 1 7 (-71521921273748) true = box27658_4_gram100_right := by decide +kernel

private def box27658_4_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram100_left.bind (run row27658Orientation.signs 21 0xb3844350b54095406197b0845074917380737632b2815471827152718071507140713270b17021707310))).map Grid.toRows)
private def box27658_4_gram101_run0 : Option (Grid 12) := box27658_4_gram101_run0Rows.map Grid.ofRows
private theorem box27658_4_gram101_run0_eq : (box27658_4_gram100_left.bind (run row27658Orientation.signs 21 0xb3844350b54095406197b0845074917380737632b2815471827152718071507140713270b17021707310)) = box27658_4_gram101_run0 := by decide +kernel

private theorem box27658_4_gram101_run : box27658_4_gram100_left.bind (run row27658Orientation.signs 21 0xb3844350b54095406197b0845074917380737632b2815471827152718071507140713270b17021707310) = box27658_4_gram101_run0 :=
  box27658_4_gram101_run0_eq

private def box27658_4_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram101_run0 0 0 0 7 (105903434964753) false).map Grid.toRows)
private def box27658_4_gram101_left : Option (Grid 12) := box27658_4_gram101_leftRows.map Grid.ofRows
private theorem box27658_4_gram101_left_eq : splitChild? row27658Orientation.signs box27658_4_gram101_run0 0 0 0 7 (105903434964753) false = box27658_4_gram101_left := by decide +kernel

private def box27658_4_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram101_run0 0 0 0 7 (105903434964753) true).map Grid.toRows)
private def box27658_4_gram101_right : Option (Grid 12) := box27658_4_gram101_rightRows.map Grid.ofRows
private theorem box27658_4_gram101_right_eq : splitChild? row27658Orientation.signs box27658_4_gram101_run0 0 0 0 7 (105903434964753) true = box27658_4_gram101_right := by decide +kernel

private def box27658_4_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram101_left.bind (run row27658Orientation.signs 32 0x6532532165ba32b8b397b587b387b796b29692538571b62153218270b17097409540b296b284b084b6738073925376328132613282715271507140715321427032702170b7407310))).map Grid.toRows)
private def box27658_4_gram102_run0 : Option (Grid 12) := box27658_4_gram102_run0Rows.map Grid.ofRows
private theorem box27658_4_gram102_run0_eq : (box27658_4_gram101_left.bind (run row27658Orientation.signs 32 0x6532532165ba32b8b397b587b387b796b29692538571b62153218270b17097409540b296b284b084b6738073925376328132613282715271507140715321427032702170b7407310)) = box27658_4_gram102_run0 := by decide +kernel

private def box27658_4_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram102_run0.bind (run row27658Orientation.signs 4 0x6532532165ba32b8))).map Grid.toRows)
private def box27658_4_gram102_run32 : Option (Grid 12) := box27658_4_gram102_run32Rows.map Grid.ofRows
private theorem box27658_4_gram102_run32_eq : (box27658_4_gram102_run0.bind (run row27658Orientation.signs 4 0x6532532165ba32b8)) = box27658_4_gram102_run32 := by decide +kernel

private theorem box27658_4_gram102_run : box27658_4_gram101_left.bind (run row27658Orientation.signs 36 0x6532532165ba32b8b397b587b387b796b29692538571b62153218270b17097409540b296b284b084b6738073925376328132613282715271507140715321427032702170b7407310) = box27658_4_gram102_run32 :=
  run_from_eq row27658Orientation.signs 32 4 0x6532532165ba32b8b397b587b387b796b29692538571b62153218270b17097409540b296b284b084b6738073925376328132613282715271507140715321427032702170b7407310 box27658_4_gram102_run0_eq (box27658_4_gram102_run32_eq)

def box27658_4_gram102 : Tree 12 := .close 36 0x6532532165ba32b8b397b587b387b796b29692538571b62153218270b17097409540b296b284b084b6738073925376328132613282715271507140715321427032702170b7407310
private theorem box27658_4_gram102_checked : box27658_4_gram102.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram101_left = true :=
  Tree.checkToFrom_close_eq box27658_4_gram102_run (by decide +kernel)

private def box27658_4_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram101_right.bind (run row27658Orientation.signs 32 0x63525261615065bab587b5a6b79665328571b6215321974065bab296b284b184b673607392539053607276328132613282715271427150714071532142703270b1702170b7407310))).map Grid.toRows)
private def box27658_4_gram103_run0 : Option (Grid 12) := box27658_4_gram103_run0Rows.map Grid.ofRows
private theorem box27658_4_gram103_run0_eq : (box27658_4_gram101_right.bind (run row27658Orientation.signs 32 0x63525261615065bab587b5a6b79665328571b6215321974065bab296b284b184b673607392539053607276328132613282715271427150714071532142703270b1702170b7407310)) = box27658_4_gram103_run0 := by decide +kernel

private def box27658_4_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram103_run0.bind (run row27658Orientation.signs 4 0x63525261615065ba))).map Grid.toRows)
private def box27658_4_gram103_run32 : Option (Grid 12) := box27658_4_gram103_run32Rows.map Grid.ofRows
private theorem box27658_4_gram103_run32_eq : (box27658_4_gram103_run0.bind (run row27658Orientation.signs 4 0x63525261615065ba)) = box27658_4_gram103_run32 := by decide +kernel

private theorem box27658_4_gram103_run : box27658_4_gram101_right.bind (run row27658Orientation.signs 36 0x63525261615065bab587b5a6b79665328571b6215321974065bab296b284b184b673607392539053607276328132613282715271427150714071532142703270b1702170b7407310) = box27658_4_gram103_run32 :=
  run_from_eq row27658Orientation.signs 32 4 0x63525261615065bab587b5a6b79665328571b6215321974065bab296b284b184b673607392539053607276328132613282715271427150714071532142703270b1702170b7407310 box27658_4_gram103_run0_eq (box27658_4_gram103_run32_eq)

def box27658_4_gram103 : Tree 12 := .close 36 0x63525261615065bab587b5a6b79665328571b6215321974065bab296b284b184b673607392539053607276328132613282715271427150714071532142703270b1702170b7407310
private theorem box27658_4_gram103_checked : box27658_4_gram103.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram101_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram103_run (by decide +kernel)

def box27658_4_gram101 : Tree 12 := .split 21 0xb3844350b54095406197b0845074917380737632b2815471827152718071507140713270b17021707310 0 7 (105903434964753) box27658_4_gram102 box27658_4_gram103
private theorem box27658_4_gram101_checked : box27658_4_gram101.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram100_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram101_run box27658_4_gram101_left_eq box27658_4_gram101_right_eq box27658_4_gram102_checked box27658_4_gram103_checked

private def box27658_4_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram100_right.bind (run row27658Orientation.signs 32 0x21b8b2969265b174819391b2b1828271b721b62165bab296b18492538132b621b54095406197b296b284b18491749253763282715071b690b2909270b1709840974095403210b084507480736073527142715071407176215321327021707310))).map Grid.toRows)
private def box27658_4_gram104_run0 : Option (Grid 12) := box27658_4_gram104_run0Rows.map Grid.ofRows
private theorem box27658_4_gram104_run0_eq : (box27658_4_gram100_right.bind (run row27658Orientation.signs 32 0x21b8b2969265b174819391b2b1828271b721b62165bab296b18492538132b621b54095406197b296b284b18491749253763282715071b690b2909270b1709840974095403210b084507480736073527142715071407176215321327021707310)) = box27658_4_gram104_run0 := by decide +kernel

private def box27658_4_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram104_run0.bind (run row27658Orientation.signs 16 0x21b8b2969265b174819391b2b1828271b721b62165bab296b18492538132b621))).map Grid.toRows)
private def box27658_4_gram104_run32 : Option (Grid 12) := box27658_4_gram104_run32Rows.map Grid.ofRows
private theorem box27658_4_gram104_run32_eq : (box27658_4_gram104_run0.bind (run row27658Orientation.signs 16 0x21b8b2969265b174819391b2b1828271b721b62165bab296b18492538132b621)) = box27658_4_gram104_run32 := by decide +kernel

private theorem box27658_4_gram104_run : box27658_4_gram100_right.bind (run row27658Orientation.signs 48 0x21b8b2969265b174819391b2b1828271b721b62165bab296b18492538132b621b54095406197b296b284b18491749253763282715071b690b2909270b1709840974095403210b084507480736073527142715071407176215321327021707310) = box27658_4_gram104_run32 :=
  run_from_eq row27658Orientation.signs 32 16 0x21b8b2969265b174819391b2b1828271b721b62165bab296b18492538132b621b54095406197b296b284b18491749253763282715071b690b2909270b1709840974095403210b084507480736073527142715071407176215321327021707310 box27658_4_gram104_run0_eq (box27658_4_gram104_run32_eq)

def box27658_4_gram104 : Tree 12 := .close 48 0x21b8b2969265b174819391b2b1828271b721b62165bab296b18492538132b621b54095406197b296b284b18491749253763282715071b690b2909270b1709840974095403210b084507480736073527142715071407176215321327021707310
private theorem box27658_4_gram104_checked : box27658_4_gram104.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram100_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram104_run (by decide +kernel)

def box27658_4_gram100 : Tree 12 := .split 14 0x61324251b29021702130b084b0838073765380719270327097407310 1 7 (-71521921273748) box27658_4_gram101 box27658_4_gram104
private theorem box27658_4_gram100_checked : box27658_4_gram100.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram96_right = true :=
  Tree.checkToFrom_split_eq box27658_4_gram100_run box27658_4_gram100_left_eq box27658_4_gram100_right_eq box27658_4_gram101_checked box27658_4_gram104_checked

def box27658_4_gram96 : Tree 12 := .split 7 0x85412130b3975471327097307310 0 7 (100036868628963) box27658_4_gram97 box27658_4_gram100
theorem box27658_4_gram96_checked : box27658_4_gram96.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram70_right = true :=
  Tree.checkToFrom_split_eq box27658_4_gram96_run box27658_4_gram96_left_eq box27658_4_gram96_right_eq box27658_4_gram97_checked box27658_4_gram100_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
