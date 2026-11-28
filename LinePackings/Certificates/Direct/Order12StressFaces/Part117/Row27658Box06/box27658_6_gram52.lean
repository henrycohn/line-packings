module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.Bounds

/-! # Gram checks for row 27658 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27658_6_gram52_run : box27658_6_gram51_left.bind (run row27658Orientation.signs 0 0x0) = box27658_6_gram51_left :=
  run_from_zero row27658Orientation.signs 0 box27658_6_gram51_left

private def box27658_6_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram51_left 0 0 1 7 (-101574657136445) false).map Grid.toRows)
private def box27658_6_gram52_left : Option (Grid 12) := box27658_6_gram52_leftRows.map Grid.ofRows
private theorem box27658_6_gram52_left_eq : splitChild? row27658Orientation.signs box27658_6_gram51_left 0 0 1 7 (-101574657136445) false = box27658_6_gram52_left := by decide +kernel

private def box27658_6_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram51_left 0 0 1 7 (-101574657136445) true).map Grid.toRows)
private def box27658_6_gram52_right : Option (Grid 12) := box27658_6_gram52_rightRows.map Grid.ofRows
private theorem box27658_6_gram52_right_eq : splitChild? row27658Orientation.signs box27658_6_gram51_left 0 0 1 7 (-101574657136445) true = box27658_6_gram52_right := by decide +kernel

private def box27658_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram52_left.bind (run row27658Orientation.signs 2 0x54718071))).map Grid.toRows)
private def box27658_6_gram53_run0 : Option (Grid 12) := box27658_6_gram53_run0Rows.map Grid.ofRows
private theorem box27658_6_gram53_run0_eq : (box27658_6_gram52_left.bind (run row27658Orientation.signs 2 0x54718071)) = box27658_6_gram53_run0 := by decide +kernel

private theorem box27658_6_gram53_run : box27658_6_gram52_left.bind (run row27658Orientation.signs 2 0x54718071) = box27658_6_gram53_run0 :=
  box27658_6_gram53_run0_eq

private def box27658_6_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram53_run0 0 0 0 7 (78190246005256) false).map Grid.toRows)
private def box27658_6_gram53_left : Option (Grid 12) := box27658_6_gram53_leftRows.map Grid.ofRows
private theorem box27658_6_gram53_left_eq : splitChild? row27658Orientation.signs box27658_6_gram53_run0 0 0 0 7 (78190246005256) false = box27658_6_gram53_left := by decide +kernel

private def box27658_6_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram53_run0 0 0 0 7 (78190246005256) true).map Grid.toRows)
private def box27658_6_gram53_right : Option (Grid 12) := box27658_6_gram53_rightRows.map Grid.ofRows
private theorem box27658_6_gram53_right_eq : splitChild? row27658Orientation.signs box27658_6_gram53_run0 0 0 0 7 (78190246005256) true = box27658_6_gram53_right := by decide +kernel

private def box27658_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram53_left.bind (run row27658Orientation.signs 19 0x9740612060737632405132105071b29021702130b0845074b083807340719270327097407310))).map Grid.toRows)
private def box27658_6_gram54_run0 : Option (Grid 12) := box27658_6_gram54_run0Rows.map Grid.ofRows
private theorem box27658_6_gram54_run0_eq : (box27658_6_gram53_left.bind (run row27658Orientation.signs 19 0x9740612060737632405132105071b29021702130b0845074b083807340719270327097407310)) = box27658_6_gram54_run0 := by decide +kernel

private theorem box27658_6_gram54_run : box27658_6_gram53_left.bind (run row27658Orientation.signs 19 0x9740612060737632405132105071b29021702130b0845074b083807340719270327097407310) = box27658_6_gram54_run0 :=
  box27658_6_gram54_run0_eq

private def box27658_6_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram54_run0 0 0 1 7 (-107396839211478) false).map Grid.toRows)
private def box27658_6_gram54_left : Option (Grid 12) := box27658_6_gram54_leftRows.map Grid.ofRows
private theorem box27658_6_gram54_left_eq : splitChild? row27658Orientation.signs box27658_6_gram54_run0 0 0 1 7 (-107396839211478) false = box27658_6_gram54_left := by decide +kernel

private def box27658_6_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram54_run0 0 0 1 7 (-107396839211478) true).map Grid.toRows)
private def box27658_6_gram54_right : Option (Grid 12) := box27658_6_gram54_rightRows.map Grid.ofRows
private theorem box27658_6_gram54_right_eq : splitChild? row27658Orientation.signs box27658_6_gram54_run0 0 0 1 7 (-107396839211478) true = box27658_6_gram54_right := by decide +kernel

private def box27658_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram54_left.bind (run row27658Orientation.signs 32 0x32959265956395626352927065ba9053b621b54095406197b296b284b184b0849174819390536532b2815341b621987084704370927042709840974095409140b296b184b1939053915276326132b281425140515341847092708270b170b74095403210b384b084917490738073547182715271807150715021437021707310))).map Grid.toRows)
private def box27658_6_gram55_run0 : Option (Grid 12) := box27658_6_gram55_run0Rows.map Grid.ofRows
private theorem box27658_6_gram55_run0_eq : (box27658_6_gram54_left.bind (run row27658Orientation.signs 32 0x32959265956395626352927065ba9053b621b54095406197b296b284b184b0849174819390536532b2815341b621987084704370927042709840974095409140b296b184b1939053915276326132b281425140515341847092708270b170b74095403210b384b084917490738073547182715271807150715021437021707310)) = box27658_6_gram55_run0 := by decide +kernel

private def box27658_6_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram55_run0.bind (run row27658Orientation.signs 32 0x32959265956395626352927065ba9053b621b54095406197b296b284b184b0849174819390536532b2815341b621987084704370927042709840974095409140))).map Grid.toRows)
private def box27658_6_gram55_run32 : Option (Grid 12) := box27658_6_gram55_run32Rows.map Grid.ofRows
private theorem box27658_6_gram55_run32_eq : (box27658_6_gram55_run0.bind (run row27658Orientation.signs 32 0x32959265956395626352927065ba9053b621b54095406197b296b284b184b0849174819390536532b2815341b621987084704370927042709840974095409140)) = box27658_6_gram55_run32 := by decide +kernel

private theorem box27658_6_gram55_run : box27658_6_gram54_left.bind (run row27658Orientation.signs 64 0x32959265956395626352927065ba9053b621b54095406197b296b284b184b0849174819390536532b2815341b621987084704370927042709840974095409140b296b184b1939053915276326132b281425140515341847092708270b170b74095403210b384b084917490738073547182715271807150715021437021707310) = box27658_6_gram55_run32 :=
  run_from_eq row27658Orientation.signs 32 32 0x32959265956395626352927065ba9053b621b54095406197b296b284b184b0849174819390536532b2815341b621987084704370927042709840974095409140b296b184b1939053915276326132b281425140515341847092708270b170b74095403210b384b084917490738073547182715271807150715021437021707310 box27658_6_gram55_run0_eq (box27658_6_gram55_run32_eq)

def box27658_6_gram55 : Tree 12 := .close 64 0x32959265956395626352927065ba9053b621b54095406197b296b284b184b0849174819390536532b2815341b621987084704370927042709840974095409140b296b184b1939053915276326132b281425140515341847092708270b170b74095403210b384b084917490738073547182715271807150715021437021707310
private theorem box27658_6_gram55_checked : box27658_6_gram55.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram54_left = true :=
  Tree.checkToFrom_close_eq box27658_6_gram55_run (by decide +kernel)

private def box27658_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram54_right.bind (run row27658Orientation.signs 32 0x71525261615065ba6097b5a6b6a5609490536452b62164704270b540954065bab296b0a5b284b184b0848193925390539152763265326132b281425140515341b690987084708270b170917043509840b540954032106097b0848073a05276328471547143718271527150715021327021707310))).map Grid.toRows)
private def box27658_6_gram56_run0 : Option (Grid 12) := box27658_6_gram56_run0Rows.map Grid.ofRows
private theorem box27658_6_gram56_run0_eq : (box27658_6_gram54_right.bind (run row27658Orientation.signs 32 0x71525261615065ba6097b5a6b6a5609490536452b62164704270b540954065bab296b0a5b284b184b0848193925390539152763265326132b281425140515341b690987084708270b170917043509840b540954032106097b0848073a05276328471547143718271527150715021327021707310)) = box27658_6_gram56_run0 := by decide +kernel

private def box27658_6_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram56_run0.bind (run row27658Orientation.signs 26 0x71525261615065ba6097b5a6b6a5609490536452b62164704270b540954065bab296b0a5b284b184b08481939253905391527632))).map Grid.toRows)
private def box27658_6_gram56_run32 : Option (Grid 12) := box27658_6_gram56_run32Rows.map Grid.ofRows
private theorem box27658_6_gram56_run32_eq : (box27658_6_gram56_run0.bind (run row27658Orientation.signs 26 0x71525261615065ba6097b5a6b6a5609490536452b62164704270b540954065bab296b0a5b284b184b08481939253905391527632)) = box27658_6_gram56_run32 := by decide +kernel

private theorem box27658_6_gram56_run : box27658_6_gram54_right.bind (run row27658Orientation.signs 58 0x71525261615065ba6097b5a6b6a5609490536452b62164704270b540954065bab296b0a5b284b184b0848193925390539152763265326132b281425140515341b690987084708270b170917043509840b540954032106097b0848073a05276328471547143718271527150715021327021707310) = box27658_6_gram56_run32 :=
  run_from_eq row27658Orientation.signs 32 26 0x71525261615065ba6097b5a6b6a5609490536452b62164704270b540954065bab296b0a5b284b184b0848193925390539152763265326132b281425140515341b690987084708270b170917043509840b540954032106097b0848073a05276328471547143718271527150715021327021707310 box27658_6_gram56_run0_eq (box27658_6_gram56_run32_eq)

def box27658_6_gram56 : Tree 12 := .close 58 0x71525261615065ba6097b5a6b6a5609490536452b62164704270b540954065bab296b0a5b284b184b0848193925390539152763265326132b281425140515341b690987084708270b170917043509840b540954032106097b0848073a05276328471547143718271527150715021327021707310
private theorem box27658_6_gram56_checked : box27658_6_gram56.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram54_right = true :=
  Tree.checkToFrom_close_eq box27658_6_gram56_run (by decide +kernel)

def box27658_6_gram54 : Tree 12 := .split 19 0x9740612060737632405132105071b29021702130b0845074b083807340719270327097407310 1 7 (-107396839211478) box27658_6_gram55 box27658_6_gram56
private theorem box27658_6_gram54_checked : box27658_6_gram54.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram53_left = true :=
  Tree.checkToFrom_split_eq box27658_6_gram54_run box27658_6_gram54_left_eq box27658_6_gram54_right_eq box27658_6_gram55_checked box27658_6_gram56_checked

private def box27658_6_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram53_right.bind (run row27658Orientation.signs 4 0xb384807143707310))).map Grid.toRows)
private def box27658_6_gram57_run0 : Option (Grid 12) := box27658_6_gram57_run0Rows.map Grid.ofRows
private theorem box27658_6_gram57_run0_eq : (box27658_6_gram53_right.bind (run row27658Orientation.signs 4 0xb384807143707310)) = box27658_6_gram57_run0 := by decide +kernel

private theorem box27658_6_gram57_run : box27658_6_gram53_right.bind (run row27658Orientation.signs 4 0xb384807143707310) = box27658_6_gram57_run0 :=
  box27658_6_gram57_run0_eq

private def box27658_6_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram57_run0 0 0 1 7 (-107396839211478) false).map Grid.toRows)
private def box27658_6_gram57_left : Option (Grid 12) := box27658_6_gram57_leftRows.map Grid.ofRows
private theorem box27658_6_gram57_left_eq : splitChild? row27658Orientation.signs box27658_6_gram57_run0 0 0 1 7 (-107396839211478) false = box27658_6_gram57_left := by decide +kernel

private def box27658_6_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram57_run0 0 0 1 7 (-107396839211478) true).map Grid.toRows)
private def box27658_6_gram57_right : Option (Grid 12) := box27658_6_gram57_rightRows.map Grid.ofRows
private theorem box27658_6_gram57_right_eq : splitChild? row27658Orientation.signs box27658_6_gram57_run0 0 0 1 7 (-107396839211478) true = box27658_6_gram57_right := by decide +kernel

private def box27658_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram57_left.bind (run row27658Orientation.signs 28 0x65bab593954090539540b193915390539540917453415041403197402130b384b184b0836172763284715471437180715071407132707310))).map Grid.toRows)
private def box27658_6_gram58_run0 : Option (Grid 12) := box27658_6_gram58_run0Rows.map Grid.ofRows
private theorem box27658_6_gram58_run0_eq : (box27658_6_gram57_left.bind (run row27658Orientation.signs 28 0x65bab593954090539540b193915390539540917453415041403197402130b384b184b0836172763284715471437180715071407132707310)) = box27658_6_gram58_run0 := by decide +kernel

private theorem box27658_6_gram58_run : box27658_6_gram57_left.bind (run row27658Orientation.signs 28 0x65bab593954090539540b193915390539540917453415041403197402130b384b184b0836172763284715471437180715071407132707310) = box27658_6_gram58_run0 :=
  box27658_6_gram58_run0_eq

private def box27658_6_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram58_run0 0 0 0 7 (84002859797184) false).map Grid.toRows)
private def box27658_6_gram58_left : Option (Grid 12) := box27658_6_gram58_leftRows.map Grid.ofRows
private theorem box27658_6_gram58_left_eq : splitChild? row27658Orientation.signs box27658_6_gram58_run0 0 0 0 7 (84002859797184) false = box27658_6_gram58_left := by decide +kernel

private def box27658_6_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram58_run0 0 0 0 7 (84002859797184) true).map Grid.toRows)
private def box27658_6_gram58_right : Option (Grid 12) := box27658_6_gram58_rightRows.map Grid.ofRows
private theorem box27658_6_gram58_right_eq : splitChild? row27658Orientation.signs box27658_6_gram58_run0 0 0 0 7 (84002859797184) true = box27658_6_gram58_right := by decide +kernel

private def box27658_6_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram58_left.bind (run row27658Orientation.signs 32 0x52baa296b2a5b284b5939253a95284709270427097409540a29692539053b281425140515341b29092708270a9509540b0838073a05243718271527150714071327021707310))).map Grid.toRows)
private def box27658_6_gram59_run0 : Option (Grid 12) := box27658_6_gram59_run0Rows.map Grid.ofRows
private theorem box27658_6_gram59_run0_eq : (box27658_6_gram58_left.bind (run row27658Orientation.signs 32 0x52baa296b2a5b284b5939253a95284709270427097409540a29692539053b281425140515341b29092708270a9509540b0838073a05243718271527150714071327021707310)) = box27658_6_gram59_run0 := by decide +kernel

private def box27658_6_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram59_run0.bind (run row27658Orientation.signs 3 0x52baa296b2a5))).map Grid.toRows)
private def box27658_6_gram59_run32 : Option (Grid 12) := box27658_6_gram59_run32Rows.map Grid.ofRows
private theorem box27658_6_gram59_run32_eq : (box27658_6_gram59_run0.bind (run row27658Orientation.signs 3 0x52baa296b2a5)) = box27658_6_gram59_run32 := by decide +kernel

private theorem box27658_6_gram59_run : box27658_6_gram58_left.bind (run row27658Orientation.signs 35 0x52baa296b2a5b284b5939253a95284709270427097409540a29692539053b281425140515341b29092708270a9509540b0838073a05243718271527150714071327021707310) = box27658_6_gram59_run32 :=
  run_from_eq row27658Orientation.signs 32 3 0x52baa296b2a5b284b5939253a95284709270427097409540a29692539053b281425140515341b29092708270a9509540b0838073a05243718271527150714071327021707310 box27658_6_gram59_run0_eq (box27658_6_gram59_run32_eq)

def box27658_6_gram59 : Tree 12 := .close 35 0x52baa296b2a5b284b5939253a95284709270427097409540a29692539053b281425140515341b29092708270a9509540b0838073a05243718271527150714071327021707310
private theorem box27658_6_gram59_checked : box27658_6_gram59.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram58_left = true :=
  Tree.checkToFrom_close_eq box27658_6_gram59_run (by decide +kernel)

private def box27658_6_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram58_right.bind (run row27658Orientation.signs 32 0x705252bab287a296b7a5b2a5a975b593a763a7539253a352a321b79097409540a3b9a9b6a296b6a5a165b084b59352739253905365328271a3514051534140312170a9509540213065baa165b384b5936573527361739053a05276326132437150715341437032707310))).map Grid.toRows)
private def box27658_6_gram60_run0 : Option (Grid 12) := box27658_6_gram60_run0Rows.map Grid.ofRows
private theorem box27658_6_gram60_run0_eq : (box27658_6_gram58_right.bind (run row27658Orientation.signs 32 0x705252bab287a296b7a5b2a5a975b593a763a7539253a352a321b79097409540a3b9a9b6a296b6a5a165b084b59352739253905365328271a3514051534140312170a9509540213065baa165b384b5936573527361739053a05276326132437150715341437032707310)) = box27658_6_gram60_run0 := by decide +kernel

private def box27658_6_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram60_run0.bind (run row27658Orientation.signs 21 0x705252bab287a296b7a5b2a5a975b593a763a7539253a352a321b79097409540a3b9a9b6a296b6a5a165))).map Grid.toRows)
private def box27658_6_gram60_run32 : Option (Grid 12) := box27658_6_gram60_run32Rows.map Grid.ofRows
private theorem box27658_6_gram60_run32_eq : (box27658_6_gram60_run0.bind (run row27658Orientation.signs 21 0x705252bab287a296b7a5b2a5a975b593a763a7539253a352a321b79097409540a3b9a9b6a296b6a5a165)) = box27658_6_gram60_run32 := by decide +kernel

private theorem box27658_6_gram60_run : box27658_6_gram58_right.bind (run row27658Orientation.signs 53 0x705252bab287a296b7a5b2a5a975b593a763a7539253a352a321b79097409540a3b9a9b6a296b6a5a165b084b59352739253905365328271a3514051534140312170a9509540213065baa165b384b5936573527361739053a05276326132437150715341437032707310) = box27658_6_gram60_run32 :=
  run_from_eq row27658Orientation.signs 32 21 0x705252bab287a296b7a5b2a5a975b593a763a7539253a352a321b79097409540a3b9a9b6a296b6a5a165b084b59352739253905365328271a3514051534140312170a9509540213065baa165b384b5936573527361739053a05276326132437150715341437032707310 box27658_6_gram60_run0_eq (box27658_6_gram60_run32_eq)

def box27658_6_gram60 : Tree 12 := .close 53 0x705252bab287a296b7a5b2a5a975b593a763a7539253a352a321b79097409540a3b9a9b6a296b6a5a165b084b59352739253905365328271a3514051534140312170a9509540213065baa165b384b5936573527361739053a05276326132437150715341437032707310
private theorem box27658_6_gram60_checked : box27658_6_gram60.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram58_right = true :=
  Tree.checkToFrom_close_eq box27658_6_gram60_run (by decide +kernel)

def box27658_6_gram58 : Tree 12 := .split 28 0x65bab593954090539540b193915390539540917453415041403197402130b384b184b0836172763284715471437180715071407132707310 0 7 (84002859797184) box27658_6_gram59 box27658_6_gram60
private theorem box27658_6_gram58_checked : box27658_6_gram58.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram57_left = true :=
  Tree.checkToFrom_split_eq box27658_6_gram58_run box27658_6_gram58_left_eq box27658_6_gram58_right_eq box27658_6_gram59_checked box27658_6_gram60_checked

private def box27658_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram57_right.bind (run row27658Orientation.signs 32 0x6197b296b28192709740b1849174b19390539152b29092709740954091409053405153419540613282715271507121702130b384b0845074b0836173807361727632847154714371407132707310))).map Grid.toRows)
private def box27658_6_gram61_run0 : Option (Grid 12) := box27658_6_gram61_run0Rows.map Grid.ofRows
private theorem box27658_6_gram61_run0_eq : (box27658_6_gram57_right.bind (run row27658Orientation.signs 32 0x6197b296b28192709740b1849174b19390539152b29092709740954091409053405153419540613282715271507121702130b384b0845074b0836173807361727632847154714371407132707310)) = box27658_6_gram61_run0 := by decide +kernel

private def box27658_6_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram61_run0.bind (run row27658Orientation.signs 7 0x6197b296b28192709740b1849174))).map Grid.toRows)
private def box27658_6_gram61_run32 : Option (Grid 12) := box27658_6_gram61_run32Rows.map Grid.ofRows
private theorem box27658_6_gram61_run32_eq : (box27658_6_gram61_run0.bind (run row27658Orientation.signs 7 0x6197b296b28192709740b1849174)) = box27658_6_gram61_run32 := by decide +kernel

private theorem box27658_6_gram61_run : box27658_6_gram57_right.bind (run row27658Orientation.signs 39 0x6197b296b28192709740b1849174b19390539152b29092709740954091409053405153419540613282715271507121702130b384b0845074b0836173807361727632847154714371407132707310) = box27658_6_gram61_run32 :=
  run_from_eq row27658Orientation.signs 32 7 0x6197b296b28192709740b1849174b19390539152b29092709740954091409053405153419540613282715271507121702130b384b0845074b0836173807361727632847154714371407132707310 box27658_6_gram61_run0_eq (box27658_6_gram61_run32_eq)

private def box27658_6_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram61_run32 0 0 0 7 (84002859797184) false).map Grid.toRows)
private def box27658_6_gram61_left : Option (Grid 12) := box27658_6_gram61_leftRows.map Grid.ofRows
private theorem box27658_6_gram61_left_eq : splitChild? row27658Orientation.signs box27658_6_gram61_run32 0 0 0 7 (84002859797184) false = box27658_6_gram61_left := by decide +kernel

private def box27658_6_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram61_run32 0 0 0 7 (84002859797184) true).map Grid.toRows)
private def box27658_6_gram61_right : Option (Grid 12) := box27658_6_gram61_rightRows.map Grid.ofRows
private theorem box27658_6_gram61_right_eq : splitChild? row27658Orientation.signs box27658_6_gram61_run32 0 0 0 7 (84002859797184) true = box27658_6_gram61_right := by decide +kernel

private def box27658_6_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram61_left.bind (run row27658Orientation.signs 32 0x21b6b6a5b284b184b1526152653242515341b62184708270b54065bab296b284b084b5938273807343715271407142515341b621437092703270217097407310))).map Grid.toRows)
private def box27658_6_gram62_run0 : Option (Grid 12) := box27658_6_gram62_run0Rows.map Grid.ofRows
private theorem box27658_6_gram62_run0_eq : (box27658_6_gram61_left.bind (run row27658Orientation.signs 32 0x21b6b6a5b284b184b1526152653242515341b62184708270b54065bab296b284b084b5938273807343715271407142515341b621437092703270217097407310)) = box27658_6_gram62_run0 := by decide +kernel

private theorem box27658_6_gram62_run : box27658_6_gram61_left.bind (run row27658Orientation.signs 32 0x21b6b6a5b284b184b1526152653242515341b62184708270b54065bab296b284b084b5938273807343715271407142515341b621437092703270217097407310) = box27658_6_gram62_run0 :=
  box27658_6_gram62_run0_eq

def box27658_6_gram62 : Tree 12 := .close 32 0x21b6b6a5b284b184b1526152653242515341b62184708270b54065bab296b284b084b5938273807343715271407142515341b621437092703270217097407310
private theorem box27658_6_gram62_checked : box27658_6_gram62.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram61_left = true :=
  Tree.checkToFrom_close_eq box27658_6_gram62_run (by decide +kernel)

private def box27658_6_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram61_right.bind (run row27658Orientation.signs 28 0x9562954065bab593925390535341b6219540b296b6a5b384b284b59392539053653261324371827152715071425153414370327021707310))).map Grid.toRows)
private def box27658_6_gram63_run0 : Option (Grid 12) := box27658_6_gram63_run0Rows.map Grid.ofRows
private theorem box27658_6_gram63_run0_eq : (box27658_6_gram61_right.bind (run row27658Orientation.signs 28 0x9562954065bab593925390535341b6219540b296b6a5b384b284b59392539053653261324371827152715071425153414370327021707310)) = box27658_6_gram63_run0 := by decide +kernel

private theorem box27658_6_gram63_run : box27658_6_gram61_right.bind (run row27658Orientation.signs 28 0x9562954065bab593925390535341b6219540b296b6a5b384b284b59392539053653261324371827152715071425153414370327021707310) = box27658_6_gram63_run0 :=
  box27658_6_gram63_run0_eq

def box27658_6_gram63 : Tree 12 := .close 28 0x9562954065bab593925390535341b6219540b296b6a5b384b284b59392539053653261324371827152715071425153414370327021707310
private theorem box27658_6_gram63_checked : box27658_6_gram63.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram61_right = true :=
  Tree.checkToFrom_close_eq box27658_6_gram63_run (by decide +kernel)

def box27658_6_gram61 : Tree 12 := .split 39 0x6197b296b28192709740b1849174b19390539152b29092709740954091409053405153419540613282715271507121702130b384b0845074b0836173807361727632847154714371407132707310 0 7 (84002859797184) box27658_6_gram62 box27658_6_gram63
private theorem box27658_6_gram61_checked : box27658_6_gram61.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram57_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram61_run box27658_6_gram61_left_eq box27658_6_gram61_right_eq box27658_6_gram62_checked box27658_6_gram63_checked

def box27658_6_gram57 : Tree 12 := .split 4 0xb384807143707310 1 7 (-107396839211478) box27658_6_gram58 box27658_6_gram61
private theorem box27658_6_gram57_checked : box27658_6_gram57.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram53_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram57_run box27658_6_gram57_left_eq box27658_6_gram57_right_eq box27658_6_gram58_checked box27658_6_gram61_checked

def box27658_6_gram53 : Tree 12 := .split 2 0x54718071 0 7 (78190246005256) box27658_6_gram54 box27658_6_gram57
private theorem box27658_6_gram53_checked : box27658_6_gram53.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram52_left = true :=
  Tree.checkToFrom_split_eq box27658_6_gram53_run box27658_6_gram53_left_eq box27658_6_gram53_right_eq box27658_6_gram54_checked box27658_6_gram57_checked

private def box27658_6_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram52_right.bind (run row27658Orientation.signs 8 0x50714251213050745471407132707310))).map Grid.toRows)
private def box27658_6_gram64_run0 : Option (Grid 12) := box27658_6_gram64_run0Rows.map Grid.ofRows
private theorem box27658_6_gram64_run0_eq : (box27658_6_gram52_right.bind (run row27658Orientation.signs 8 0x50714251213050745471407132707310)) = box27658_6_gram64_run0 := by decide +kernel

private theorem box27658_6_gram64_run : box27658_6_gram52_right.bind (run row27658Orientation.signs 8 0x50714251213050745471407132707310) = box27658_6_gram64_run0 :=
  box27658_6_gram64_run0_eq

private def box27658_6_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram64_run0 0 0 0 7 (78190246005256) false).map Grid.toRows)
private def box27658_6_gram64_left : Option (Grid 12) := box27658_6_gram64_leftRows.map Grid.ofRows
private theorem box27658_6_gram64_left_eq : splitChild? row27658Orientation.signs box27658_6_gram64_run0 0 0 0 7 (78190246005256) false = box27658_6_gram64_left := by decide +kernel

private def box27658_6_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram64_run0 0 0 0 7 (78190246005256) true).map Grid.toRows)
private def box27658_6_gram64_right : Option (Grid 12) := box27658_6_gram64_rightRows.map Grid.ofRows
private theorem box27658_6_gram64_right_eq : splitChild? row27658Orientation.signs box27658_6_gram64_run0 0 0 0 7 (78190246005256) true = box27658_6_gram64_right := by decide +kernel

private def box27658_6_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram64_left.bind (run row27658Orientation.signs 32 0xb2a5a265b28465939563956263525271847082704270954021305310321065bab6215021b54021303210b296b094b284b184b08480736132b28140515021b690b2908470927082704270b170213073203210b084b08380738072605282715071405150213270217097407310))).map Grid.toRows)
private def box27658_6_gram65_run0 : Option (Grid 12) := box27658_6_gram65_run0Rows.map Grid.ofRows
private theorem box27658_6_gram65_run0_eq : (box27658_6_gram64_left.bind (run row27658Orientation.signs 32 0xb2a5a265b28465939563956263525271847082704270954021305310321065bab6215021b54021303210b296b094b284b184b08480736132b28140515021b690b2908470927082704270b170213073203210b084b08380738072605282715071405150213270217097407310)) = box27658_6_gram65_run0 := by decide +kernel

private def box27658_6_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram65_run0.bind (run row27658Orientation.signs 22 0xb2a5a265b28465939563956263525271847082704270954021305310321065bab6215021b54021303210b296))).map Grid.toRows)
private def box27658_6_gram65_run32 : Option (Grid 12) := box27658_6_gram65_run32Rows.map Grid.ofRows
private theorem box27658_6_gram65_run32_eq : (box27658_6_gram65_run0.bind (run row27658Orientation.signs 22 0xb2a5a265b28465939563956263525271847082704270954021305310321065bab6215021b54021303210b296)) = box27658_6_gram65_run32 := by decide +kernel

private theorem box27658_6_gram65_run : box27658_6_gram64_left.bind (run row27658Orientation.signs 54 0xb2a5a265b28465939563956263525271847082704270954021305310321065bab6215021b54021303210b296b094b284b184b08480736132b28140515021b690b2908470927082704270b170213073203210b084b08380738072605282715071405150213270217097407310) = box27658_6_gram65_run32 :=
  run_from_eq row27658Orientation.signs 32 22 0xb2a5a265b28465939563956263525271847082704270954021305310321065bab6215021b54021303210b296b094b284b184b08480736132b28140515021b690b2908470927082704270b170213073203210b084b08380738072605282715071405150213270217097407310 box27658_6_gram65_run0_eq (box27658_6_gram65_run32_eq)

def box27658_6_gram65 : Tree 12 := .close 54 0xb2a5a265b28465939563956263525271847082704270954021305310321065bab6215021b54021303210b296b094b284b184b08480736132b28140515021b690b2908470927082704270b170213073203210b084b08380738072605282715071405150213270217097407310
private theorem box27658_6_gram65_checked : box27658_6_gram65.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram64_left = true :=
  Tree.checkToFrom_close_eq box27658_6_gram65_run (by decide +kernel)

private def box27658_6_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram64_right.bind (run row27658Orientation.signs 12 0xb2909270b17095403210b084b08380738071217097407310))).map Grid.toRows)
private def box27658_6_gram66_run0 : Option (Grid 12) := box27658_6_gram66_run0Rows.map Grid.ofRows
private theorem box27658_6_gram66_run0_eq : (box27658_6_gram64_right.bind (run row27658Orientation.signs 12 0xb2909270b17095403210b084b08380738071217097407310)) = box27658_6_gram66_run0 := by decide +kernel

private theorem box27658_6_gram66_run : box27658_6_gram64_right.bind (run row27658Orientation.signs 12 0xb2909270b17095403210b084b08380738071217097407310) = box27658_6_gram66_run0 :=
  box27658_6_gram66_run0_eq

private def box27658_6_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram66_run0 0 0 1 7 (-95752475061412) false).map Grid.toRows)
private def box27658_6_gram66_left : Option (Grid 12) := box27658_6_gram66_leftRows.map Grid.ofRows
private theorem box27658_6_gram66_left_eq : splitChild? row27658Orientation.signs box27658_6_gram66_run0 0 0 1 7 (-95752475061412) false = box27658_6_gram66_left := by decide +kernel

private def box27658_6_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram66_run0 0 0 1 7 (-95752475061412) true).map Grid.toRows)
private def box27658_6_gram66_right : Option (Grid 12) := box27658_6_gram66_rightRows.map Grid.ofRows
private theorem box27658_6_gram66_right_eq : splitChild? row27658Orientation.signs box27658_6_gram66_run0 0 0 1 7 (-95752475061412) true = box27658_6_gram66_right := by decide +kernel

private def box27658_6_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram66_left.bind (run row27658Orientation.signs 32 0x21b8b1a6b2a5a265a1656593956263526152954065ba9053b621b5409540b296b284b184b084925390536132425140515341b6908270b170435095406120b084807360737632b281847154714371827152714271807150714071327021707310))).map Grid.toRows)
private def box27658_6_gram67_run0 : Option (Grid 12) := box27658_6_gram67_run0Rows.map Grid.ofRows
private theorem box27658_6_gram67_run0_eq : (box27658_6_gram66_left.bind (run row27658Orientation.signs 32 0x21b8b1a6b2a5a265a1656593956263526152954065ba9053b621b5409540b296b284b184b084925390536132425140515341b6908270b170435095406120b084807360737632b281847154714371827152714271807150714071327021707310)) = box27658_6_gram67_run0 := by decide +kernel

private def box27658_6_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram67_run0.bind (run row27658Orientation.signs 16 0x21b8b1a6b2a5a265a1656593956263526152954065ba9053b621b5409540b296))).map Grid.toRows)
private def box27658_6_gram67_run32 : Option (Grid 12) := box27658_6_gram67_run32Rows.map Grid.ofRows
private theorem box27658_6_gram67_run32_eq : (box27658_6_gram67_run0.bind (run row27658Orientation.signs 16 0x21b8b1a6b2a5a265a1656593956263526152954065ba9053b621b5409540b296)) = box27658_6_gram67_run32 := by decide +kernel

private theorem box27658_6_gram67_run : box27658_6_gram66_left.bind (run row27658Orientation.signs 48 0x21b8b1a6b2a5a265a1656593956263526152954065ba9053b621b5409540b296b284b184b084925390536132425140515341b6908270b170435095406120b084807360737632b281847154714371827152714271807150714071327021707310) = box27658_6_gram67_run32 :=
  run_from_eq row27658Orientation.signs 32 16 0x21b8b1a6b2a5a265a1656593956263526152954065ba9053b621b5409540b296b284b184b084925390536132425140515341b6908270b170435095406120b084807360737632b281847154714371827152714271807150714071327021707310 box27658_6_gram67_run0_eq (box27658_6_gram67_run32_eq)

def box27658_6_gram67 : Tree 12 := .close 48 0x21b8b1a6b2a5a265a1656593956263526152954065ba9053b621b5409540b296b284b184b084925390536132425140515341b6908270b170435095406120b084807360737632b281847154714371827152714271807150714071327021707310
private theorem box27658_6_gram67_checked : box27658_6_gram67.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram66_left = true :=
  Tree.checkToFrom_close_eq box27658_6_gram67_run (by decide +kernel)

private def box27658_6_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram66_right.bind (run row27658Orientation.signs 32 0x659395636352954065bab5a69053b621954065ba6197b296b284b1848193925390537632653261324051b6215321b690987084708270b170917098409740b540954061203210b296b284b08480736073925376326132b28184715471827152714271507140715321327021707310))).map Grid.toRows)
private def box27658_6_gram68_run0 : Option (Grid 12) := box27658_6_gram68_run0Rows.map Grid.ofRows
private theorem box27658_6_gram68_run0_eq : (box27658_6_gram66_right.bind (run row27658Orientation.signs 32 0x659395636352954065bab5a69053b621954065ba6197b296b284b1848193925390537632653261324051b6215321b690987084708270b170917098409740b540954061203210b296b284b08480736073925376326132b28184715471827152714271507140715321327021707310)) = box27658_6_gram68_run0 := by decide +kernel

private def box27658_6_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram68_run0.bind (run row27658Orientation.signs 23 0x659395636352954065bab5a69053b621954065ba6197b296b284b1848193925390537632653261324051b6215321))).map Grid.toRows)
private def box27658_6_gram68_run32 : Option (Grid 12) := box27658_6_gram68_run32Rows.map Grid.ofRows
private theorem box27658_6_gram68_run32_eq : (box27658_6_gram68_run0.bind (run row27658Orientation.signs 23 0x659395636352954065bab5a69053b621954065ba6197b296b284b1848193925390537632653261324051b6215321)) = box27658_6_gram68_run32 := by decide +kernel

private theorem box27658_6_gram68_run : box27658_6_gram66_right.bind (run row27658Orientation.signs 55 0x659395636352954065bab5a69053b621954065ba6197b296b284b1848193925390537632653261324051b6215321b690987084708270b170917098409740b540954061203210b296b284b08480736073925376326132b28184715471827152714271507140715321327021707310) = box27658_6_gram68_run32 :=
  run_from_eq row27658Orientation.signs 32 23 0x659395636352954065bab5a69053b621954065ba6197b296b284b1848193925390537632653261324051b6215321b690987084708270b170917098409740b540954061203210b296b284b08480736073925376326132b28184715471827152714271507140715321327021707310 box27658_6_gram68_run0_eq (box27658_6_gram68_run32_eq)

def box27658_6_gram68 : Tree 12 := .close 55 0x659395636352954065bab5a69053b621954065ba6197b296b284b1848193925390537632653261324051b6215321b690987084708270b170917098409740b540954061203210b296b284b08480736073925376326132b28184715471827152714271507140715321327021707310
private theorem box27658_6_gram68_checked : box27658_6_gram68.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram66_right = true :=
  Tree.checkToFrom_close_eq box27658_6_gram68_run (by decide +kernel)

def box27658_6_gram66 : Tree 12 := .split 12 0xb2909270b17095403210b084b08380738071217097407310 1 7 (-95752475061412) box27658_6_gram67 box27658_6_gram68
private theorem box27658_6_gram66_checked : box27658_6_gram66.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram64_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram66_run box27658_6_gram66_left_eq box27658_6_gram66_right_eq box27658_6_gram67_checked box27658_6_gram68_checked

def box27658_6_gram64 : Tree 12 := .split 8 0x50714251213050745471407132707310 0 7 (78190246005256) box27658_6_gram65 box27658_6_gram66
private theorem box27658_6_gram64_checked : box27658_6_gram64.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram52_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram64_run box27658_6_gram64_left_eq box27658_6_gram64_right_eq box27658_6_gram65_checked box27658_6_gram66_checked

def box27658_6_gram52 : Tree 12 := .split 0 0x0 1 7 (-101574657136445) box27658_6_gram53 box27658_6_gram64
theorem box27658_6_gram52_checked : box27658_6_gram52.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram51_left = true :=
  Tree.checkToFrom_split_eq box27658_6_gram52_run box27658_6_gram52_left_eq box27658_6_gram52_right_eq box27658_6_gram53_checked box27658_6_gram64_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
