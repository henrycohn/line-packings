module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box00.Bounds

/-! # Gram checks for row 27658 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27658_0_gram54_run : box27658_0_gram46_right.bind (run row27658Orientation.signs 0 0x0) = box27658_0_gram46_right :=
  run_from_zero row27658Orientation.signs 0 box27658_0_gram46_right

private def box27658_0_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram46_right 0 0 1 7 (-81614908877311) false).map Grid.toRows)
private def box27658_0_gram54_left : Option (Grid 12) := box27658_0_gram54_leftRows.map Grid.ofRows
private theorem box27658_0_gram54_left_eq : splitChild? row27658Orientation.signs box27658_0_gram46_right 0 0 1 7 (-81614908877311) false = box27658_0_gram54_left := by decide +kernel

private def box27658_0_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram46_right 0 0 1 7 (-81614908877311) true).map Grid.toRows)
private def box27658_0_gram54_right : Option (Grid 12) := box27658_0_gram54_rightRows.map Grid.ofRows
private theorem box27658_0_gram54_right_eq : splitChild? row27658Orientation.signs box27658_0_gram46_right 0 0 1 7 (-81614908877311) true = box27658_0_gram54_right := by decide +kernel

private def box27658_0_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram54_left.bind (run row27658Orientation.signs 5 0x97539540807150717310))).map Grid.toRows)
private def box27658_0_gram55_run0 : Option (Grid 12) := box27658_0_gram55_run0Rows.map Grid.ofRows
private theorem box27658_0_gram55_run0_eq : (box27658_0_gram54_left.bind (run row27658Orientation.signs 5 0x97539540807150717310)) = box27658_0_gram55_run0 := by decide +kernel

private theorem box27658_0_gram55_run : box27658_0_gram54_left.bind (run row27658Orientation.signs 5 0x97539540807150717310) = box27658_0_gram55_run0 :=
  box27658_0_gram55_run0_eq

private def box27658_0_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram55_run0 0 0 0 7 (96974383498957) false).map Grid.toRows)
private def box27658_0_gram55_left : Option (Grid 12) := box27658_0_gram55_leftRows.map Grid.ofRows
private theorem box27658_0_gram55_left_eq : splitChild? row27658Orientation.signs box27658_0_gram55_run0 0 0 0 7 (96974383498957) false = box27658_0_gram55_left := by decide +kernel

private def box27658_0_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram55_run0 0 0 0 7 (96974383498957) true).map Grid.toRows)
private def box27658_0_gram55_right : Option (Grid 12) := box27658_0_gram55_rightRows.map Grid.ofRows
private theorem box27658_0_gram55_right_eq : splitChild? row27658Orientation.signs box27658_0_gram55_run0 0 0 0 7 (96974383498957) true = box27658_0_gram55_right := by decide +kernel

private def box27658_0_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram55_left.bind (run row27658Orientation.signs 9 0xb38476924370927097402130407132707310))).map Grid.toRows)
private def box27658_0_gram56_run0 : Option (Grid 12) := box27658_0_gram56_run0Rows.map Grid.ofRows
private theorem box27658_0_gram56_run0_eq : (box27658_0_gram55_left.bind (run row27658Orientation.signs 9 0xb38476924370927097402130407132707310)) = box27658_0_gram56_run0 := by decide +kernel

private theorem box27658_0_gram56_run : box27658_0_gram55_left.bind (run row27658Orientation.signs 9 0xb38476924370927097402130407132707310) = box27658_0_gram56_run0 :=
  box27658_0_gram56_run0_eq

private def box27658_0_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram56_run0 0 0 1 7 (-92949080677878) false).map Grid.toRows)
private def box27658_0_gram56_left : Option (Grid 12) := box27658_0_gram56_leftRows.map Grid.ofRows
private theorem box27658_0_gram56_left_eq : splitChild? row27658Orientation.signs box27658_0_gram56_run0 0 0 1 7 (-92949080677878) false = box27658_0_gram56_left := by decide +kernel

private def box27658_0_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram56_run0 0 0 1 7 (-92949080677878) true).map Grid.toRows)
private def box27658_0_gram56_right : Option (Grid 12) := box27658_0_gram56_rightRows.map Grid.ofRows
private theorem box27658_0_gram56_right_eq : splitChild? row27658Orientation.signs box27658_0_gram56_run0 0 0 1 7 (-92949080677878) true = box27658_0_gram56_right := by decide +kernel

private def box27658_0_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram56_left.bind (run row27658Orientation.signs 17 0x65bab5409540b084405150715074b083807386726172763254718071407132707310))).map Grid.toRows)
private def box27658_0_gram57_run0 : Option (Grid 12) := box27658_0_gram57_run0Rows.map Grid.ofRows
private theorem box27658_0_gram57_run0_eq : (box27658_0_gram56_left.bind (run row27658Orientation.signs 17 0x65bab5409540b084405150715074b083807386726172763254718071407132707310)) = box27658_0_gram57_run0 := by decide +kernel

private theorem box27658_0_gram57_run : box27658_0_gram56_left.bind (run row27658Orientation.signs 17 0x65bab5409540b084405150715074b083807386726172763254718071407132707310) = box27658_0_gram57_run0 :=
  box27658_0_gram57_run0_eq

private def box27658_0_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram57_run0 0 0 0 7 (91019775968596) false).map Grid.toRows)
private def box27658_0_gram57_left : Option (Grid 12) := box27658_0_gram57_leftRows.map Grid.ofRows
private theorem box27658_0_gram57_left_eq : splitChild? row27658Orientation.signs box27658_0_gram57_run0 0 0 0 7 (91019775968596) false = box27658_0_gram57_left := by decide +kernel

private def box27658_0_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram57_run0 0 0 0 7 (91019775968596) true).map Grid.toRows)
private def box27658_0_gram57_right : Option (Grid 12) := box27658_0_gram57_rightRows.map Grid.ofRows
private theorem box27658_0_gram57_right_eq : splitChild? row27658Orientation.signs box27658_0_gram57_run0 0 0 0 7 (91019775968596) true = box27658_0_gram57_right := by decide +kernel

private def box27658_0_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram57_left.bind (run row27658Orientation.signs 32 0xb062b0526052b032b2616051b621615065ba6097b376b6a5b384b284b184653281324251b6215321b690847082704270b170b7409740b540b296b6a5b284b0848273807360739253763265326132b281827152715071407142515341b2904370927042703270b170217097407310))).map Grid.toRows)
private def box27658_0_gram58_run0 : Option (Grid 12) := box27658_0_gram58_run0Rows.map Grid.ofRows
private theorem box27658_0_gram58_run0_eq : (box27658_0_gram57_left.bind (run row27658Orientation.signs 32 0xb062b0526052b032b2616051b621615065ba6097b376b6a5b384b284b184653281324251b6215321b690847082704270b170b7409740b540b296b6a5b284b0848273807360739253763265326132b281827152715071407142515341b2904370927042703270b170217097407310)) = box27658_0_gram58_run0 := by decide +kernel

private def box27658_0_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram58_run0.bind (run row27658Orientation.signs 23 0xb062b0526052b032b2616051b621615065ba6097b376b6a5b384b284b184653281324251b6215321b69084708270))).map Grid.toRows)
private def box27658_0_gram58_run32 : Option (Grid 12) := box27658_0_gram58_run32Rows.map Grid.ofRows
private theorem box27658_0_gram58_run32_eq : (box27658_0_gram58_run0.bind (run row27658Orientation.signs 23 0xb062b0526052b032b2616051b621615065ba6097b376b6a5b384b284b184653281324251b6215321b69084708270)) = box27658_0_gram58_run32 := by decide +kernel

private theorem box27658_0_gram58_run : box27658_0_gram57_left.bind (run row27658Orientation.signs 55 0xb062b0526052b032b2616051b621615065ba6097b376b6a5b384b284b184653281324251b6215321b690847082704270b170b7409740b540b296b6a5b284b0848273807360739253763265326132b281827152715071407142515341b2904370927042703270b170217097407310) = box27658_0_gram58_run32 :=
  run_from_eq row27658Orientation.signs 32 23 0xb062b0526052b032b2616051b621615065ba6097b376b6a5b384b284b184653281324251b6215321b690847082704270b170b7409740b540b296b6a5b284b0848273807360739253763265326132b281827152715071407142515341b2904370927042703270b170217097407310 box27658_0_gram58_run0_eq (box27658_0_gram58_run32_eq)

def box27658_0_gram58 : Tree 12 := .close 55 0xb062b0526052b032b2616051b621615065ba6097b376b6a5b384b284b184653281324251b6215321b690847082704270b170b7409740b540b296b6a5b284b0848273807360739253763265326132b281827152715071407142515341b2904370927042703270b170217097407310
private theorem box27658_0_gram58_checked : box27658_0_gram58.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram57_left = true :=
  Tree.checkToFrom_close_eq box27658_0_gram58_run (by decide +kernel)

private def box27658_0_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram57_right.bind (run row27658Orientation.signs 32 0xb1a6b186b6a5a165b684b683b35261526451b62165ba86b9b296b6a5b184b6738673925386326532b2815341862198708270b170b7409740b5409540b384b08480737632613243718271527180715071b29043709270327021707310))).map Grid.toRows)
private def box27658_0_gram59_run0 : Option (Grid 12) := box27658_0_gram59_run0Rows.map Grid.ofRows
private theorem box27658_0_gram59_run0_eq : (box27658_0_gram57_right.bind (run row27658Orientation.signs 32 0xb1a6b186b6a5a165b684b683b35261526451b62165ba86b9b296b6a5b184b6738673925386326532b2815341862198708270b170b7409740b5409540b384b08480737632613243718271527180715071b29043709270327021707310)) = box27658_0_gram59_run0 := by decide +kernel

private def box27658_0_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram59_run0.bind (run row27658Orientation.signs 14 0xb1a6b186b6a5a165b684b683b35261526451b62165ba86b9b296b6a5))).map Grid.toRows)
private def box27658_0_gram59_run32 : Option (Grid 12) := box27658_0_gram59_run32Rows.map Grid.ofRows
private theorem box27658_0_gram59_run32_eq : (box27658_0_gram59_run0.bind (run row27658Orientation.signs 14 0xb1a6b186b6a5a165b684b683b35261526451b62165ba86b9b296b6a5)) = box27658_0_gram59_run32 := by decide +kernel

private theorem box27658_0_gram59_run : box27658_0_gram57_right.bind (run row27658Orientation.signs 46 0xb1a6b186b6a5a165b684b683b35261526451b62165ba86b9b296b6a5b184b6738673925386326532b2815341862198708270b170b7409740b5409540b384b08480737632613243718271527180715071b29043709270327021707310) = box27658_0_gram59_run32 :=
  run_from_eq row27658Orientation.signs 32 14 0xb1a6b186b6a5a165b684b683b35261526451b62165ba86b9b296b6a5b184b6738673925386326532b2815341862198708270b170b7409740b5409540b384b08480737632613243718271527180715071b29043709270327021707310 box27658_0_gram59_run0_eq (box27658_0_gram59_run32_eq)

def box27658_0_gram59 : Tree 12 := .close 46 0xb1a6b186b6a5a165b684b683b35261526451b62165ba86b9b296b6a5b184b6738673925386326532b2815341862198708270b170b7409740b5409540b384b08480737632613243718271527180715071b29043709270327021707310
private theorem box27658_0_gram59_checked : box27658_0_gram59.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram57_right = true :=
  Tree.checkToFrom_close_eq box27658_0_gram59_run (by decide +kernel)

def box27658_0_gram57 : Tree 12 := .split 17 0x65bab5409540b084405150715074b083807386726172763254718071407132707310 0 7 (91019775968596) box27658_0_gram58 box27658_0_gram59
private theorem box27658_0_gram57_checked : box27658_0_gram57.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram56_left = true :=
  Tree.checkToFrom_split_eq box27658_0_gram57_run box27658_0_gram57_left_eq box27658_0_gram57_right_eq box27658_0_gram58_checked box27658_0_gram59_checked

private def box27658_0_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram56_right.bind (run row27658Orientation.signs 32 0x7152526165bab587b5a6b796b6a56152b621b52165ba6197b296b284b1849253763265326132b2815321b690b29092708270b17091709740b540954061203210b0845074b0838073607376328571547152714271507140714251327021707310))).map Grid.toRows)
private def box27658_0_gram60_run0 : Option (Grid 12) := box27658_0_gram60_run0Rows.map Grid.ofRows
private theorem box27658_0_gram60_run0_eq : (box27658_0_gram56_right.bind (run row27658Orientation.signs 32 0x7152526165bab587b5a6b796b6a56152b621b52165ba6197b296b284b1849253763265326132b2815321b690b29092708270b17091709740b540954061203210b0845074b0838073607376328571547152714271507140714251327021707310)) = box27658_0_gram60_run0 := by decide +kernel

private def box27658_0_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram60_run0.bind (run row27658Orientation.signs 16 0x7152526165bab587b5a6b796b6a56152b621b52165ba6197b296b284b1849253))).map Grid.toRows)
private def box27658_0_gram60_run32 : Option (Grid 12) := box27658_0_gram60_run32Rows.map Grid.ofRows
private theorem box27658_0_gram60_run32_eq : (box27658_0_gram60_run0.bind (run row27658Orientation.signs 16 0x7152526165bab587b5a6b796b6a56152b621b52165ba6197b296b284b1849253)) = box27658_0_gram60_run32 := by decide +kernel

private theorem box27658_0_gram60_run : box27658_0_gram56_right.bind (run row27658Orientation.signs 48 0x7152526165bab587b5a6b796b6a56152b621b52165ba6197b296b284b1849253763265326132b2815321b690b29092708270b17091709740b540954061203210b0845074b0838073607376328571547152714271507140714251327021707310) = box27658_0_gram60_run32 :=
  run_from_eq row27658Orientation.signs 32 16 0x7152526165bab587b5a6b796b6a56152b621b52165ba6197b296b284b1849253763265326132b2815321b690b29092708270b17091709740b540954061203210b0845074b0838073607376328571547152714271507140714251327021707310 box27658_0_gram60_run0_eq (box27658_0_gram60_run32_eq)

def box27658_0_gram60 : Tree 12 := .close 48 0x7152526165bab587b5a6b796b6a56152b621b52165ba6197b296b284b1849253763265326132b2815321b690b29092708270b17091709740b540954061203210b0845074b0838073607376328571547152714271507140714251327021707310
private theorem box27658_0_gram60_checked : box27658_0_gram60.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram56_right = true :=
  Tree.checkToFrom_close_eq box27658_0_gram60_run (by decide +kernel)

def box27658_0_gram56 : Tree 12 := .split 9 0xb38476924370927097402130407132707310 1 7 (-92949080677878) box27658_0_gram57 box27658_0_gram60
private theorem box27658_0_gram56_checked : box27658_0_gram56.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram55_left = true :=
  Tree.checkToFrom_split_eq box27658_0_gram56_run box27658_0_gram56_left_eq box27658_0_gram56_right_eq box27658_0_gram57_checked box27658_0_gram60_checked

private def box27658_0_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram55_right.bind (run row27658Orientation.signs 4 0xb384435080715071))).map Grid.toRows)
private def box27658_0_gram61_run0 : Option (Grid 12) := box27658_0_gram61_run0Rows.map Grid.ofRows
private theorem box27658_0_gram61_run0_eq : (box27658_0_gram55_right.bind (run row27658Orientation.signs 4 0xb384435080715071)) = box27658_0_gram61_run0 := by decide +kernel

private theorem box27658_0_gram61_run : box27658_0_gram55_right.bind (run row27658Orientation.signs 4 0xb384435080715071) = box27658_0_gram61_run0 :=
  box27658_0_gram61_run0_eq

private def box27658_0_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram61_run0 0 0 1 7 (-92949080677878) false).map Grid.toRows)
private def box27658_0_gram61_left : Option (Grid 12) := box27658_0_gram61_leftRows.map Grid.ofRows
private theorem box27658_0_gram61_left_eq : splitChild? row27658Orientation.signs box27658_0_gram61_run0 0 0 1 7 (-92949080677878) false = box27658_0_gram61_left := by decide +kernel

private def box27658_0_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram61_run0 0 0 1 7 (-92949080677878) true).map Grid.toRows)
private def box27658_0_gram61_right : Option (Grid 12) := box27658_0_gram61_rightRows.map Grid.ofRows
private theorem box27658_0_gram61_right_eq : splitChild? row27658Orientation.signs box27658_0_gram61_run0 0 0 1 7 (-92949080677878) true = box27658_0_gram61_right := by decide +kernel

private def box27658_0_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram61_left.bind (run row27658Orientation.signs 17 0xb083534150414031b384615265328571547143718271807150714370327021707310))).map Grid.toRows)
private def box27658_0_gram62_run0 : Option (Grid 12) := box27658_0_gram62_run0Rows.map Grid.ofRows
private theorem box27658_0_gram62_run0_eq : (box27658_0_gram61_left.bind (run row27658Orientation.signs 17 0xb083534150414031b384615265328571547143718271807150714370327021707310)) = box27658_0_gram62_run0 := by decide +kernel

private theorem box27658_0_gram62_run : box27658_0_gram61_left.bind (run row27658Orientation.signs 17 0xb083534150414031b384615265328571547143718271807150714370327021707310) = box27658_0_gram62_run0 :=
  box27658_0_gram62_run0_eq

private def box27658_0_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram62_run0 0 0 0 7 (102928991029317) false).map Grid.toRows)
private def box27658_0_gram62_left : Option (Grid 12) := box27658_0_gram62_leftRows.map Grid.ofRows
private theorem box27658_0_gram62_left_eq : splitChild? row27658Orientation.signs box27658_0_gram62_run0 0 0 0 7 (102928991029317) false = box27658_0_gram62_left := by decide +kernel

private def box27658_0_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram62_run0 0 0 0 7 (102928991029317) true).map Grid.toRows)
private def box27658_0_gram62_right : Option (Grid 12) := box27658_0_gram62_rightRows.map Grid.ofRows
private theorem box27658_0_gram62_right_eq : splitChild? row27658Orientation.signs box27658_0_gram62_run0 0 0 0 7 (102928991029317) true = box27658_0_gram62_right := by decide +kernel

private def box27658_0_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram62_left.bind (run row27658Orientation.signs 18 0x65bab5939540917490539740954090539540507390535341b5409540b384437140717310))).map Grid.toRows)
private def box27658_0_gram63_run0 : Option (Grid 12) := box27658_0_gram63_run0Rows.map Grid.ofRows
private theorem box27658_0_gram63_run0_eq : (box27658_0_gram62_left.bind (run row27658Orientation.signs 18 0x65bab5939540917490539740954090539540507390535341b5409540b384437140717310)) = box27658_0_gram63_run0 := by decide +kernel

private theorem box27658_0_gram63_run : box27658_0_gram62_left.bind (run row27658Orientation.signs 18 0x65bab5939540917490539740954090539540507390535341b5409540b384437140717310) = box27658_0_gram63_run0 :=
  box27658_0_gram63_run0_eq

private def box27658_0_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram63_run0 0 0 1 7 (-98616166578161) false).map Grid.toRows)
private def box27658_0_gram63_left : Option (Grid 12) := box27658_0_gram63_leftRows.map Grid.ofRows
private theorem box27658_0_gram63_left_eq : splitChild? row27658Orientation.signs box27658_0_gram63_run0 0 0 1 7 (-98616166578161) false = box27658_0_gram63_left := by decide +kernel

private def box27658_0_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram63_run0 0 0 1 7 (-98616166578161) true).map Grid.toRows)
private def box27658_0_gram63_right : Option (Grid 12) := box27658_0_gram63_rightRows.map Grid.ofRows
private theorem box27658_0_gram63_right_eq : splitChild? row27658Orientation.signs box27658_0_gram63_run0 0 0 1 7 (-98616166578161) true = box27658_0_gram63_right := by decide +kernel

private def box27658_0_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram63_left.bind (run row27658Orientation.signs 32 0xa263a253a352a351a3b9a9b6a296b376b6a5a165b59352739253653261325341954065baa9b6b6a5b584b3846573527361735073763285718471547143715071407132707310))).map Grid.toRows)
private def box27658_0_gram64_run0 : Option (Grid 12) := box27658_0_gram64_run0Rows.map Grid.ofRows
private theorem box27658_0_gram64_run0_eq : (box27658_0_gram63_left.bind (run row27658Orientation.signs 32 0xa263a253a352a351a3b9a9b6a296b376b6a5a165b59352739253653261325341954065baa9b6b6a5b584b3846573527361735073763285718471547143715071407132707310)) = box27658_0_gram64_run0 := by decide +kernel

private def box27658_0_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram64_run0.bind (run row27658Orientation.signs 3 0xa263a253a352))).map Grid.toRows)
private def box27658_0_gram64_run32 : Option (Grid 12) := box27658_0_gram64_run32Rows.map Grid.ofRows
private theorem box27658_0_gram64_run32_eq : (box27658_0_gram64_run0.bind (run row27658Orientation.signs 3 0xa263a253a352)) = box27658_0_gram64_run32 := by decide +kernel

private theorem box27658_0_gram64_run : box27658_0_gram63_left.bind (run row27658Orientation.signs 35 0xa263a253a352a351a3b9a9b6a296b376b6a5a165b59352739253653261325341954065baa9b6b6a5b584b3846573527361735073763285718471547143715071407132707310) = box27658_0_gram64_run32 :=
  run_from_eq row27658Orientation.signs 32 3 0xa263a253a352a351a3b9a9b6a296b376b6a5a165b59352739253653261325341954065baa9b6b6a5b584b3846573527361735073763285718471547143715071407132707310 box27658_0_gram64_run0_eq (box27658_0_gram64_run32_eq)

def box27658_0_gram64 : Tree 12 := .close 35 0xa263a253a352a351a3b9a9b6a296b376b6a5a165b59352739253653261325341954065baa9b6b6a5b584b3846573527361735073763285718471547143715071407132707310
private theorem box27658_0_gram64_checked : box27658_0_gram64.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram63_left = true :=
  Tree.checkToFrom_close_eq box27658_0_gram64_run (by decide +kernel)

private def box27658_0_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram63_right.bind (run row27658Orientation.signs 32 0xb296b6a5b28492536532b67184715271427142515341b290927082702170b740b5409540213065bab584b184b0845074b19381736173807391437632857184715471437150714071327091707310))).map Grid.toRows)
private def box27658_0_gram65_run0 : Option (Grid 12) := box27658_0_gram65_run0Rows.map Grid.ofRows
private theorem box27658_0_gram65_run0_eq : (box27658_0_gram63_right.bind (run row27658Orientation.signs 32 0xb296b6a5b28492536532b67184715271427142515341b290927082702170b740b5409540213065bab584b184b0845074b19381736173807391437632857184715471437150714071327091707310)) = box27658_0_gram65_run0 := by decide +kernel

private def box27658_0_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram65_run0.bind (run row27658Orientation.signs 7 0xb296b6a5b28492536532b6718471))).map Grid.toRows)
private def box27658_0_gram65_run32 : Option (Grid 12) := box27658_0_gram65_run32Rows.map Grid.ofRows
private theorem box27658_0_gram65_run32_eq : (box27658_0_gram65_run0.bind (run row27658Orientation.signs 7 0xb296b6a5b28492536532b6718471)) = box27658_0_gram65_run32 := by decide +kernel

private theorem box27658_0_gram65_run : box27658_0_gram63_right.bind (run row27658Orientation.signs 39 0xb296b6a5b28492536532b67184715271427142515341b290927082702170b740b5409540213065bab584b184b0845074b19381736173807391437632857184715471437150714071327091707310) = box27658_0_gram65_run32 :=
  run_from_eq row27658Orientation.signs 32 7 0xb296b6a5b28492536532b67184715271427142515341b290927082702170b740b5409540213065bab584b184b0845074b19381736173807391437632857184715471437150714071327091707310 box27658_0_gram65_run0_eq (box27658_0_gram65_run32_eq)

def box27658_0_gram65 : Tree 12 := .close 39 0xb296b6a5b28492536532b67184715271427142515341b290927082702170b740b5409540213065bab584b184b0845074b19381736173807391437632857184715471437150714071327091707310
private theorem box27658_0_gram65_checked : box27658_0_gram65.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram63_right = true :=
  Tree.checkToFrom_close_eq box27658_0_gram65_run (by decide +kernel)

def box27658_0_gram63 : Tree 12 := .split 18 0x65bab5939540917490539740954090539540507390535341b5409540b384437140717310 1 7 (-98616166578161) box27658_0_gram64 box27658_0_gram65
private theorem box27658_0_gram63_checked : box27658_0_gram63.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram62_left = true :=
  Tree.checkToFrom_split_eq box27658_0_gram63_run box27658_0_gram63_left_eq box27658_0_gram63_right_eq box27658_0_gram64_checked box27658_0_gram65_checked

private def box27658_0_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram62_right.bind (run row27658Orientation.signs 32 0xa21021baa0b9b287b187b087a9b6a296b7a5b6a5b1a5b0a5a175b593a963a763b352a352a152a052a35165baa3b9b587b287a9b6b2a6a296b6a5a165b184b593b1939173b76392709740954065baa9b6b6a59174b593905365329740954065bab593527350739053a0625341403182709540b38461736073507390537632437180715071327095407310))).map Grid.toRows)
private def box27658_0_gram66_run0 : Option (Grid 12) := box27658_0_gram66_run0Rows.map Grid.ofRows
private theorem box27658_0_gram66_run0_eq : (box27658_0_gram62_right.bind (run row27658Orientation.signs 32 0xa21021baa0b9b287b187b087a9b6a296b7a5b6a5b1a5b0a5a175b593a963a763b352a352a152a052a35165baa3b9b587b287a9b6b2a6a296b6a5a165b184b593b1939173b76392709740954065baa9b6b6a59174b593905365329740954065bab593527350739053a0625341403182709540b38461736073507390537632437180715071327095407310)) = box27658_0_gram66_run0 := by decide +kernel

private def box27658_0_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram66_run0.bind (run row27658Orientation.signs 32 0xa21021baa0b9b287b187b087a9b6a296b7a5b6a5b1a5b0a5a175b593a963a763b352a352a152a052a35165baa3b9b587b287a9b6b2a6a296b6a5a165b184b593b1939173b76392709740))).map Grid.toRows)
private def box27658_0_gram66_run32 : Option (Grid 12) := box27658_0_gram66_run32Rows.map Grid.ofRows
private theorem box27658_0_gram66_run32_eq : (box27658_0_gram66_run0.bind (run row27658Orientation.signs 32 0xa21021baa0b9b287b187b087a9b6a296b7a5b6a5b1a5b0a5a175b593a963a763b352a352a152a052a35165baa3b9b587b287a9b6b2a6a296b6a5a165b184b593b1939173b76392709740)) = box27658_0_gram66_run32 := by decide +kernel

private def box27658_0_gram66_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram66_run32.bind (run row27658Orientation.signs 5 0xa21021baa0b9b287b187))).map Grid.toRows)
private def box27658_0_gram66_run64 : Option (Grid 12) := box27658_0_gram66_run64Rows.map Grid.ofRows
private theorem box27658_0_gram66_run64_eq : (box27658_0_gram66_run32.bind (run row27658Orientation.signs 5 0xa21021baa0b9b287b187)) = box27658_0_gram66_run64 := by decide +kernel

private theorem box27658_0_gram66_run : box27658_0_gram62_right.bind (run row27658Orientation.signs 69 0xa21021baa0b9b287b187b087a9b6a296b7a5b6a5b1a5b0a5a175b593a963a763b352a352a152a052a35165baa3b9b587b287a9b6b2a6a296b6a5a165b184b593b1939173b76392709740954065baa9b6b6a59174b593905365329740954065bab593527350739053a0625341403182709540b38461736073507390537632437180715071327095407310) = box27658_0_gram66_run64 :=
  run_from_eq row27658Orientation.signs 32 37 0xa21021baa0b9b287b187b087a9b6a296b7a5b6a5b1a5b0a5a175b593a963a763b352a352a152a052a35165baa3b9b587b287a9b6b2a6a296b6a5a165b184b593b1939173b76392709740954065baa9b6b6a59174b593905365329740954065bab593527350739053a0625341403182709540b38461736073507390537632437180715071327095407310 box27658_0_gram66_run0_eq (run_from_eq row27658Orientation.signs 32 5 0xa21021baa0b9b287b187b087a9b6a296b7a5b6a5b1a5b0a5a175b593a963a763b352a352a152a052a35165baa3b9b587b287a9b6b2a6a296b6a5a165b184b593b1939173b76392709740 box27658_0_gram66_run32_eq (box27658_0_gram66_run64_eq))

def box27658_0_gram66 : Tree 12 := .close 69 0xa21021baa0b9b287b187b087a9b6a296b7a5b6a5b1a5b0a5a175b593a963a763b352a352a152a052a35165baa3b9b587b287a9b6b2a6a296b6a5a165b184b593b1939173b76392709740954065baa9b6b6a59174b593905365329740954065bab593527350739053a0625341403182709540b38461736073507390537632437180715071327095407310
private theorem box27658_0_gram66_checked : box27658_0_gram66.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram62_right = true :=
  Tree.checkToFrom_close_eq box27658_0_gram66_run (by decide +kernel)

def box27658_0_gram62 : Tree 12 := .split 17 0xb083534150414031b384615265328571547143718271807150714370327021707310 0 7 (102928991029317) box27658_0_gram63 box27658_0_gram66
private theorem box27658_0_gram62_checked : box27658_0_gram62.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram61_left = true :=
  Tree.checkToFrom_split_eq box27658_0_gram62_run box27658_0_gram62_left_eq box27658_0_gram62_right_eq box27658_0_gram63_checked box27658_0_gram66_checked

private def box27658_0_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram61_right.bind (run row27658Orientation.signs 13 0x5271217095402130b0845074b083807354715071407132707310))).map Grid.toRows)
private def box27658_0_gram67_run0 : Option (Grid 12) := box27658_0_gram67_run0Rows.map Grid.ofRows
private theorem box27658_0_gram67_run0_eq : (box27658_0_gram61_right.bind (run row27658Orientation.signs 13 0x5271217095402130b0845074b083807354715071407132707310)) = box27658_0_gram67_run0 := by decide +kernel

private theorem box27658_0_gram67_run : box27658_0_gram61_right.bind (run row27658Orientation.signs 13 0x5271217095402130b0845074b083807354715071407132707310) = box27658_0_gram67_run0 :=
  box27658_0_gram67_run0_eq

private def box27658_0_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram67_run0 0 0 0 7 (102928991029317) false).map Grid.toRows)
private def box27658_0_gram67_left : Option (Grid 12) := box27658_0_gram67_leftRows.map Grid.ofRows
private theorem box27658_0_gram67_left_eq : splitChild? row27658Orientation.signs box27658_0_gram67_run0 0 0 0 7 (102928991029317) false = box27658_0_gram67_left := by decide +kernel

private def box27658_0_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram67_run0 0 0 0 7 (102928991029317) true).map Grid.toRows)
private def box27658_0_gram67_right : Option (Grid 12) := box27658_0_gram67_rightRows.map Grid.ofRows
private theorem box27658_0_gram67_right_eq : splitChild? row27658Orientation.signs box27658_0_gram67_run0 0 0 0 7 (102928991029317) true = box27658_0_gram67_right := by decide +kernel

private def box27658_0_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram67_left.bind (run row27658Orientation.signs 31 0x65325271213065ba32b8b296b376b6a5b6739253653253218270b740b5409540b384b0848073905376324371827152715071407153214370327021707310))).map Grid.toRows)
private def box27658_0_gram68_run0 : Option (Grid 12) := box27658_0_gram68_run0Rows.map Grid.ofRows
private theorem box27658_0_gram68_run0_eq : (box27658_0_gram67_left.bind (run row27658Orientation.signs 31 0x65325271213065ba32b8b296b376b6a5b6739253653253218270b740b5409540b384b0848073905376324371827152715071407153214370327021707310)) = box27658_0_gram68_run0 := by decide +kernel

private theorem box27658_0_gram68_run : box27658_0_gram67_left.bind (run row27658Orientation.signs 31 0x65325271213065ba32b8b296b376b6a5b6739253653253218270b740b5409540b384b0848073905376324371827152715071407153214370327021707310) = box27658_0_gram68_run0 :=
  box27658_0_gram68_run0_eq

def box27658_0_gram68 : Tree 12 := .close 31 0x65325271213065ba32b8b296b376b6a5b6739253653253218270b740b5409540b384b0848073905376324371827152715071407153214370327021707310
private theorem box27658_0_gram68_checked : box27658_0_gram68.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram67_left = true :=
  Tree.checkToFrom_close_eq box27658_0_gram68_run (by decide +kernel)

private def box27658_0_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram67_right.bind (run row27658Orientation.signs 28 0xb2a5a265526365bab6736532b740b540b384b284b08480737632b281827152718071507140715321b290437092703270b170217097407310))).map Grid.toRows)
private def box27658_0_gram69_run0 : Option (Grid 12) := box27658_0_gram69_run0Rows.map Grid.ofRows
private theorem box27658_0_gram69_run0_eq : (box27658_0_gram67_right.bind (run row27658Orientation.signs 28 0xb2a5a265526365bab6736532b740b540b384b284b08480737632b281827152718071507140715321b290437092703270b170217097407310)) = box27658_0_gram69_run0 := by decide +kernel

private theorem box27658_0_gram69_run : box27658_0_gram67_right.bind (run row27658Orientation.signs 28 0xb2a5a265526365bab6736532b740b540b384b284b08480737632b281827152718071507140715321b290437092703270b170217097407310) = box27658_0_gram69_run0 :=
  box27658_0_gram69_run0_eq

def box27658_0_gram69 : Tree 12 := .close 28 0xb2a5a265526365bab6736532b740b540b384b284b08480737632b281827152718071507140715321b290437092703270b170217097407310
private theorem box27658_0_gram69_checked : box27658_0_gram69.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram67_right = true :=
  Tree.checkToFrom_close_eq box27658_0_gram69_run (by decide +kernel)

def box27658_0_gram67 : Tree 12 := .split 13 0x5271217095402130b0845074b083807354715071407132707310 0 7 (102928991029317) box27658_0_gram68 box27658_0_gram69
private theorem box27658_0_gram67_checked : box27658_0_gram67.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram61_right = true :=
  Tree.checkToFrom_split_eq box27658_0_gram67_run box27658_0_gram67_left_eq box27658_0_gram67_right_eq box27658_0_gram68_checked box27658_0_gram69_checked

def box27658_0_gram61 : Tree 12 := .split 4 0xb384435080715071 1 7 (-92949080677878) box27658_0_gram62 box27658_0_gram67
private theorem box27658_0_gram61_checked : box27658_0_gram61.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram55_right = true :=
  Tree.checkToFrom_split_eq box27658_0_gram61_run box27658_0_gram61_left_eq box27658_0_gram61_right_eq box27658_0_gram62_checked box27658_0_gram67_checked

def box27658_0_gram55 : Tree 12 := .split 5 0x97539540807150717310 0 7 (96974383498957) box27658_0_gram56 box27658_0_gram61
private theorem box27658_0_gram55_checked : box27658_0_gram55.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram54_left = true :=
  Tree.checkToFrom_split_eq box27658_0_gram55_run box27658_0_gram55_left_eq box27658_0_gram55_right_eq box27658_0_gram56_checked box27658_0_gram61_checked

private def box27658_0_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram54_right.bind (run row27658Orientation.signs 10 0x3210425121702130917454713270974097307310))).map Grid.toRows)
private def box27658_0_gram70_run0 : Option (Grid 12) := box27658_0_gram70_run0Rows.map Grid.ofRows
private theorem box27658_0_gram70_run0_eq : (box27658_0_gram54_right.bind (run row27658Orientation.signs 10 0x3210425121702130917454713270974097307310)) = box27658_0_gram70_run0 := by decide +kernel

private theorem box27658_0_gram70_run : box27658_0_gram54_right.bind (run row27658Orientation.signs 10 0x3210425121702130917454713270974097307310) = box27658_0_gram70_run0 :=
  box27658_0_gram70_run0_eq

private def box27658_0_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram70_run0 0 0 0 7 (96974383498957) false).map Grid.toRows)
private def box27658_0_gram70_left : Option (Grid 12) := box27658_0_gram70_leftRows.map Grid.ofRows
private theorem box27658_0_gram70_left_eq : splitChild? row27658Orientation.signs box27658_0_gram70_run0 0 0 0 7 (96974383498957) false = box27658_0_gram70_left := by decide +kernel

private def box27658_0_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram70_run0 0 0 0 7 (96974383498957) true).map Grid.toRows)
private def box27658_0_gram70_right : Option (Grid 12) := box27658_0_gram70_rightRows.map Grid.ofRows
private theorem box27658_0_gram70_right_eq : splitChild? row27658Orientation.signs box27658_0_gram70_run0 0 0 0 7 (96974383498957) true = box27658_0_gram70_right := by decide +kernel

private def box27658_0_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram70_left.bind (run row27658Orientation.signs 32 0x3071732032b8b397b387b796b296b6837683928382718621762192709840b74097402130321086b9b397b796807376328132613282714051b621b690b17098402130732032106197b296b284b08492838073607376328132b28182715071b690b29092704270b170917098409740213073203210b0845074b083807376536053615265325032407153215021327021707310))).map Grid.toRows)
private def box27658_0_gram71_run0 : Option (Grid 12) := box27658_0_gram71_run0Rows.map Grid.ofRows
private theorem box27658_0_gram71_run0_eq : (box27658_0_gram70_left.bind (run row27658Orientation.signs 32 0x3071732032b8b397b387b796b296b6837683928382718621762192709840b74097402130321086b9b397b796807376328132613282714051b621b690b17098402130732032106197b296b284b08492838073607376328132b28182715071b690b29092704270b170917098409740213073203210b0845074b083807376536053615265325032407153215021327021707310)) = box27658_0_gram71_run0 := by decide +kernel

private def box27658_0_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram71_run0.bind (run row27658Orientation.signs 32 0x3071732032b8b397b387b796b296b6837683928382718621762192709840b74097402130321086b9b397b796807376328132613282714051b621b690b17098402130732032106197b296b284b08492838073))).map Grid.toRows)
private def box27658_0_gram71_run32 : Option (Grid 12) := box27658_0_gram71_run32Rows.map Grid.ofRows
private theorem box27658_0_gram71_run32_eq : (box27658_0_gram71_run0.bind (run row27658Orientation.signs 32 0x3071732032b8b397b387b796b296b6837683928382718621762192709840b74097402130321086b9b397b796807376328132613282714051b621b690b17098402130732032106197b296b284b08492838073)) = box27658_0_gram71_run32 := by decide +kernel

private def box27658_0_gram71_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram71_run32.bind (run row27658Orientation.signs 9 0x3071732032b8b397b387b796b296b6837683))).map Grid.toRows)
private def box27658_0_gram71_run64 : Option (Grid 12) := box27658_0_gram71_run64Rows.map Grid.ofRows
private theorem box27658_0_gram71_run64_eq : (box27658_0_gram71_run32.bind (run row27658Orientation.signs 9 0x3071732032b8b397b387b796b296b6837683)) = box27658_0_gram71_run64 := by decide +kernel

private theorem box27658_0_gram71_run : box27658_0_gram70_left.bind (run row27658Orientation.signs 73 0x3071732032b8b397b387b796b296b6837683928382718621762192709840b74097402130321086b9b397b796807376328132613282714051b621b690b17098402130732032106197b296b284b08492838073607376328132b28182715071b690b29092704270b170917098409740213073203210b0845074b083807376536053615265325032407153215021327021707310) = box27658_0_gram71_run64 :=
  run_from_eq row27658Orientation.signs 32 41 0x3071732032b8b397b387b796b296b6837683928382718621762192709840b74097402130321086b9b397b796807376328132613282714051b621b690b17098402130732032106197b296b284b08492838073607376328132b28182715071b690b29092704270b170917098409740213073203210b0845074b083807376536053615265325032407153215021327021707310 box27658_0_gram71_run0_eq (run_from_eq row27658Orientation.signs 32 9 0x3071732032b8b397b387b796b296b6837683928382718621762192709840b74097402130321086b9b397b796807376328132613282714051b621b690b17098402130732032106197b296b284b08492838073 box27658_0_gram71_run32_eq (box27658_0_gram71_run64_eq))

def box27658_0_gram71 : Tree 12 := .close 73 0x3071732032b8b397b387b796b296b6837683928382718621762192709840b74097402130321086b9b397b796807376328132613282714051b621b690b17098402130732032106197b296b284b08492838073607376328132b28182715071b690b29092704270b170917098409740213073203210b0845074b083807376536053615265325032407153215021327021707310
private theorem box27658_0_gram71_checked : box27658_0_gram71.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram70_left = true :=
  Tree.checkToFrom_close_eq box27658_0_gram71_run (by decide +kernel)

private def box27658_0_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram70_right.bind (run row27658Orientation.signs 22 0x6197763276217653615265326132b2815321b2909740b1403210b084b0838073827140719270327021707310))).map Grid.toRows)
private def box27658_0_gram72_run0 : Option (Grid 12) := box27658_0_gram72_run0Rows.map Grid.ofRows
private theorem box27658_0_gram72_run0_eq : (box27658_0_gram70_right.bind (run row27658Orientation.signs 22 0x6197763276217653615265326132b2815321b2909740b1403210b084b0838073827140719270327021707310)) = box27658_0_gram72_run0 := by decide +kernel

private theorem box27658_0_gram72_run : box27658_0_gram70_right.bind (run row27658Orientation.signs 22 0x6197763276217653615265326132b2815321b2909740b1403210b084b0838073827140719270327021707310) = box27658_0_gram72_run0 :=
  box27658_0_gram72_run0_eq

private def box27658_0_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram72_run0 0 0 1 7 (-70280737076744) false).map Grid.toRows)
private def box27658_0_gram72_left : Option (Grid 12) := box27658_0_gram72_leftRows.map Grid.ofRows
private theorem box27658_0_gram72_left_eq : splitChild? row27658Orientation.signs box27658_0_gram72_run0 0 0 1 7 (-70280737076744) false = box27658_0_gram72_left := by decide +kernel

private def box27658_0_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram72_run0 0 0 1 7 (-70280737076744) true).map Grid.toRows)
private def box27658_0_gram72_right : Option (Grid 12) := box27658_0_gram72_rightRows.map Grid.ofRows
private theorem box27658_0_gram72_right_eq : splitChild? row27658Orientation.signs box27658_0_gram72_run0 0 0 1 7 (-70280737076744) true = box27658_0_gram72_right := by decide +kernel

private def box27658_0_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram72_left.bind (run row27658Orientation.signs 32 0x81626152862165ba86b9b587b5a6b796b62165ba6197b296b1849174b6909270b17098409740b540b284b08480736073763265326132857154718271527142718071507140715321327021707310))).map Grid.toRows)
private def box27658_0_gram73_run0 : Option (Grid 12) := box27658_0_gram73_run0Rows.map Grid.ofRows
private theorem box27658_0_gram73_run0_eq : (box27658_0_gram72_left.bind (run row27658Orientation.signs 32 0x81626152862165ba86b9b587b5a6b796b62165ba6197b296b1849174b6909270b17098409740b540b284b08480736073763265326132857154718271527142718071507140715321327021707310)) = box27658_0_gram73_run0 := by decide +kernel

private def box27658_0_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram73_run0.bind (run row27658Orientation.signs 7 0x81626152862165ba86b9b587b5a6))).map Grid.toRows)
private def box27658_0_gram73_run32 : Option (Grid 12) := box27658_0_gram73_run32Rows.map Grid.ofRows
private theorem box27658_0_gram73_run32_eq : (box27658_0_gram73_run0.bind (run row27658Orientation.signs 7 0x81626152862165ba86b9b587b5a6)) = box27658_0_gram73_run32 := by decide +kernel

private theorem box27658_0_gram73_run : box27658_0_gram72_left.bind (run row27658Orientation.signs 39 0x81626152862165ba86b9b587b5a6b796b62165ba6197b296b1849174b6909270b17098409740b540b284b08480736073763265326132857154718271527142718071507140715321327021707310) = box27658_0_gram73_run32 :=
  run_from_eq row27658Orientation.signs 32 7 0x81626152862165ba86b9b587b5a6b796b62165ba6197b296b1849174b6909270b17098409740b540b284b08480736073763265326132857154718271527142718071507140715321327021707310 box27658_0_gram73_run0_eq (box27658_0_gram73_run32_eq)

def box27658_0_gram73 : Tree 12 := .close 39 0x81626152862165ba86b9b587b5a6b796b62165ba6197b296b1849174b6909270b17098409740b540b284b08480736073763265326132857154718271527142718071507140715321327021707310
private theorem box27658_0_gram73_checked : box27658_0_gram73.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram72_left = true :=
  Tree.checkToFrom_close_eq box27658_0_gram73_run (by decide +kernel)

private def box27658_0_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram72_right.bind (run row27658Orientation.signs 28 0x32b8b397b387b796b2968271b6217621b6909270b170b7409740b296b284b08480736073b643813261324371827140719231327021707310))).map Grid.toRows)
private def box27658_0_gram74_run0 : Option (Grid 12) := box27658_0_gram74_run0Rows.map Grid.ofRows
private theorem box27658_0_gram74_run0_eq : (box27658_0_gram72_right.bind (run row27658Orientation.signs 28 0x32b8b397b387b796b2968271b6217621b6909270b170b7409740b296b284b08480736073b643813261324371827140719231327021707310)) = box27658_0_gram74_run0 := by decide +kernel

private theorem box27658_0_gram74_run : box27658_0_gram72_right.bind (run row27658Orientation.signs 28 0x32b8b397b387b796b2968271b6217621b6909270b170b7409740b296b284b08480736073b643813261324371827140719231327021707310) = box27658_0_gram74_run0 :=
  box27658_0_gram74_run0_eq

def box27658_0_gram74 : Tree 12 := .close 28 0x32b8b397b387b796b2968271b6217621b6909270b170b7409740b296b284b08480736073b643813261324371827140719231327021707310
private theorem box27658_0_gram74_checked : box27658_0_gram74.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram72_right = true :=
  Tree.checkToFrom_close_eq box27658_0_gram74_run (by decide +kernel)

def box27658_0_gram72 : Tree 12 := .split 22 0x6197763276217653615265326132b2815321b2909740b1403210b084b0838073827140719270327021707310 1 7 (-70280737076744) box27658_0_gram73 box27658_0_gram74
private theorem box27658_0_gram72_checked : box27658_0_gram72.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram70_right = true :=
  Tree.checkToFrom_split_eq box27658_0_gram72_run box27658_0_gram72_left_eq box27658_0_gram72_right_eq box27658_0_gram73_checked box27658_0_gram74_checked

def box27658_0_gram70 : Tree 12 := .split 10 0x3210425121702130917454713270974097307310 0 7 (96974383498957) box27658_0_gram71 box27658_0_gram72
private theorem box27658_0_gram70_checked : box27658_0_gram70.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram54_right = true :=
  Tree.checkToFrom_split_eq box27658_0_gram70_run box27658_0_gram70_left_eq box27658_0_gram70_right_eq box27658_0_gram71_checked box27658_0_gram72_checked

def box27658_0_gram54 : Tree 12 := .split 0 0x0 1 7 (-81614908877311) box27658_0_gram55 box27658_0_gram70
theorem box27658_0_gram54_checked : box27658_0_gram54.checkToFrom row27658Orientation.signs (fun _ => false) box27658_0_gram46_right = true :=
  Tree.checkToFrom_split_eq box27658_0_gram54_run box27658_0_gram54_left_eq box27658_0_gram54_right_eq box27658_0_gram55_checked box27658_0_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
