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
private def box27658_6_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram92_right.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
private def box27658_6_gram98_run0 : Option (Grid 12) := box27658_6_gram98_run0Rows.map Grid.ofRows
private theorem box27658_6_gram98_run0_eq : (box27658_6_gram92_right.bind (run row27658Orientation.signs 1 0x8071)) = box27658_6_gram98_run0 := by decide +kernel

private theorem box27658_6_gram98_run : box27658_6_gram92_right.bind (run row27658Orientation.signs 1 0x8071) = box27658_6_gram98_run0 :=
  box27658_6_gram98_run0_eq

private def box27658_6_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram98_run0 0 0 1 7 (-78285928836312) false).map Grid.toRows)
private def box27658_6_gram98_left : Option (Grid 12) := box27658_6_gram98_leftRows.map Grid.ofRows
private theorem box27658_6_gram98_left_eq : splitChild? row27658Orientation.signs box27658_6_gram98_run0 0 0 1 7 (-78285928836312) false = box27658_6_gram98_left := by decide +kernel

private def box27658_6_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram98_run0 0 0 1 7 (-78285928836312) true).map Grid.toRows)
private def box27658_6_gram98_right : Option (Grid 12) := box27658_6_gram98_rightRows.map Grid.ofRows
private theorem box27658_6_gram98_right_eq : splitChild? row27658Orientation.signs box27658_6_gram98_run0 0 0 1 7 (-78285928836312) true = box27658_6_gram98_right := by decide +kernel

private def box27658_6_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram98_left.bind (run row27658Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27658_6_gram99_run0 : Option (Grid 12) := box27658_6_gram99_run0Rows.map Grid.ofRows
private theorem box27658_6_gram99_run0_eq : (box27658_6_gram98_left.bind (run row27658Orientation.signs 1 0x5471)) = box27658_6_gram99_run0 := by decide +kernel

private theorem box27658_6_gram99_run : box27658_6_gram98_left.bind (run row27658Orientation.signs 1 0x5471) = box27658_6_gram99_run0 :=
  box27658_6_gram99_run0_eq

private def box27658_6_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram99_run0 0 0 0 7 (101440701172968) false).map Grid.toRows)
private def box27658_6_gram99_left : Option (Grid 12) := box27658_6_gram99_leftRows.map Grid.ofRows
private theorem box27658_6_gram99_left_eq : splitChild? row27658Orientation.signs box27658_6_gram99_run0 0 0 0 7 (101440701172968) false = box27658_6_gram99_left := by decide +kernel

private def box27658_6_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram99_run0 0 0 0 7 (101440701172968) true).map Grid.toRows)
private def box27658_6_gram99_right : Option (Grid 12) := box27658_6_gram99_rightRows.map Grid.ofRows
private theorem box27658_6_gram99_right_eq : splitChild? row27658Orientation.signs box27658_6_gram99_run0 0 0 0 7 (101440701172968) true = box27658_6_gram99_right := by decide +kernel

private def box27658_6_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram99_left.bind (run row27658Orientation.signs 19 0x9540b28182715071b2909270b17097402130b0845074b0838073765342534371407132707310))).map Grid.toRows)
private def box27658_6_gram100_run0 : Option (Grid 12) := box27658_6_gram100_run0Rows.map Grid.ofRows
private theorem box27658_6_gram100_run0_eq : (box27658_6_gram99_left.bind (run row27658Orientation.signs 19 0x9540b28182715071b2909270b17097402130b0845074b0838073765342534371407132707310)) = box27658_6_gram100_run0 := by decide +kernel

private theorem box27658_6_gram100_run : box27658_6_gram99_left.bind (run row27658Orientation.signs 19 0x9540b28182715071b2909270b17097402130b0845074b0838073765342534371407132707310) = box27658_6_gram100_run0 :=
  box27658_6_gram100_run0_eq

private def box27658_6_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram100_run0 0 0 1 7 (-84108110911345) false).map Grid.toRows)
private def box27658_6_gram100_left : Option (Grid 12) := box27658_6_gram100_leftRows.map Grid.ofRows
private theorem box27658_6_gram100_left_eq : splitChild? row27658Orientation.signs box27658_6_gram100_run0 0 0 1 7 (-84108110911345) false = box27658_6_gram100_left := by decide +kernel

private def box27658_6_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram100_run0 0 0 1 7 (-84108110911345) true).map Grid.toRows)
private def box27658_6_gram100_right : Option (Grid 12) := box27658_6_gram100_rightRows.map Grid.ofRows
private theorem box27658_6_gram100_right_eq : splitChild? row27658Orientation.signs box27658_6_gram100_run0 0 0 1 7 (-84108110911345) true = box27658_6_gram100_right := by decide +kernel

private def box27658_6_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram100_left.bind (run row27658Orientation.signs 32 0xb296b6a59265b2846593956392539562635284718271b621954065bab29681939053b621987098409740b54095406197b296b284b184917492539053613240515341b6908270b1704350974095406120b084807360737632847154714371827152714271807150714071327021707310))).map Grid.toRows)
private def box27658_6_gram101_run0 : Option (Grid 12) := box27658_6_gram101_run0Rows.map Grid.ofRows
private theorem box27658_6_gram101_run0_eq : (box27658_6_gram100_left.bind (run row27658Orientation.signs 32 0xb296b6a59265b2846593956392539562635284718271b621954065bab29681939053b621987098409740b54095406197b296b284b184917492539053613240515341b6908270b1704350974095406120b084807360737632847154714371827152714271807150714071327021707310)) = box27658_6_gram101_run0 := by decide +kernel

private def box27658_6_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram101_run0.bind (run row27658Orientation.signs 24 0xb296b6a59265b2846593956392539562635284718271b621954065bab29681939053b621987098409740b54095406197))).map Grid.toRows)
private def box27658_6_gram101_run32 : Option (Grid 12) := box27658_6_gram101_run32Rows.map Grid.ofRows
private theorem box27658_6_gram101_run32_eq : (box27658_6_gram101_run0.bind (run row27658Orientation.signs 24 0xb296b6a59265b2846593956392539562635284718271b621954065bab29681939053b621987098409740b54095406197)) = box27658_6_gram101_run32 := by decide +kernel

private theorem box27658_6_gram101_run : box27658_6_gram100_left.bind (run row27658Orientation.signs 56 0xb296b6a59265b2846593956392539562635284718271b621954065bab29681939053b621987098409740b54095406197b296b284b184917492539053613240515341b6908270b1704350974095406120b084807360737632847154714371827152714271807150714071327021707310) = box27658_6_gram101_run32 :=
  run_from_eq row27658Orientation.signs 32 24 0xb296b6a59265b2846593956392539562635284718271b621954065bab29681939053b621987098409740b54095406197b296b284b184917492539053613240515341b6908270b1704350974095406120b084807360737632847154714371827152714271807150714071327021707310 box27658_6_gram101_run0_eq (box27658_6_gram101_run32_eq)

def box27658_6_gram101 : Tree 12 := .close 56 0xb296b6a59265b2846593956392539562635284718271b621954065bab29681939053b621987098409740b54095406197b296b284b184917492539053613240515341b6908270b1704350974095406120b084807360737632847154714371827152714271807150714071327021707310
private theorem box27658_6_gram101_checked : box27658_6_gram101.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram100_left = true :=
  Tree.checkToFrom_close_eq box27658_6_gram101_run (by decide +kernel)

private def box27658_6_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram100_right.bind (run row27658Orientation.signs 32 0x21b8b29692658163925395626352b15261528621954065ba86b9b296b621b5219840b296b184925390536132b621b690b170954061205310b296b284b0848073607392537632613284715471827152714271507140715321327021707310))).map Grid.toRows)
private def box27658_6_gram102_run0 : Option (Grid 12) := box27658_6_gram102_run0Rows.map Grid.ofRows
private theorem box27658_6_gram102_run0_eq : (box27658_6_gram100_right.bind (run row27658Orientation.signs 32 0x21b8b29692658163925395626352b15261528621954065ba86b9b296b621b5219840b296b184925390536132b621b690b170954061205310b296b284b0848073607392537632613284715471827152714271507140715321327021707310)) = box27658_6_gram102_run0 := by decide +kernel

private def box27658_6_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram102_run0.bind (run row27658Orientation.signs 15 0x21b8b29692658163925395626352b15261528621954065ba86b9b296b621))).map Grid.toRows)
private def box27658_6_gram102_run32 : Option (Grid 12) := box27658_6_gram102_run32Rows.map Grid.ofRows
private theorem box27658_6_gram102_run32_eq : (box27658_6_gram102_run0.bind (run row27658Orientation.signs 15 0x21b8b29692658163925395626352b15261528621954065ba86b9b296b621)) = box27658_6_gram102_run32 := by decide +kernel

private theorem box27658_6_gram102_run : box27658_6_gram100_right.bind (run row27658Orientation.signs 47 0x21b8b29692658163925395626352b15261528621954065ba86b9b296b621b5219840b296b184925390536132b621b690b170954061205310b296b284b0848073607392537632613284715471827152714271507140715321327021707310) = box27658_6_gram102_run32 :=
  run_from_eq row27658Orientation.signs 32 15 0x21b8b29692658163925395626352b15261528621954065ba86b9b296b621b5219840b296b184925390536132b621b690b170954061205310b296b284b0848073607392537632613284715471827152714271507140715321327021707310 box27658_6_gram102_run0_eq (box27658_6_gram102_run32_eq)

def box27658_6_gram102 : Tree 12 := .close 47 0x21b8b29692658163925395626352b15261528621954065ba86b9b296b621b5219840b296b184925390536132b621b690b170954061205310b296b284b0848073607392537632613284715471827152714271507140715321327021707310
private theorem box27658_6_gram102_checked : box27658_6_gram102.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram100_right = true :=
  Tree.checkToFrom_close_eq box27658_6_gram102_run (by decide +kernel)

def box27658_6_gram100 : Tree 12 := .split 19 0x9540b28182715071b2909270b17097402130b0845074b0838073765342534371407132707310 1 7 (-84108110911345) box27658_6_gram101 box27658_6_gram102
private theorem box27658_6_gram100_checked : box27658_6_gram100.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram99_left = true :=
  Tree.checkToFrom_split_eq box27658_6_gram100_run box27658_6_gram100_left_eq box27658_6_gram100_right_eq box27658_6_gram101_checked box27658_6_gram102_checked

private def box27658_6_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram99_right.bind (run row27658Orientation.signs 5 0xb3844350954080715071))).map Grid.toRows)
private def box27658_6_gram103_run0 : Option (Grid 12) := box27658_6_gram103_run0Rows.map Grid.ofRows
private theorem box27658_6_gram103_run0_eq : (box27658_6_gram99_right.bind (run row27658Orientation.signs 5 0xb3844350954080715071)) = box27658_6_gram103_run0 := by decide +kernel

private theorem box27658_6_gram103_run : box27658_6_gram99_right.bind (run row27658Orientation.signs 5 0xb3844350954080715071) = box27658_6_gram103_run0 :=
  box27658_6_gram103_run0_eq

private def box27658_6_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram103_run0 0 0 1 7 (-84108110911345) false).map Grid.toRows)
private def box27658_6_gram103_left : Option (Grid 12) := box27658_6_gram103_leftRows.map Grid.ofRows
private theorem box27658_6_gram103_left_eq : splitChild? row27658Orientation.signs box27658_6_gram103_run0 0 0 1 7 (-84108110911345) false = box27658_6_gram103_left := by decide +kernel

private def box27658_6_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram103_run0 0 0 1 7 (-84108110911345) true).map Grid.toRows)
private def box27658_6_gram103_right : Option (Grid 12) := box27658_6_gram103_rightRows.map Grid.ofRows
private theorem box27658_6_gram103_right_eq : splitChild? row27658Orientation.signs box27658_6_gram103_run0 0 0 1 7 (-84108110911345) true = box27658_6_gram103_right := by decide +kernel

private def box27658_6_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram103_left.bind (run row27658Orientation.signs 29 0x9174b1939740905395409175217490535041427095409140407153414031b384b184b084b0834253867276328471547143718071507132707310))).map Grid.toRows)
private def box27658_6_gram104_run0 : Option (Grid 12) := box27658_6_gram104_run0Rows.map Grid.ofRows
private theorem box27658_6_gram104_run0_eq : (box27658_6_gram103_left.bind (run row27658Orientation.signs 29 0x9174b1939740905395409175217490535041427095409140407153414031b384b184b084b0834253867276328471547143718071507132707310)) = box27658_6_gram104_run0 := by decide +kernel

private theorem box27658_6_gram104_run : box27658_6_gram103_left.bind (run row27658Orientation.signs 29 0x9174b1939740905395409175217490535041427095409140407153414031b384b184b084b0834253867276328471547143718071507132707310) = box27658_6_gram104_run0 :=
  box27658_6_gram104_run0_eq

private def box27658_6_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram104_run0 0 0 0 7 (107253314964896) false).map Grid.toRows)
private def box27658_6_gram104_left : Option (Grid 12) := box27658_6_gram104_leftRows.map Grid.ofRows
private theorem box27658_6_gram104_left_eq : splitChild? row27658Orientation.signs box27658_6_gram104_run0 0 0 0 7 (107253314964896) false = box27658_6_gram104_left := by decide +kernel

private def box27658_6_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram104_run0 0 0 0 7 (107253314964896) true).map Grid.toRows)
private def box27658_6_gram104_right : Option (Grid 12) := box27658_6_gram104_rightRows.map Grid.ofRows
private theorem box27658_6_gram104_right_eq : splitChild? row27658Orientation.signs box27658_6_gram104_run0 0 0 0 7 (107253314964896) true = box27658_6_gram104_right := by decide +kernel

private def box27658_6_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram104_left.bind (run row27658Orientation.signs 32 0x1053536265ba50715341b621b670b740b5406097b296b284b184b0845074b1938173807392536132b28143718271527142714071b290927032709170217097407310))).map Grid.toRows)
private def box27658_6_gram105_run0 : Option (Grid 12) := box27658_6_gram105_run0Rows.map Grid.ofRows
private theorem box27658_6_gram105_run0_eq : (box27658_6_gram104_left.bind (run row27658Orientation.signs 32 0x1053536265ba50715341b621b670b740b5406097b296b284b184b0845074b1938173807392536132b28143718271527142714071b290927032709170217097407310)) = box27658_6_gram105_run0 := by decide +kernel

private def box27658_6_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram105_run0.bind (run row27658Orientation.signs 1 0x1053))).map Grid.toRows)
private def box27658_6_gram105_run32 : Option (Grid 12) := box27658_6_gram105_run32Rows.map Grid.ofRows
private theorem box27658_6_gram105_run32_eq : (box27658_6_gram105_run0.bind (run row27658Orientation.signs 1 0x1053)) = box27658_6_gram105_run32 := by decide +kernel

private theorem box27658_6_gram105_run : box27658_6_gram104_left.bind (run row27658Orientation.signs 33 0x1053536265ba50715341b621b670b740b5406097b296b284b184b0845074b1938173807392536132b28143718271527142714071b290927032709170217097407310) = box27658_6_gram105_run32 :=
  run_from_eq row27658Orientation.signs 32 1 0x1053536265ba50715341b621b670b740b5406097b296b284b184b0845074b1938173807392536132b28143718271527142714071b290927032709170217097407310 box27658_6_gram105_run0_eq (box27658_6_gram105_run32_eq)

def box27658_6_gram105 : Tree 12 := .close 33 0x1053536265ba50715341b621b670b740b5406097b296b284b184b0845074b1938173807392536132b28143718271527142714071b290927032709170217097407310
private theorem box27658_6_gram105_checked : box27658_6_gram105.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram104_left = true :=
  Tree.checkToFrom_close_eq box27658_6_gram105_run (by decide +kernel)

private def box27658_6_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram104_right.bind (run row27658Orientation.signs 25 0x65ba61979174b59397409540905382715341b29092704270984097409540b384217476324371807150714071427032707310))).map Grid.toRows)
private def box27658_6_gram106_run0 : Option (Grid 12) := box27658_6_gram106_run0Rows.map Grid.ofRows
private theorem box27658_6_gram106_run0_eq : (box27658_6_gram104_right.bind (run row27658Orientation.signs 25 0x65ba61979174b59397409540905382715341b29092704270984097409540b384217476324371807150714071427032707310)) = box27658_6_gram106_run0 := by decide +kernel

private theorem box27658_6_gram106_run : box27658_6_gram104_right.bind (run row27658Orientation.signs 25 0x65ba61979174b59397409540905382715341b29092704270984097409540b384217476324371807150714071427032707310) = box27658_6_gram106_run0 :=
  box27658_6_gram106_run0_eq

private def box27658_6_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram106_run0 0 0 1 7 (-87019201948862) false).map Grid.toRows)
private def box27658_6_gram106_left : Option (Grid 12) := box27658_6_gram106_leftRows.map Grid.ofRows
private theorem box27658_6_gram106_left_eq : splitChild? row27658Orientation.signs box27658_6_gram106_run0 0 0 1 7 (-87019201948862) false = box27658_6_gram106_left := by decide +kernel

private def box27658_6_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram106_run0 0 0 1 7 (-87019201948862) true).map Grid.toRows)
private def box27658_6_gram106_right : Option (Grid 12) := box27658_6_gram106_rightRows.map Grid.ofRows
private theorem box27658_6_gram106_right_eq : splitChild? row27658Orientation.signs box27658_6_gram106_run0 0 0 1 7 (-87019201948862) true = box27658_6_gram106_right := by decide +kernel

private def box27658_6_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram106_left.bind (run row27658Orientation.signs 20 0x65bab5a6b6a5b695b59365325271534121709540b384217450749053547143715071407132707310))).map Grid.toRows)
private def box27658_6_gram107_run0 : Option (Grid 12) := box27658_6_gram107_run0Rows.map Grid.ofRows
private theorem box27658_6_gram107_run0_eq : (box27658_6_gram106_left.bind (run row27658Orientation.signs 20 0x65bab5a6b6a5b695b59365325271534121709540b384217450749053547143715071407132707310)) = box27658_6_gram107_run0 := by decide +kernel

private theorem box27658_6_gram107_run : box27658_6_gram106_left.bind (run row27658Orientation.signs 20 0x65bab5a6b6a5b695b59365325271534121709540b384217450749053547143715071407132707310) = box27658_6_gram107_run0 :=
  box27658_6_gram107_run0_eq

def box27658_6_gram107 : Tree 12 := .close 20 0x65bab5a6b6a5b695b59365325271534121709540b384217450749053547143715071407132707310
private theorem box27658_6_gram107_checked : box27658_6_gram107.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram106_left = true :=
  Tree.checkToFrom_close_eq box27658_6_gram107_run (by decide +kernel)

private def box27658_6_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram106_right.bind (run row27658Orientation.signs 32 0xb296b6a5b684b284b593b683925365328471647182715341b670b740954065ba86b96097b6a5b695b384b0848673817380738632763265326132b28198718671847154714371827152714271507140718621327021707310))).map Grid.toRows)
private def box27658_6_gram108_run0 : Option (Grid 12) := box27658_6_gram108_run0Rows.map Grid.ofRows
private theorem box27658_6_gram108_run0_eq : (box27658_6_gram106_right.bind (run row27658Orientation.signs 32 0xb296b6a5b684b284b593b683925365328471647182715341b670b740954065ba86b96097b6a5b695b384b0848673817380738632763265326132b28198718671847154714371827152714271507140718621327021707310)) = box27658_6_gram108_run0 := by decide +kernel

private def box27658_6_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram108_run0.bind (run row27658Orientation.signs 12 0xb296b6a5b684b284b593b683925365328471647182715341))).map Grid.toRows)
private def box27658_6_gram108_run32 : Option (Grid 12) := box27658_6_gram108_run32Rows.map Grid.ofRows
private theorem box27658_6_gram108_run32_eq : (box27658_6_gram108_run0.bind (run row27658Orientation.signs 12 0xb296b6a5b684b284b593b683925365328471647182715341)) = box27658_6_gram108_run32 := by decide +kernel

private theorem box27658_6_gram108_run : box27658_6_gram106_right.bind (run row27658Orientation.signs 44 0xb296b6a5b684b284b593b683925365328471647182715341b670b740954065ba86b96097b6a5b695b384b0848673817380738632763265326132b28198718671847154714371827152714271507140718621327021707310) = box27658_6_gram108_run32 :=
  run_from_eq row27658Orientation.signs 32 12 0xb296b6a5b684b284b593b683925365328471647182715341b670b740954065ba86b96097b6a5b695b384b0848673817380738632763265326132b28198718671847154714371827152714271507140718621327021707310 box27658_6_gram108_run0_eq (box27658_6_gram108_run32_eq)

def box27658_6_gram108 : Tree 12 := .close 44 0xb296b6a5b684b284b593b683925365328471647182715341b670b740954065ba86b96097b6a5b695b384b0848673817380738632763265326132b28198718671847154714371827152714271507140718621327021707310
private theorem box27658_6_gram108_checked : box27658_6_gram108.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram106_right = true :=
  Tree.checkToFrom_close_eq box27658_6_gram108_run (by decide +kernel)

def box27658_6_gram106 : Tree 12 := .split 25 0x65ba61979174b59397409540905382715341b29092704270984097409540b384217476324371807150714071427032707310 1 7 (-87019201948862) box27658_6_gram107 box27658_6_gram108
private theorem box27658_6_gram106_checked : box27658_6_gram106.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram104_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram106_run box27658_6_gram106_left_eq box27658_6_gram106_right_eq box27658_6_gram107_checked box27658_6_gram108_checked

def box27658_6_gram104 : Tree 12 := .split 29 0x9174b1939740905395409175217490535041427095409140407153414031b384b184b084b0834253867276328471547143718071507132707310 0 7 (107253314964896) box27658_6_gram105 box27658_6_gram106
private theorem box27658_6_gram104_checked : box27658_6_gram104.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram103_left = true :=
  Tree.checkToFrom_split_eq box27658_6_gram104_run box27658_6_gram104_left_eq box27658_6_gram104_right_eq box27658_6_gram105_checked box27658_6_gram106_checked

private def box27658_6_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram103_right.bind (run row27658Orientation.signs 32 0x917497409053954090539540b384905353414350b5409540b28182715071b290b17021702130b0845074b0838073925342538471547153714371407132707310))).map Grid.toRows)
private def box27658_6_gram109_run0 : Option (Grid 12) := box27658_6_gram109_run0Rows.map Grid.ofRows
private theorem box27658_6_gram109_run0_eq : (box27658_6_gram103_right.bind (run row27658Orientation.signs 32 0x917497409053954090539540b384905353414350b5409540b28182715071b290b17021702130b0845074b0838073925342538471547153714371407132707310)) = box27658_6_gram109_run0 := by decide +kernel

private theorem box27658_6_gram109_run : box27658_6_gram103_right.bind (run row27658Orientation.signs 32 0x917497409053954090539540b384905353414350b5409540b28182715071b290b17021702130b0845074b0838073925342538471547153714371407132707310) = box27658_6_gram109_run0 :=
  box27658_6_gram109_run0_eq

private def box27658_6_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram109_run0 0 0 0 7 (107253314964896) false).map Grid.toRows)
private def box27658_6_gram109_left : Option (Grid 12) := box27658_6_gram109_leftRows.map Grid.ofRows
private theorem box27658_6_gram109_left_eq : splitChild? row27658Orientation.signs box27658_6_gram109_run0 0 0 0 7 (107253314964896) false = box27658_6_gram109_left := by decide +kernel

private def box27658_6_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram109_run0 0 0 0 7 (107253314964896) true).map Grid.toRows)
private def box27658_6_gram109_right : Option (Grid 12) := box27658_6_gram109_rightRows.map Grid.ofRows
private theorem box27658_6_gram109_right_eq : splitChild? row27658Orientation.signs box27658_6_gram109_run0 0 0 0 7 (107253314964896) true = box27658_6_gram109_right := by decide +kernel

private def box27658_6_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram109_left.bind (run row27658Orientation.signs 31 0xb296b6a5b284925365328471b62153218270b54065bab296b284b184b084b193b673807392537632813261328271527142714071327091702170b7407310))).map Grid.toRows)
private def box27658_6_gram110_run0 : Option (Grid 12) := box27658_6_gram110_run0Rows.map Grid.ofRows
private theorem box27658_6_gram110_run0_eq : (box27658_6_gram109_left.bind (run row27658Orientation.signs 31 0xb296b6a5b284925365328471b62153218270b54065bab296b284b184b084b193b673807392537632813261328271527142714071327091702170b7407310)) = box27658_6_gram110_run0 := by decide +kernel

private theorem box27658_6_gram110_run : box27658_6_gram109_left.bind (run row27658Orientation.signs 31 0xb296b6a5b284925365328471b62153218270b54065bab296b284b184b084b193b673807392537632813261328271527142714071327091702170b7407310) = box27658_6_gram110_run0 :=
  box27658_6_gram110_run0_eq

def box27658_6_gram110 : Tree 12 := .close 31 0xb296b6a5b284925365328471b62153218270b54065bab296b284b184b084b193b673807392537632813261328271527142714071327091702170b7407310
private theorem box27658_6_gram110_checked : box27658_6_gram110.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram109_left = true :=
  Tree.checkToFrom_close_eq box27658_6_gram110_run (by decide +kernel)

private def box27658_6_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram109_right.bind (run row27658Orientation.signs 32 0x21b8b296b176b6a5b184925361526532813284715321b6708270b740b5409540813065bab084b673807360737632613252718071507140713270b1702170b7407310))).map Grid.toRows)
private def box27658_6_gram111_run0 : Option (Grid 12) := box27658_6_gram111_run0Rows.map Grid.ofRows
private theorem box27658_6_gram111_run0_eq : (box27658_6_gram109_right.bind (run row27658Orientation.signs 32 0x21b8b296b176b6a5b184925361526532813284715321b6708270b740b5409540813065bab084b673807360737632613252718071507140713270b1702170b7407310)) = box27658_6_gram111_run0 := by decide +kernel

private def box27658_6_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram111_run0.bind (run row27658Orientation.signs 1 0x21b8))).map Grid.toRows)
private def box27658_6_gram111_run32 : Option (Grid 12) := box27658_6_gram111_run32Rows.map Grid.ofRows
private theorem box27658_6_gram111_run32_eq : (box27658_6_gram111_run0.bind (run row27658Orientation.signs 1 0x21b8)) = box27658_6_gram111_run32 := by decide +kernel

private theorem box27658_6_gram111_run : box27658_6_gram109_right.bind (run row27658Orientation.signs 33 0x21b8b296b176b6a5b184925361526532813284715321b6708270b740b5409540813065bab084b673807360737632613252718071507140713270b1702170b7407310) = box27658_6_gram111_run32 :=
  run_from_eq row27658Orientation.signs 32 1 0x21b8b296b176b6a5b184925361526532813284715321b6708270b740b5409540813065bab084b673807360737632613252718071507140713270b1702170b7407310 box27658_6_gram111_run0_eq (box27658_6_gram111_run32_eq)

def box27658_6_gram111 : Tree 12 := .close 33 0x21b8b296b176b6a5b184925361526532813284715321b6708270b740b5409540813065bab084b673807360737632613252718071507140713270b1702170b7407310
private theorem box27658_6_gram111_checked : box27658_6_gram111.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram109_right = true :=
  Tree.checkToFrom_close_eq box27658_6_gram111_run (by decide +kernel)

def box27658_6_gram109 : Tree 12 := .split 32 0x917497409053954090539540b384905353414350b5409540b28182715071b290b17021702130b0845074b0838073925342538471547153714371407132707310 0 7 (107253314964896) box27658_6_gram110 box27658_6_gram111
private theorem box27658_6_gram109_checked : box27658_6_gram109.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram103_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram109_run box27658_6_gram109_left_eq box27658_6_gram109_right_eq box27658_6_gram110_checked box27658_6_gram111_checked

def box27658_6_gram103 : Tree 12 := .split 5 0xb3844350954080715071 1 7 (-84108110911345) box27658_6_gram104 box27658_6_gram109
private theorem box27658_6_gram103_checked : box27658_6_gram103.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram99_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram103_run box27658_6_gram103_left_eq box27658_6_gram103_right_eq box27658_6_gram104_checked box27658_6_gram109_checked

def box27658_6_gram99 : Tree 12 := .split 1 0x5471 0 7 (101440701172968) box27658_6_gram100 box27658_6_gram103
private theorem box27658_6_gram99_checked : box27658_6_gram99.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram98_left = true :=
  Tree.checkToFrom_split_eq box27658_6_gram99_run box27658_6_gram99_left_eq box27658_6_gram99_right_eq box27658_6_gram100_checked box27658_6_gram103_checked

private def box27658_6_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram98_right.bind (run row27658Orientation.signs 10 0x6197917497402130765354714071327097307310))).map Grid.toRows)
private def box27658_6_gram112_run0 : Option (Grid 12) := box27658_6_gram112_run0Rows.map Grid.ofRows
private theorem box27658_6_gram112_run0_eq : (box27658_6_gram98_right.bind (run row27658Orientation.signs 10 0x6197917497402130765354714071327097307310)) = box27658_6_gram112_run0 := by decide +kernel

private theorem box27658_6_gram112_run : box27658_6_gram98_right.bind (run row27658Orientation.signs 10 0x6197917497402130765354714071327097307310) = box27658_6_gram112_run0 :=
  box27658_6_gram112_run0_eq

private def box27658_6_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram112_run0 0 0 0 7 (101440701172968) false).map Grid.toRows)
private def box27658_6_gram112_left : Option (Grid 12) := box27658_6_gram112_leftRows.map Grid.ofRows
private theorem box27658_6_gram112_left_eq : splitChild? row27658Orientation.signs box27658_6_gram112_run0 0 0 0 7 (101440701172968) false = box27658_6_gram112_left := by decide +kernel

private def box27658_6_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram112_run0 0 0 0 7 (101440701172968) true).map Grid.toRows)
private def box27658_6_gram112_right : Option (Grid 12) := box27658_6_gram112_rightRows.map Grid.ofRows
private theorem box27658_6_gram112_right_eq : splitChild? row27658Orientation.signs box27658_6_gram112_run0 0 0 0 7 (101440701172968) true = box27658_6_gram112_right := by decide +kernel

private def box27658_6_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram112_left.bind (run row27658Orientation.signs 32 0x21b8b296b1a59265a1658193a1b291b2b1826152813282718261b52165bab187b296a2659265b28481636152b721b6218621b52165bab187b2966152b721b621b52165ba86b9b296b1849253813261328271b621b54095406197b296b284b18476328132b28150715321b690b2909270b17091709840b74097403210b0845074b0838073607376328271527142714071425192317621327021707310))).map Grid.toRows)
private def box27658_6_gram113_run0 : Option (Grid 12) := box27658_6_gram113_run0Rows.map Grid.ofRows
private theorem box27658_6_gram113_run0_eq : (box27658_6_gram112_left.bind (run row27658Orientation.signs 32 0x21b8b296b1a59265a1658193a1b291b2b1826152813282718261b52165bab187b296a2659265b28481636152b721b6218621b52165bab187b2966152b721b621b52165ba86b9b296b1849253813261328271b621b54095406197b296b284b18476328132b28150715321b690b2909270b17091709840b74097403210b0845074b0838073607376328271527142714071425192317621327021707310)) = box27658_6_gram113_run0 := by decide +kernel

private def box27658_6_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram113_run0.bind (run row27658Orientation.signs 32 0x21b8b296b1a59265a1658193a1b291b2b1826152813282718261b52165bab187b296a2659265b28481636152b721b6218621b52165bab187b2966152b721b621b52165ba86b9b296b1849253813261328271b621b54095406197b296))).map Grid.toRows)
private def box27658_6_gram113_run32 : Option (Grid 12) := box27658_6_gram113_run32Rows.map Grid.ofRows
private theorem box27658_6_gram113_run32_eq : (box27658_6_gram113_run0.bind (run row27658Orientation.signs 32 0x21b8b296b1a59265a1658193a1b291b2b1826152813282718261b52165bab187b296a2659265b28481636152b721b6218621b52165bab187b2966152b721b621b52165ba86b9b296b1849253813261328271b621b54095406197b296)) = box27658_6_gram113_run32 := by decide +kernel

private def box27658_6_gram113_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram113_run32.bind (run row27658Orientation.signs 14 0x21b8b296b1a59265a1658193a1b291b2b1826152813282718261b521))).map Grid.toRows)
private def box27658_6_gram113_run64 : Option (Grid 12) := box27658_6_gram113_run64Rows.map Grid.ofRows
private theorem box27658_6_gram113_run64_eq : (box27658_6_gram113_run32.bind (run row27658Orientation.signs 14 0x21b8b296b1a59265a1658193a1b291b2b1826152813282718261b521)) = box27658_6_gram113_run64 := by decide +kernel

private theorem box27658_6_gram113_run : box27658_6_gram112_left.bind (run row27658Orientation.signs 78 0x21b8b296b1a59265a1658193a1b291b2b1826152813282718261b52165bab187b296a2659265b28481636152b721b6218621b52165bab187b2966152b721b621b52165ba86b9b296b1849253813261328271b621b54095406197b296b284b18476328132b28150715321b690b2909270b17091709840b74097403210b0845074b0838073607376328271527142714071425192317621327021707310) = box27658_6_gram113_run64 :=
  run_from_eq row27658Orientation.signs 32 46 0x21b8b296b1a59265a1658193a1b291b2b1826152813282718261b52165bab187b296a2659265b28481636152b721b6218621b52165bab187b2966152b721b621b52165ba86b9b296b1849253813261328271b621b54095406197b296b284b18476328132b28150715321b690b2909270b17091709840b74097403210b0845074b0838073607376328271527142714071425192317621327021707310 box27658_6_gram113_run0_eq (run_from_eq row27658Orientation.signs 32 14 0x21b8b296b1a59265a1658193a1b291b2b1826152813282718261b52165bab187b296a2659265b28481636152b721b6218621b52165bab187b2966152b721b621b52165ba86b9b296b1849253813261328271b621b54095406197b296 box27658_6_gram113_run32_eq (box27658_6_gram113_run64_eq))

def box27658_6_gram113 : Tree 12 := .close 78 0x21b8b296b1a59265a1658193a1b291b2b1826152813282718261b52165bab187b296a2659265b28481636152b721b6218621b52165bab187b2966152b721b621b52165ba86b9b296b1849253813261328271b621b54095406197b296b284b18476328132b28150715321b690b2909270b17091709840b74097403210b0845074b0838073607376328271527142714071425192317621327021707310
private theorem box27658_6_gram113_checked : box27658_6_gram113.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram112_left = true :=
  Tree.checkToFrom_close_eq box27658_6_gram113_run (by decide +kernel)

private def box27658_6_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram112_right.bind (run row27658Orientation.signs 20 0x95406197b2815071b2909270b1709740b397b0845074b08380737632827140714251327021707310))).map Grid.toRows)
private def box27658_6_gram114_run0 : Option (Grid 12) := box27658_6_gram114_run0Rows.map Grid.ofRows
private theorem box27658_6_gram114_run0_eq : (box27658_6_gram112_right.bind (run row27658Orientation.signs 20 0x95406197b2815071b2909270b1709740b397b0845074b08380737632827140714251327021707310)) = box27658_6_gram114_run0 := by decide +kernel

private theorem box27658_6_gram114_run : box27658_6_gram112_right.bind (run row27658Orientation.signs 20 0x95406197b2815071b2909270b1709740b397b0845074b08380737632827140714251327021707310) = box27658_6_gram114_run0 :=
  box27658_6_gram114_run0_eq

private def box27658_6_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram114_run0 0 0 1 7 (-72463746761279) false).map Grid.toRows)
private def box27658_6_gram114_left : Option (Grid 12) := box27658_6_gram114_leftRows.map Grid.ofRows
private theorem box27658_6_gram114_left_eq : splitChild? row27658Orientation.signs box27658_6_gram114_run0 0 0 1 7 (-72463746761279) false = box27658_6_gram114_left := by decide +kernel

private def box27658_6_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram114_run0 0 0 1 7 (-72463746761279) true).map Grid.toRows)
private def box27658_6_gram114_right : Option (Grid 12) := box27658_6_gram114_rightRows.map Grid.ofRows
private theorem box27658_6_gram114_right_eq : splitChild? row27658Orientation.signs box27658_6_gram114_run0 0 0 1 7 (-72463746761279) true = box27658_6_gram114_right := by decide +kernel

private def box27658_6_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram114_left.bind (run row27658Orientation.signs 32 0x21b8b1a6b2969265a165816363526152b6218621954065ba86b96197b296b1849174819392539053b6219840974095406197b296b1849174b673925390536532b170b7409740b54095405310b284b0848073905376326132847154718271527142718071507140715321327021707310))).map Grid.toRows)
private def box27658_6_gram115_run0 : Option (Grid 12) := box27658_6_gram115_run0Rows.map Grid.ofRows
private theorem box27658_6_gram115_run0_eq : (box27658_6_gram114_left.bind (run row27658Orientation.signs 32 0x21b8b1a6b2969265a165816363526152b6218621954065ba86b96197b296b1849174819392539053b6219840974095406197b296b1849174b673925390536532b170b7409740b54095405310b284b0848073905376326132847154718271527142718071507140715321327021707310)) = box27658_6_gram115_run0 := by decide +kernel

private def box27658_6_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram115_run0.bind (run row27658Orientation.signs 24 0x21b8b1a6b2969265a165816363526152b6218621954065ba86b96197b296b1849174819392539053b621984097409540))).map Grid.toRows)
private def box27658_6_gram115_run32 : Option (Grid 12) := box27658_6_gram115_run32Rows.map Grid.ofRows
private theorem box27658_6_gram115_run32_eq : (box27658_6_gram115_run0.bind (run row27658Orientation.signs 24 0x21b8b1a6b2969265a165816363526152b6218621954065ba86b96197b296b1849174819392539053b621984097409540)) = box27658_6_gram115_run32 := by decide +kernel

private theorem box27658_6_gram115_run : box27658_6_gram114_left.bind (run row27658Orientation.signs 56 0x21b8b1a6b2969265a165816363526152b6218621954065ba86b96197b296b1849174819392539053b6219840974095406197b296b1849174b673925390536532b170b7409740b54095405310b284b0848073905376326132847154718271527142718071507140715321327021707310) = box27658_6_gram115_run32 :=
  run_from_eq row27658Orientation.signs 32 24 0x21b8b1a6b2969265a165816363526152b6218621954065ba86b96197b296b1849174819392539053b6219840974095406197b296b1849174b673925390536532b170b7409740b54095405310b284b0848073905376326132847154718271527142718071507140715321327021707310 box27658_6_gram115_run0_eq (box27658_6_gram115_run32_eq)

def box27658_6_gram115 : Tree 12 := .close 56 0x21b8b1a6b2969265a165816363526152b6218621954065ba86b96197b296b1849174819392539053b6219840974095406197b296b1849174b673925390536532b170b7409740b54095405310b284b0848073905376326132847154718271527142718071507140715321327021707310
private theorem box27658_6_gram115_checked : box27658_6_gram115.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram114_left = true :=
  Tree.checkToFrom_close_eq box27658_6_gram115_run (by decide +kernel)

private def box27658_6_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram114_right.bind (run row27658Orientation.signs 32 0x10838163804384b243b281b2b482b382b1826352615282b18271862165ba86b9b397b387b187b296b284b1749253813284718271b721b621b52195406197b296b284b184917492539053813284718271b6217621b690b1709840b740974095405310b296b284b0848073607392539053b6438132613254714371827152714271507140715321327021707310))).map Grid.toRows)
private def box27658_6_gram116_run0 : Option (Grid 12) := box27658_6_gram116_run0Rows.map Grid.ofRows
private theorem box27658_6_gram116_run0_eq : (box27658_6_gram114_right.bind (run row27658Orientation.signs 32 0x10838163804384b243b281b2b482b382b1826352615282b18271862165ba86b9b397b387b187b296b284b1749253813284718271b721b621b52195406197b296b284b184917492539053813284718271b6217621b690b1709840b740974095405310b296b284b0848073607392539053b6438132613254714371827152714271507140715321327021707310)) = box27658_6_gram116_run0 := by decide +kernel

private def box27658_6_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram116_run0.bind (run row27658Orientation.signs 32 0x10838163804384b243b281b2b482b382b1826352615282b18271862165ba86b9b397b387b187b296b284b1749253813284718271b721b621b52195406197b296b284b1849174925390538132))).map Grid.toRows)
private def box27658_6_gram116_run32 : Option (Grid 12) := box27658_6_gram116_run32Rows.map Grid.ofRows
private theorem box27658_6_gram116_run32_eq : (box27658_6_gram116_run0.bind (run row27658Orientation.signs 32 0x10838163804384b243b281b2b482b382b1826352615282b18271862165ba86b9b397b387b187b296b284b1749253813284718271b721b621b52195406197b296b284b1849174925390538132)) = box27658_6_gram116_run32 := by decide +kernel

private def box27658_6_gram116_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram116_run32.bind (run row27658Orientation.signs 6 0x10838163804384b243b281b2))).map Grid.toRows)
private def box27658_6_gram116_run64 : Option (Grid 12) := box27658_6_gram116_run64Rows.map Grid.ofRows
private theorem box27658_6_gram116_run64_eq : (box27658_6_gram116_run32.bind (run row27658Orientation.signs 6 0x10838163804384b243b281b2)) = box27658_6_gram116_run64 := by decide +kernel

private theorem box27658_6_gram116_run : box27658_6_gram114_right.bind (run row27658Orientation.signs 70 0x10838163804384b243b281b2b482b382b1826352615282b18271862165ba86b9b397b387b187b296b284b1749253813284718271b721b621b52195406197b296b284b184917492539053813284718271b6217621b690b1709840b740974095405310b296b284b0848073607392539053b6438132613254714371827152714271507140715321327021707310) = box27658_6_gram116_run64 :=
  run_from_eq row27658Orientation.signs 32 38 0x10838163804384b243b281b2b482b382b1826352615282b18271862165ba86b9b397b387b187b296b284b1749253813284718271b721b621b52195406197b296b284b184917492539053813284718271b6217621b690b1709840b740974095405310b296b284b0848073607392539053b6438132613254714371827152714271507140715321327021707310 box27658_6_gram116_run0_eq (run_from_eq row27658Orientation.signs 32 6 0x10838163804384b243b281b2b482b382b1826352615282b18271862165ba86b9b397b387b187b296b284b1749253813284718271b721b621b52195406197b296b284b1849174925390538132 box27658_6_gram116_run32_eq (box27658_6_gram116_run64_eq))

def box27658_6_gram116 : Tree 12 := .close 70 0x10838163804384b243b281b2b482b382b1826352615282b18271862165ba86b9b397b387b187b296b284b1749253813284718271b721b621b52195406197b296b284b184917492539053813284718271b6217621b690b1709840b740974095405310b296b284b0848073607392539053b6438132613254714371827152714271507140715321327021707310
private theorem box27658_6_gram116_checked : box27658_6_gram116.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram114_right = true :=
  Tree.checkToFrom_close_eq box27658_6_gram116_run (by decide +kernel)

def box27658_6_gram114 : Tree 12 := .split 20 0x95406197b2815071b2909270b1709740b397b0845074b08380737632827140714251327021707310 1 7 (-72463746761279) box27658_6_gram115 box27658_6_gram116
private theorem box27658_6_gram114_checked : box27658_6_gram114.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram112_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram114_run box27658_6_gram114_left_eq box27658_6_gram114_right_eq box27658_6_gram115_checked box27658_6_gram116_checked

def box27658_6_gram112 : Tree 12 := .split 10 0x6197917497402130765354714071327097307310 0 7 (101440701172968) box27658_6_gram113 box27658_6_gram114
private theorem box27658_6_gram112_checked : box27658_6_gram112.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram98_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram112_run box27658_6_gram112_left_eq box27658_6_gram112_right_eq box27658_6_gram113_checked box27658_6_gram114_checked

def box27658_6_gram98 : Tree 12 := .split 1 0x8071 1 7 (-78285928836312) box27658_6_gram99 box27658_6_gram112
theorem box27658_6_gram98_checked : box27658_6_gram98.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram92_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram98_run box27658_6_gram98_left_eq box27658_6_gram98_right_eq box27658_6_gram99_checked box27658_6_gram112_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
