module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.Bounds

/-! # Gram checks for row 27658 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_12_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram134_right.bind (run row27658Orientation.signs 1 0x7653))).map Grid.toRows)
private def box27658_12_gram154_run0 : Option (Grid 12) := box27658_12_gram154_run0Rows.map Grid.ofRows
private theorem box27658_12_gram154_run0_eq : (box27658_12_gram134_right.bind (run row27658Orientation.signs 1 0x7653)) = box27658_12_gram154_run0 := by decide +kernel

private theorem box27658_12_gram154_run : box27658_12_gram134_right.bind (run row27658Orientation.signs 1 0x7653) = box27658_12_gram154_run0 :=
  box27658_12_gram154_run0_eq

private def box27658_12_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram154_run0 0 0 0 7 (102827631686452) false).map Grid.toRows)
private def box27658_12_gram154_left : Option (Grid 12) := box27658_12_gram154_leftRows.map Grid.ofRows
private theorem box27658_12_gram154_left_eq : splitChild? row27658Orientation.signs box27658_12_gram154_run0 0 0 0 7 (102827631686452) false = box27658_12_gram154_left := by decide +kernel

private def box27658_12_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram154_run0 0 0 0 7 (102827631686452) true).map Grid.toRows)
private def box27658_12_gram154_right : Option (Grid 12) := box27658_12_gram154_rightRows.map Grid.ofRows
private theorem box27658_12_gram154_right_eq : splitChild? row27658Orientation.signs box27658_12_gram154_run0 0 0 0 7 (102827631686452) true = box27658_12_gram154_right := by decide +kernel

private def box27658_12_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram154_left.bind (run row27658Orientation.signs 18 0xb281b290927082704270b17042302130b0845074b0838073437140713270974097307310))).map Grid.toRows)
private def box27658_12_gram155_run0 : Option (Grid 12) := box27658_12_gram155_run0Rows.map Grid.ofRows
private theorem box27658_12_gram155_run0_eq : (box27658_12_gram154_left.bind (run row27658Orientation.signs 18 0xb281b290927082704270b17042302130b0845074b0838073437140713270974097307310)) = box27658_12_gram155_run0 := by decide +kernel

private theorem box27658_12_gram155_run : box27658_12_gram154_left.bind (run row27658Orientation.signs 18 0xb281b290927082704270b17042302130b0845074b0838073437140713270974097307310) = box27658_12_gram155_run0 :=
  box27658_12_gram155_run0_eq

private def box27658_12_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram155_run0 0 0 1 7 (-76395330172831) false).map Grid.toRows)
private def box27658_12_gram155_left : Option (Grid 12) := box27658_12_gram155_leftRows.map Grid.ofRows
private theorem box27658_12_gram155_left_eq : splitChild? row27658Orientation.signs box27658_12_gram155_run0 0 0 1 7 (-76395330172831) false = box27658_12_gram155_left := by decide +kernel

private def box27658_12_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram155_run0 0 0 1 7 (-76395330172831) true).map Grid.toRows)
private def box27658_12_gram155_right : Option (Grid 12) := box27658_12_gram155_rightRows.map Grid.ofRows
private theorem box27658_12_gram155_right_eq : splitChild? row27658Orientation.signs box27658_12_gram155_run0 0 0 1 7 (-76395330172831) true = box27658_12_gram155_right := by decide +kernel

private def box27658_12_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram155_left.bind (run row27658Orientation.signs 8 0xb0848073847154718271807140717310))).map Grid.toRows)
private def box27658_12_gram156_run0 : Option (Grid 12) := box27658_12_gram156_run0Rows.map Grid.ofRows
private theorem box27658_12_gram156_run0_eq : (box27658_12_gram155_left.bind (run row27658Orientation.signs 8 0xb0848073847154718271807140717310)) = box27658_12_gram156_run0 := by decide +kernel

private theorem box27658_12_gram156_run : box27658_12_gram155_left.bind (run row27658Orientation.signs 8 0xb0848073847154718271807140717310) = box27658_12_gram156_run0 :=
  box27658_12_gram156_run0_eq

private def box27658_12_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram156_run0 0 0 0 7 (97381955243452) false).map Grid.toRows)
private def box27658_12_gram156_left : Option (Grid 12) := box27658_12_gram156_leftRows.map Grid.ofRows
private theorem box27658_12_gram156_left_eq : splitChild? row27658Orientation.signs box27658_12_gram156_run0 0 0 0 7 (97381955243452) false = box27658_12_gram156_left := by decide +kernel

private def box27658_12_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram156_run0 0 0 0 7 (97381955243452) true).map Grid.toRows)
private def box27658_12_gram156_right : Option (Grid 12) := box27658_12_gram156_rightRows.map Grid.ofRows
private theorem box27658_12_gram156_right_eq : splitChild? row27658Orientation.signs box27658_12_gram156_run0 0 0 0 7 (97381955243452) true = box27658_12_gram156_right := by decide +kernel

private def box27658_12_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram156_left.bind (run row27658Orientation.signs 29 0xb48282b1b2818471b296b18492538132b6218470827095405310b296b284b184817380739253613282715271427150713270b170217095407310))).map Grid.toRows)
private def box27658_12_gram157_run0 : Option (Grid 12) := box27658_12_gram157_run0Rows.map Grid.ofRows
private theorem box27658_12_gram157_run0_eq : (box27658_12_gram156_left.bind (run row27658Orientation.signs 29 0xb48282b1b2818471b296b18492538132b6218470827095405310b296b284b184817380739253613282715271427150713270b170217095407310)) = box27658_12_gram157_run0 := by decide +kernel

private theorem box27658_12_gram157_run : box27658_12_gram156_left.bind (run row27658Orientation.signs 29 0xb48282b1b2818471b296b18492538132b6218470827095405310b296b284b184817380739253613282715271427150713270b170217095407310) = box27658_12_gram157_run0 :=
  box27658_12_gram157_run0_eq

def box27658_12_gram157 : Tree 12 := .close 29 0xb48282b1b2818471b296b18492538132b6218470827095405310b296b284b184817380739253613282715271427150713270b170217095407310
private theorem box27658_12_gram157_checked : box27658_12_gram157.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram156_left = true :=
  Tree.checkToFrom_close_eq box27658_12_gram157_run (by decide +kernel)

private def box27658_12_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram156_right.bind (run row27658Orientation.signs 31 0x84b282b1b2818471b296b184925381328471b621827095405310b296b284b18482738173807392536132527142718071507153213270b170217095407310))).map Grid.toRows)
private def box27658_12_gram158_run0 : Option (Grid 12) := box27658_12_gram158_run0Rows.map Grid.ofRows
private theorem box27658_12_gram158_run0_eq : (box27658_12_gram156_right.bind (run row27658Orientation.signs 31 0x84b282b1b2818471b296b184925381328471b621827095405310b296b284b18482738173807392536132527142718071507153213270b170217095407310)) = box27658_12_gram158_run0 := by decide +kernel

private theorem box27658_12_gram158_run : box27658_12_gram156_right.bind (run row27658Orientation.signs 31 0x84b282b1b2818471b296b184925381328471b621827095405310b296b284b18482738173807392536132527142718071507153213270b170217095407310) = box27658_12_gram158_run0 :=
  box27658_12_gram158_run0_eq

def box27658_12_gram158 : Tree 12 := .close 31 0x84b282b1b2818471b296b184925381328471b621827095405310b296b284b18482738173807392536132527142718071507153213270b170217095407310
private theorem box27658_12_gram158_checked : box27658_12_gram158.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram156_right = true :=
  Tree.checkToFrom_close_eq box27658_12_gram158_run (by decide +kernel)

def box27658_12_gram156 : Tree 12 := .split 8 0xb0848073847154718271807140717310 0 7 (97381955243452) box27658_12_gram157 box27658_12_gram158
private theorem box27658_12_gram156_checked : box27658_12_gram156.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram155_left = true :=
  Tree.checkToFrom_split_eq box27658_12_gram156_run box27658_12_gram156_left_eq box27658_12_gram156_right_eq box27658_12_gram157_checked box27658_12_gram158_checked

private def box27658_12_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram155_right.bind (run row27658Orientation.signs 31 0xb296b284925390538471b6219540813261328270b17053103210b296b284b0848073b6438471547143718271527142715071407192314370327021707310))).map Grid.toRows)
private def box27658_12_gram159_run0 : Option (Grid 12) := box27658_12_gram159_run0Rows.map Grid.ofRows
private theorem box27658_12_gram159_run0_eq : (box27658_12_gram155_right.bind (run row27658Orientation.signs 31 0xb296b284925390538471b6219540813261328270b17053103210b296b284b0848073b6438471547143718271527142715071407192314370327021707310)) = box27658_12_gram159_run0 := by decide +kernel

private theorem box27658_12_gram159_run : box27658_12_gram155_right.bind (run row27658Orientation.signs 31 0xb296b284925390538471b6219540813261328270b17053103210b296b284b0848073b6438471547143718271527142715071407192314370327021707310) = box27658_12_gram159_run0 :=
  box27658_12_gram159_run0_eq

private def box27658_12_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram159_run0 0 0 0 7 (97381955243452) false).map Grid.toRows)
private def box27658_12_gram159_left : Option (Grid 12) := box27658_12_gram159_leftRows.map Grid.ofRows
private theorem box27658_12_gram159_left_eq : splitChild? row27658Orientation.signs box27658_12_gram159_run0 0 0 0 7 (97381955243452) false = box27658_12_gram159_left := by decide +kernel

private def box27658_12_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram159_run0 0 0 0 7 (97381955243452) true).map Grid.toRows)
private def box27658_12_gram159_right : Option (Grid 12) := box27658_12_gram159_rightRows.map Grid.ofRows
private theorem box27658_12_gram159_right_eq : splitChild? row27658Orientation.signs box27658_12_gram159_run0 0 0 0 7 (97381955243452) true = box27658_12_gram159_right := by decide +kernel

private def box27658_12_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram159_left.bind (run row27658Orientation.signs 18 0x84b2b28184708270b296b184807392538132527142714071b6213270b170217095407310))).map Grid.toRows)
private def box27658_12_gram160_run0 : Option (Grid 12) := box27658_12_gram160_run0Rows.map Grid.ofRows
private theorem box27658_12_gram160_run0_eq : (box27658_12_gram159_left.bind (run row27658Orientation.signs 18 0x84b2b28184708270b296b184807392538132527142714071b6213270b170217095407310)) = box27658_12_gram160_run0 := by decide +kernel

private theorem box27658_12_gram160_run : box27658_12_gram159_left.bind (run row27658Orientation.signs 18 0x84b2b28184708270b296b184807392538132527142714071b6213270b170217095407310) = box27658_12_gram160_run0 :=
  box27658_12_gram160_run0_eq

def box27658_12_gram160 : Tree 12 := .close 18 0x84b2b28184708270b296b184807392538132527142714071b6213270b170217095407310
private theorem box27658_12_gram160_checked : box27658_12_gram160.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram159_left = true :=
  Tree.checkToFrom_close_eq box27658_12_gram160_run (by decide +kernel)

private def box27658_12_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram159_right.bind (run row27658Orientation.signs 23 0xb48282b1b281847182704270b296b1848073925381325271427180714071b621532182703270b170217095407310))).map Grid.toRows)
private def box27658_12_gram161_run0 : Option (Grid 12) := box27658_12_gram161_run0Rows.map Grid.ofRows
private theorem box27658_12_gram161_run0_eq : (box27658_12_gram159_right.bind (run row27658Orientation.signs 23 0xb48282b1b281847182704270b296b1848073925381325271427180714071b621532182703270b170217095407310)) = box27658_12_gram161_run0 := by decide +kernel

private theorem box27658_12_gram161_run : box27658_12_gram159_right.bind (run row27658Orientation.signs 23 0xb48282b1b281847182704270b296b1848073925381325271427180714071b621532182703270b170217095407310) = box27658_12_gram161_run0 :=
  box27658_12_gram161_run0_eq

def box27658_12_gram161 : Tree 12 := .close 23 0xb48282b1b281847182704270b296b1848073925381325271427180714071b621532182703270b170217095407310
private theorem box27658_12_gram161_checked : box27658_12_gram161.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram159_right = true :=
  Tree.checkToFrom_close_eq box27658_12_gram161_run (by decide +kernel)

def box27658_12_gram159 : Tree 12 := .split 31 0xb296b284925390538471b6219540813261328270b17053103210b296b284b0848073b6438471547143718271527142715071407192314370327021707310 0 7 (97381955243452) box27658_12_gram160 box27658_12_gram161
private theorem box27658_12_gram159_checked : box27658_12_gram159.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram155_right = true :=
  Tree.checkToFrom_split_eq box27658_12_gram159_run box27658_12_gram159_left_eq box27658_12_gram159_right_eq box27658_12_gram160_checked box27658_12_gram161_checked

def box27658_12_gram155 : Tree 12 := .split 18 0xb281b290927082704270b17042302130b0845074b0838073437140713270974097307310 1 7 (-76395330172831) box27658_12_gram156 box27658_12_gram159
private theorem box27658_12_gram155_checked : box27658_12_gram155.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram154_left = true :=
  Tree.checkToFrom_split_eq box27658_12_gram155_run box27658_12_gram155_left_eq box27658_12_gram155_right_eq box27658_12_gram156_checked box27658_12_gram159_checked

private def box27658_12_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram154_right.bind (run row27658Orientation.signs 12 0xb283b3848271425140312170435021304371507132707310))).map Grid.toRows)
private def box27658_12_gram162_run0 : Option (Grid 12) := box27658_12_gram162_run0Rows.map Grid.ofRows
private theorem box27658_12_gram162_run0_eq : (box27658_12_gram154_right.bind (run row27658Orientation.signs 12 0xb283b3848271425140312170435021304371507132707310)) = box27658_12_gram162_run0 := by decide +kernel

private theorem box27658_12_gram162_run : box27658_12_gram154_right.bind (run row27658Orientation.signs 12 0xb283b3848271425140312170435021304371507132707310) = box27658_12_gram162_run0 :=
  box27658_12_gram162_run0_eq

private def box27658_12_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram162_run0 0 0 1 7 (-76395330172831) false).map Grid.toRows)
private def box27658_12_gram162_left : Option (Grid 12) := box27658_12_gram162_leftRows.map Grid.ofRows
private theorem box27658_12_gram162_left_eq : splitChild? row27658Orientation.signs box27658_12_gram162_run0 0 0 1 7 (-76395330172831) false = box27658_12_gram162_left := by decide +kernel

private def box27658_12_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram162_run0 0 0 1 7 (-76395330172831) true).map Grid.toRows)
private def box27658_12_gram162_right : Option (Grid 12) := box27658_12_gram162_rightRows.map Grid.ofRows
private theorem box27658_12_gram162_right_eq : splitChild? row27658Orientation.signs box27658_12_gram162_run0 0 0 1 7 (-76395330172831) true = box27658_12_gram162_right := by decide +kernel

private def box27658_12_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram162_left.bind (run row27658Orientation.signs 22 0xb19391749740905395409053954090539540b384905353414350954050748471547143715271807150714071))).map Grid.toRows)
private def box27658_12_gram163_run0 : Option (Grid 12) := box27658_12_gram163_run0Rows.map Grid.ofRows
private theorem box27658_12_gram163_run0_eq : (box27658_12_gram162_left.bind (run row27658Orientation.signs 22 0xb19391749740905395409053954090539540b384905353414350954050748471547143715271807150714071)) = box27658_12_gram163_run0 := by decide +kernel

private theorem box27658_12_gram163_run : box27658_12_gram162_left.bind (run row27658Orientation.signs 22 0xb19391749740905395409053954090539540b384905353414350954050748471547143715271807150714071) = box27658_12_gram163_run0 :=
  box27658_12_gram163_run0_eq

private def box27658_12_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram163_run0 0 0 0 7 (108273308129452) false).map Grid.toRows)
private def box27658_12_gram163_left : Option (Grid 12) := box27658_12_gram163_leftRows.map Grid.ofRows
private theorem box27658_12_gram163_left_eq : splitChild? row27658Orientation.signs box27658_12_gram163_run0 0 0 0 7 (108273308129452) false = box27658_12_gram163_left := by decide +kernel

private def box27658_12_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram163_run0 0 0 0 7 (108273308129452) true).map Grid.toRows)
private def box27658_12_gram163_right : Option (Grid 12) := box27658_12_gram163_rightRows.map Grid.ofRows
private theorem box27658_12_gram163_right_eq : splitChild? row27658Orientation.signs box27658_12_gram163_run0 0 0 0 7 (108273308129452) true = box27658_12_gram163_right := by decide +kernel

private def box27658_12_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram163_left.bind (run row27658Orientation.signs 32 0x817484b2b48282b1b281b187b2969253b721b6219540b296b284b1849253905381328471b62182704270954081305310b296b284b184b19382738173807392539053b643647276326132b281437182715271427150714071532132709170217097407310))).map Grid.toRows)
private def box27658_12_gram164_run0 : Option (Grid 12) := box27658_12_gram164_run0Rows.map Grid.ofRows
private theorem box27658_12_gram164_run0_eq : (box27658_12_gram163_left.bind (run row27658Orientation.signs 32 0x817484b2b48282b1b281b187b2969253b721b6219540b296b284b1849253905381328471b62182704270954081305310b296b284b184b19382738173807392539053b643647276326132b281437182715271427150714071532132709170217097407310)) = box27658_12_gram164_run0 := by decide +kernel

private def box27658_12_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram164_run0.bind (run row27658Orientation.signs 18 0x817484b2b48282b1b281b187b2969253b721b6219540b296b284b1849253905381328471))).map Grid.toRows)
private def box27658_12_gram164_run32 : Option (Grid 12) := box27658_12_gram164_run32Rows.map Grid.ofRows
private theorem box27658_12_gram164_run32_eq : (box27658_12_gram164_run0.bind (run row27658Orientation.signs 18 0x817484b2b48282b1b281b187b2969253b721b6219540b296b284b1849253905381328471)) = box27658_12_gram164_run32 := by decide +kernel

private theorem box27658_12_gram164_run : box27658_12_gram163_left.bind (run row27658Orientation.signs 50 0x817484b2b48282b1b281b187b2969253b721b6219540b296b284b1849253905381328471b62182704270954081305310b296b284b184b19382738173807392539053b643647276326132b281437182715271427150714071532132709170217097407310) = box27658_12_gram164_run32 :=
  run_from_eq row27658Orientation.signs 32 18 0x817484b2b48282b1b281b187b2969253b721b6219540b296b284b1849253905381328471b62182704270954081305310b296b284b184b19382738173807392539053b643647276326132b281437182715271427150714071532132709170217097407310 box27658_12_gram164_run0_eq (box27658_12_gram164_run32_eq)

def box27658_12_gram164 : Tree 12 := .close 50 0x817484b2b48282b1b281b187b2969253b721b6219540b296b284b1849253905381328471b62182704270954081305310b296b284b184b19382738173807392539053b643647276326132b281437182715271427150714071532132709170217097407310
private theorem box27658_12_gram164_checked : box27658_12_gram164.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram163_left = true :=
  Tree.checkToFrom_close_eq box27658_12_gram164_run (by decide +kernel)

private def box27658_12_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram163_right.bind (run row27658Orientation.signs 32 0x65325271532165ba63b932b821b8b296b6a59265b593b683b1a2b3526352862165ba86b9b5a6b296a2659265a165b5936152b621b321987065bab296b593b1936152b621b3219840954065bab296b593b19390536152b621b32165bab296b593b193b621b3216197b2969174b1939253b621974095406197b2969174b19392539053b621974095406197b296b284b1849174b193b673925390536532534182704270b74097409540b384b084b0838073905376326132b2814371527142718071507140715321327021707310))).map Grid.toRows)
private def box27658_12_gram165_run0 : Option (Grid 12) := box27658_12_gram165_run0Rows.map Grid.ofRows
private theorem box27658_12_gram165_run0_eq : (box27658_12_gram163_right.bind (run row27658Orientation.signs 32 0x65325271532165ba63b932b821b8b296b6a59265b593b683b1a2b3526352862165ba86b9b5a6b296a2659265a165b5936152b621b321987065bab296b593b1936152b621b3219840954065bab296b593b19390536152b621b32165bab296b593b193b621b3216197b2969174b1939253b621974095406197b2969174b19392539053b621974095406197b296b284b1849174b193b673925390536532534182704270b74097409540b384b084b0838073905376326132b2814371527142718071507140715321327021707310)) = box27658_12_gram165_run0 := by decide +kernel

private def box27658_12_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram165_run0.bind (run row27658Orientation.signs 32 0x65325271532165ba63b932b821b8b296b6a59265b593b683b1a2b3526352862165ba86b9b5a6b296a2659265a165b5936152b621b321987065bab296b593b1936152b621b3219840954065bab296b593b19390536152b621b32165bab296b593b193b621b3216197b2969174b1939253b621974095406197b2969174b19392539053b621974095406197b296))).map Grid.toRows)
private def box27658_12_gram165_run32 : Option (Grid 12) := box27658_12_gram165_run32Rows.map Grid.ofRows
private theorem box27658_12_gram165_run32_eq : (box27658_12_gram165_run0.bind (run row27658Orientation.signs 32 0x65325271532165ba63b932b821b8b296b6a59265b593b683b1a2b3526352862165ba86b9b5a6b296a2659265a165b5936152b621b321987065bab296b593b1936152b621b3219840954065bab296b593b19390536152b621b32165bab296b593b193b621b3216197b2969174b1939253b621974095406197b2969174b19392539053b621974095406197b296)) = box27658_12_gram165_run32 := by decide +kernel

private def box27658_12_gram165_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram165_run32.bind (run row27658Orientation.signs 32 0x65325271532165ba63b932b821b8b296b6a59265b593b683b1a2b3526352862165ba86b9b5a6b296a2659265a165b5936152b621b321987065bab296b593b1936152b621b3219840954065ba))).map Grid.toRows)
private def box27658_12_gram165_run64 : Option (Grid 12) := box27658_12_gram165_run64Rows.map Grid.ofRows
private theorem box27658_12_gram165_run64_eq : (box27658_12_gram165_run32.bind (run row27658Orientation.signs 32 0x65325271532165ba63b932b821b8b296b6a59265b593b683b1a2b3526352862165ba86b9b5a6b296a2659265a165b5936152b621b321987065bab296b593b1936152b621b3219840954065ba)) = box27658_12_gram165_run64 := by decide +kernel

private def box27658_12_gram165_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram165_run64.bind (run row27658Orientation.signs 6 0x65325271532165ba63b932b8))).map Grid.toRows)
private def box27658_12_gram165_run96 : Option (Grid 12) := box27658_12_gram165_run96Rows.map Grid.ofRows
private theorem box27658_12_gram165_run96_eq : (box27658_12_gram165_run64.bind (run row27658Orientation.signs 6 0x65325271532165ba63b932b8)) = box27658_12_gram165_run96 := by decide +kernel

private theorem box27658_12_gram165_run : box27658_12_gram163_right.bind (run row27658Orientation.signs 102 0x65325271532165ba63b932b821b8b296b6a59265b593b683b1a2b3526352862165ba86b9b5a6b296a2659265a165b5936152b621b321987065bab296b593b1936152b621b3219840954065bab296b593b19390536152b621b32165bab296b593b193b621b3216197b2969174b1939253b621974095406197b2969174b19392539053b621974095406197b296b284b1849174b193b673925390536532534182704270b74097409540b384b084b0838073905376326132b2814371527142718071507140715321327021707310) = box27658_12_gram165_run96 :=
  run_from_eq row27658Orientation.signs 32 70 0x65325271532165ba63b932b821b8b296b6a59265b593b683b1a2b3526352862165ba86b9b5a6b296a2659265a165b5936152b621b321987065bab296b593b1936152b621b3219840954065bab296b593b19390536152b621b32165bab296b593b193b621b3216197b2969174b1939253b621974095406197b2969174b19392539053b621974095406197b296b284b1849174b193b673925390536532534182704270b74097409540b384b084b0838073905376326132b2814371527142718071507140715321327021707310 box27658_12_gram165_run0_eq (run_from_eq row27658Orientation.signs 32 38 0x65325271532165ba63b932b821b8b296b6a59265b593b683b1a2b3526352862165ba86b9b5a6b296a2659265a165b5936152b621b321987065bab296b593b1936152b621b3219840954065bab296b593b19390536152b621b32165bab296b593b193b621b3216197b2969174b1939253b621974095406197b2969174b19392539053b621974095406197b296 box27658_12_gram165_run32_eq (run_from_eq row27658Orientation.signs 32 6 0x65325271532165ba63b932b821b8b296b6a59265b593b683b1a2b3526352862165ba86b9b5a6b296a2659265a165b5936152b621b321987065bab296b593b1936152b621b3219840954065ba box27658_12_gram165_run64_eq (box27658_12_gram165_run96_eq)))

def box27658_12_gram165 : Tree 12 := .close 102 0x65325271532165ba63b932b821b8b296b6a59265b593b683b1a2b3526352862165ba86b9b5a6b296a2659265a165b5936152b621b321987065bab296b593b1936152b621b3219840954065bab296b593b19390536152b621b32165bab296b593b193b621b3216197b2969174b1939253b621974095406197b2969174b19392539053b621974095406197b296b284b1849174b193b673925390536532534182704270b74097409540b384b084b0838073905376326132b2814371527142718071507140715321327021707310
private theorem box27658_12_gram165_checked : box27658_12_gram165.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram163_right = true :=
  Tree.checkToFrom_close_eq box27658_12_gram165_run (by decide +kernel)

def box27658_12_gram163 : Tree 12 := .split 22 0xb19391749740905395409053954090539540b384905353414350954050748471547143715271807150714071 0 7 (108273308129452) box27658_12_gram164 box27658_12_gram165
private theorem box27658_12_gram163_checked : box27658_12_gram163.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram162_left = true :=
  Tree.checkToFrom_split_eq box27658_12_gram163_run box27658_12_gram163_left_eq box27658_12_gram163_right_eq box27658_12_gram164_checked box27658_12_gram165_checked

private def box27658_12_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram162_right.bind (run row27658Orientation.signs 15 0xb695b384905343509540b0845074b0838073807284715471507140717310))).map Grid.toRows)
private def box27658_12_gram166_run0 : Option (Grid 12) := box27658_12_gram166_run0Rows.map Grid.ofRows
private theorem box27658_12_gram166_run0_eq : (box27658_12_gram162_right.bind (run row27658Orientation.signs 15 0xb695b384905343509540b0845074b0838073807284715471507140717310)) = box27658_12_gram166_run0 := by decide +kernel

private theorem box27658_12_gram166_run : box27658_12_gram162_right.bind (run row27658Orientation.signs 15 0xb695b384905343509540b0845074b0838073807284715471507140717310) = box27658_12_gram166_run0 :=
  box27658_12_gram166_run0_eq

private def box27658_12_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram166_run0 0 0 0 7 (108273308129452) false).map Grid.toRows)
private def box27658_12_gram166_left : Option (Grid 12) := box27658_12_gram166_leftRows.map Grid.ofRows
private theorem box27658_12_gram166_left_eq : splitChild? row27658Orientation.signs box27658_12_gram166_run0 0 0 0 7 (108273308129452) false = box27658_12_gram166_left := by decide +kernel

private def box27658_12_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram166_run0 0 0 0 7 (108273308129452) true).map Grid.toRows)
private def box27658_12_gram166_right : Option (Grid 12) := box27658_12_gram166_rightRows.map Grid.ofRows
private theorem box27658_12_gram166_right_eq : splitChild? row27658Orientation.signs box27658_12_gram166_run0 0 0 0 7 (108273308129452) true = box27658_12_gram166_right := by decide +kernel

private def box27658_12_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram166_left.bind (run row27658Orientation.signs 32 0x21b8b296b1849253b6428132b2818471647082704270b17095405310b296b08464938073607392539053763281324371827152714271507140715321327021707310))).map Grid.toRows)
private def box27658_12_gram167_run0 : Option (Grid 12) := box27658_12_gram167_run0Rows.map Grid.ofRows
private theorem box27658_12_gram167_run0_eq : (box27658_12_gram166_left.bind (run row27658Orientation.signs 32 0x21b8b296b1849253b6428132b2818471647082704270b17095405310b296b08464938073607392539053763281324371827152714271507140715321327021707310)) = box27658_12_gram167_run0 := by decide +kernel

private def box27658_12_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram167_run0.bind (run row27658Orientation.signs 1 0x21b8))).map Grid.toRows)
private def box27658_12_gram167_run32 : Option (Grid 12) := box27658_12_gram167_run32Rows.map Grid.ofRows
private theorem box27658_12_gram167_run32_eq : (box27658_12_gram167_run0.bind (run row27658Orientation.signs 1 0x21b8)) = box27658_12_gram167_run32 := by decide +kernel

private theorem box27658_12_gram167_run : box27658_12_gram166_left.bind (run row27658Orientation.signs 33 0x21b8b296b1849253b6428132b2818471647082704270b17095405310b296b08464938073607392539053763281324371827152714271507140715321327021707310) = box27658_12_gram167_run32 :=
  run_from_eq row27658Orientation.signs 32 1 0x21b8b296b1849253b6428132b2818471647082704270b17095405310b296b08464938073607392539053763281324371827152714271507140715321327021707310 box27658_12_gram167_run0_eq (box27658_12_gram167_run32_eq)

def box27658_12_gram167 : Tree 12 := .close 33 0x21b8b296b1849253b6428132b2818471647082704270b17095405310b296b08464938073607392539053763281324371827152714271507140715321327021707310
private theorem box27658_12_gram167_checked : box27658_12_gram167.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram166_left = true :=
  Tree.checkToFrom_close_eq box27658_12_gram167_run (by decide +kernel)

private def box27658_12_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram166_right.bind (run row27658Orientation.signs 32 0x21b8b187b174817484b2b482b281b721b296b1849253b6428132b28184716471534182704270b1704350954081306497b296b084b67380739253905376326132437152714271807150714071532132702170b74097407310))).map Grid.toRows)
private def box27658_12_gram168_run0 : Option (Grid 12) := box27658_12_gram168_run0Rows.map Grid.ofRows
private theorem box27658_12_gram168_run0_eq : (box27658_12_gram166_right.bind (run row27658Orientation.signs 32 0x21b8b187b174817484b2b482b281b721b296b1849253b6428132b28184716471534182704270b1704350954081306497b296b084b67380739253905376326132437152714271807150714071532132702170b74097407310)) = box27658_12_gram168_run0 := by decide +kernel

private def box27658_12_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram168_run0.bind (run row27658Orientation.signs 12 0x21b8b187b174817484b2b482b281b721b296b1849253b642))).map Grid.toRows)
private def box27658_12_gram168_run32 : Option (Grid 12) := box27658_12_gram168_run32Rows.map Grid.ofRows
private theorem box27658_12_gram168_run32_eq : (box27658_12_gram168_run0.bind (run row27658Orientation.signs 12 0x21b8b187b174817484b2b482b281b721b296b1849253b642)) = box27658_12_gram168_run32 := by decide +kernel

private theorem box27658_12_gram168_run : box27658_12_gram166_right.bind (run row27658Orientation.signs 44 0x21b8b187b174817484b2b482b281b721b296b1849253b6428132b28184716471534182704270b1704350954081306497b296b084b67380739253905376326132437152714271807150714071532132702170b74097407310) = box27658_12_gram168_run32 :=
  run_from_eq row27658Orientation.signs 32 12 0x21b8b187b174817484b2b482b281b721b296b1849253b6428132b28184716471534182704270b1704350954081306497b296b084b67380739253905376326132437152714271807150714071532132702170b74097407310 box27658_12_gram168_run0_eq (box27658_12_gram168_run32_eq)

def box27658_12_gram168 : Tree 12 := .close 44 0x21b8b187b174817484b2b482b281b721b296b1849253b6428132b28184716471534182704270b1704350954081306497b296b084b67380739253905376326132437152714271807150714071532132702170b74097407310
private theorem box27658_12_gram168_checked : box27658_12_gram168.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram166_right = true :=
  Tree.checkToFrom_close_eq box27658_12_gram168_run (by decide +kernel)

def box27658_12_gram166 : Tree 12 := .split 15 0xb695b384905343509540b0845074b0838073807284715471507140717310 0 7 (108273308129452) box27658_12_gram167 box27658_12_gram168
private theorem box27658_12_gram166_checked : box27658_12_gram166.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram162_right = true :=
  Tree.checkToFrom_split_eq box27658_12_gram166_run box27658_12_gram166_left_eq box27658_12_gram166_right_eq box27658_12_gram167_checked box27658_12_gram168_checked

def box27658_12_gram162 : Tree 12 := .split 12 0xb283b3848271425140312170435021304371507132707310 1 7 (-76395330172831) box27658_12_gram163 box27658_12_gram166
private theorem box27658_12_gram162_checked : box27658_12_gram162.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram154_right = true :=
  Tree.checkToFrom_split_eq box27658_12_gram162_run box27658_12_gram162_left_eq box27658_12_gram162_right_eq box27658_12_gram163_checked box27658_12_gram166_checked

def box27658_12_gram154 : Tree 12 := .split 1 0x7653 0 7 (102827631686452) box27658_12_gram155 box27658_12_gram162
theorem box27658_12_gram154_checked : box27658_12_gram154.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram134_right = true :=
  Tree.checkToFrom_split_eq box27658_12_gram154_run box27658_12_gram154_left_eq box27658_12_gram154_right_eq box27658_12_gram155_checked box27658_12_gram162_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
