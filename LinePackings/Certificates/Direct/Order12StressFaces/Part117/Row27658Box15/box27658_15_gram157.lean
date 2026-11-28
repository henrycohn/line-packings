module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.Bounds

/-! # Gram checks for row 27658 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_15_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram137_right.bind (run row27658Orientation.signs 12 0x3210b28321303210b397b083807382714071327021707310))).map Grid.toRows)
private def box27658_15_gram157_run0 : Option (Grid 12) := box27658_15_gram157_run0Rows.map Grid.ofRows
private theorem box27658_15_gram157_run0_eq : (box27658_15_gram137_right.bind (run row27658Orientation.signs 12 0x3210b28321303210b397b083807382714071327021707310)) = box27658_15_gram157_run0 := by decide +kernel

private theorem box27658_15_gram157_run : box27658_15_gram137_right.bind (run row27658Orientation.signs 12 0x3210b28321303210b397b083807382714071327021707310) = box27658_15_gram157_run0 :=
  box27658_15_gram157_run0_eq

private def box27658_15_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram157_run0 0 0 0 7 (82433318673010) false).map Grid.toRows)
private def box27658_15_gram157_left : Option (Grid 12) := box27658_15_gram157_leftRows.map Grid.ofRows
private theorem box27658_15_gram157_left_eq : splitChild? row27658Orientation.signs box27658_15_gram157_run0 0 0 0 7 (82433318673010) false = box27658_15_gram157_left := by decide +kernel

private def box27658_15_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram157_run0 0 0 0 7 (82433318673010) true).map Grid.toRows)
private def box27658_15_gram157_right : Option (Grid 12) := box27658_15_gram157_rightRows.map Grid.ofRows
private theorem box27658_15_gram157_right_eq : splitChild? row27658Orientation.signs box27658_15_gram157_run0 0 0 0 7 (82433318673010) true = box27658_15_gram157_right := by decide +kernel

private def box27658_15_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram157_left.bind (run row27658Orientation.signs 32 0x21b8b296b1849283987382738173b62198708470713021307320321080736132b281b170213073203210b296b084827381738073b6434370927032702170974073207310))).map Grid.toRows)
private def box27658_15_gram158_run0 : Option (Grid 12) := box27658_15_gram158_run0Rows.map Grid.ofRows
private theorem box27658_15_gram158_run0_eq : (box27658_15_gram157_left.bind (run row27658Orientation.signs 32 0x21b8b296b1849283987382738173b62198708470713021307320321080736132b281b170213073203210b296b084827381738073b6434370927032702170974073207310)) = box27658_15_gram158_run0 := by decide +kernel

private def box27658_15_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram158_run0.bind (run row27658Orientation.signs 2 0x21b8b296))).map Grid.toRows)
private def box27658_15_gram158_run32 : Option (Grid 12) := box27658_15_gram158_run32Rows.map Grid.ofRows
private theorem box27658_15_gram158_run32_eq : (box27658_15_gram158_run0.bind (run row27658Orientation.signs 2 0x21b8b296)) = box27658_15_gram158_run32 := by decide +kernel

private theorem box27658_15_gram158_run : box27658_15_gram157_left.bind (run row27658Orientation.signs 34 0x21b8b296b1849283987382738173b62198708470713021307320321080736132b281b170213073203210b296b084827381738073b6434370927032702170974073207310) = box27658_15_gram158_run32 :=
  run_from_eq row27658Orientation.signs 32 2 0x21b8b296b1849283987382738173b62198708470713021307320321080736132b281b170213073203210b296b084827381738073b6434370927032702170974073207310 box27658_15_gram158_run0_eq (box27658_15_gram158_run32_eq)

def box27658_15_gram158 : Tree 12 := .close 34 0x21b8b296b1849283987382738173b62198708470713021307320321080736132b281b170213073203210b296b084827381738073b6434370927032702170974073207310
private theorem box27658_15_gram158_checked : box27658_15_gram158.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram157_left = true :=
  Tree.checkToFrom_close_eq box27658_15_gram158_run (by decide +kernel)

private def box27658_15_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram157_right.bind (run row27658Orientation.signs 3 0x527180712170))).map Grid.toRows)
private def box27658_15_gram159_run0 : Option (Grid 12) := box27658_15_gram159_run0Rows.map Grid.ofRows
private theorem box27658_15_gram159_run0_eq : (box27658_15_gram157_right.bind (run row27658Orientation.signs 3 0x527180712170)) = box27658_15_gram159_run0 := by decide +kernel

private theorem box27658_15_gram159_run : box27658_15_gram157_right.bind (run row27658Orientation.signs 3 0x527180712170) = box27658_15_gram159_run0 :=
  box27658_15_gram159_run0_eq

private def box27658_15_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram159_run0 0 0 1 7 (-77415875224478) false).map Grid.toRows)
private def box27658_15_gram159_left : Option (Grid 12) := box27658_15_gram159_leftRows.map Grid.ofRows
private theorem box27658_15_gram159_left_eq : splitChild? row27658Orientation.signs box27658_15_gram159_run0 0 0 1 7 (-77415875224478) false = box27658_15_gram159_left := by decide +kernel

private def box27658_15_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram159_run0 0 0 1 7 (-77415875224478) true).map Grid.toRows)
private def box27658_15_gram159_right : Option (Grid 12) := box27658_15_gram159_rightRows.map Grid.ofRows
private theorem box27658_15_gram159_right_eq : splitChild? row27658Orientation.signs box27658_15_gram159_run0 0 0 1 7 (-77415875224478) true = box27658_15_gram159_right := by decide +kernel

private def box27658_15_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram159_left.bind (run row27658Orientation.signs 14 0x95403210b0848073b643547143718271527180715071407121707310))).map Grid.toRows)
private def box27658_15_gram160_run0 : Option (Grid 12) := box27658_15_gram160_run0Rows.map Grid.ofRows
private theorem box27658_15_gram160_run0_eq : (box27658_15_gram159_left.bind (run row27658Orientation.signs 14 0x95403210b0848073b643547143718271527180715071407121707310)) = box27658_15_gram160_run0 := by decide +kernel

private theorem box27658_15_gram160_run : box27658_15_gram159_left.bind (run row27658Orientation.signs 14 0x95403210b0848073b643547143718271527180715071407121707310) = box27658_15_gram160_run0 :=
  box27658_15_gram160_run0_eq

private def box27658_15_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram160_run0 0 0 0 7 (87689013344951) false).map Grid.toRows)
private def box27658_15_gram160_left : Option (Grid 12) := box27658_15_gram160_leftRows.map Grid.ofRows
private theorem box27658_15_gram160_left_eq : splitChild? row27658Orientation.signs box27658_15_gram160_run0 0 0 0 7 (87689013344951) false = box27658_15_gram160_left := by decide +kernel

private def box27658_15_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram160_run0 0 0 0 7 (87689013344951) true).map Grid.toRows)
private def box27658_15_gram160_right : Option (Grid 12) := box27658_15_gram160_rightRows.map Grid.ofRows
private theorem box27658_15_gram160_right_eq : splitChild? row27658Orientation.signs box27658_15_gram160_run0 0 0 0 7 (87689013344951) true = box27658_15_gram160_right := by decide +kernel

private def box27658_15_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram160_left.bind (run row27658Orientation.signs 32 0x108381b2807282b1b2818270b296b1848073925381325271b6215321847082709540213073203210b296b184807381326132b2815071407192315021847082703270b1709170217097407310))).map Grid.toRows)
private def box27658_15_gram161_run0 : Option (Grid 12) := box27658_15_gram161_run0Rows.map Grid.ofRows
private theorem box27658_15_gram161_run0_eq : (box27658_15_gram160_left.bind (run row27658Orientation.signs 32 0x108381b2807282b1b2818270b296b1848073925381325271b6215321847082709540213073203210b296b184807381326132b2815071407192315021847082703270b1709170217097407310)) = box27658_15_gram161_run0 := by decide +kernel

private def box27658_15_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram161_run0.bind (run row27658Orientation.signs 6 0x108381b2807282b1b2818270))).map Grid.toRows)
private def box27658_15_gram161_run32 : Option (Grid 12) := box27658_15_gram161_run32Rows.map Grid.ofRows
private theorem box27658_15_gram161_run32_eq : (box27658_15_gram161_run0.bind (run row27658Orientation.signs 6 0x108381b2807282b1b2818270)) = box27658_15_gram161_run32 := by decide +kernel

private theorem box27658_15_gram161_run : box27658_15_gram160_left.bind (run row27658Orientation.signs 38 0x108381b2807282b1b2818270b296b1848073925381325271b6215321847082709540213073203210b296b184807381326132b2815071407192315021847082703270b1709170217097407310) = box27658_15_gram161_run32 :=
  run_from_eq row27658Orientation.signs 32 6 0x108381b2807282b1b2818270b296b1848073925381325271b6215321847082709540213073203210b296b184807381326132b2815071407192315021847082703270b1709170217097407310 box27658_15_gram161_run0_eq (box27658_15_gram161_run32_eq)

def box27658_15_gram161 : Tree 12 := .close 38 0x108381b2807282b1b2818270b296b1848073925381325271b6215321847082709540213073203210b296b184807381326132b2815071407192315021847082703270b1709170217097407310
private theorem box27658_15_gram161_checked : box27658_15_gram161.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram160_left = true :=
  Tree.checkToFrom_close_eq box27658_15_gram161_run (by decide +kernel)

private def box27658_15_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram160_right.bind (run row27658Orientation.signs 32 0xb271b761b261b741762161ba21ba61a5a265a165a1b2b1826152813282b1b281b62165bab587b187b296a265b59392536152b281b721954065bab397b587b187b296b593925390538571b721b621b3219540b296b184925390538132b621847082709540854053103210b296b18480739253615281326132b281527180715071407153215021847082703270b17021707310))).map Grid.toRows)
private def box27658_15_gram162_run0 : Option (Grid 12) := box27658_15_gram162_run0Rows.map Grid.ofRows
private theorem box27658_15_gram162_run0_eq : (box27658_15_gram160_right.bind (run row27658Orientation.signs 32 0xb271b761b261b741762161ba21ba61a5a265a165a1b2b1826152813282b1b281b62165bab587b187b296a265b59392536152b281b721954065bab397b587b187b296b593925390538571b721b621b3219540b296b184925390538132b621847082709540854053103210b296b18480739253615281326132b281527180715071407153215021847082703270b17021707310)) = box27658_15_gram162_run0 := by decide +kernel

private def box27658_15_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram162_run0.bind (run row27658Orientation.signs 32 0xb271b761b261b741762161ba21ba61a5a265a165a1b2b1826152813282b1b281b62165bab587b187b296a265b59392536152b281b721954065bab397b587b187b296b593925390538571b721b621b3219540))).map Grid.toRows)
private def box27658_15_gram162_run32 : Option (Grid 12) := box27658_15_gram162_run32Rows.map Grid.ofRows
private theorem box27658_15_gram162_run32_eq : (box27658_15_gram162_run0.bind (run row27658Orientation.signs 32 0xb271b761b261b741762161ba21ba61a5a265a165a1b2b1826152813282b1b281b62165bab587b187b296a265b59392536152b281b721954065bab397b587b187b296b593925390538571b721b621b3219540)) = box27658_15_gram162_run32 := by decide +kernel

private def box27658_15_gram162_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram162_run32.bind (run row27658Orientation.signs 9 0xb271b761b261b741762161ba21ba61a5a265))).map Grid.toRows)
private def box27658_15_gram162_run64 : Option (Grid 12) := box27658_15_gram162_run64Rows.map Grid.ofRows
private theorem box27658_15_gram162_run64_eq : (box27658_15_gram162_run32.bind (run row27658Orientation.signs 9 0xb271b761b261b741762161ba21ba61a5a265)) = box27658_15_gram162_run64 := by decide +kernel

private theorem box27658_15_gram162_run : box27658_15_gram160_right.bind (run row27658Orientation.signs 73 0xb271b761b261b741762161ba21ba61a5a265a165a1b2b1826152813282b1b281b62165bab587b187b296a265b59392536152b281b721954065bab397b587b187b296b593925390538571b721b621b3219540b296b184925390538132b621847082709540854053103210b296b18480739253615281326132b281527180715071407153215021847082703270b17021707310) = box27658_15_gram162_run64 :=
  run_from_eq row27658Orientation.signs 32 41 0xb271b761b261b741762161ba21ba61a5a265a165a1b2b1826152813282b1b281b62165bab587b187b296a265b59392536152b281b721954065bab397b587b187b296b593925390538571b721b621b3219540b296b184925390538132b621847082709540854053103210b296b18480739253615281326132b281527180715071407153215021847082703270b17021707310 box27658_15_gram162_run0_eq (run_from_eq row27658Orientation.signs 32 9 0xb271b761b261b741762161ba21ba61a5a265a165a1b2b1826152813282b1b281b62165bab587b187b296a265b59392536152b281b721954065bab397b587b187b296b593925390538571b721b621b3219540 box27658_15_gram162_run32_eq (box27658_15_gram162_run64_eq))

def box27658_15_gram162 : Tree 12 := .close 73 0xb271b761b261b741762161ba21ba61a5a265a165a1b2b1826152813282b1b281b62165bab587b187b296a265b59392536152b281b721954065bab397b587b187b296b593925390538571b721b621b3219540b296b184925390538132b621847082709540854053103210b296b18480739253615281326132b281527180715071407153215021847082703270b17021707310
private theorem box27658_15_gram162_checked : box27658_15_gram162.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram160_right = true :=
  Tree.checkToFrom_close_eq box27658_15_gram162_run (by decide +kernel)

def box27658_15_gram160 : Tree 12 := .split 14 0x95403210b0848073b643547143718271527180715071407121707310 0 7 (87689013344951) box27658_15_gram161 box27658_15_gram162
private theorem box27658_15_gram160_checked : box27658_15_gram160.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram159_left = true :=
  Tree.checkToFrom_split_eq box27658_15_gram160_run box27658_15_gram160_left_eq box27658_15_gram160_right_eq box27658_15_gram161_checked box27658_15_gram162_checked

private def box27658_15_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram159_right.bind (run row27658Orientation.signs 32 0xb18495403210b2968073925381328471827152714051b621502195402130b2965271b62153103210b296b184925381326132b281502184708270b17095402130732053103210b084807384715471507140715021327021707310))).map Grid.toRows)
private def box27658_15_gram163_run0 : Option (Grid 12) := box27658_15_gram163_run0Rows.map Grid.ofRows
private theorem box27658_15_gram163_run0_eq : (box27658_15_gram159_right.bind (run row27658Orientation.signs 32 0xb18495403210b2968073925381328471827152714051b621502195402130b2965271b62153103210b296b184925381326132b281502184708270b17095402130732053103210b084807384715471507140715021327021707310)) = box27658_15_gram163_run0 := by decide +kernel

private def box27658_15_gram163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram163_run0.bind (run row27658Orientation.signs 13 0xb18495403210b2968073925381328471827152714051b6215021))).map Grid.toRows)
private def box27658_15_gram163_run32 : Option (Grid 12) := box27658_15_gram163_run32Rows.map Grid.ofRows
private theorem box27658_15_gram163_run32_eq : (box27658_15_gram163_run0.bind (run row27658Orientation.signs 13 0xb18495403210b2968073925381328471827152714051b6215021)) = box27658_15_gram163_run32 := by decide +kernel

private theorem box27658_15_gram163_run : box27658_15_gram159_right.bind (run row27658Orientation.signs 45 0xb18495403210b2968073925381328471827152714051b621502195402130b2965271b62153103210b296b184925381326132b281502184708270b17095402130732053103210b084807384715471507140715021327021707310) = box27658_15_gram163_run32 :=
  run_from_eq row27658Orientation.signs 32 13 0xb18495403210b2968073925381328471827152714051b621502195402130b2965271b62153103210b296b184925381326132b281502184708270b17095402130732053103210b084807384715471507140715021327021707310 box27658_15_gram163_run0_eq (box27658_15_gram163_run32_eq)

private def box27658_15_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram163_run32 0 0 0 7 (87689013344951) false).map Grid.toRows)
private def box27658_15_gram163_left : Option (Grid 12) := box27658_15_gram163_leftRows.map Grid.ofRows
private theorem box27658_15_gram163_left_eq : splitChild? row27658Orientation.signs box27658_15_gram163_run32 0 0 0 7 (87689013344951) false = box27658_15_gram163_left := by decide +kernel

private def box27658_15_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram163_run32 0 0 0 7 (87689013344951) true).map Grid.toRows)
private def box27658_15_gram163_right : Option (Grid 12) := box27658_15_gram163_rightRows.map Grid.ofRows
private theorem box27658_15_gram163_right_eq : splitChild? row27658Orientation.signs box27658_15_gram163_run32 0 0 0 7 (87689013344951) true = box27658_15_gram163_right := by decide +kernel

private def box27658_15_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram163_left.bind (run row27658Orientation.signs 8 0x21b8b296827392538132327073207310))).map Grid.toRows)
private def box27658_15_gram164_run0 : Option (Grid 12) := box27658_15_gram164_run0Rows.map Grid.ofRows
private theorem box27658_15_gram164_run0_eq : (box27658_15_gram163_left.bind (run row27658Orientation.signs 8 0x21b8b296827392538132327073207310)) = box27658_15_gram164_run0 := by decide +kernel

private theorem box27658_15_gram164_run : box27658_15_gram163_left.bind (run row27658Orientation.signs 8 0x21b8b296827392538132327073207310) = box27658_15_gram164_run0 :=
  box27658_15_gram164_run0_eq

def box27658_15_gram164 : Tree 12 := .close 8 0x21b8b296827392538132327073207310
private theorem box27658_15_gram164_checked : box27658_15_gram164.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram163_left = true :=
  Tree.checkToFrom_close_eq box27658_15_gram164_run (by decide +kernel)

private def box27658_15_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram163_right.bind (run row27658Orientation.signs 22 0x108381b2b1828132b2818270b187b296b184807392538132847152718071b7215321827032702170b7407310))).map Grid.toRows)
private def box27658_15_gram165_run0 : Option (Grid 12) := box27658_15_gram165_run0Rows.map Grid.ofRows
private theorem box27658_15_gram165_run0_eq : (box27658_15_gram163_right.bind (run row27658Orientation.signs 22 0x108381b2b1828132b2818270b187b296b184807392538132847152718071b7215321827032702170b7407310)) = box27658_15_gram165_run0 := by decide +kernel

private theorem box27658_15_gram165_run : box27658_15_gram163_right.bind (run row27658Orientation.signs 22 0x108381b2b1828132b2818270b187b296b184807392538132847152718071b7215321827032702170b7407310) = box27658_15_gram165_run0 :=
  box27658_15_gram165_run0_eq

def box27658_15_gram165 : Tree 12 := .close 22 0x108381b2b1828132b2818270b187b296b184807392538132847152718071b7215321827032702170b7407310
private theorem box27658_15_gram165_checked : box27658_15_gram165.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram163_right = true :=
  Tree.checkToFrom_close_eq box27658_15_gram165_run (by decide +kernel)

def box27658_15_gram163 : Tree 12 := .split 45 0xb18495403210b2968073925381328471827152714051b621502195402130b2965271b62153103210b296b184925381326132b281502184708270b17095402130732053103210b084807384715471507140715021327021707310 0 7 (87689013344951) box27658_15_gram164 box27658_15_gram165
private theorem box27658_15_gram163_checked : box27658_15_gram163.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram159_right = true :=
  Tree.checkToFrom_split_eq box27658_15_gram163_run box27658_15_gram163_left_eq box27658_15_gram163_right_eq box27658_15_gram164_checked box27658_15_gram165_checked

def box27658_15_gram159 : Tree 12 := .split 3 0x527180712170 1 7 (-77415875224478) box27658_15_gram160 box27658_15_gram163
private theorem box27658_15_gram159_checked : box27658_15_gram159.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram157_right = true :=
  Tree.checkToFrom_split_eq box27658_15_gram159_run box27658_15_gram159_left_eq box27658_15_gram159_right_eq box27658_15_gram160_checked box27658_15_gram163_checked

def box27658_15_gram157 : Tree 12 := .split 12 0x3210b28321303210b397b083807382714071327021707310 0 7 (82433318673010) box27658_15_gram158 box27658_15_gram159
theorem box27658_15_gram157_checked : box27658_15_gram157.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram137_right = true :=
  Tree.checkToFrom_split_eq box27658_15_gram157_run box27658_15_gram157_left_eq box27658_15_gram157_right_eq box27658_15_gram158_checked box27658_15_gram159_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
