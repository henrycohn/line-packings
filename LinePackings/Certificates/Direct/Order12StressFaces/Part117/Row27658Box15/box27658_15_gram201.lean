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
private def box27658_15_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram200_left.bind (run row27658Orientation.signs 11 0xb2902130b0845074b083807342534371407132707310))).map Grid.toRows)
private def box27658_15_gram201_run0 : Option (Grid 12) := box27658_15_gram201_run0Rows.map Grid.ofRows
private theorem box27658_15_gram201_run0_eq : (box27658_15_gram200_left.bind (run row27658Orientation.signs 11 0xb2902130b0845074b083807342534371407132707310)) = box27658_15_gram201_run0 := by decide +kernel

private theorem box27658_15_gram201_run : box27658_15_gram200_left.bind (run row27658Orientation.signs 11 0xb2902130b0845074b083807342534371407132707310) = box27658_15_gram201_run0 :=
  box27658_15_gram201_run0_eq

private def box27658_15_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram201_run0 0 0 1 7 (-77415875224478) false).map Grid.toRows)
private def box27658_15_gram201_left : Option (Grid 12) := box27658_15_gram201_leftRows.map Grid.ofRows
private theorem box27658_15_gram201_left_eq : splitChild? row27658Orientation.signs box27658_15_gram201_run0 0 0 1 7 (-77415875224478) false = box27658_15_gram201_left := by decide +kernel

private def box27658_15_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram201_run0 0 0 1 7 (-77415875224478) true).map Grid.toRows)
private def box27658_15_gram201_right : Option (Grid 12) := box27658_15_gram201_rightRows.map Grid.ofRows
private theorem box27658_15_gram201_right_eq : splitChild? row27658Orientation.signs box27658_15_gram201_run0 0 0 1 7 (-77415875224478) true = box27658_15_gram201_right := by decide +kernel

private def box27658_15_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram201_left.bind (run row27658Orientation.signs 9 0x905395405471527180715071407153212170))).map Grid.toRows)
private def box27658_15_gram202_run0 : Option (Grid 12) := box27658_15_gram202_run0Rows.map Grid.ofRows
private theorem box27658_15_gram202_run0_eq : (box27658_15_gram201_left.bind (run row27658Orientation.signs 9 0x905395405471527180715071407153212170)) = box27658_15_gram202_run0 := by decide +kernel

private theorem box27658_15_gram202_run : box27658_15_gram201_left.bind (run row27658Orientation.signs 9 0x905395405471527180715071407153212170) = box27658_15_gram202_run0 :=
  box27658_15_gram202_run0_eq

private def box27658_15_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram202_run0 0 0 0 7 (98200402688833) false).map Grid.toRows)
private def box27658_15_gram202_left : Option (Grid 12) := box27658_15_gram202_leftRows.map Grid.ofRows
private theorem box27658_15_gram202_left_eq : splitChild? row27658Orientation.signs box27658_15_gram202_run0 0 0 0 7 (98200402688833) false = box27658_15_gram202_left := by decide +kernel

private def box27658_15_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram202_run0 0 0 0 7 (98200402688833) true).map Grid.toRows)
private def box27658_15_gram202_right : Option (Grid 12) := box27658_15_gram202_rightRows.map Grid.ofRows
private theorem box27658_15_gram202_right_eq : splitChild? row27658Orientation.signs box27658_15_gram202_run0 0 0 0 7 (98200402688833) true = box27658_15_gram202_right := by decide +kernel

private def box27658_15_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram202_left.bind (run row27658Orientation.signs 32 0x108381b2b1a2a2b182b1b271b741b721a265a165b182615265bab187b281b721b521b187b721b187b2969253b7219540b187b721b187b296b59392539053b721b6219540b187b29692539053b721b321b7409540b296b184925390538471b6219540b18490538132b28184708270b17095405310b084807390536132827152715071407153213270217095407310))).map Grid.toRows)
private def box27658_15_gram203_run0 : Option (Grid 12) := box27658_15_gram203_run0Rows.map Grid.ofRows
private theorem box27658_15_gram203_run0_eq : (box27658_15_gram202_left.bind (run row27658Orientation.signs 32 0x108381b2b1a2a2b182b1b271b741b721a265a165b182615265bab187b281b721b521b187b721b187b2969253b7219540b187b721b187b296b59392539053b721b6219540b187b29692539053b721b321b7409540b296b184925390538471b6219540b18490538132b28184708270b17095405310b084807390536132827152715071407153213270217095407310)) = box27658_15_gram203_run0 := by decide +kernel

private def box27658_15_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram203_run0.bind (run row27658Orientation.signs 32 0x108381b2b1a2a2b182b1b271b741b721a265a165b182615265bab187b281b721b521b187b721b187b2969253b7219540b187b721b187b296b59392539053b721b6219540b187b29692539053b721))).map Grid.toRows)
private def box27658_15_gram203_run32 : Option (Grid 12) := box27658_15_gram203_run32Rows.map Grid.ofRows
private theorem box27658_15_gram203_run32_eq : (box27658_15_gram203_run0.bind (run row27658Orientation.signs 32 0x108381b2b1a2a2b182b1b271b741b721a265a165b182615265bab187b281b721b521b187b721b187b2969253b7219540b187b721b187b296b59392539053b721b6219540b187b29692539053b721)) = box27658_15_gram203_run32 := by decide +kernel

private def box27658_15_gram203_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram203_run32.bind (run row27658Orientation.signs 7 0x108381b2b1a2a2b182b1b271b741))).map Grid.toRows)
private def box27658_15_gram203_run64 : Option (Grid 12) := box27658_15_gram203_run64Rows.map Grid.ofRows
private theorem box27658_15_gram203_run64_eq : (box27658_15_gram203_run32.bind (run row27658Orientation.signs 7 0x108381b2b1a2a2b182b1b271b741)) = box27658_15_gram203_run64 := by decide +kernel

private theorem box27658_15_gram203_run : box27658_15_gram202_left.bind (run row27658Orientation.signs 71 0x108381b2b1a2a2b182b1b271b741b721a265a165b182615265bab187b281b721b521b187b721b187b2969253b7219540b187b721b187b296b59392539053b721b6219540b187b29692539053b721b321b7409540b296b184925390538471b6219540b18490538132b28184708270b17095405310b084807390536132827152715071407153213270217095407310) = box27658_15_gram203_run64 :=
  run_from_eq row27658Orientation.signs 32 39 0x108381b2b1a2a2b182b1b271b741b721a265a165b182615265bab187b281b721b521b187b721b187b2969253b7219540b187b721b187b296b59392539053b721b6219540b187b29692539053b721b321b7409540b296b184925390538471b6219540b18490538132b28184708270b17095405310b084807390536132827152715071407153213270217095407310 box27658_15_gram203_run0_eq (run_from_eq row27658Orientation.signs 32 7 0x108381b2b1a2a2b182b1b271b741b721a265a165b182615265bab187b281b721b521b187b721b187b2969253b7219540b187b721b187b296b59392539053b721b6219540b187b29692539053b721 box27658_15_gram203_run32_eq (box27658_15_gram203_run64_eq))

def box27658_15_gram203 : Tree 12 := .close 71 0x108381b2b1a2a2b182b1b271b741b721a265a165b182615265bab187b281b721b521b187b721b187b2969253b7219540b187b721b187b296b59392539053b721b6219540b187b29692539053b721b321b7409540b296b184925390538471b6219540b18490538132b28184708270b17095405310b084807390536132827152715071407153213270217095407310
private theorem box27658_15_gram203_checked : box27658_15_gram203.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram202_left = true :=
  Tree.checkToFrom_close_eq box27658_15_gram203_run (by decide +kernel)

private def box27658_15_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram202_right.bind (run row27658Orientation.signs 26 0xb296b6219540b296b284b18492539053b281847182704270b170954081305310b084807390536132807150714071327095407310))).map Grid.toRows)
private def box27658_15_gram204_run0 : Option (Grid 12) := box27658_15_gram204_run0Rows.map Grid.ofRows
private theorem box27658_15_gram204_run0_eq : (box27658_15_gram202_right.bind (run row27658Orientation.signs 26 0xb296b6219540b296b284b18492539053b281847182704270b170954081305310b084807390536132807150714071327095407310)) = box27658_15_gram204_run0 := by decide +kernel

private theorem box27658_15_gram204_run : box27658_15_gram202_right.bind (run row27658Orientation.signs 26 0xb296b6219540b296b284b18492539053b281847182704270b170954081305310b084807390536132807150714071327095407310) = box27658_15_gram204_run0 :=
  box27658_15_gram204_run0_eq

private def box27658_15_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram204_run0 0 0 1 7 (-80056958739527) false).map Grid.toRows)
private def box27658_15_gram204_left : Option (Grid 12) := box27658_15_gram204_leftRows.map Grid.ofRows
private theorem box27658_15_gram204_left_eq : splitChild? row27658Orientation.signs box27658_15_gram204_run0 0 0 1 7 (-80056958739527) false = box27658_15_gram204_left := by decide +kernel

private def box27658_15_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram204_run0 0 0 1 7 (-80056958739527) true).map Grid.toRows)
private def box27658_15_gram204_right : Option (Grid 12) := box27658_15_gram204_rightRows.map Grid.ofRows
private theorem box27658_15_gram204_right_eq : splitChild? row27658Orientation.signs box27658_15_gram204_run0 0 0 1 7 (-80056958739527) true = box27658_15_gram204_right := by decide +kernel

private def box27658_15_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram204_left.bind (run row27658Orientation.signs 20 0x817484b2b482b28182708130b296b184817380739253847153718271527142718071327021707310))).map Grid.toRows)
private def box27658_15_gram205_run0 : Option (Grid 12) := box27658_15_gram205_run0Rows.map Grid.ofRows
private theorem box27658_15_gram205_run0_eq : (box27658_15_gram204_left.bind (run row27658Orientation.signs 20 0x817484b2b482b28182708130b296b184817380739253847153718271527142718071327021707310)) = box27658_15_gram205_run0 := by decide +kernel

private theorem box27658_15_gram205_run : box27658_15_gram204_left.bind (run row27658Orientation.signs 20 0x817484b2b482b28182708130b296b184817380739253847153718271527142718071327021707310) = box27658_15_gram205_run0 :=
  box27658_15_gram205_run0_eq

def box27658_15_gram205 : Tree 12 := .close 20 0x817484b2b482b28182708130b296b184817380739253847153718271527142718071327021707310
private theorem box27658_15_gram205_checked : box27658_15_gram205.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram204_left = true :=
  Tree.checkToFrom_close_eq box27658_15_gram205_run (by decide +kernel)

private def box27658_15_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram204_right.bind (run row27658Orientation.signs 21 0x84b282b1b281847182708130b187b296b1848173807392538471537152714271b721b621327021707310))).map Grid.toRows)
private def box27658_15_gram206_run0 : Option (Grid 12) := box27658_15_gram206_run0Rows.map Grid.ofRows
private theorem box27658_15_gram206_run0_eq : (box27658_15_gram204_right.bind (run row27658Orientation.signs 21 0x84b282b1b281847182708130b187b296b1848173807392538471537152714271b721b621327021707310)) = box27658_15_gram206_run0 := by decide +kernel

private theorem box27658_15_gram206_run : box27658_15_gram204_right.bind (run row27658Orientation.signs 21 0x84b282b1b281847182708130b187b296b1848173807392538471537152714271b721b621327021707310) = box27658_15_gram206_run0 :=
  box27658_15_gram206_run0_eq

def box27658_15_gram206 : Tree 12 := .close 21 0x84b282b1b281847182708130b187b296b1848173807392538471537152714271b721b621327021707310
private theorem box27658_15_gram206_checked : box27658_15_gram206.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram204_right = true :=
  Tree.checkToFrom_close_eq box27658_15_gram206_run (by decide +kernel)

def box27658_15_gram204 : Tree 12 := .split 26 0xb296b6219540b296b284b18492539053b281847182704270b170954081305310b084807390536132807150714071327095407310 1 7 (-80056958739527) box27658_15_gram205 box27658_15_gram206
private theorem box27658_15_gram204_checked : box27658_15_gram204.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram202_right = true :=
  Tree.checkToFrom_split_eq box27658_15_gram204_run box27658_15_gram204_left_eq box27658_15_gram204_right_eq box27658_15_gram205_checked box27658_15_gram206_checked

def box27658_15_gram202 : Tree 12 := .split 9 0x905395405471527180715071407153212170 0 7 (98200402688833) box27658_15_gram203 box27658_15_gram204
private theorem box27658_15_gram202_checked : box27658_15_gram202.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram201_left = true :=
  Tree.checkToFrom_split_eq box27658_15_gram202_run box27658_15_gram202_left_eq box27658_15_gram202_right_eq box27658_15_gram203_checked box27658_15_gram204_checked

private def box27658_15_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram201_right.bind (run row27658Orientation.signs 10 0x9053b695b5409540531084715471827150714071))).map Grid.toRows)
private def box27658_15_gram207_run0 : Option (Grid 12) := box27658_15_gram207_run0Rows.map Grid.ofRows
private theorem box27658_15_gram207_run0_eq : (box27658_15_gram201_right.bind (run row27658Orientation.signs 10 0x9053b695b5409540531084715471827150714071)) = box27658_15_gram207_run0 := by decide +kernel

private theorem box27658_15_gram207_run : box27658_15_gram201_right.bind (run row27658Orientation.signs 10 0x9053b695b5409540531084715471827150714071) = box27658_15_gram207_run0 :=
  box27658_15_gram207_run0_eq

private def box27658_15_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram207_run0 0 0 0 7 (98200402688833) false).map Grid.toRows)
private def box27658_15_gram207_left : Option (Grid 12) := box27658_15_gram207_leftRows.map Grid.ofRows
private theorem box27658_15_gram207_left_eq : splitChild? row27658Orientation.signs box27658_15_gram207_run0 0 0 0 7 (98200402688833) false = box27658_15_gram207_left := by decide +kernel

private def box27658_15_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram207_run0 0 0 0 7 (98200402688833) true).map Grid.toRows)
private def box27658_15_gram207_right : Option (Grid 12) := box27658_15_gram207_rightRows.map Grid.ofRows
private theorem box27658_15_gram207_right_eq : splitChild? row27658Orientation.signs box27658_15_gram207_run0 0 0 0 7 (98200402688833) true = box27658_15_gram207_right := by decide +kernel

private def box27658_15_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram207_left.bind (run row27658Orientation.signs 29 0x108381b2b296b1849253b6428132b2818270b170954081305310b296b08464938073645392539053437152714271507140713270217095407310))).map Grid.toRows)
private def box27658_15_gram208_run0 : Option (Grid 12) := box27658_15_gram208_run0Rows.map Grid.ofRows
private theorem box27658_15_gram208_run0_eq : (box27658_15_gram207_left.bind (run row27658Orientation.signs 29 0x108381b2b296b1849253b6428132b2818270b170954081305310b296b08464938073645392539053437152714271507140713270217095407310)) = box27658_15_gram208_run0 := by decide +kernel

private theorem box27658_15_gram208_run : box27658_15_gram207_left.bind (run row27658Orientation.signs 29 0x108381b2b296b1849253b6428132b2818270b170954081305310b296b08464938073645392539053437152714271507140713270217095407310) = box27658_15_gram208_run0 :=
  box27658_15_gram208_run0_eq

def box27658_15_gram208 : Tree 12 := .close 29 0x108381b2b296b1849253b6428132b2818270b170954081305310b296b08464938073645392539053437152714271507140713270217095407310
private theorem box27658_15_gram208_checked : box27658_15_gram208.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram207_left = true :=
  Tree.checkToFrom_close_eq box27658_15_gram208_run (by decide +kernel)

private def box27658_15_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram207_right.bind (run row27658Orientation.signs 32 0x108381b2b281b296b1849253b6428132b2818471647082704270b170954081305310b296b0846493807360739253905376324371527142718071507140713270217095407310))).map Grid.toRows)
private def box27658_15_gram209_run0 : Option (Grid 12) := box27658_15_gram209_run0Rows.map Grid.ofRows
private theorem box27658_15_gram209_run0_eq : (box27658_15_gram207_right.bind (run row27658Orientation.signs 32 0x108381b2b281b296b1849253b6428132b2818471647082704270b170954081305310b296b0846493807360739253905376324371527142718071507140713270217095407310)) = box27658_15_gram209_run0 := by decide +kernel

private def box27658_15_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram209_run0.bind (run row27658Orientation.signs 3 0x108381b2b281))).map Grid.toRows)
private def box27658_15_gram209_run32 : Option (Grid 12) := box27658_15_gram209_run32Rows.map Grid.ofRows
private theorem box27658_15_gram209_run32_eq : (box27658_15_gram209_run0.bind (run row27658Orientation.signs 3 0x108381b2b281)) = box27658_15_gram209_run32 := by decide +kernel

private theorem box27658_15_gram209_run : box27658_15_gram207_right.bind (run row27658Orientation.signs 35 0x108381b2b281b296b1849253b6428132b2818471647082704270b170954081305310b296b0846493807360739253905376324371527142718071507140713270217095407310) = box27658_15_gram209_run32 :=
  run_from_eq row27658Orientation.signs 32 3 0x108381b2b281b296b1849253b6428132b2818471647082704270b170954081305310b296b0846493807360739253905376324371527142718071507140713270217095407310 box27658_15_gram209_run0_eq (box27658_15_gram209_run32_eq)

def box27658_15_gram209 : Tree 12 := .close 35 0x108381b2b281b296b1849253b6428132b2818471647082704270b170954081305310b296b0846493807360739253905376324371527142718071507140713270217095407310
private theorem box27658_15_gram209_checked : box27658_15_gram209.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram207_right = true :=
  Tree.checkToFrom_close_eq box27658_15_gram209_run (by decide +kernel)

def box27658_15_gram207 : Tree 12 := .split 10 0x9053b695b5409540531084715471827150714071 0 7 (98200402688833) box27658_15_gram208 box27658_15_gram209
private theorem box27658_15_gram207_checked : box27658_15_gram207.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram201_right = true :=
  Tree.checkToFrom_split_eq box27658_15_gram207_run box27658_15_gram207_left_eq box27658_15_gram207_right_eq box27658_15_gram208_checked box27658_15_gram209_checked

def box27658_15_gram201 : Tree 12 := .split 11 0xb2902130b0845074b083807342534371407132707310 1 7 (-77415875224478) box27658_15_gram202 box27658_15_gram207
theorem box27658_15_gram201_checked : box27658_15_gram201.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram200_left = true :=
  Tree.checkToFrom_split_eq box27658_15_gram201_run box27658_15_gram201_left_eq box27658_15_gram201_right_eq box27658_15_gram202_checked box27658_15_gram207_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
