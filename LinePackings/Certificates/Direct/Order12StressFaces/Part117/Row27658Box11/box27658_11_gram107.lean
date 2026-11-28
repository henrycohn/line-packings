module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box11.Bounds

/-! # Gram checks for row 27658 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_11_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram106_left.bind (run row27658Orientation.signs 6 0x321042512130b39732707310))).map Grid.toRows)
private def box27658_11_gram107_run0 : Option (Grid 12) := box27658_11_gram107_run0Rows.map Grid.ofRows
private theorem box27658_11_gram107_run0_eq : (box27658_11_gram106_left.bind (run row27658Orientation.signs 6 0x321042512130b39732707310)) = box27658_11_gram107_run0 := by decide +kernel

private theorem box27658_11_gram107_run : box27658_11_gram106_left.bind (run row27658Orientation.signs 6 0x321042512130b39732707310) = box27658_11_gram107_run0 :=
  box27658_11_gram107_run0_eq

private def box27658_11_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram107_run0 0 0 1 7 (-81468816110441) false).map Grid.toRows)
private def box27658_11_gram107_left : Option (Grid 12) := box27658_11_gram107_leftRows.map Grid.ofRows
private theorem box27658_11_gram107_left_eq : splitChild? row27658Orientation.signs box27658_11_gram107_run0 0 0 1 7 (-81468816110441) false = box27658_11_gram107_left := by decide +kernel

private def box27658_11_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram107_run0 0 0 1 7 (-81468816110441) true).map Grid.toRows)
private def box27658_11_gram107_right : Option (Grid 12) := box27658_11_gram107_rightRows.map Grid.ofRows
private theorem box27658_11_gram107_right_eq : splitChild? row27658Orientation.signs box27658_11_gram107_run0 0 0 1 7 (-81468816110441) true = box27658_11_gram107_right := by decide +kernel

private def box27658_11_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram107_left.bind (run row27658Orientation.signs 6 0x321050745471807140712170))).map Grid.toRows)
private def box27658_11_gram108_run0 : Option (Grid 12) := box27658_11_gram108_run0Rows.map Grid.ofRows
private theorem box27658_11_gram108_run0_eq : (box27658_11_gram107_left.bind (run row27658Orientation.signs 6 0x321050745471807140712170)) = box27658_11_gram108_run0 := by decide +kernel

private theorem box27658_11_gram108_run : box27658_11_gram107_left.bind (run row27658Orientation.signs 6 0x321050745471807140712170) = box27658_11_gram108_run0 :=
  box27658_11_gram108_run0_eq

private def box27658_11_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram108_run0 0 0 0 7 (80576053334763) false).map Grid.toRows)
private def box27658_11_gram108_left : Option (Grid 12) := box27658_11_gram108_leftRows.map Grid.ofRows
private theorem box27658_11_gram108_left_eq : splitChild? row27658Orientation.signs box27658_11_gram108_run0 0 0 0 7 (80576053334763) false = box27658_11_gram108_left := by decide +kernel

private def box27658_11_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram108_run0 0 0 0 7 (80576053334763) true).map Grid.toRows)
private def box27658_11_gram108_right : Option (Grid 12) := box27658_11_gram108_rightRows.map Grid.ofRows
private theorem box27658_11_gram108_right_eq : splitChild? row27658Orientation.signs box27658_11_gram108_run0 0 0 0 7 (80576053334763) true = box27658_11_gram108_right := by decide +kernel

private def box27658_11_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram108_left.bind (run row27658Orientation.signs 32 0x21baa265a165b18261528132b281826165ba86b9b187b5a6b296b18498738273925361528132613282b15271b721b621b5218470984097409540213073205310321065ba63b9b387b296b18482738073925381326132b28152714051b721b621b521b32150218470b7402130732053103210b296b284b184b08482738073925381325271b62150218470b17095402130732053103210b296b284b184b0848273807392536132b281427140515021b690b29084709540b14021307320531052103210b084b08380736052827152715071407150213270217073207310))).map Grid.toRows)
private def box27658_11_gram109_run0 : Option (Grid 12) := box27658_11_gram109_run0Rows.map Grid.ofRows
private theorem box27658_11_gram109_run0_eq : (box27658_11_gram108_left.bind (run row27658Orientation.signs 32 0x21baa265a165b18261528132b281826165ba86b9b187b5a6b296b18498738273925361528132613282b15271b721b621b5218470984097409540213073205310321065ba63b9b387b296b18482738073925381326132b28152714051b721b621b521b32150218470b7402130732053103210b296b284b184b08482738073925381325271b62150218470b17095402130732053103210b296b284b184b0848273807392536132b281427140515021b690b29084709540b14021307320531052103210b084b08380736052827152715071407150213270217073207310)) = box27658_11_gram109_run0 := by decide +kernel

private def box27658_11_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram109_run0.bind (run row27658Orientation.signs 32 0x21baa265a165b18261528132b281826165ba86b9b187b5a6b296b18498738273925361528132613282b15271b721b621b5218470984097409540213073205310321065ba63b9b387b296b18482738073925381326132b28152714051b721b621b521b32150218470b7402130732053103210b296b284b184b08482738073925381325271b62150218470b17095402130732053103210b296b284b184))).map Grid.toRows)
private def box27658_11_gram109_run32 : Option (Grid 12) := box27658_11_gram109_run32Rows.map Grid.ofRows
private theorem box27658_11_gram109_run32_eq : (box27658_11_gram109_run0.bind (run row27658Orientation.signs 32 0x21baa265a165b18261528132b281826165ba86b9b187b5a6b296b18498738273925361528132613282b15271b721b621b5218470984097409540213073205310321065ba63b9b387b296b18482738073925381326132b28152714051b721b621b521b32150218470b7402130732053103210b296b284b184b08482738073925381325271b62150218470b17095402130732053103210b296b284b184)) = box27658_11_gram109_run32 := by decide +kernel

private def box27658_11_gram109_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram109_run32.bind (run row27658Orientation.signs 32 0x21baa265a165b18261528132b281826165ba86b9b187b5a6b296b18498738273925361528132613282b15271b721b621b5218470984097409540213073205310321065ba63b9b387b296b18482738073925381326132b28152714051))).map Grid.toRows)
private def box27658_11_gram109_run64 : Option (Grid 12) := box27658_11_gram109_run64Rows.map Grid.ofRows
private theorem box27658_11_gram109_run64_eq : (box27658_11_gram109_run32.bind (run row27658Orientation.signs 32 0x21baa265a165b18261528132b281826165ba86b9b187b5a6b296b18498738273925361528132613282b15271b721b621b5218470984097409540213073205310321065ba63b9b387b296b18482738073925381326132b28152714051)) = box27658_11_gram109_run64 := by decide +kernel

private def box27658_11_gram109_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram109_run64.bind (run row27658Orientation.signs 14 0x21baa265a165b18261528132b281826165ba86b9b187b5a6b296b184))).map Grid.toRows)
private def box27658_11_gram109_run96 : Option (Grid 12) := box27658_11_gram109_run96Rows.map Grid.ofRows
private theorem box27658_11_gram109_run96_eq : (box27658_11_gram109_run64.bind (run row27658Orientation.signs 14 0x21baa265a165b18261528132b281826165ba86b9b187b5a6b296b184)) = box27658_11_gram109_run96 := by decide +kernel

private theorem box27658_11_gram109_run : box27658_11_gram108_left.bind (run row27658Orientation.signs 110 0x21baa265a165b18261528132b281826165ba86b9b187b5a6b296b18498738273925361528132613282b15271b721b621b5218470984097409540213073205310321065ba63b9b387b296b18482738073925381326132b28152714051b721b621b521b32150218470b7402130732053103210b296b284b184b08482738073925381325271b62150218470b17095402130732053103210b296b284b184b0848273807392536132b281427140515021b690b29084709540b14021307320531052103210b084b08380736052827152715071407150213270217073207310) = box27658_11_gram109_run96 :=
  run_from_eq row27658Orientation.signs 32 78 0x21baa265a165b18261528132b281826165ba86b9b187b5a6b296b18498738273925361528132613282b15271b721b621b5218470984097409540213073205310321065ba63b9b387b296b18482738073925381326132b28152714051b721b621b521b32150218470b7402130732053103210b296b284b184b08482738073925381325271b62150218470b17095402130732053103210b296b284b184b0848273807392536132b281427140515021b690b29084709540b14021307320531052103210b084b08380736052827152715071407150213270217073207310 box27658_11_gram109_run0_eq (run_from_eq row27658Orientation.signs 32 46 0x21baa265a165b18261528132b281826165ba86b9b187b5a6b296b18498738273925361528132613282b15271b721b621b5218470984097409540213073205310321065ba63b9b387b296b18482738073925381326132b28152714051b721b621b521b32150218470b7402130732053103210b296b284b184b08482738073925381325271b62150218470b17095402130732053103210b296b284b184 box27658_11_gram109_run32_eq (run_from_eq row27658Orientation.signs 32 14 0x21baa265a165b18261528132b281826165ba86b9b187b5a6b296b18498738273925361528132613282b15271b721b621b5218470984097409540213073205310321065ba63b9b387b296b18482738073925381326132b28152714051 box27658_11_gram109_run64_eq (box27658_11_gram109_run96_eq)))

def box27658_11_gram109 : Tree 12 := .close 110 0x21baa265a165b18261528132b281826165ba86b9b187b5a6b296b18498738273925361528132613282b15271b721b621b5218470984097409540213073205310321065ba63b9b387b296b18482738073925381326132b28152714051b721b621b521b32150218470b7402130732053103210b296b284b184b08482738073925381325271b62150218470b17095402130732053103210b296b284b184b0848273807392536132b281427140515021b690b29084709540b14021307320531052103210b084b08380736052827152715071407150213270217073207310
private theorem box27658_11_gram109_checked : box27658_11_gram109.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram108_left = true :=
  Tree.checkToFrom_close_eq box27658_11_gram109_run (by decide +kernel)

private def box27658_11_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram108_right.bind (run row27658Orientation.signs 12 0xb281b29092708270b170b084b08380738071327097407310))).map Grid.toRows)
private def box27658_11_gram110_run0 : Option (Grid 12) := box27658_11_gram110_run0Rows.map Grid.ofRows
private theorem box27658_11_gram110_run0_eq : (box27658_11_gram108_right.bind (run row27658Orientation.signs 12 0xb281b29092708270b170b084b08380738071327097407310)) = box27658_11_gram110_run0 := by decide +kernel

private theorem box27658_11_gram110_run : box27658_11_gram108_right.bind (run row27658Orientation.signs 12 0xb281b29092708270b170b084b08380738071327097407310) = box27658_11_gram110_run0 :=
  box27658_11_gram110_run0_eq

private def box27658_11_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram110_run0 0 0 1 7 (-87066100680975) false).map Grid.toRows)
private def box27658_11_gram110_left : Option (Grid 12) := box27658_11_gram110_leftRows.map Grid.ofRows
private theorem box27658_11_gram110_left_eq : splitChild? row27658Orientation.signs box27658_11_gram110_run0 0 0 1 7 (-87066100680975) false = box27658_11_gram110_left := by decide +kernel

private def box27658_11_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram110_run0 0 0 1 7 (-87066100680975) true).map Grid.toRows)
private def box27658_11_gram110_right : Option (Grid 12) := box27658_11_gram110_rightRows.map Grid.ofRows
private theorem box27658_11_gram110_right_eq : splitChild? row27658Orientation.signs box27658_11_gram110_run0 0 0 1 7 (-87066100680975) true = box27658_11_gram110_right := by decide +kernel

private def box27658_11_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram110_left.bind (run row27658Orientation.signs 32 0x65bab6216152954065bab296b621b296b621b296b284b18492539053613284708270b170b540954053103210b08480738471547182715271427180715071407121707310))).map Grid.toRows)
private def box27658_11_gram111_run0 : Option (Grid 12) := box27658_11_gram111_run0Rows.map Grid.ofRows
private theorem box27658_11_gram111_run0_eq : (box27658_11_gram110_left.bind (run row27658Orientation.signs 32 0x65bab6216152954065bab296b621b296b621b296b284b18492539053613284708270b170b540954053103210b08480738471547182715271427180715071407121707310)) = box27658_11_gram111_run0 := by decide +kernel

private def box27658_11_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram111_run0.bind (run row27658Orientation.signs 2 0x65bab621))).map Grid.toRows)
private def box27658_11_gram111_run32 : Option (Grid 12) := box27658_11_gram111_run32Rows.map Grid.ofRows
private theorem box27658_11_gram111_run32_eq : (box27658_11_gram111_run0.bind (run row27658Orientation.signs 2 0x65bab621)) = box27658_11_gram111_run32 := by decide +kernel

private theorem box27658_11_gram111_run : box27658_11_gram110_left.bind (run row27658Orientation.signs 34 0x65bab6216152954065bab296b621b296b621b296b284b18492539053613284708270b170b540954053103210b08480738471547182715271427180715071407121707310) = box27658_11_gram111_run32 :=
  run_from_eq row27658Orientation.signs 32 2 0x65bab6216152954065bab296b621b296b621b296b284b18492539053613284708270b170b540954053103210b08480738471547182715271427180715071407121707310 box27658_11_gram111_run0_eq (box27658_11_gram111_run32_eq)

private def box27658_11_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram111_run32 0 0 0 7 (86084061627729) false).map Grid.toRows)
private def box27658_11_gram111_left : Option (Grid 12) := box27658_11_gram111_leftRows.map Grid.ofRows
private theorem box27658_11_gram111_left_eq : splitChild? row27658Orientation.signs box27658_11_gram111_run32 0 0 0 7 (86084061627729) false = box27658_11_gram111_left := by decide +kernel

private def box27658_11_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram111_run32 0 0 0 7 (86084061627729) true).map Grid.toRows)
private def box27658_11_gram111_right : Option (Grid 12) := box27658_11_gram111_rightRows.map Grid.ofRows
private theorem box27658_11_gram111_right_eq : splitChild? row27658Orientation.signs box27658_11_gram111_run32 0 0 0 7 (86084061627729) true = box27658_11_gram111_right := by decide +kernel

private def box27658_11_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram111_left.bind (run row27658Orientation.signs 22 0x108381b2b1a2b182b28182708130b296a265a165b18481738073925361528132527153218470327021707310))).map Grid.toRows)
private def box27658_11_gram112_run0 : Option (Grid 12) := box27658_11_gram112_run0Rows.map Grid.ofRows
private theorem box27658_11_gram112_run0_eq : (box27658_11_gram111_left.bind (run row27658Orientation.signs 22 0x108381b2b1a2b182b28182708130b296a265a165b18481738073925361528132527153218470327021707310)) = box27658_11_gram112_run0 := by decide +kernel

private theorem box27658_11_gram112_run : box27658_11_gram111_left.bind (run row27658Orientation.signs 22 0x108381b2b1a2b182b28182708130b296a265a165b18481738073925361528132527153218470327021707310) = box27658_11_gram112_run0 :=
  box27658_11_gram112_run0_eq

def box27658_11_gram112 : Tree 12 := .close 22 0x108381b2b1a2b182b28182708130b296a265a165b18481738073925361528132527153218470327021707310
private theorem box27658_11_gram112_checked : box27658_11_gram112.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram111_left = true :=
  Tree.checkToFrom_close_eq box27658_11_gram112_run (by decide +kernel)

private def box27658_11_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram111_right.bind (run row27658Orientation.signs 24 0x108381b2b1a2b182b28182708130b296a2659265a165b184817380739253615265325271807153218470327021707310))).map Grid.toRows)
private def box27658_11_gram113_run0 : Option (Grid 12) := box27658_11_gram113_run0Rows.map Grid.ofRows
private theorem box27658_11_gram113_run0_eq : (box27658_11_gram111_right.bind (run row27658Orientation.signs 24 0x108381b2b1a2b182b28182708130b296a2659265a165b184817380739253615265325271807153218470327021707310)) = box27658_11_gram113_run0 := by decide +kernel

private theorem box27658_11_gram113_run : box27658_11_gram111_right.bind (run row27658Orientation.signs 24 0x108381b2b1a2b182b28182708130b296a2659265a165b184817380739253615265325271807153218470327021707310) = box27658_11_gram113_run0 :=
  box27658_11_gram113_run0_eq

def box27658_11_gram113 : Tree 12 := .close 24 0x108381b2b1a2b182b28182708130b296a2659265a165b184817380739253615265325271807153218470327021707310
private theorem box27658_11_gram113_checked : box27658_11_gram113.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram111_right = true :=
  Tree.checkToFrom_close_eq box27658_11_gram113_run (by decide +kernel)

def box27658_11_gram111 : Tree 12 := .split 34 0x65bab6216152954065bab296b621b296b621b296b284b18492539053613284708270b170b540954053103210b08480738471547182715271427180715071407121707310 0 7 (86084061627729) box27658_11_gram112 box27658_11_gram113
private theorem box27658_11_gram111_checked : box27658_11_gram111.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram110_left = true :=
  Tree.checkToFrom_split_eq box27658_11_gram111_run box27658_11_gram111_left_eq box27658_11_gram111_right_eq box27658_11_gram112_checked box27658_11_gram113_checked

private def box27658_11_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram110_right.bind (run row27658Orientation.signs 22 0xb296b621b296b284b184847092708270b170974095403210b084807361328271527142715071407121707310))).map Grid.toRows)
private def box27658_11_gram114_run0 : Option (Grid 12) := box27658_11_gram114_run0Rows.map Grid.ofRows
private theorem box27658_11_gram114_run0_eq : (box27658_11_gram110_right.bind (run row27658Orientation.signs 22 0xb296b621b296b284b184847092708270b170974095403210b084807361328271527142715071407121707310)) = box27658_11_gram114_run0 := by decide +kernel

private theorem box27658_11_gram114_run : box27658_11_gram110_right.bind (run row27658Orientation.signs 22 0xb296b621b296b284b184847092708270b170974095403210b084807361328271527142715071407121707310) = box27658_11_gram114_run0 :=
  box27658_11_gram114_run0_eq

private def box27658_11_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram114_run0 0 0 0 7 (86084061627729) false).map Grid.toRows)
private def box27658_11_gram114_left : Option (Grid 12) := box27658_11_gram114_leftRows.map Grid.ofRows
private theorem box27658_11_gram114_left_eq : splitChild? row27658Orientation.signs box27658_11_gram114_run0 0 0 0 7 (86084061627729) false = box27658_11_gram114_left := by decide +kernel

private def box27658_11_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram114_run0 0 0 0 7 (86084061627729) true).map Grid.toRows)
private def box27658_11_gram114_right : Option (Grid 12) := box27658_11_gram114_rightRows.map Grid.ofRows
private theorem box27658_11_gram114_right_eq : splitChild? row27658Orientation.signs box27658_11_gram114_run0 0 0 0 7 (86084061627729) true = box27658_11_gram114_right := by decide +kernel

private def box27658_11_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram114_left.bind (run row27658Orientation.signs 17 0xb482b281847082704270b296b1848073925381324071b62153218470327021707310))).map Grid.toRows)
private def box27658_11_gram115_run0 : Option (Grid 12) := box27658_11_gram115_run0Rows.map Grid.ofRows
private theorem box27658_11_gram115_run0_eq : (box27658_11_gram114_left.bind (run row27658Orientation.signs 17 0xb482b281847082704270b296b1848073925381324071b62153218470327021707310)) = box27658_11_gram115_run0 := by decide +kernel

private theorem box27658_11_gram115_run : box27658_11_gram114_left.bind (run row27658Orientation.signs 17 0xb482b281847082704270b296b1848073925381324071b62153218470327021707310) = box27658_11_gram115_run0 :=
  box27658_11_gram115_run0_eq

def box27658_11_gram115 : Tree 12 := .close 17 0xb482b281847082704270b296b1848073925381324071b62153218470327021707310
private theorem box27658_11_gram115_checked : box27658_11_gram115.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram114_left = true :=
  Tree.checkToFrom_close_eq box27658_11_gram115_run (by decide +kernel)

private def box27658_11_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram114_right.bind (run row27658Orientation.signs 19 0x84b2b281847082704270b296b184807392538132527180714071b62153218270327021707310))).map Grid.toRows)
private def box27658_11_gram116_run0 : Option (Grid 12) := box27658_11_gram116_run0Rows.map Grid.ofRows
private theorem box27658_11_gram116_run0_eq : (box27658_11_gram114_right.bind (run row27658Orientation.signs 19 0x84b2b281847082704270b296b184807392538132527180714071b62153218270327021707310)) = box27658_11_gram116_run0 := by decide +kernel

private theorem box27658_11_gram116_run : box27658_11_gram114_right.bind (run row27658Orientation.signs 19 0x84b2b281847082704270b296b184807392538132527180714071b62153218270327021707310) = box27658_11_gram116_run0 :=
  box27658_11_gram116_run0_eq

def box27658_11_gram116 : Tree 12 := .close 19 0x84b2b281847082704270b296b184807392538132527180714071b62153218270327021707310
private theorem box27658_11_gram116_checked : box27658_11_gram116.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram114_right = true :=
  Tree.checkToFrom_close_eq box27658_11_gram116_run (by decide +kernel)

def box27658_11_gram114 : Tree 12 := .split 22 0xb296b621b296b284b184847092708270b170974095403210b084807361328271527142715071407121707310 0 7 (86084061627729) box27658_11_gram115 box27658_11_gram116
private theorem box27658_11_gram114_checked : box27658_11_gram114.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram110_right = true :=
  Tree.checkToFrom_split_eq box27658_11_gram114_run box27658_11_gram114_left_eq box27658_11_gram114_right_eq box27658_11_gram115_checked box27658_11_gram116_checked

def box27658_11_gram110 : Tree 12 := .split 12 0xb281b29092708270b170b084b08380738071327097407310 1 7 (-87066100680975) box27658_11_gram111 box27658_11_gram114
private theorem box27658_11_gram110_checked : box27658_11_gram110.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram108_right = true :=
  Tree.checkToFrom_split_eq box27658_11_gram110_run box27658_11_gram110_left_eq box27658_11_gram110_right_eq box27658_11_gram111_checked box27658_11_gram114_checked

def box27658_11_gram108 : Tree 12 := .split 6 0x321050745471807140712170 0 7 (80576053334763) box27658_11_gram109 box27658_11_gram110
private theorem box27658_11_gram108_checked : box27658_11_gram108.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram107_left = true :=
  Tree.checkToFrom_split_eq box27658_11_gram108_run box27658_11_gram108_left_eq box27658_11_gram108_right_eq box27658_11_gram109_checked box27658_11_gram110_checked

private def box27658_11_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram107_right.bind (run row27658Orientation.signs 25 0x3210649797402130321040515021213032105071854021303210b3975074b283b08380735471827140715021327021707310))).map Grid.toRows)
private def box27658_11_gram117_run0 : Option (Grid 12) := box27658_11_gram117_run0Rows.map Grid.ofRows
private theorem box27658_11_gram117_run0_eq : (box27658_11_gram107_right.bind (run row27658Orientation.signs 25 0x3210649797402130321040515021213032105071854021303210b3975074b283b08380735471827140715021327021707310)) = box27658_11_gram117_run0 := by decide +kernel

private theorem box27658_11_gram117_run : box27658_11_gram107_right.bind (run row27658Orientation.signs 25 0x3210649797402130321040515021213032105071854021303210b3975074b283b08380735471827140715021327021707310) = box27658_11_gram117_run0 :=
  box27658_11_gram117_run0_eq

private def box27658_11_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram117_run0 0 0 0 7 (80576053334763) false).map Grid.toRows)
private def box27658_11_gram117_left : Option (Grid 12) := box27658_11_gram117_leftRows.map Grid.ofRows
private theorem box27658_11_gram117_left_eq : splitChild? row27658Orientation.signs box27658_11_gram117_run0 0 0 0 7 (80576053334763) false = box27658_11_gram117_left := by decide +kernel

private def box27658_11_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram117_run0 0 0 0 7 (80576053334763) true).map Grid.toRows)
private def box27658_11_gram117_right : Option (Grid 12) := box27658_11_gram117_rightRows.map Grid.ofRows
private theorem box27658_11_gram117_right_eq : splitChild? row27658Orientation.signs box27658_11_gram117_run0 0 0 0 7 (80576053334763) true = box27658_11_gram117_right := by decide +kernel

private def box27658_11_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram117_left.bind (run row27658Orientation.signs 32 0x9183984398b284b291b281b2b192b482b182b1328132b281437182714271b170917071302130b32073203210b296b084928398738273817390738073b643437198704370327021709740713073207310))).map Grid.toRows)
private def box27658_11_gram118_run0 : Option (Grid 12) := box27658_11_gram118_run0Rows.map Grid.ofRows
private theorem box27658_11_gram118_run0_eq : (box27658_11_gram117_left.bind (run row27658Orientation.signs 32 0x9183984398b284b291b281b2b192b482b182b1328132b281437182714271b170917071302130b32073203210b296b084928398738273817390738073b643437198704370327021709740713073207310)) = box27658_11_gram118_run0 := by decide +kernel

private def box27658_11_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram118_run0.bind (run row27658Orientation.signs 8 0x9183984398b284b291b281b2b192b482))).map Grid.toRows)
private def box27658_11_gram118_run32 : Option (Grid 12) := box27658_11_gram118_run32Rows.map Grid.ofRows
private theorem box27658_11_gram118_run32_eq : (box27658_11_gram118_run0.bind (run row27658Orientation.signs 8 0x9183984398b284b291b281b2b192b482)) = box27658_11_gram118_run32 := by decide +kernel

private theorem box27658_11_gram118_run : box27658_11_gram117_left.bind (run row27658Orientation.signs 40 0x9183984398b284b291b281b2b192b482b182b1328132b281437182714271b170917071302130b32073203210b296b084928398738273817390738073b643437198704370327021709740713073207310) = box27658_11_gram118_run32 :=
  run_from_eq row27658Orientation.signs 32 8 0x9183984398b284b291b281b2b192b482b182b1328132b281437182714271b170917071302130b32073203210b296b084928398738273817390738073b643437198704370327021709740713073207310 box27658_11_gram118_run0_eq (box27658_11_gram118_run32_eq)

def box27658_11_gram118 : Tree 12 := .close 40 0x9183984398b284b291b281b2b192b482b182b1328132b281437182714271b170917071302130b32073203210b296b084928398738273817390738073b643437198704370327021709740713073207310
private theorem box27658_11_gram118_checked : box27658_11_gram118.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram117_left = true :=
  Tree.checkToFrom_close_eq box27658_11_gram118_run (by decide +kernel)

private def box27658_11_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram117_right.bind (run row27658Orientation.signs 32 0xb1848132b28184718271b170954021303210b796b296b08480738132847182714051b62176215021b1709740213073203210b296b0848073925381326132b28182718132827152714051b621b17095402130732053103210b296b284b0848073925381326132b28152714271502182704270b17095402130732053103210b0848073b64380714370327021707310))).map Grid.toRows)
private def box27658_11_gram119_run0 : Option (Grid 12) := box27658_11_gram119_run0Rows.map Grid.ofRows
private theorem box27658_11_gram119_run0_eq : (box27658_11_gram117_right.bind (run row27658Orientation.signs 32 0xb1848132b28184718271b170954021303210b796b296b08480738132847182714051b62176215021b1709740213073203210b296b0848073925381326132b28182718132827152714051b621b17095402130732053103210b296b284b0848073925381326132b28152714271502182704270b17095402130732053103210b0848073b64380714370327021707310)) = box27658_11_gram119_run0 := by decide +kernel

private def box27658_11_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram119_run0.bind (run row27658Orientation.signs 32 0xb1848132b28184718271b170954021303210b796b296b08480738132847182714051b62176215021b1709740213073203210b296b0848073925381326132b28182718132827152714051b621b170))).map Grid.toRows)
private def box27658_11_gram119_run32 : Option (Grid 12) := box27658_11_gram119_run32Rows.map Grid.ofRows
private theorem box27658_11_gram119_run32_eq : (box27658_11_gram119_run0.bind (run row27658Orientation.signs 32 0xb1848132b28184718271b170954021303210b796b296b08480738132847182714051b62176215021b1709740213073203210b296b0848073925381326132b28182718132827152714051b621b170)) = box27658_11_gram119_run32 := by decide +kernel

private def box27658_11_gram119_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram119_run32.bind (run row27658Orientation.signs 7 0xb1848132b28184718271b1709540))).map Grid.toRows)
private def box27658_11_gram119_run64 : Option (Grid 12) := box27658_11_gram119_run64Rows.map Grid.ofRows
private theorem box27658_11_gram119_run64_eq : (box27658_11_gram119_run32.bind (run row27658Orientation.signs 7 0xb1848132b28184718271b1709540)) = box27658_11_gram119_run64 := by decide +kernel

private theorem box27658_11_gram119_run : box27658_11_gram117_right.bind (run row27658Orientation.signs 71 0xb1848132b28184718271b170954021303210b796b296b08480738132847182714051b62176215021b1709740213073203210b296b0848073925381326132b28182718132827152714051b621b17095402130732053103210b296b284b0848073925381326132b28152714271502182704270b17095402130732053103210b0848073b64380714370327021707310) = box27658_11_gram119_run64 :=
  run_from_eq row27658Orientation.signs 32 39 0xb1848132b28184718271b170954021303210b796b296b08480738132847182714051b62176215021b1709740213073203210b296b0848073925381326132b28182718132827152714051b621b17095402130732053103210b296b284b0848073925381326132b28152714271502182704270b17095402130732053103210b0848073b64380714370327021707310 box27658_11_gram119_run0_eq (run_from_eq row27658Orientation.signs 32 7 0xb1848132b28184718271b170954021303210b796b296b08480738132847182714051b62176215021b1709740213073203210b296b0848073925381326132b28182718132827152714051b621b170 box27658_11_gram119_run32_eq (box27658_11_gram119_run64_eq))

private def box27658_11_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram119_run64 0 0 1 7 (-75871531539907) false).map Grid.toRows)
private def box27658_11_gram119_left : Option (Grid 12) := box27658_11_gram119_leftRows.map Grid.ofRows
private theorem box27658_11_gram119_left_eq : splitChild? row27658Orientation.signs box27658_11_gram119_run64 0 0 1 7 (-75871531539907) false = box27658_11_gram119_left := by decide +kernel

private def box27658_11_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram119_run64 0 0 1 7 (-75871531539907) true).map Grid.toRows)
private def box27658_11_gram119_right : Option (Grid 12) := box27658_11_gram119_rightRows.map Grid.ofRows
private theorem box27658_11_gram119_right_eq : splitChild? row27658Orientation.signs box27658_11_gram119_run64 0 0 1 7 (-75871531539907) true = box27658_11_gram119_right := by decide +kernel

private def box27658_11_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram119_left.bind (run row27658Orientation.signs 32 0xb2a1b2818271b1a5a265a1658193a1b291b2b18261528132b2818271b521984065bab587b187b296a26592538132b281857184718271b721917097409540531065bab296b184925381328471547182715271807150714071b621b521))).map Grid.toRows)
private def box27658_11_gram120_run0 : Option (Grid 12) := box27658_11_gram120_run0Rows.map Grid.ofRows
private theorem box27658_11_gram120_run0_eq : (box27658_11_gram119_left.bind (run row27658Orientation.signs 32 0xb2a1b2818271b1a5a265a1658193a1b291b2b18261528132b2818271b521984065bab587b187b296a26592538132b281857184718271b721917097409540531065bab296b184925381328471547182715271807150714071b621b521)) = box27658_11_gram120_run0 := by decide +kernel

private def box27658_11_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram120_run0.bind (run row27658Orientation.signs 14 0xb2a1b2818271b1a5a265a1658193a1b291b2b18261528132b2818271))).map Grid.toRows)
private def box27658_11_gram120_run32 : Option (Grid 12) := box27658_11_gram120_run32Rows.map Grid.ofRows
private theorem box27658_11_gram120_run32_eq : (box27658_11_gram120_run0.bind (run row27658Orientation.signs 14 0xb2a1b2818271b1a5a265a1658193a1b291b2b18261528132b2818271)) = box27658_11_gram120_run32 := by decide +kernel

private theorem box27658_11_gram120_run : box27658_11_gram119_left.bind (run row27658Orientation.signs 46 0xb2a1b2818271b1a5a265a1658193a1b291b2b18261528132b2818271b521984065bab587b187b296a26592538132b281857184718271b721917097409540531065bab296b184925381328471547182715271807150714071b621b521) = box27658_11_gram120_run32 :=
  run_from_eq row27658Orientation.signs 32 14 0xb2a1b2818271b1a5a265a1658193a1b291b2b18261528132b2818271b521984065bab587b187b296a26592538132b281857184718271b721917097409540531065bab296b184925381328471547182715271807150714071b621b521 box27658_11_gram120_run0_eq (box27658_11_gram120_run32_eq)

def box27658_11_gram120 : Tree 12 := .close 46 0xb2a1b2818271b1a5a265a1658193a1b291b2b18261528132b2818271b521984065bab587b187b296a26592538132b281857184718271b721917097409540531065bab296b184925381328471547182715271807150714071b621b521
private theorem box27658_11_gram120_checked : box27658_11_gram120.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram119_left = true :=
  Tree.checkToFrom_close_eq box27658_11_gram120_run (by decide +kernel)

private def box27658_11_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram119_right.bind (run row27658Orientation.signs 19 0x84b282b1b2818471827142712130b187b2969253813282715271b721b62153213270b7407310))).map Grid.toRows)
private def box27658_11_gram121_run0 : Option (Grid 12) := box27658_11_gram121_run0Rows.map Grid.ofRows
private theorem box27658_11_gram121_run0_eq : (box27658_11_gram119_right.bind (run row27658Orientation.signs 19 0x84b282b1b2818471827142712130b187b2969253813282715271b721b62153213270b7407310)) = box27658_11_gram121_run0 := by decide +kernel

private theorem box27658_11_gram121_run : box27658_11_gram119_right.bind (run row27658Orientation.signs 19 0x84b282b1b2818471827142712130b187b2969253813282715271b721b62153213270b7407310) = box27658_11_gram121_run0 :=
  box27658_11_gram121_run0_eq

def box27658_11_gram121 : Tree 12 := .close 19 0x84b282b1b2818471827142712130b187b2969253813282715271b721b62153213270b7407310
private theorem box27658_11_gram121_checked : box27658_11_gram121.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram119_right = true :=
  Tree.checkToFrom_close_eq box27658_11_gram121_run (by decide +kernel)

def box27658_11_gram119 : Tree 12 := .split 71 0xb1848132b28184718271b170954021303210b796b296b08480738132847182714051b62176215021b1709740213073203210b296b0848073925381326132b28182718132827152714051b621b17095402130732053103210b296b284b0848073925381326132b28152714271502182704270b17095402130732053103210b0848073b64380714370327021707310 1 7 (-75871531539907) box27658_11_gram120 box27658_11_gram121
private theorem box27658_11_gram119_checked : box27658_11_gram119.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram117_right = true :=
  Tree.checkToFrom_split_eq box27658_11_gram119_run box27658_11_gram119_left_eq box27658_11_gram119_right_eq box27658_11_gram120_checked box27658_11_gram121_checked

def box27658_11_gram117 : Tree 12 := .split 25 0x3210649797402130321040515021213032105071854021303210b3975074b283b08380735471827140715021327021707310 0 7 (80576053334763) box27658_11_gram118 box27658_11_gram119
private theorem box27658_11_gram117_checked : box27658_11_gram117.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram107_right = true :=
  Tree.checkToFrom_split_eq box27658_11_gram117_run box27658_11_gram117_left_eq box27658_11_gram117_right_eq box27658_11_gram118_checked box27658_11_gram119_checked

def box27658_11_gram107 : Tree 12 := .split 6 0x321042512130b39732707310 1 7 (-81468816110441) box27658_11_gram108 box27658_11_gram117
theorem box27658_11_gram107_checked : box27658_11_gram107.checkToFrom row27658Orientation.signs (fun _ => false) box27658_11_gram106_left = true :=
  Tree.checkToFrom_split_eq box27658_11_gram107_run box27658_11_gram107_left_eq box27658_11_gram107_right_eq box27658_11_gram108_checked box27658_11_gram117_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
