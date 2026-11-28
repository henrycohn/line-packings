module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

/-! # Gram checks for row 27686 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_9_gram83_run : box27686_9_gram82_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram82_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram82_left

private def box27686_9_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram82_left 0 0 1 10 (158837298165003) false).map Grid.toRows)
private def box27686_9_gram83_left : Option (Grid 12) := box27686_9_gram83_leftRows.map Grid.ofRows
private theorem box27686_9_gram83_left_eq : splitChild? row27686Orientation.signs box27686_9_gram82_left 0 0 1 10 (158837298165003) false = box27686_9_gram83_left := by decide +kernel

private def box27686_9_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram82_left 0 0 1 10 (158837298165003) true).map Grid.toRows)
private def box27686_9_gram83_right : Option (Grid 12) := box27686_9_gram83_rightRows.map Grid.ofRows
private theorem box27686_9_gram83_right_eq : splitChild? row27686Orientation.signs box27686_9_gram82_left 0 0 1 10 (158837298165003) true = box27686_9_gram83_right := by decide +kernel

private theorem box27686_9_gram84_run : box27686_9_gram83_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram83_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram83_left

private def box27686_9_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram83_left 0 0 1 7 (-158837298165004) false).map Grid.toRows)
private def box27686_9_gram84_left : Option (Grid 12) := box27686_9_gram84_leftRows.map Grid.ofRows
private theorem box27686_9_gram84_left_eq : splitChild? row27686Orientation.signs box27686_9_gram83_left 0 0 1 7 (-158837298165004) false = box27686_9_gram84_left := by decide +kernel

private def box27686_9_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram83_left 0 0 1 7 (-158837298165004) true).map Grid.toRows)
private def box27686_9_gram84_right : Option (Grid 12) := box27686_9_gram84_rightRows.map Grid.ofRows
private theorem box27686_9_gram84_right_eq : splitChild? row27686Orientation.signs box27686_9_gram83_left 0 0 1 7 (-158837298165004) true = box27686_9_gram84_right := by decide +kernel

private def box27686_9_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram84_left.bind (run row27686Orientation.signs 7 0xa97491744351974054a1a4717031))).map Grid.toRows)
private def box27686_9_gram85_run0 : Option (Grid 12) := box27686_9_gram85_run0Rows.map Grid.ofRows
private theorem box27686_9_gram85_run0_eq : (box27686_9_gram84_left.bind (run row27686Orientation.signs 7 0xa97491744351974054a1a4717031)) = box27686_9_gram85_run0 := by decide +kernel

private theorem box27686_9_gram85_run : box27686_9_gram84_left.bind (run row27686Orientation.signs 7 0xa97491744351974054a1a4717031) = box27686_9_gram85_run0 :=
  box27686_9_gram85_run0_eq

private def box27686_9_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram85_run0 0 0 3 7 (-59145494875108) false).map Grid.toRows)
private def box27686_9_gram85_left : Option (Grid 12) := box27686_9_gram85_leftRows.map Grid.ofRows
private theorem box27686_9_gram85_left_eq : splitChild? row27686Orientation.signs box27686_9_gram85_run0 0 0 3 7 (-59145494875108) false = box27686_9_gram85_left := by decide +kernel

private def box27686_9_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram85_run0 0 0 3 7 (-59145494875108) true).map Grid.toRows)
private def box27686_9_gram85_right : Option (Grid 12) := box27686_9_gram85_rightRows.map Grid.ofRows
private theorem box27686_9_gram85_right_eq : splitChild? row27686Orientation.signs box27686_9_gram85_run0 0 0 3 7 (-59145494875108) true = box27686_9_gram85_right := by decide +kernel

private def box27686_9_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram85_left.bind (run row27686Orientation.signs 32 0x73a887939870974073a887a380a38793407380917341a0419031703140319870a470a37097409140713087a380a391734073809143717341a0419831903170314031a470a370974091407130917340734371a0517341a0415041903170314031a47097409140713054739173a07390734073754375a154a14371734170314031a4709740713043717341a04170317130734170317130734170314031713073417031713073417031439171309173a0737031))).map Grid.toRows)
private def box27686_9_gram86_run0 : Option (Grid 12) := box27686_9_gram86_run0Rows.map Grid.ofRows
private theorem box27686_9_gram86_run0_eq : (box27686_9_gram85_left.bind (run row27686Orientation.signs 32 0x73a887939870974073a887a380a38793407380917341a0419031703140319870a470a37097409140713087a380a391734073809143717341a0419831903170314031a470a370974091407130917340734371a0517341a0415041903170314031a47097409140713054739173a07390734073754375a154a14371734170314031a4709740713043717341a04170317130734170317130734170314031713073417031713073417031439171309173a0737031)) = box27686_9_gram86_run0 := by decide +kernel

private def box27686_9_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram86_run0.bind (run row27686Orientation.signs 32 0x73a887939870974073a887a380a38793407380917341a0419031703140319870a470a37097409140713087a380a391734073809143717341a0419831903170314031a470a370974091407130917340734371a0517341a0415041903170314031a47097409140713054739173a07390734073))).map Grid.toRows)
private def box27686_9_gram86_run32 : Option (Grid 12) := box27686_9_gram86_run32Rows.map Grid.ofRows
private theorem box27686_9_gram86_run32_eq : (box27686_9_gram86_run0.bind (run row27686Orientation.signs 32 0x73a887939870974073a887a380a38793407380917341a0419031703140319870a470a37097409140713087a380a391734073809143717341a0419831903170314031a470a370974091407130917340734371a0517341a0415041903170314031a47097409140713054739173a07390734073)) = box27686_9_gram86_run32 := by decide +kernel

private def box27686_9_gram86_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram86_run32.bind (run row27686Orientation.signs 25 0x73a887939870974073a887a380a38793407380917341a0419031703140319870a470a37097409140713087a380a391734073))).map Grid.toRows)
private def box27686_9_gram86_run64 : Option (Grid 12) := box27686_9_gram86_run64Rows.map Grid.ofRows
private theorem box27686_9_gram86_run64_eq : (box27686_9_gram86_run32.bind (run row27686Orientation.signs 25 0x73a887939870974073a887a380a38793407380917341a0419031703140319870a470a37097409140713087a380a391734073)) = box27686_9_gram86_run64 := by decide +kernel

private theorem box27686_9_gram86_run : box27686_9_gram85_left.bind (run row27686Orientation.signs 89 0x73a887939870974073a887a380a38793407380917341a0419031703140319870a470a37097409140713087a380a391734073809143717341a0419831903170314031a470a370974091407130917340734371a0517341a0415041903170314031a47097409140713054739173a07390734073754375a154a14371734170314031a4709740713043717341a04170317130734170317130734170314031713073417031713073417031439171309173a0737031) = box27686_9_gram86_run64 :=
  run_from_eq row27686Orientation.signs 32 57 0x73a887939870974073a887a380a38793407380917341a0419031703140319870a470a37097409140713087a380a391734073809143717341a0419831903170314031a470a370974091407130917340734371a0517341a0415041903170314031a47097409140713054739173a07390734073754375a154a14371734170314031a4709740713043717341a04170317130734170317130734170314031713073417031713073417031439171309173a0737031 box27686_9_gram86_run0_eq (run_from_eq row27686Orientation.signs 32 25 0x73a887939870974073a887a380a38793407380917341a0419031703140319870a470a37097409140713087a380a391734073809143717341a0419831903170314031a470a370974091407130917340734371a0517341a0415041903170314031a47097409140713054739173a07390734073 box27686_9_gram86_run32_eq (box27686_9_gram86_run64_eq))

def box27686_9_gram86 : Tree 12 := .close 89 0x73a887939870974073a887a380a38793407380917341a0419031703140319870a470a37097409140713087a380a391734073809143717341a0419831903170314031a470a370974091407130917340734371a0517341a0415041903170314031a47097409140713054739173a07390734073754375a154a14371734170314031a4709740713043717341a04170317130734170317130734170314031713073417031713073417031439171309173a0737031
private theorem box27686_9_gram86_checked : box27686_9_gram86.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram85_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram86_run (by decide +kernel)

private def box27686_9_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram85_right.bind (run row27686Orientation.signs 7 0x9073703140314370974071307031))).map Grid.toRows)
private def box27686_9_gram87_run0 : Option (Grid 12) := box27686_9_gram87_run0Rows.map Grid.ofRows
private theorem box27686_9_gram87_run0_eq : (box27686_9_gram85_right.bind (run row27686Orientation.signs 7 0x9073703140314370974071307031)) = box27686_9_gram87_run0 := by decide +kernel

private theorem box27686_9_gram87_run : box27686_9_gram85_right.bind (run row27686Orientation.signs 7 0x9073703140314370974071307031) = box27686_9_gram87_run0 :=
  box27686_9_gram87_run0_eq

private def box27686_9_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram87_run0 0 0 1 10 (135438415910916) false).map Grid.toRows)
private def box27686_9_gram87_left : Option (Grid 12) := box27686_9_gram87_leftRows.map Grid.ofRows
private theorem box27686_9_gram87_left_eq : splitChild? row27686Orientation.signs box27686_9_gram87_run0 0 0 1 10 (135438415910916) false = box27686_9_gram87_left := by decide +kernel

private def box27686_9_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram87_run0 0 0 1 10 (135438415910916) true).map Grid.toRows)
private def box27686_9_gram87_right : Option (Grid 12) := box27686_9_gram87_rightRows.map Grid.ofRows
private theorem box27686_9_gram87_right_eq : splitChild? row27686Orientation.signs box27686_9_gram87_run0 0 0 1 10 (135438415910916) true = box27686_9_gram87_right := by decide +kernel

private def box27686_9_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram87_left.bind (run row27686Orientation.signs 3 0xa341a041a471))).map Grid.toRows)
private def box27686_9_gram88_run0 : Option (Grid 12) := box27686_9_gram88_run0Rows.map Grid.ofRows
private theorem box27686_9_gram88_run0_eq : (box27686_9_gram87_left.bind (run row27686Orientation.signs 3 0xa341a041a471)) = box27686_9_gram88_run0 := by decide +kernel

private theorem box27686_9_gram88_run : box27686_9_gram87_left.bind (run row27686Orientation.signs 3 0xa341a041a471) = box27686_9_gram88_run0 :=
  box27686_9_gram88_run0_eq

private def box27686_9_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram88_run0 0 0 1 7 (-179991307376046) false).map Grid.toRows)
private def box27686_9_gram88_left : Option (Grid 12) := box27686_9_gram88_leftRows.map Grid.ofRows
private theorem box27686_9_gram88_left_eq : splitChild? row27686Orientation.signs box27686_9_gram88_run0 0 0 1 7 (-179991307376046) false = box27686_9_gram88_left := by decide +kernel

private def box27686_9_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram88_run0 0 0 1 7 (-179991307376046) true).map Grid.toRows)
private def box27686_9_gram88_right : Option (Grid 12) := box27686_9_gram88_rightRows.map Grid.ofRows
private theorem box27686_9_gram88_right_eq : splitChild? row27686Orientation.signs box27686_9_gram88_run0 0 0 1 7 (-179991307376046) true = box27686_9_gram88_right := by decide +kernel

private def box27686_9_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram88_left.bind (run row27686Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27686_9_gram89_run0 : Option (Grid 12) := box27686_9_gram89_run0Rows.map Grid.ofRows
private theorem box27686_9_gram89_run0_eq : (box27686_9_gram88_left.bind (run row27686Orientation.signs 1 0x7210)) = box27686_9_gram89_run0 := by decide +kernel

private theorem box27686_9_gram89_run : box27686_9_gram88_left.bind (run row27686Orientation.signs 1 0x7210) = box27686_9_gram89_run0 :=
  box27686_9_gram89_run0_eq

def box27686_9_gram89 : Tree 12 := .close 1 0x7210
private theorem box27686_9_gram89_checked : box27686_9_gram89.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram88_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram89_run (by decide +kernel)

private def box27686_9_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram88_right.bind (run row27686Orientation.signs 17 0xa097a094a983a0838091a3419870974087a380a391739073a471a371437173417031))).map Grid.toRows)
private def box27686_9_gram90_run0 : Option (Grid 12) := box27686_9_gram90_run0Rows.map Grid.ofRows
private theorem box27686_9_gram90_run0_eq : (box27686_9_gram88_right.bind (run row27686Orientation.signs 17 0xa097a094a983a0838091a3419870974087a380a391739073a471a371437173417031)) = box27686_9_gram90_run0 := by decide +kernel

private theorem box27686_9_gram90_run : box27686_9_gram88_right.bind (run row27686Orientation.signs 17 0xa097a094a983a0838091a3419870974087a380a391739073a471a371437173417031) = box27686_9_gram90_run0 :=
  box27686_9_gram90_run0_eq

def box27686_9_gram90 : Tree 12 := .close 17 0xa097a094a983a0838091a3419870974087a380a391739073a471a371437173417031
private theorem box27686_9_gram90_checked : box27686_9_gram90.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram88_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram90_run (by decide +kernel)

def box27686_9_gram88 : Tree 12 := .split 3 0xa341a041a471 1 7 (-179991307376046) box27686_9_gram89 box27686_9_gram90
private theorem box27686_9_gram88_checked : box27686_9_gram88.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram87_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram88_run box27686_9_gram88_left_eq box27686_9_gram88_right_eq box27686_9_gram89_checked box27686_9_gram90_checked

private def box27686_9_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram87_right.bind (run row27686Orientation.signs 30 0x73a88793974073a887939073703140314370713073a887939870974087a380a38793a341a04140319870437087a380a3a471a451a351a04140314370))).map Grid.toRows)
private def box27686_9_gram91_run0 : Option (Grid 12) := box27686_9_gram91_run0Rows.map Grid.ofRows
private theorem box27686_9_gram91_run0_eq : (box27686_9_gram87_right.bind (run row27686Orientation.signs 30 0x73a88793974073a887939073703140314370713073a887939870974087a380a38793a341a04140319870437087a380a3a471a451a351a04140314370)) = box27686_9_gram91_run0 := by decide +kernel

private theorem box27686_9_gram91_run : box27686_9_gram87_right.bind (run row27686Orientation.signs 30 0x73a88793974073a887939073703140314370713073a887939870974087a380a38793a341a04140319870437087a380a3a471a451a351a04140314370) = box27686_9_gram91_run0 :=
  box27686_9_gram91_run0_eq

def box27686_9_gram91 : Tree 12 := .close 30 0x73a88793974073a887939073703140314370713073a887939870974087a380a38793a341a04140319870437087a380a3a471a451a351a04140314370
private theorem box27686_9_gram91_checked : box27686_9_gram91.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram87_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram91_run (by decide +kernel)

def box27686_9_gram87 : Tree 12 := .split 7 0x9073703140314370974071307031 1 10 (135438415910916) box27686_9_gram88 box27686_9_gram91
private theorem box27686_9_gram87_checked : box27686_9_gram87.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram85_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram87_run box27686_9_gram87_left_eq box27686_9_gram87_right_eq box27686_9_gram88_checked box27686_9_gram91_checked

def box27686_9_gram85 : Tree 12 := .split 7 0xa97491744351974054a1a4717031 3 7 (-59145494875108) box27686_9_gram86 box27686_9_gram87
private theorem box27686_9_gram85_checked : box27686_9_gram85.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram84_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram85_run box27686_9_gram85_left_eq box27686_9_gram85_right_eq box27686_9_gram86_checked box27686_9_gram87_checked

private def box27686_9_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram84_right.bind (run row27686Orientation.signs 7 0x437195417341437575a154a1a471))).map Grid.toRows)
private def box27686_9_gram92_run0 : Option (Grid 12) := box27686_9_gram92_run0Rows.map Grid.ofRows
private theorem box27686_9_gram92_run0_eq : (box27686_9_gram84_right.bind (run row27686Orientation.signs 7 0x437195417341437575a154a1a471)) = box27686_9_gram92_run0 := by decide +kernel

private theorem box27686_9_gram92_run : box27686_9_gram84_right.bind (run row27686Orientation.signs 7 0x437195417341437575a154a1a471) = box27686_9_gram92_run0 :=
  box27686_9_gram92_run0_eq

private def box27686_9_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram92_run0 0 0 1 7 (-135438415910918) false).map Grid.toRows)
private def box27686_9_gram92_left : Option (Grid 12) := box27686_9_gram92_leftRows.map Grid.ofRows
private theorem box27686_9_gram92_left_eq : splitChild? row27686Orientation.signs box27686_9_gram92_run0 0 0 1 7 (-135438415910918) false = box27686_9_gram92_left := by decide +kernel

private def box27686_9_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram92_run0 0 0 1 7 (-135438415910918) true).map Grid.toRows)
private def box27686_9_gram92_right : Option (Grid 12) := box27686_9_gram92_rightRows.map Grid.ofRows
private theorem box27686_9_gram92_right_eq : splitChild? row27686Orientation.signs box27686_9_gram92_run0 0 0 1 7 (-135438415910918) true = box27686_9_gram92_right := by decide +kernel

private def box27686_9_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram92_left.bind (run row27686Orientation.signs 9 0x879398319173974070314031a47143717341))).map Grid.toRows)
private def box27686_9_gram93_run0 : Option (Grid 12) := box27686_9_gram93_run0Rows.map Grid.ofRows
private theorem box27686_9_gram93_run0_eq : (box27686_9_gram92_left.bind (run row27686Orientation.signs 9 0x879398319173974070314031a47143717341)) = box27686_9_gram93_run0 := by decide +kernel

private theorem box27686_9_gram93_run : box27686_9_gram92_left.bind (run row27686Orientation.signs 9 0x879398319173974070314031a47143717341) = box27686_9_gram93_run0 :=
  box27686_9_gram93_run0_eq

private def box27686_9_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram93_run0 0 0 1 10 (135438415910916) false).map Grid.toRows)
private def box27686_9_gram93_left : Option (Grid 12) := box27686_9_gram93_leftRows.map Grid.ofRows
private theorem box27686_9_gram93_left_eq : splitChild? row27686Orientation.signs box27686_9_gram93_run0 0 0 1 10 (135438415910916) false = box27686_9_gram93_left := by decide +kernel

private def box27686_9_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram93_run0 0 0 1 10 (135438415910916) true).map Grid.toRows)
private def box27686_9_gram93_right : Option (Grid 12) := box27686_9_gram93_rightRows.map Grid.ofRows
private theorem box27686_9_gram93_right_eq : splitChild? row27686Orientation.signs box27686_9_gram93_run0 0 0 1 10 (135438415910916) true = box27686_9_gram93_right := by decide +kernel

private def box27686_9_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram93_left.bind (run row27686Orientation.signs 2 0x73a8a371))).map Grid.toRows)
private def box27686_9_gram94_run0 : Option (Grid 12) := box27686_9_gram94_run0Rows.map Grid.ofRows
private theorem box27686_9_gram94_run0_eq : (box27686_9_gram93_left.bind (run row27686Orientation.signs 2 0x73a8a371)) = box27686_9_gram94_run0 := by decide +kernel

private theorem box27686_9_gram94_run : box27686_9_gram93_left.bind (run row27686Orientation.signs 2 0x73a8a371) = box27686_9_gram94_run0 :=
  box27686_9_gram94_run0_eq

def box27686_9_gram94 : Tree 12 := .close 2 0x73a8a371
private theorem box27686_9_gram94_checked : box27686_9_gram94.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram93_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram94_run (by decide +kernel)

private def box27686_9_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram93_right.bind (run row27686Orientation.signs 21 0x95b885a48493987395738573a4735473754373a887a387939870a38787a380a375a154a1a471a371a041))).map Grid.toRows)
private def box27686_9_gram95_run0 : Option (Grid 12) := box27686_9_gram95_run0Rows.map Grid.ofRows
private theorem box27686_9_gram95_run0_eq : (box27686_9_gram93_right.bind (run row27686Orientation.signs 21 0x95b885a48493987395738573a4735473754373a887a387939870a38787a380a375a154a1a471a371a041)) = box27686_9_gram95_run0 := by decide +kernel

private theorem box27686_9_gram95_run : box27686_9_gram93_right.bind (run row27686Orientation.signs 21 0x95b885a48493987395738573a4735473754373a887a387939870a38787a380a375a154a1a471a371a041) = box27686_9_gram95_run0 :=
  box27686_9_gram95_run0_eq

def box27686_9_gram95 : Tree 12 := .close 21 0x95b885a48493987395738573a4735473754373a887a387939870a38787a380a375a154a1a471a371a041
private theorem box27686_9_gram95_checked : box27686_9_gram95.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram93_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram95_run (by decide +kernel)

def box27686_9_gram93 : Tree 12 := .split 9 0x879398319173974070314031a47143717341 1 10 (135438415910916) box27686_9_gram94 box27686_9_gram95
private theorem box27686_9_gram93_checked : box27686_9_gram93.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram92_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram93_run box27686_9_gram93_left_eq box27686_9_gram93_right_eq box27686_9_gram94_checked box27686_9_gram95_checked

private def box27686_9_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram92_right.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_9_gram96_run0 : Option (Grid 12) := box27686_9_gram96_run0Rows.map Grid.ofRows
private theorem box27686_9_gram96_run0_eq : (box27686_9_gram92_right.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_9_gram96_run0 := by decide +kernel

private theorem box27686_9_gram96_run : box27686_9_gram92_right.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_9_gram96_run0 :=
  box27686_9_gram96_run0_eq

def box27686_9_gram96 : Tree 12 := .close 3 0x714343717341
private theorem box27686_9_gram96_checked : box27686_9_gram96.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram92_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram96_run (by decide +kernel)

def box27686_9_gram92 : Tree 12 := .split 7 0x437195417341437575a154a1a471 1 7 (-135438415910918) box27686_9_gram93 box27686_9_gram96
private theorem box27686_9_gram92_checked : box27686_9_gram92.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram84_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram92_run box27686_9_gram92_left_eq box27686_9_gram92_right_eq box27686_9_gram93_checked box27686_9_gram96_checked

def box27686_9_gram84 : Tree 12 := .split 0 0x0 1 7 (-158837298165004) box27686_9_gram85 box27686_9_gram92
private theorem box27686_9_gram84_checked : box27686_9_gram84.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram83_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram84_run box27686_9_gram84_left_eq box27686_9_gram84_right_eq box27686_9_gram85_checked box27686_9_gram92_checked

private def box27686_9_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram83_right.bind (run row27686Orientation.signs 5 0x437575a354a1a451a351))).map Grid.toRows)
private def box27686_9_gram97_run0 : Option (Grid 12) := box27686_9_gram97_run0Rows.map Grid.ofRows
private theorem box27686_9_gram97_run0_eq : (box27686_9_gram83_right.bind (run row27686Orientation.signs 5 0x437575a354a1a451a351)) = box27686_9_gram97_run0 := by decide +kernel

private theorem box27686_9_gram97_run : box27686_9_gram83_right.bind (run row27686Orientation.signs 5 0x437575a354a1a451a351) = box27686_9_gram97_run0 :=
  box27686_9_gram97_run0_eq

private def box27686_9_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram97_run0 0 0 1 7 (-158837298165004) false).map Grid.toRows)
private def box27686_9_gram97_left : Option (Grid 12) := box27686_9_gram97_leftRows.map Grid.ofRows
private theorem box27686_9_gram97_left_eq : splitChild? row27686Orientation.signs box27686_9_gram97_run0 0 0 1 7 (-158837298165004) false = box27686_9_gram97_left := by decide +kernel

private def box27686_9_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram97_run0 0 0 1 7 (-158837298165004) true).map Grid.toRows)
private def box27686_9_gram97_right : Option (Grid 12) := box27686_9_gram97_rightRows.map Grid.ofRows
private theorem box27686_9_gram97_right_eq : splitChild? row27686Orientation.signs box27686_9_gram97_run0 0 0 1 7 (-158837298165004) true = box27686_9_gram97_right := by decide +kernel

private def box27686_9_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram97_left.bind (run row27686Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27686_9_gram98_run0 : Option (Grid 12) := box27686_9_gram98_run0Rows.map Grid.ofRows
private theorem box27686_9_gram98_run0_eq : (box27686_9_gram97_left.bind (run row27686Orientation.signs 1 0x7541)) = box27686_9_gram98_run0 := by decide +kernel

private theorem box27686_9_gram98_run : box27686_9_gram97_left.bind (run row27686Orientation.signs 1 0x7541) = box27686_9_gram98_run0 :=
  box27686_9_gram98_run0_eq

private def box27686_9_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram98_run0 0 0 1 10 (182236180419090) false).map Grid.toRows)
private def box27686_9_gram98_left : Option (Grid 12) := box27686_9_gram98_leftRows.map Grid.ofRows
private theorem box27686_9_gram98_left_eq : splitChild? row27686Orientation.signs box27686_9_gram98_run0 0 0 1 10 (182236180419090) false = box27686_9_gram98_left := by decide +kernel

private def box27686_9_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram98_run0 0 0 1 10 (182236180419090) true).map Grid.toRows)
private def box27686_9_gram98_right : Option (Grid 12) := box27686_9_gram98_rightRows.map Grid.ofRows
private theorem box27686_9_gram98_right_eq : splitChild? row27686Orientation.signs box27686_9_gram98_run0 0 0 1 10 (182236180419090) true = box27686_9_gram98_right := by decide +kernel

private def box27686_9_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram98_left.bind (run row27686Orientation.signs 13 0x9870974080a3a04170414031437587a375a154a1a471a451a051))).map Grid.toRows)
private def box27686_9_gram99_run0 : Option (Grid 12) := box27686_9_gram99_run0Rows.map Grid.ofRows
private theorem box27686_9_gram99_run0_eq : (box27686_9_gram98_left.bind (run row27686Orientation.signs 13 0x9870974080a3a04170414031437587a375a154a1a471a451a051)) = box27686_9_gram99_run0 := by decide +kernel

private theorem box27686_9_gram99_run : box27686_9_gram98_left.bind (run row27686Orientation.signs 13 0x9870974080a3a04170414031437587a375a154a1a471a451a051) = box27686_9_gram99_run0 :=
  box27686_9_gram99_run0_eq

private def box27686_9_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram99_run0 0 0 1 7 (-182236180419091) false).map Grid.toRows)
private def box27686_9_gram99_left : Option (Grid 12) := box27686_9_gram99_leftRows.map Grid.ofRows
private theorem box27686_9_gram99_left_eq : splitChild? row27686Orientation.signs box27686_9_gram99_run0 0 0 1 7 (-182236180419091) false = box27686_9_gram99_left := by decide +kernel

private def box27686_9_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram99_run0 0 0 1 7 (-182236180419091) true).map Grid.toRows)
private def box27686_9_gram99_right : Option (Grid 12) := box27686_9_gram99_rightRows.map Grid.ofRows
private theorem box27686_9_gram99_right_eq : splitChild? row27686Orientation.signs box27686_9_gram99_run0 0 0 1 7 (-182236180419091) true = box27686_9_gram99_right := by decide +kernel

private def box27686_9_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram99_left.bind (run row27686Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27686_9_gram100_run0 : Option (Grid 12) := box27686_9_gram100_run0Rows.map Grid.ofRows
private theorem box27686_9_gram100_run0_eq : (box27686_9_gram99_left.bind (run row27686Orientation.signs 1 0x7210)) = box27686_9_gram100_run0 := by decide +kernel

private theorem box27686_9_gram100_run : box27686_9_gram99_left.bind (run row27686Orientation.signs 1 0x7210) = box27686_9_gram100_run0 :=
  box27686_9_gram100_run0_eq

def box27686_9_gram100 : Tree 12 := .close 1 0x7210
private theorem box27686_9_gram100_checked : box27686_9_gram100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram99_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram100_run (by decide +kernel)

private def box27686_9_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram99_right.bind (run row27686Orientation.signs 29 0xb1a8ba98b198b183a97398739173a970974073a8b39887a38793a9839873a341a041703140319870974073a887a387939073a471437173417031))).map Grid.toRows)
private def box27686_9_gram101_run0 : Option (Grid 12) := box27686_9_gram101_run0Rows.map Grid.ofRows
private theorem box27686_9_gram101_run0_eq : (box27686_9_gram99_right.bind (run row27686Orientation.signs 29 0xb1a8ba98b198b183a97398739173a970974073a8b39887a38793a9839873a341a041703140319870974073a887a387939073a471437173417031)) = box27686_9_gram101_run0 := by decide +kernel

private theorem box27686_9_gram101_run : box27686_9_gram99_right.bind (run row27686Orientation.signs 29 0xb1a8ba98b198b183a97398739173a970974073a8b39887a38793a9839873a341a041703140319870974073a887a387939073a471437173417031) = box27686_9_gram101_run0 :=
  box27686_9_gram101_run0_eq

def box27686_9_gram101 : Tree 12 := .close 29 0xb1a8ba98b198b183a97398739173a970974073a8b39887a38793a9839873a341a041703140319870974073a887a387939073a471437173417031
private theorem box27686_9_gram101_checked : box27686_9_gram101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram99_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram101_run (by decide +kernel)

def box27686_9_gram99 : Tree 12 := .split 13 0x9870974080a3a04170414031437587a375a154a1a471a451a051 1 7 (-182236180419091) box27686_9_gram100 box27686_9_gram101
private theorem box27686_9_gram99_checked : box27686_9_gram99.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram98_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram99_run box27686_9_gram99_left_eq box27686_9_gram99_right_eq box27686_9_gram100_checked box27686_9_gram101_checked

private def box27686_9_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram98_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_9_gram102_run0 : Option (Grid 12) := box27686_9_gram102_run0Rows.map Grid.ofRows
private theorem box27686_9_gram102_run0_eq : (box27686_9_gram98_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_9_gram102_run0 := by decide +kernel

private theorem box27686_9_gram102_run : box27686_9_gram98_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_9_gram102_run0 :=
  box27686_9_gram102_run0_eq

def box27686_9_gram102 : Tree 12 := .close 1 0xa031
private theorem box27686_9_gram102_checked : box27686_9_gram102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram98_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram102_run (by decide +kernel)

def box27686_9_gram98 : Tree 12 := .split 1 0x7541 1 10 (182236180419090) box27686_9_gram99 box27686_9_gram102
private theorem box27686_9_gram98_checked : box27686_9_gram98.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram97_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram98_run box27686_9_gram98_left_eq box27686_9_gram98_right_eq box27686_9_gram99_checked box27686_9_gram102_checked

private def box27686_9_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram97_right.bind (run row27686Orientation.signs 12 0x809198319173974070319741954173414031914343717341))).map Grid.toRows)
private def box27686_9_gram103_run0 : Option (Grid 12) := box27686_9_gram103_run0Rows.map Grid.ofRows
private theorem box27686_9_gram103_run0_eq : (box27686_9_gram97_right.bind (run row27686Orientation.signs 12 0x809198319173974070319741954173414031914343717341)) = box27686_9_gram103_run0 := by decide +kernel

private theorem box27686_9_gram103_run : box27686_9_gram97_right.bind (run row27686Orientation.signs 12 0x809198319173974070319741954173414031914343717341) = box27686_9_gram103_run0 :=
  box27686_9_gram103_run0_eq

private def box27686_9_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram103_run0 0 0 1 10 (182236180419090) false).map Grid.toRows)
private def box27686_9_gram103_left : Option (Grid 12) := box27686_9_gram103_leftRows.map Grid.ofRows
private theorem box27686_9_gram103_left_eq : splitChild? row27686Orientation.signs box27686_9_gram103_run0 0 0 1 10 (182236180419090) false = box27686_9_gram103_left := by decide +kernel

private def box27686_9_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram103_run0 0 0 1 10 (182236180419090) true).map Grid.toRows)
private def box27686_9_gram103_right : Option (Grid 12) := box27686_9_gram103_rightRows.map Grid.ofRows
private theorem box27686_9_gram103_right_eq : splitChild? row27686Orientation.signs box27686_9_gram103_run0 0 0 1 10 (182236180419090) true = box27686_9_gram103_right := by decide +kernel

private def box27686_9_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram103_left.bind (run row27686Orientation.signs 27 0x847184a78793984084a787938493984084a78793984084a787938493984084a78793984084a787a380a387938493a341a041a471a451))).map Grid.toRows)
private def box27686_9_gram104_run0 : Option (Grid 12) := box27686_9_gram104_run0Rows.map Grid.ofRows
private theorem box27686_9_gram104_run0_eq : (box27686_9_gram103_left.bind (run row27686Orientation.signs 27 0x847184a78793984084a787938493984084a78793984084a787938493984084a78793984084a787a380a387938493a341a041a471a451)) = box27686_9_gram104_run0 := by decide +kernel

private theorem box27686_9_gram104_run : box27686_9_gram103_left.bind (run row27686Orientation.signs 27 0x847184a78793984084a787938493984084a78793984084a787938493984084a78793984084a787a380a387938493a341a041a471a451) = box27686_9_gram104_run0 :=
  box27686_9_gram104_run0_eq

private def box27686_9_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram104_run0 0 0 1 7 (-135438415910918) false).map Grid.toRows)
private def box27686_9_gram104_left : Option (Grid 12) := box27686_9_gram104_leftRows.map Grid.ofRows
private theorem box27686_9_gram104_left_eq : splitChild? row27686Orientation.signs box27686_9_gram104_run0 0 0 1 7 (-135438415910918) false = box27686_9_gram104_left := by decide +kernel

private def box27686_9_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram104_run0 0 0 1 7 (-135438415910918) true).map Grid.toRows)
private def box27686_9_gram104_right : Option (Grid 12) := box27686_9_gram104_rightRows.map Grid.ofRows
private theorem box27686_9_gram104_right_eq : splitChild? row27686Orientation.signs box27686_9_gram104_run0 0 0 1 7 (-135438415910918) true = box27686_9_gram104_right := by decide +kernel

private def box27686_9_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram104_left.bind (run row27686Orientation.signs 19 0x95b885a48493987395738573a4739840a38787a38793974375a1a47184715471437173419840))).map Grid.toRows)
private def box27686_9_gram105_run0 : Option (Grid 12) := box27686_9_gram105_run0Rows.map Grid.ofRows
private theorem box27686_9_gram105_run0_eq : (box27686_9_gram104_left.bind (run row27686Orientation.signs 19 0x95b885a48493987395738573a4739840a38787a38793974375a1a47184715471437173419840)) = box27686_9_gram105_run0 := by decide +kernel

private theorem box27686_9_gram105_run : box27686_9_gram104_left.bind (run row27686Orientation.signs 19 0x95b885a48493987395738573a4739840a38787a38793974375a1a47184715471437173419840) = box27686_9_gram105_run0 :=
  box27686_9_gram105_run0_eq

def box27686_9_gram105 : Tree 12 := .close 19 0x95b885a48493987395738573a4739840a38787a38793974375a1a47184715471437173419840
private theorem box27686_9_gram105_checked : box27686_9_gram105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram104_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram105_run (by decide +kernel)

private def box27686_9_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram104_right.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_9_gram106_run0 : Option (Grid 12) := box27686_9_gram106_run0Rows.map Grid.ofRows
private theorem box27686_9_gram106_run0_eq : (box27686_9_gram104_right.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_9_gram106_run0 := by decide +kernel

private theorem box27686_9_gram106_run : box27686_9_gram104_right.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_9_gram106_run0 :=
  box27686_9_gram106_run0_eq

def box27686_9_gram106 : Tree 12 := .close 3 0x714343717341
private theorem box27686_9_gram106_checked : box27686_9_gram106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram104_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram106_run (by decide +kernel)

def box27686_9_gram104 : Tree 12 := .split 27 0x847184a78793984084a787938493984084a78793984084a787938493984084a78793984084a787a380a387938493a341a041a471a451 1 7 (-135438415910918) box27686_9_gram105 box27686_9_gram106
private theorem box27686_9_gram104_checked : box27686_9_gram104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram103_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram104_run box27686_9_gram104_left_eq box27686_9_gram104_right_eq box27686_9_gram105_checked box27686_9_gram106_checked

private def box27686_9_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram103_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_9_gram107_run0 : Option (Grid 12) := box27686_9_gram107_run0Rows.map Grid.ofRows
private theorem box27686_9_gram107_run0_eq : (box27686_9_gram103_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_9_gram107_run0 := by decide +kernel

private theorem box27686_9_gram107_run : box27686_9_gram103_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_9_gram107_run0 :=
  box27686_9_gram107_run0_eq

def box27686_9_gram107 : Tree 12 := .close 1 0xa031
private theorem box27686_9_gram107_checked : box27686_9_gram107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram103_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram107_run (by decide +kernel)

def box27686_9_gram103 : Tree 12 := .split 12 0x809198319173974070319741954173414031914343717341 1 10 (182236180419090) box27686_9_gram104 box27686_9_gram107
private theorem box27686_9_gram103_checked : box27686_9_gram103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram97_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram103_run box27686_9_gram103_left_eq box27686_9_gram103_right_eq box27686_9_gram104_checked box27686_9_gram107_checked

def box27686_9_gram97 : Tree 12 := .split 5 0x437575a354a1a451a351 1 7 (-158837298165004) box27686_9_gram98 box27686_9_gram103
private theorem box27686_9_gram97_checked : box27686_9_gram97.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram83_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram97_run box27686_9_gram97_left_eq box27686_9_gram97_right_eq box27686_9_gram98_checked box27686_9_gram103_checked

def box27686_9_gram83 : Tree 12 := .split 0 0x0 1 10 (158837298165003) box27686_9_gram84 box27686_9_gram97
theorem box27686_9_gram83_checked : box27686_9_gram83.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram82_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram83_run box27686_9_gram83_left_eq box27686_9_gram83_right_eq box27686_9_gram84_checked box27686_9_gram97_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
