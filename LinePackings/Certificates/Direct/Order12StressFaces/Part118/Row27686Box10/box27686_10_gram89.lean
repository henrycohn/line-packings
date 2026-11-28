module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_10_gram89_run : box27686_10_gram88_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram88_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram88_left

private def box27686_10_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram88_left 0 0 1 10 (159110724029403) false).map Grid.toRows)
private def box27686_10_gram89_left : Option (Grid 12) := box27686_10_gram89_leftRows.map Grid.ofRows
private theorem box27686_10_gram89_left_eq : splitChild? row27686Orientation.signs box27686_10_gram88_left 0 0 1 10 (159110724029403) false = box27686_10_gram89_left := by decide +kernel

private def box27686_10_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram88_left 0 0 1 10 (159110724029403) true).map Grid.toRows)
private def box27686_10_gram89_right : Option (Grid 12) := box27686_10_gram89_rightRows.map Grid.ofRows
private theorem box27686_10_gram89_right_eq : splitChild? row27686Orientation.signs box27686_10_gram88_left 0 0 1 10 (159110724029403) true = box27686_10_gram89_right := by decide +kernel

private theorem box27686_10_gram90_run : box27686_10_gram89_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram89_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram89_left

private def box27686_10_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram89_left 0 0 1 7 (-159110724029404) false).map Grid.toRows)
private def box27686_10_gram90_left : Option (Grid 12) := box27686_10_gram90_leftRows.map Grid.ofRows
private theorem box27686_10_gram90_left_eq : splitChild? row27686Orientation.signs box27686_10_gram89_left 0 0 1 7 (-159110724029404) false = box27686_10_gram90_left := by decide +kernel

private def box27686_10_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram89_left 0 0 1 7 (-159110724029404) true).map Grid.toRows)
private def box27686_10_gram90_right : Option (Grid 12) := box27686_10_gram90_rightRows.map Grid.ofRows
private theorem box27686_10_gram90_right_eq : splitChild? row27686Orientation.signs box27686_10_gram89_left 0 0 1 7 (-159110724029404) true = box27686_10_gram90_right := by decide +kernel

private def box27686_10_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram90_left.bind (run row27686Orientation.signs 7 0xa97491744351974054a1a4717031))).map Grid.toRows)
private def box27686_10_gram91_run0 : Option (Grid 12) := box27686_10_gram91_run0Rows.map Grid.ofRows
private theorem box27686_10_gram91_run0_eq : (box27686_10_gram90_left.bind (run row27686Orientation.signs 7 0xa97491744351974054a1a4717031)) = box27686_10_gram91_run0 := by decide +kernel

private theorem box27686_10_gram91_run : box27686_10_gram90_left.bind (run row27686Orientation.signs 7 0xa97491744351974054a1a4717031) = box27686_10_gram91_run0 :=
  box27686_10_gram91_run0_eq

private def box27686_10_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram91_run0 0 0 3 7 (-58657111847735) false).map Grid.toRows)
private def box27686_10_gram91_left : Option (Grid 12) := box27686_10_gram91_leftRows.map Grid.ofRows
private theorem box27686_10_gram91_left_eq : splitChild? row27686Orientation.signs box27686_10_gram91_run0 0 0 3 7 (-58657111847735) false = box27686_10_gram91_left := by decide +kernel

private def box27686_10_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram91_run0 0 0 3 7 (-58657111847735) true).map Grid.toRows)
private def box27686_10_gram91_right : Option (Grid 12) := box27686_10_gram91_rightRows.map Grid.ofRows
private theorem box27686_10_gram91_right_eq : splitChild? row27686Orientation.signs box27686_10_gram91_run0 0 0 3 7 (-58657111847735) true = box27686_10_gram91_right := by decide +kernel

private def box27686_10_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram91_left.bind (run row27686Orientation.signs 32 0x73a887939870974073a887a380a38793407380917341a041903170319870a470a37097409140713087a380a3917340738091a0517341a04150419831903170314031a470a37097409140713054739173a07390734073754375a154a143717341a04170314031a47097407130a073907340734371734170314031713043717341703171307341a04170317130734170314391713091737031))).map Grid.toRows)
private def box27686_10_gram92_run0 : Option (Grid 12) := box27686_10_gram92_run0Rows.map Grid.ofRows
private theorem box27686_10_gram92_run0_eq : (box27686_10_gram91_left.bind (run row27686Orientation.signs 32 0x73a887939870974073a887a380a38793407380917341a041903170319870a470a37097409140713087a380a3917340738091a0517341a04150419831903170314031a470a37097409140713054739173a07390734073754375a154a143717341a04170314031a47097407130a073907340734371734170314031713043717341703171307341a04170317130734170314391713091737031)) = box27686_10_gram92_run0 := by decide +kernel

private def box27686_10_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram92_run0.bind (run row27686Orientation.signs 32 0x73a887939870974073a887a380a38793407380917341a041903170319870a470a37097409140713087a380a3917340738091a0517341a04150419831903170314031a470a37097409140713054739173a073907340737543))).map Grid.toRows)
private def box27686_10_gram92_run32 : Option (Grid 12) := box27686_10_gram92_run32Rows.map Grid.ofRows
private theorem box27686_10_gram92_run32_eq : (box27686_10_gram92_run0.bind (run row27686Orientation.signs 32 0x73a887939870974073a887a380a38793407380917341a041903170319870a470a37097409140713087a380a3917340738091a0517341a04150419831903170314031a470a37097409140713054739173a073907340737543)) = box27686_10_gram92_run32 := by decide +kernel

private def box27686_10_gram92_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram92_run32.bind (run row27686Orientation.signs 12 0x73a887939870974073a887a380a38793407380917341a041))).map Grid.toRows)
private def box27686_10_gram92_run64 : Option (Grid 12) := box27686_10_gram92_run64Rows.map Grid.ofRows
private theorem box27686_10_gram92_run64_eq : (box27686_10_gram92_run32.bind (run row27686Orientation.signs 12 0x73a887939870974073a887a380a38793407380917341a041)) = box27686_10_gram92_run64 := by decide +kernel

private theorem box27686_10_gram92_run : box27686_10_gram91_left.bind (run row27686Orientation.signs 76 0x73a887939870974073a887a380a38793407380917341a041903170319870a470a37097409140713087a380a3917340738091a0517341a04150419831903170314031a470a37097409140713054739173a07390734073754375a154a143717341a04170314031a47097407130a073907340734371734170314031713043717341703171307341a04170317130734170314391713091737031) = box27686_10_gram92_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x73a887939870974073a887a380a38793407380917341a041903170319870a470a37097409140713087a380a3917340738091a0517341a04150419831903170314031a470a37097409140713054739173a07390734073754375a154a143717341a04170314031a47097407130a073907340734371734170314031713043717341703171307341a04170317130734170314391713091737031 box27686_10_gram92_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x73a887939870974073a887a380a38793407380917341a041903170319870a470a37097409140713087a380a3917340738091a0517341a04150419831903170314031a470a37097409140713054739173a073907340737543 box27686_10_gram92_run32_eq (box27686_10_gram92_run64_eq))

def box27686_10_gram92 : Tree 12 := .close 76 0x73a887939870974073a887a380a38793407380917341a041903170319870a470a37097409140713087a380a3917340738091a0517341a04150419831903170314031a470a37097409140713054739173a07390734073754375a154a143717341a04170314031a47097407130a073907340734371734170314031713043717341703171307341a04170317130734170314391713091737031
private theorem box27686_10_gram92_checked : box27686_10_gram92.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram91_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram92_run (by decide +kernel)

private def box27686_10_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram91_right.bind (run row27686Orientation.signs 14 0x91739073a47170314031437097407130907370314031437071307031))).map Grid.toRows)
private def box27686_10_gram93_run0 : Option (Grid 12) := box27686_10_gram93_run0Rows.map Grid.ofRows
private theorem box27686_10_gram93_run0_eq : (box27686_10_gram91_right.bind (run row27686Orientation.signs 14 0x91739073a47170314031437097407130907370314031437071307031)) = box27686_10_gram93_run0 := by decide +kernel

private theorem box27686_10_gram93_run : box27686_10_gram91_right.bind (run row27686Orientation.signs 14 0x91739073a47170314031437097407130907370314031437071307031) = box27686_10_gram93_run0 :=
  box27686_10_gram93_run0_eq

private def box27686_10_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram93_run0 0 0 1 10 (135756195730783) false).map Grid.toRows)
private def box27686_10_gram93_left : Option (Grid 12) := box27686_10_gram93_leftRows.map Grid.ofRows
private theorem box27686_10_gram93_left_eq : splitChild? row27686Orientation.signs box27686_10_gram93_run0 0 0 1 10 (135756195730783) false = box27686_10_gram93_left := by decide +kernel

private def box27686_10_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram93_run0 0 0 1 10 (135756195730783) true).map Grid.toRows)
private def box27686_10_gram93_right : Option (Grid 12) := box27686_10_gram93_rightRows.map Grid.ofRows
private theorem box27686_10_gram93_right_eq : splitChild? row27686Orientation.signs box27686_10_gram93_run0 0 0 1 10 (135756195730783) true = box27686_10_gram93_right := by decide +kernel

private def box27686_10_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram93_left.bind (run row27686Orientation.signs 3 0xa341a041a471))).map Grid.toRows)
private def box27686_10_gram94_run0 : Option (Grid 12) := box27686_10_gram94_run0Rows.map Grid.ofRows
private theorem box27686_10_gram94_run0_eq : (box27686_10_gram93_left.bind (run row27686Orientation.signs 3 0xa341a041a471)) = box27686_10_gram94_run0 := by decide +kernel

private theorem box27686_10_gram94_run : box27686_10_gram93_left.bind (run row27686Orientation.signs 3 0xa341a041a471) = box27686_10_gram94_run0 :=
  box27686_10_gram94_run0_eq

private def box27686_10_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram94_run0 0 0 1 7 (-179591021444837) false).map Grid.toRows)
private def box27686_10_gram94_left : Option (Grid 12) := box27686_10_gram94_leftRows.map Grid.ofRows
private theorem box27686_10_gram94_left_eq : splitChild? row27686Orientation.signs box27686_10_gram94_run0 0 0 1 7 (-179591021444837) false = box27686_10_gram94_left := by decide +kernel

private def box27686_10_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram94_run0 0 0 1 7 (-179591021444837) true).map Grid.toRows)
private def box27686_10_gram94_right : Option (Grid 12) := box27686_10_gram94_rightRows.map Grid.ofRows
private theorem box27686_10_gram94_right_eq : splitChild? row27686Orientation.signs box27686_10_gram94_run0 0 0 1 7 (-179591021444837) true = box27686_10_gram94_right := by decide +kernel

private def box27686_10_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram94_left.bind (run row27686Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27686_10_gram95_run0 : Option (Grid 12) := box27686_10_gram95_run0Rows.map Grid.ofRows
private theorem box27686_10_gram95_run0_eq : (box27686_10_gram94_left.bind (run row27686Orientation.signs 1 0x7210)) = box27686_10_gram95_run0 := by decide +kernel

private theorem box27686_10_gram95_run : box27686_10_gram94_left.bind (run row27686Orientation.signs 1 0x7210) = box27686_10_gram95_run0 :=
  box27686_10_gram95_run0_eq

def box27686_10_gram95 : Tree 12 := .close 1 0x7210
private theorem box27686_10_gram95_checked : box27686_10_gram95.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram94_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram95_run (by decide +kernel)

private def box27686_10_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram94_right.bind (run row27686Orientation.signs 19 0xa09790a4a094a983a0838091a341a04140319870974087a380a39173a471a371437173417031))).map Grid.toRows)
private def box27686_10_gram96_run0 : Option (Grid 12) := box27686_10_gram96_run0Rows.map Grid.ofRows
private theorem box27686_10_gram96_run0_eq : (box27686_10_gram94_right.bind (run row27686Orientation.signs 19 0xa09790a4a094a983a0838091a341a04140319870974087a380a39173a471a371437173417031)) = box27686_10_gram96_run0 := by decide +kernel

private theorem box27686_10_gram96_run : box27686_10_gram94_right.bind (run row27686Orientation.signs 19 0xa09790a4a094a983a0838091a341a04140319870974087a380a39173a471a371437173417031) = box27686_10_gram96_run0 :=
  box27686_10_gram96_run0_eq

def box27686_10_gram96 : Tree 12 := .close 19 0xa09790a4a094a983a0838091a341a04140319870974087a380a39173a471a371437173417031
private theorem box27686_10_gram96_checked : box27686_10_gram96.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram94_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram96_run (by decide +kernel)

def box27686_10_gram94 : Tree 12 := .split 3 0xa341a041a471 1 7 (-179591021444837) box27686_10_gram95 box27686_10_gram96
private theorem box27686_10_gram94_checked : box27686_10_gram94.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram93_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram94_run box27686_10_gram94_left_eq box27686_10_gram94_right_eq box27686_10_gram95_checked box27686_10_gram96_checked

private def box27686_10_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram93_right.bind (run row27686Orientation.signs 32 0x73a88793974073a8879390737031403143709740713073a88793907370314031987043709740713073a887a38793a34140319870437087a380a38091a451a351a04197409140))).map Grid.toRows)
private def box27686_10_gram97_run0 : Option (Grid 12) := box27686_10_gram97_run0Rows.map Grid.ofRows
private theorem box27686_10_gram97_run0_eq : (box27686_10_gram93_right.bind (run row27686Orientation.signs 32 0x73a88793974073a8879390737031403143709740713073a88793907370314031987043709740713073a887a38793a34140319870437087a380a38091a451a351a04197409140)) = box27686_10_gram97_run0 := by decide +kernel

private def box27686_10_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram97_run0.bind (run row27686Orientation.signs 3 0x73a887939740))).map Grid.toRows)
private def box27686_10_gram97_run32 : Option (Grid 12) := box27686_10_gram97_run32Rows.map Grid.ofRows
private theorem box27686_10_gram97_run32_eq : (box27686_10_gram97_run0.bind (run row27686Orientation.signs 3 0x73a887939740)) = box27686_10_gram97_run32 := by decide +kernel

private theorem box27686_10_gram97_run : box27686_10_gram93_right.bind (run row27686Orientation.signs 35 0x73a88793974073a8879390737031403143709740713073a88793907370314031987043709740713073a887a38793a34140319870437087a380a38091a451a351a04197409140) = box27686_10_gram97_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x73a88793974073a8879390737031403143709740713073a88793907370314031987043709740713073a887a38793a34140319870437087a380a38091a451a351a04197409140 box27686_10_gram97_run0_eq (box27686_10_gram97_run32_eq)

def box27686_10_gram97 : Tree 12 := .close 35 0x73a88793974073a8879390737031403143709740713073a88793907370314031987043709740713073a887a38793a34140319870437087a380a38091a451a351a04197409140
private theorem box27686_10_gram97_checked : box27686_10_gram97.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram93_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram97_run (by decide +kernel)

def box27686_10_gram93 : Tree 12 := .split 14 0x91739073a47170314031437097407130907370314031437071307031 1 10 (135756195730783) box27686_10_gram94 box27686_10_gram97
private theorem box27686_10_gram93_checked : box27686_10_gram93.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram91_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram93_run box27686_10_gram93_left_eq box27686_10_gram93_right_eq box27686_10_gram94_checked box27686_10_gram97_checked

def box27686_10_gram91 : Tree 12 := .split 7 0xa97491744351974054a1a4717031 3 7 (-58657111847735) box27686_10_gram92 box27686_10_gram93
private theorem box27686_10_gram91_checked : box27686_10_gram91.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram90_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram91_run box27686_10_gram91_left_eq box27686_10_gram91_right_eq box27686_10_gram92_checked box27686_10_gram93_checked

private def box27686_10_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram90_right.bind (run row27686Orientation.signs 6 0x43717341437575a154a1a471))).map Grid.toRows)
private def box27686_10_gram98_run0 : Option (Grid 12) := box27686_10_gram98_run0Rows.map Grid.ofRows
private theorem box27686_10_gram98_run0_eq : (box27686_10_gram90_right.bind (run row27686Orientation.signs 6 0x43717341437575a154a1a471)) = box27686_10_gram98_run0 := by decide +kernel

private theorem box27686_10_gram98_run : box27686_10_gram90_right.bind (run row27686Orientation.signs 6 0x43717341437575a154a1a471) = box27686_10_gram98_run0 :=
  box27686_10_gram98_run0_eq

private def box27686_10_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram98_run0 0 0 1 7 (-135756195730785) false).map Grid.toRows)
private def box27686_10_gram98_left : Option (Grid 12) := box27686_10_gram98_leftRows.map Grid.ofRows
private theorem box27686_10_gram98_left_eq : splitChild? row27686Orientation.signs box27686_10_gram98_run0 0 0 1 7 (-135756195730785) false = box27686_10_gram98_left := by decide +kernel

private def box27686_10_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram98_run0 0 0 1 7 (-135756195730785) true).map Grid.toRows)
private def box27686_10_gram98_right : Option (Grid 12) := box27686_10_gram98_rightRows.map Grid.ofRows
private theorem box27686_10_gram98_right_eq : splitChild? row27686Orientation.signs box27686_10_gram98_run0 0 0 1 7 (-135756195730785) true = box27686_10_gram98_right := by decide +kernel

private def box27686_10_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram98_left.bind (run row27686Orientation.signs 9 0x879398319173974070314031a47143717341))).map Grid.toRows)
private def box27686_10_gram99_run0 : Option (Grid 12) := box27686_10_gram99_run0Rows.map Grid.ofRows
private theorem box27686_10_gram99_run0_eq : (box27686_10_gram98_left.bind (run row27686Orientation.signs 9 0x879398319173974070314031a47143717341)) = box27686_10_gram99_run0 := by decide +kernel

private theorem box27686_10_gram99_run : box27686_10_gram98_left.bind (run row27686Orientation.signs 9 0x879398319173974070314031a47143717341) = box27686_10_gram99_run0 :=
  box27686_10_gram99_run0_eq

private def box27686_10_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram99_run0 0 0 1 10 (135756195730783) false).map Grid.toRows)
private def box27686_10_gram99_left : Option (Grid 12) := box27686_10_gram99_leftRows.map Grid.ofRows
private theorem box27686_10_gram99_left_eq : splitChild? row27686Orientation.signs box27686_10_gram99_run0 0 0 1 10 (135756195730783) false = box27686_10_gram99_left := by decide +kernel

private def box27686_10_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram99_run0 0 0 1 10 (135756195730783) true).map Grid.toRows)
private def box27686_10_gram99_right : Option (Grid 12) := box27686_10_gram99_rightRows.map Grid.ofRows
private theorem box27686_10_gram99_right_eq : splitChild? row27686Orientation.signs box27686_10_gram99_run0 0 0 1 10 (135756195730783) true = box27686_10_gram99_right := by decide +kernel

private def box27686_10_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram99_left.bind (run row27686Orientation.signs 2 0x73a8a371))).map Grid.toRows)
private def box27686_10_gram100_run0 : Option (Grid 12) := box27686_10_gram100_run0Rows.map Grid.ofRows
private theorem box27686_10_gram100_run0_eq : (box27686_10_gram99_left.bind (run row27686Orientation.signs 2 0x73a8a371)) = box27686_10_gram100_run0 := by decide +kernel

private theorem box27686_10_gram100_run : box27686_10_gram99_left.bind (run row27686Orientation.signs 2 0x73a8a371) = box27686_10_gram100_run0 :=
  box27686_10_gram100_run0_eq

def box27686_10_gram100 : Tree 12 := .close 2 0x73a8a371
private theorem box27686_10_gram100_checked : box27686_10_gram100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram99_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram100_run (by decide +kernel)

private def box27686_10_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram99_right.bind (run row27686Orientation.signs 15 0x9374978373a887a3879373a8a38787a387939870a38787a380a3a371a041))).map Grid.toRows)
private def box27686_10_gram101_run0 : Option (Grid 12) := box27686_10_gram101_run0Rows.map Grid.ofRows
private theorem box27686_10_gram101_run0_eq : (box27686_10_gram99_right.bind (run row27686Orientation.signs 15 0x9374978373a887a3879373a8a38787a387939870a38787a380a3a371a041)) = box27686_10_gram101_run0 := by decide +kernel

private theorem box27686_10_gram101_run : box27686_10_gram99_right.bind (run row27686Orientation.signs 15 0x9374978373a887a3879373a8a38787a387939870a38787a380a3a371a041) = box27686_10_gram101_run0 :=
  box27686_10_gram101_run0_eq

def box27686_10_gram101 : Tree 12 := .close 15 0x9374978373a887a3879373a8a38787a387939870a38787a380a3a371a041
private theorem box27686_10_gram101_checked : box27686_10_gram101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram99_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram101_run (by decide +kernel)

def box27686_10_gram99 : Tree 12 := .split 9 0x879398319173974070314031a47143717341 1 10 (135756195730783) box27686_10_gram100 box27686_10_gram101
private theorem box27686_10_gram99_checked : box27686_10_gram99.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram98_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram99_run box27686_10_gram99_left_eq box27686_10_gram99_right_eq box27686_10_gram100_checked box27686_10_gram101_checked

private def box27686_10_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram98_right.bind (run row27686Orientation.signs 2 0x41734371))).map Grid.toRows)
private def box27686_10_gram102_run0 : Option (Grid 12) := box27686_10_gram102_run0Rows.map Grid.ofRows
private theorem box27686_10_gram102_run0_eq : (box27686_10_gram98_right.bind (run row27686Orientation.signs 2 0x41734371)) = box27686_10_gram102_run0 := by decide +kernel

private theorem box27686_10_gram102_run : box27686_10_gram98_right.bind (run row27686Orientation.signs 2 0x41734371) = box27686_10_gram102_run0 :=
  box27686_10_gram102_run0_eq

def box27686_10_gram102 : Tree 12 := .close 2 0x41734371
private theorem box27686_10_gram102_checked : box27686_10_gram102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram98_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram102_run (by decide +kernel)

def box27686_10_gram98 : Tree 12 := .split 6 0x43717341437575a154a1a471 1 7 (-135756195730785) box27686_10_gram99 box27686_10_gram102
private theorem box27686_10_gram98_checked : box27686_10_gram98.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram90_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram98_run box27686_10_gram98_left_eq box27686_10_gram98_right_eq box27686_10_gram99_checked box27686_10_gram102_checked

def box27686_10_gram90 : Tree 12 := .split 0 0x0 1 7 (-159110724029404) box27686_10_gram91 box27686_10_gram98
private theorem box27686_10_gram90_checked : box27686_10_gram90.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram89_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram90_run box27686_10_gram90_left_eq box27686_10_gram90_right_eq box27686_10_gram91_checked box27686_10_gram98_checked

private def box27686_10_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram89_right.bind (run row27686Orientation.signs 5 0x437575a354a1a451a351))).map Grid.toRows)
private def box27686_10_gram103_run0 : Option (Grid 12) := box27686_10_gram103_run0Rows.map Grid.ofRows
private theorem box27686_10_gram103_run0_eq : (box27686_10_gram89_right.bind (run row27686Orientation.signs 5 0x437575a354a1a451a351)) = box27686_10_gram103_run0 := by decide +kernel

private theorem box27686_10_gram103_run : box27686_10_gram89_right.bind (run row27686Orientation.signs 5 0x437575a354a1a451a351) = box27686_10_gram103_run0 :=
  box27686_10_gram103_run0_eq

private def box27686_10_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram103_run0 0 0 1 7 (-159110724029404) false).map Grid.toRows)
private def box27686_10_gram103_left : Option (Grid 12) := box27686_10_gram103_leftRows.map Grid.ofRows
private theorem box27686_10_gram103_left_eq : splitChild? row27686Orientation.signs box27686_10_gram103_run0 0 0 1 7 (-159110724029404) false = box27686_10_gram103_left := by decide +kernel

private def box27686_10_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram103_run0 0 0 1 7 (-159110724029404) true).map Grid.toRows)
private def box27686_10_gram103_right : Option (Grid 12) := box27686_10_gram103_rightRows.map Grid.ofRows
private theorem box27686_10_gram103_right_eq : splitChild? row27686Orientation.signs box27686_10_gram103_run0 0 0 1 7 (-159110724029404) true = box27686_10_gram103_right := by decide +kernel

private def box27686_10_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram103_left.bind (run row27686Orientation.signs 4 0x9541734143757541))).map Grid.toRows)
private def box27686_10_gram104_run0 : Option (Grid 12) := box27686_10_gram104_run0Rows.map Grid.ofRows
private theorem box27686_10_gram104_run0_eq : (box27686_10_gram103_left.bind (run row27686Orientation.signs 4 0x9541734143757541)) = box27686_10_gram104_run0 := by decide +kernel

private theorem box27686_10_gram104_run : box27686_10_gram103_left.bind (run row27686Orientation.signs 4 0x9541734143757541) = box27686_10_gram104_run0 :=
  box27686_10_gram104_run0_eq

private def box27686_10_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram104_run0 0 0 1 10 (182465252328023) false).map Grid.toRows)
private def box27686_10_gram104_left : Option (Grid 12) := box27686_10_gram104_leftRows.map Grid.ofRows
private theorem box27686_10_gram104_left_eq : splitChild? row27686Orientation.signs box27686_10_gram104_run0 0 0 1 10 (182465252328023) false = box27686_10_gram104_left := by decide +kernel

private def box27686_10_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram104_run0 0 0 1 10 (182465252328023) true).map Grid.toRows)
private def box27686_10_gram104_right : Option (Grid 12) := box27686_10_gram104_rightRows.map Grid.ofRows
private theorem box27686_10_gram104_right_eq : splitChild? row27686Orientation.signs box27686_10_gram104_run0 0 0 1 10 (182465252328023) true = box27686_10_gram104_right := by decide +kernel

private def box27686_10_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram104_left.bind (run row27686Orientation.signs 15 0x9870974087a380a3a051a341a041704150414031437575a154a1a471a451))).map Grid.toRows)
private def box27686_10_gram105_run0 : Option (Grid 12) := box27686_10_gram105_run0Rows.map Grid.ofRows
private theorem box27686_10_gram105_run0_eq : (box27686_10_gram104_left.bind (run row27686Orientation.signs 15 0x9870974087a380a3a051a341a041704150414031437575a154a1a471a451)) = box27686_10_gram105_run0 := by decide +kernel

private theorem box27686_10_gram105_run : box27686_10_gram104_left.bind (run row27686Orientation.signs 15 0x9870974087a380a3a051a341a041704150414031437575a154a1a471a451) = box27686_10_gram105_run0 :=
  box27686_10_gram105_run0_eq

private def box27686_10_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram105_run0 0 0 1 7 (-182465252328024) false).map Grid.toRows)
private def box27686_10_gram105_left : Option (Grid 12) := box27686_10_gram105_leftRows.map Grid.ofRows
private theorem box27686_10_gram105_left_eq : splitChild? row27686Orientation.signs box27686_10_gram105_run0 0 0 1 7 (-182465252328024) false = box27686_10_gram105_left := by decide +kernel

private def box27686_10_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram105_run0 0 0 1 7 (-182465252328024) true).map Grid.toRows)
private def box27686_10_gram105_right : Option (Grid 12) := box27686_10_gram105_rightRows.map Grid.ofRows
private theorem box27686_10_gram105_right_eq : splitChild? row27686Orientation.signs box27686_10_gram105_run0 0 0 1 7 (-182465252328024) true = box27686_10_gram105_right := by decide +kernel

private def box27686_10_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram105_left.bind (run row27686Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27686_10_gram106_run0 : Option (Grid 12) := box27686_10_gram106_run0Rows.map Grid.ofRows
private theorem box27686_10_gram106_run0_eq : (box27686_10_gram105_left.bind (run row27686Orientation.signs 1 0x7210)) = box27686_10_gram106_run0 := by decide +kernel

private theorem box27686_10_gram106_run : box27686_10_gram105_left.bind (run row27686Orientation.signs 1 0x7210) = box27686_10_gram106_run0 :=
  box27686_10_gram106_run0_eq

def box27686_10_gram106 : Tree 12 := .close 1 0x7210
private theorem box27686_10_gram106_checked : box27686_10_gram106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram105_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram106_run (by decide +kernel)

private def box27686_10_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram105_right.bind (run row27686Orientation.signs 32 0x7541548085b995b8b59885a784a750a487a380a387939873b573957385738073a041a470974095b8b7a873a8b39885a787a38793b78398738573a341703140319870974073a887a387938493907375a1a4714371754173417031))).map Grid.toRows)
private def box27686_10_gram107_run0 : Option (Grid 12) := box27686_10_gram107_run0Rows.map Grid.ofRows
private theorem box27686_10_gram107_run0_eq : (box27686_10_gram105_right.bind (run row27686Orientation.signs 32 0x7541548085b995b8b59885a784a750a487a380a387939873b573957385738073a041a470974095b8b7a873a8b39885a787a38793b78398738573a341703140319870974073a887a387938493907375a1a4714371754173417031)) = box27686_10_gram107_run0 := by decide +kernel

private def box27686_10_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram107_run0.bind (run row27686Orientation.signs 13 0x7541548085b995b8b59885a784a750a487a380a387939873b573))).map Grid.toRows)
private def box27686_10_gram107_run32 : Option (Grid 12) := box27686_10_gram107_run32Rows.map Grid.ofRows
private theorem box27686_10_gram107_run32_eq : (box27686_10_gram107_run0.bind (run row27686Orientation.signs 13 0x7541548085b995b8b59885a784a750a487a380a387939873b573)) = box27686_10_gram107_run32 := by decide +kernel

private theorem box27686_10_gram107_run : box27686_10_gram105_right.bind (run row27686Orientation.signs 45 0x7541548085b995b8b59885a784a750a487a380a387939873b573957385738073a041a470974095b8b7a873a8b39885a787a38793b78398738573a341703140319870974073a887a387938493907375a1a4714371754173417031) = box27686_10_gram107_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x7541548085b995b8b59885a784a750a487a380a387939873b573957385738073a041a470974095b8b7a873a8b39885a787a38793b78398738573a341703140319870974073a887a387938493907375a1a4714371754173417031 box27686_10_gram107_run0_eq (box27686_10_gram107_run32_eq)

def box27686_10_gram107 : Tree 12 := .close 45 0x7541548085b995b8b59885a784a750a487a380a387939873b573957385738073a041a470974095b8b7a873a8b39885a787a38793b78398738573a341703140319870974073a887a387938493907375a1a4714371754173417031
private theorem box27686_10_gram107_checked : box27686_10_gram107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram105_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram107_run (by decide +kernel)

def box27686_10_gram105 : Tree 12 := .split 15 0x9870974087a380a3a051a341a041704150414031437575a154a1a471a451 1 7 (-182465252328024) box27686_10_gram106 box27686_10_gram107
private theorem box27686_10_gram105_checked : box27686_10_gram105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram104_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram105_run box27686_10_gram105_left_eq box27686_10_gram105_right_eq box27686_10_gram106_checked box27686_10_gram107_checked

private def box27686_10_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram104_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_10_gram108_run0 : Option (Grid 12) := box27686_10_gram108_run0Rows.map Grid.ofRows
private theorem box27686_10_gram108_run0_eq : (box27686_10_gram104_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_10_gram108_run0 := by decide +kernel

private theorem box27686_10_gram108_run : box27686_10_gram104_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_10_gram108_run0 :=
  box27686_10_gram108_run0_eq

def box27686_10_gram108 : Tree 12 := .close 1 0xa031
private theorem box27686_10_gram108_checked : box27686_10_gram108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram104_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram108_run (by decide +kernel)

def box27686_10_gram104 : Tree 12 := .split 4 0x9541734143757541 1 10 (182465252328023) box27686_10_gram105 box27686_10_gram108
private theorem box27686_10_gram104_checked : box27686_10_gram104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram103_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram104_run box27686_10_gram104_left_eq box27686_10_gram104_right_eq box27686_10_gram105_checked box27686_10_gram108_checked

private def box27686_10_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram103_right.bind (run row27686Orientation.signs 7 0x9740974170314031914343717341))).map Grid.toRows)
private def box27686_10_gram109_run0 : Option (Grid 12) := box27686_10_gram109_run0Rows.map Grid.ofRows
private theorem box27686_10_gram109_run0_eq : (box27686_10_gram103_right.bind (run row27686Orientation.signs 7 0x9740974170314031914343717341)) = box27686_10_gram109_run0 := by decide +kernel

private theorem box27686_10_gram109_run : box27686_10_gram103_right.bind (run row27686Orientation.signs 7 0x9740974170314031914343717341) = box27686_10_gram109_run0 :=
  box27686_10_gram109_run0_eq

private def box27686_10_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram109_run0 0 0 1 10 (182465252328023) false).map Grid.toRows)
private def box27686_10_gram109_left : Option (Grid 12) := box27686_10_gram109_leftRows.map Grid.ofRows
private theorem box27686_10_gram109_left_eq : splitChild? row27686Orientation.signs box27686_10_gram109_run0 0 0 1 10 (182465252328023) false = box27686_10_gram109_left := by decide +kernel

private def box27686_10_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram109_run0 0 0 1 10 (182465252328023) true).map Grid.toRows)
private def box27686_10_gram109_right : Option (Grid 12) := box27686_10_gram109_rightRows.map Grid.ofRows
private theorem box27686_10_gram109_right_eq : splitChild? row27686Orientation.signs box27686_10_gram109_run0 0 0 1 10 (182465252328023) true = box27686_10_gram109_right := by decide +kernel

private def box27686_10_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram109_left.bind (run row27686Orientation.signs 8 0x8793987087a380a3a341a041a471a451))).map Grid.toRows)
private def box27686_10_gram110_run0 : Option (Grid 12) := box27686_10_gram110_run0Rows.map Grid.ofRows
private theorem box27686_10_gram110_run0_eq : (box27686_10_gram109_left.bind (run row27686Orientation.signs 8 0x8793987087a380a3a341a041a471a451)) = box27686_10_gram110_run0 := by decide +kernel

private theorem box27686_10_gram110_run : box27686_10_gram109_left.bind (run row27686Orientation.signs 8 0x8793987087a380a3a341a041a471a451) = box27686_10_gram110_run0 :=
  box27686_10_gram110_run0_eq

private def box27686_10_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram110_run0 0 0 1 7 (-135756195730785) false).map Grid.toRows)
private def box27686_10_gram110_left : Option (Grid 12) := box27686_10_gram110_leftRows.map Grid.ofRows
private theorem box27686_10_gram110_left_eq : splitChild? row27686Orientation.signs box27686_10_gram110_run0 0 0 1 7 (-135756195730785) false = box27686_10_gram110_left := by decide +kernel

private def box27686_10_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram110_run0 0 0 1 7 (-135756195730785) true).map Grid.toRows)
private def box27686_10_gram110_right : Option (Grid 12) := box27686_10_gram110_rightRows.map Grid.ofRows
private theorem box27686_10_gram110_right_eq : splitChild? row27686Orientation.signs box27686_10_gram110_run0 0 0 1 7 (-135756195730785) true = box27686_10_gram110_right := by decide +kernel

private def box27686_10_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram110_left.bind (run row27686Orientation.signs 32 0x73b575b3b7a375a3b783b573ba81b781b7a8b398b198a38787a38793b1938193978398739173a35198409740914084a7537487a387938493907380739743754375a154a19871a471437173417031))).map Grid.toRows)
private def box27686_10_gram111_run0 : Option (Grid 12) := box27686_10_gram111_run0Rows.map Grid.ofRows
private theorem box27686_10_gram111_run0_eq : (box27686_10_gram110_left.bind (run row27686Orientation.signs 32 0x73b575b3b7a375a3b783b573ba81b781b7a8b398b198a38787a38793b1938193978398739173a35198409740914084a7537487a387938493907380739743754375a154a19871a471437173417031)) = box27686_10_gram111_run0 := by decide +kernel

private def box27686_10_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram111_run0.bind (run row27686Orientation.signs 7 0x73b575b3b7a375a3b783b573ba81))).map Grid.toRows)
private def box27686_10_gram111_run32 : Option (Grid 12) := box27686_10_gram111_run32Rows.map Grid.ofRows
private theorem box27686_10_gram111_run32_eq : (box27686_10_gram111_run0.bind (run row27686Orientation.signs 7 0x73b575b3b7a375a3b783b573ba81)) = box27686_10_gram111_run32 := by decide +kernel

private theorem box27686_10_gram111_run : box27686_10_gram110_left.bind (run row27686Orientation.signs 39 0x73b575b3b7a375a3b783b573ba81b781b7a8b398b198a38787a38793b1938193978398739173a35198409740914084a7537487a387938493907380739743754375a154a19871a471437173417031) = box27686_10_gram111_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x73b575b3b7a375a3b783b573ba81b781b7a8b398b198a38787a38793b1938193978398739173a35198409740914084a7537487a387938493907380739743754375a154a19871a471437173417031 box27686_10_gram111_run0_eq (box27686_10_gram111_run32_eq)

def box27686_10_gram111 : Tree 12 := .close 39 0x73b575b3b7a375a3b783b573ba81b781b7a8b398b198a38787a38793b1938193978398739173a35198409740914084a7537487a387938493907380739743754375a154a19871a471437173417031
private theorem box27686_10_gram111_checked : box27686_10_gram111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram110_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram111_run (by decide +kernel)

private def box27686_10_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram110_right.bind (run row27686Orientation.signs 2 0x41734371))).map Grid.toRows)
private def box27686_10_gram112_run0 : Option (Grid 12) := box27686_10_gram112_run0Rows.map Grid.ofRows
private theorem box27686_10_gram112_run0_eq : (box27686_10_gram110_right.bind (run row27686Orientation.signs 2 0x41734371)) = box27686_10_gram112_run0 := by decide +kernel

private theorem box27686_10_gram112_run : box27686_10_gram110_right.bind (run row27686Orientation.signs 2 0x41734371) = box27686_10_gram112_run0 :=
  box27686_10_gram112_run0_eq

def box27686_10_gram112 : Tree 12 := .close 2 0x41734371
private theorem box27686_10_gram112_checked : box27686_10_gram112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram110_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram112_run (by decide +kernel)

def box27686_10_gram110 : Tree 12 := .split 8 0x8793987087a380a3a341a041a471a451 1 7 (-135756195730785) box27686_10_gram111 box27686_10_gram112
private theorem box27686_10_gram110_checked : box27686_10_gram110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram109_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram110_run box27686_10_gram110_left_eq box27686_10_gram110_right_eq box27686_10_gram111_checked box27686_10_gram112_checked

private def box27686_10_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram109_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_10_gram113_run0 : Option (Grid 12) := box27686_10_gram113_run0Rows.map Grid.ofRows
private theorem box27686_10_gram113_run0_eq : (box27686_10_gram109_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_10_gram113_run0 := by decide +kernel

private theorem box27686_10_gram113_run : box27686_10_gram109_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_10_gram113_run0 :=
  box27686_10_gram113_run0_eq

def box27686_10_gram113 : Tree 12 := .close 1 0xa031
private theorem box27686_10_gram113_checked : box27686_10_gram113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram109_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram113_run (by decide +kernel)

def box27686_10_gram109 : Tree 12 := .split 7 0x9740974170314031914343717341 1 10 (182465252328023) box27686_10_gram110 box27686_10_gram113
private theorem box27686_10_gram109_checked : box27686_10_gram109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram103_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram109_run box27686_10_gram109_left_eq box27686_10_gram109_right_eq box27686_10_gram110_checked box27686_10_gram113_checked

def box27686_10_gram103 : Tree 12 := .split 5 0x437575a354a1a451a351 1 7 (-159110724029404) box27686_10_gram104 box27686_10_gram109
private theorem box27686_10_gram103_checked : box27686_10_gram103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram89_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram103_run box27686_10_gram103_left_eq box27686_10_gram103_right_eq box27686_10_gram104_checked box27686_10_gram109_checked

def box27686_10_gram89 : Tree 12 := .split 0 0x0 1 10 (159110724029403) box27686_10_gram90 box27686_10_gram103
theorem box27686_10_gram89_checked : box27686_10_gram89.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram88_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram89_run box27686_10_gram89_left_eq box27686_10_gram89_right_eq box27686_10_gram90_checked box27686_10_gram103_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
