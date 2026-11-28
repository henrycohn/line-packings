module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_8_gram85_run : box27686_8_gram84_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram84_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram84_left

private def box27686_8_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram84_left 0 0 1 10 (158563993521760) false).map Grid.toRows)
private def box27686_8_gram85_left : Option (Grid 12) := box27686_8_gram85_leftRows.map Grid.ofRows
private theorem box27686_8_gram85_left_eq : splitChild? row27686Orientation.signs box27686_8_gram84_left 0 0 1 10 (158563993521760) false = box27686_8_gram85_left := by decide +kernel

private def box27686_8_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram84_left 0 0 1 10 (158563993521760) true).map Grid.toRows)
private def box27686_8_gram85_right : Option (Grid 12) := box27686_8_gram85_rightRows.map Grid.ofRows
private theorem box27686_8_gram85_right_eq : splitChild? row27686Orientation.signs box27686_8_gram84_left 0 0 1 10 (158563993521760) true = box27686_8_gram85_right := by decide +kernel

private theorem box27686_8_gram86_run : box27686_8_gram85_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram85_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram85_left

private def box27686_8_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram85_left 0 0 1 7 (-158563993521761) false).map Grid.toRows)
private def box27686_8_gram86_left : Option (Grid 12) := box27686_8_gram86_leftRows.map Grid.ofRows
private theorem box27686_8_gram86_left_eq : splitChild? row27686Orientation.signs box27686_8_gram85_left 0 0 1 7 (-158563993521761) false = box27686_8_gram86_left := by decide +kernel

private def box27686_8_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram85_left 0 0 1 7 (-158563993521761) true).map Grid.toRows)
private def box27686_8_gram86_right : Option (Grid 12) := box27686_8_gram86_rightRows.map Grid.ofRows
private theorem box27686_8_gram86_right_eq : splitChild? row27686Orientation.signs box27686_8_gram85_left 0 0 1 7 (-158563993521761) true = box27686_8_gram86_right := by decide +kernel

private def box27686_8_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram86_left.bind (run row27686Orientation.signs 7 0xa97491744351974054a1a4717031))).map Grid.toRows)
private def box27686_8_gram87_run0 : Option (Grid 12) := box27686_8_gram87_run0Rows.map Grid.ofRows
private theorem box27686_8_gram87_run0_eq : (box27686_8_gram86_left.bind (run row27686Orientation.signs 7 0xa97491744351974054a1a4717031)) = box27686_8_gram87_run0 := by decide +kernel

private theorem box27686_8_gram87_run : box27686_8_gram86_left.bind (run row27686Orientation.signs 7 0xa97491744351974054a1a4717031) = box27686_8_gram87_run0 :=
  box27686_8_gram87_run0_eq

private def box27686_8_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram87_run0 0 0 3 7 (-59632418892745) false).map Grid.toRows)
private def box27686_8_gram87_left : Option (Grid 12) := box27686_8_gram87_leftRows.map Grid.ofRows
private theorem box27686_8_gram87_left_eq : splitChild? row27686Orientation.signs box27686_8_gram87_run0 0 0 3 7 (-59632418892745) false = box27686_8_gram87_left := by decide +kernel

private def box27686_8_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram87_run0 0 0 3 7 (-59632418892745) true).map Grid.toRows)
private def box27686_8_gram87_right : Option (Grid 12) := box27686_8_gram87_rightRows.map Grid.ofRows
private theorem box27686_8_gram87_right_eq : splitChild? row27686Orientation.signs box27686_8_gram87_run0 0 0 3 7 (-59632418892745) true = box27686_8_gram87_right := by decide +kernel

private def box27686_8_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram87_left.bind (run row27686Orientation.signs 17 0xa07398317031917343717341a0417130734170319740713073414391713091737031))).map Grid.toRows)
private def box27686_8_gram88_run0 : Option (Grid 12) := box27686_8_gram88_run0Rows.map Grid.ofRows
private theorem box27686_8_gram88_run0_eq : (box27686_8_gram87_left.bind (run row27686Orientation.signs 17 0xa07398317031917343717341a0417130734170319740713073414391713091737031)) = box27686_8_gram88_run0 := by decide +kernel

private theorem box27686_8_gram88_run : box27686_8_gram87_left.bind (run row27686Orientation.signs 17 0xa07398317031917343717341a0417130734170319740713073414391713091737031) = box27686_8_gram88_run0 :=
  box27686_8_gram88_run0_eq

private def box27686_8_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram88_run0 0 0 1 10 (135120817922785) false).map Grid.toRows)
private def box27686_8_gram88_left : Option (Grid 12) := box27686_8_gram88_leftRows.map Grid.ofRows
private theorem box27686_8_gram88_left_eq : splitChild? row27686Orientation.signs box27686_8_gram88_run0 0 0 1 10 (135120817922785) false = box27686_8_gram88_left := by decide +kernel

private def box27686_8_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram88_run0 0 0 1 10 (135120817922785) true).map Grid.toRows)
private def box27686_8_gram88_right : Option (Grid 12) := box27686_8_gram88_rightRows.map Grid.ofRows
private theorem box27686_8_gram88_right_eq : splitChild? row27686Orientation.signs box27686_8_gram88_run0 0 0 1 10 (135120817922785) true = box27686_8_gram88_right := by decide +kernel

private def box27686_8_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram88_left.bind (run row27686Orientation.signs 6 0x73a88793a3417341a4707130))).map Grid.toRows)
private def box27686_8_gram89_run0 : Option (Grid 12) := box27686_8_gram89_run0Rows.map Grid.ofRows
private theorem box27686_8_gram89_run0_eq : (box27686_8_gram88_left.bind (run row27686Orientation.signs 6 0x73a88793a3417341a4707130)) = box27686_8_gram89_run0 := by decide +kernel

private theorem box27686_8_gram89_run : box27686_8_gram88_left.bind (run row27686Orientation.signs 6 0x73a88793a3417341a4707130) = box27686_8_gram89_run0 :=
  box27686_8_gram89_run0_eq

def box27686_8_gram89 : Tree 12 := .close 6 0x73a88793a3417341a4707130
private theorem box27686_8_gram89_checked : box27686_8_gram89.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram88_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram89_run (by decide +kernel)

private def box27686_8_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram88_right.bind (run row27686Orientation.signs 11 0x73a88793734198709740713087a380a3a351a041a470))).map Grid.toRows)
private def box27686_8_gram90_run0 : Option (Grid 12) := box27686_8_gram90_run0Rows.map Grid.ofRows
private theorem box27686_8_gram90_run0_eq : (box27686_8_gram88_right.bind (run row27686Orientation.signs 11 0x73a88793734198709740713087a380a3a351a041a470)) = box27686_8_gram90_run0 := by decide +kernel

private theorem box27686_8_gram90_run : box27686_8_gram88_right.bind (run row27686Orientation.signs 11 0x73a88793734198709740713087a380a3a351a041a470) = box27686_8_gram90_run0 :=
  box27686_8_gram90_run0_eq

def box27686_8_gram90 : Tree 12 := .close 11 0x73a88793734198709740713087a380a3a351a041a470
private theorem box27686_8_gram90_checked : box27686_8_gram90.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram88_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram90_run (by decide +kernel)

def box27686_8_gram88 : Tree 12 := .split 17 0xa07398317031917343717341a0417130734170319740713073414391713091737031 1 10 (135120817922785) box27686_8_gram89 box27686_8_gram90
private theorem box27686_8_gram88_checked : box27686_8_gram88.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram87_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram88_run box27686_8_gram88_left_eq box27686_8_gram88_right_eq box27686_8_gram89_checked box27686_8_gram90_checked

private def box27686_8_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram87_right.bind (run row27686Orientation.signs 6 0x403143707130703140314370))).map Grid.toRows)
private def box27686_8_gram91_run0 : Option (Grid 12) := box27686_8_gram91_run0Rows.map Grid.ofRows
private theorem box27686_8_gram91_run0_eq : (box27686_8_gram87_right.bind (run row27686Orientation.signs 6 0x403143707130703140314370)) = box27686_8_gram91_run0 := by decide +kernel

private theorem box27686_8_gram91_run : box27686_8_gram87_right.bind (run row27686Orientation.signs 6 0x403143707130703140314370) = box27686_8_gram91_run0 :=
  box27686_8_gram91_run0_eq

private def box27686_8_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram91_run0 0 0 1 10 (135120817922785) false).map Grid.toRows)
private def box27686_8_gram91_left : Option (Grid 12) := box27686_8_gram91_leftRows.map Grid.ofRows
private theorem box27686_8_gram91_left_eq : splitChild? row27686Orientation.signs box27686_8_gram91_run0 0 0 1 10 (135120817922785) false = box27686_8_gram91_left := by decide +kernel

private def box27686_8_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram91_run0 0 0 1 10 (135120817922785) true).map Grid.toRows)
private def box27686_8_gram91_right : Option (Grid 12) := box27686_8_gram91_rightRows.map Grid.ofRows
private theorem box27686_8_gram91_right_eq : splitChild? row27686Orientation.signs box27686_8_gram91_run0 0 0 1 10 (135120817922785) true = box27686_8_gram91_right := by decide +kernel

private theorem box27686_8_gram92_run : box27686_8_gram91_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram91_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram91_left

private def box27686_8_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram91_left 0 0 1 7 (-180388429200879) false).map Grid.toRows)
private def box27686_8_gram92_left : Option (Grid 12) := box27686_8_gram92_leftRows.map Grid.ofRows
private theorem box27686_8_gram92_left_eq : splitChild? row27686Orientation.signs box27686_8_gram91_left 0 0 1 7 (-180388429200879) false = box27686_8_gram92_left := by decide +kernel

private def box27686_8_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram91_left 0 0 1 7 (-180388429200879) true).map Grid.toRows)
private def box27686_8_gram92_right : Option (Grid 12) := box27686_8_gram92_rightRows.map Grid.ofRows
private theorem box27686_8_gram92_right_eq : splitChild? row27686Orientation.signs box27686_8_gram91_left 0 0 1 7 (-180388429200879) true = box27686_8_gram92_right := by decide +kernel

private def box27686_8_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram92_left.bind (run row27686Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27686_8_gram93_run0 : Option (Grid 12) := box27686_8_gram93_run0Rows.map Grid.ofRows
private theorem box27686_8_gram93_run0_eq : (box27686_8_gram92_left.bind (run row27686Orientation.signs 1 0x7210)) = box27686_8_gram93_run0 := by decide +kernel

private theorem box27686_8_gram93_run : box27686_8_gram92_left.bind (run row27686Orientation.signs 1 0x7210) = box27686_8_gram93_run0 :=
  box27686_8_gram93_run0_eq

def box27686_8_gram93 : Tree 12 := .close 1 0x7210
private theorem box27686_8_gram93_checked : box27686_8_gram93.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram92_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram93_run (by decide +kernel)

private def box27686_8_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram92_right.bind (run row27686Orientation.signs 14 0xa09790a4a094a983a08390738091a341a04198319173a47143717341))).map Grid.toRows)
private def box27686_8_gram94_run0 : Option (Grid 12) := box27686_8_gram94_run0Rows.map Grid.ofRows
private theorem box27686_8_gram94_run0_eq : (box27686_8_gram92_right.bind (run row27686Orientation.signs 14 0xa09790a4a094a983a08390738091a341a04198319173a47143717341)) = box27686_8_gram94_run0 := by decide +kernel

private theorem box27686_8_gram94_run : box27686_8_gram92_right.bind (run row27686Orientation.signs 14 0xa09790a4a094a983a08390738091a341a04198319173a47143717341) = box27686_8_gram94_run0 :=
  box27686_8_gram94_run0_eq

def box27686_8_gram94 : Tree 12 := .close 14 0xa09790a4a094a983a08390738091a341a04198319173a47143717341
private theorem box27686_8_gram94_checked : box27686_8_gram94.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram92_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram94_run (by decide +kernel)

def box27686_8_gram92 : Tree 12 := .split 0 0x0 1 7 (-180388429200879) box27686_8_gram93 box27686_8_gram94
private theorem box27686_8_gram92_checked : box27686_8_gram92.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram91_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram92_run box27686_8_gram92_left_eq box27686_8_gram92_right_eq box27686_8_gram93_checked box27686_8_gram94_checked

private def box27686_8_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram91_right.bind (run row27686Orientation.signs 32 0x73a88793974073a8879390737031403198704370713073a887939870974080a787a380a38793a051a341a041504140319870437087a380a3907354a1a471a451a351a041403143709740))).map Grid.toRows)
private def box27686_8_gram95_run0 : Option (Grid 12) := box27686_8_gram95_run0Rows.map Grid.ofRows
private theorem box27686_8_gram95_run0_eq : (box27686_8_gram91_right.bind (run row27686Orientation.signs 32 0x73a88793974073a8879390737031403198704370713073a887939870974080a787a380a38793a051a341a041504140319870437087a380a3907354a1a471a451a351a041403143709740)) = box27686_8_gram95_run0 := by decide +kernel

private def box27686_8_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram95_run0.bind (run row27686Orientation.signs 5 0x73a88793974073a88793))).map Grid.toRows)
private def box27686_8_gram95_run32 : Option (Grid 12) := box27686_8_gram95_run32Rows.map Grid.ofRows
private theorem box27686_8_gram95_run32_eq : (box27686_8_gram95_run0.bind (run row27686Orientation.signs 5 0x73a88793974073a88793)) = box27686_8_gram95_run32 := by decide +kernel

private theorem box27686_8_gram95_run : box27686_8_gram91_right.bind (run row27686Orientation.signs 37 0x73a88793974073a8879390737031403198704370713073a887939870974080a787a380a38793a051a341a041504140319870437087a380a3907354a1a471a451a351a041403143709740) = box27686_8_gram95_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x73a88793974073a8879390737031403198704370713073a887939870974080a787a380a38793a051a341a041504140319870437087a380a3907354a1a471a451a351a041403143709740 box27686_8_gram95_run0_eq (box27686_8_gram95_run32_eq)

def box27686_8_gram95 : Tree 12 := .close 37 0x73a88793974073a8879390737031403198704370713073a887939870974080a787a380a38793a051a341a041504140319870437087a380a3907354a1a471a451a351a041403143709740
private theorem box27686_8_gram95_checked : box27686_8_gram95.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram91_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram95_run (by decide +kernel)

def box27686_8_gram91 : Tree 12 := .split 6 0x403143707130703140314370 1 10 (135120817922785) box27686_8_gram92 box27686_8_gram95
private theorem box27686_8_gram91_checked : box27686_8_gram91.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram87_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram91_run box27686_8_gram91_left_eq box27686_8_gram91_right_eq box27686_8_gram92_checked box27686_8_gram95_checked

def box27686_8_gram87 : Tree 12 := .split 7 0xa97491744351974054a1a4717031 3 7 (-59632418892745) box27686_8_gram88 box27686_8_gram91
private theorem box27686_8_gram87_checked : box27686_8_gram87.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram86_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram87_run box27686_8_gram87_left_eq box27686_8_gram87_right_eq box27686_8_gram88_checked box27686_8_gram91_checked

private def box27686_8_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram86_right.bind (run row27686Orientation.signs 6 0x43717341437575a154a1a471))).map Grid.toRows)
private def box27686_8_gram96_run0 : Option (Grid 12) := box27686_8_gram96_run0Rows.map Grid.ofRows
private theorem box27686_8_gram96_run0_eq : (box27686_8_gram86_right.bind (run row27686Orientation.signs 6 0x43717341437575a154a1a471)) = box27686_8_gram96_run0 := by decide +kernel

private theorem box27686_8_gram96_run : box27686_8_gram86_right.bind (run row27686Orientation.signs 6 0x43717341437575a154a1a471) = box27686_8_gram96_run0 :=
  box27686_8_gram96_run0_eq

private def box27686_8_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram96_run0 0 0 1 7 (-135120817922786) false).map Grid.toRows)
private def box27686_8_gram96_left : Option (Grid 12) := box27686_8_gram96_leftRows.map Grid.ofRows
private theorem box27686_8_gram96_left_eq : splitChild? row27686Orientation.signs box27686_8_gram96_run0 0 0 1 7 (-135120817922786) false = box27686_8_gram96_left := by decide +kernel

private def box27686_8_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram96_run0 0 0 1 7 (-135120817922786) true).map Grid.toRows)
private def box27686_8_gram96_right : Option (Grid 12) := box27686_8_gram96_rightRows.map Grid.ofRows
private theorem box27686_8_gram96_right_eq : splitChild? row27686Orientation.signs box27686_8_gram96_run0 0 0 1 7 (-135120817922786) true = box27686_8_gram96_right := by decide +kernel

private def box27686_8_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram96_left.bind (run row27686Orientation.signs 30 0x73a8879397407043703173a887939831974073a8879391737031974073a88793703173a8879373a88793983191409173907397407031403143717341))).map Grid.toRows)
private def box27686_8_gram97_run0 : Option (Grid 12) := box27686_8_gram97_run0Rows.map Grid.ofRows
private theorem box27686_8_gram97_run0_eq : (box27686_8_gram96_left.bind (run row27686Orientation.signs 30 0x73a8879397407043703173a887939831974073a8879391737031974073a88793703173a8879373a88793983191409173907397407031403143717341)) = box27686_8_gram97_run0 := by decide +kernel

private theorem box27686_8_gram97_run : box27686_8_gram96_left.bind (run row27686Orientation.signs 30 0x73a8879397407043703173a887939831974073a8879391737031974073a88793703173a8879373a88793983191409173907397407031403143717341) = box27686_8_gram97_run0 :=
  box27686_8_gram97_run0_eq

def box27686_8_gram97 : Tree 12 := .close 30 0x73a8879397407043703173a887939831974073a8879391737031974073a88793703173a8879373a88793983191409173907397407031403143717341
private theorem box27686_8_gram97_checked : box27686_8_gram97.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram96_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram97_run (by decide +kernel)

private def box27686_8_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram96_right.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_8_gram98_run0 : Option (Grid 12) := box27686_8_gram98_run0Rows.map Grid.ofRows
private theorem box27686_8_gram98_run0_eq : (box27686_8_gram96_right.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_8_gram98_run0 := by decide +kernel

private theorem box27686_8_gram98_run : box27686_8_gram96_right.bind (run row27686Orientation.signs 2 0x71434371) = box27686_8_gram98_run0 :=
  box27686_8_gram98_run0_eq

def box27686_8_gram98 : Tree 12 := .close 2 0x71434371
private theorem box27686_8_gram98_checked : box27686_8_gram98.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram96_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram98_run (by decide +kernel)

def box27686_8_gram96 : Tree 12 := .split 6 0x43717341437575a154a1a471 1 7 (-135120817922786) box27686_8_gram97 box27686_8_gram98
private theorem box27686_8_gram96_checked : box27686_8_gram96.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram86_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram96_run box27686_8_gram96_left_eq box27686_8_gram96_right_eq box27686_8_gram97_checked box27686_8_gram98_checked

def box27686_8_gram86 : Tree 12 := .split 0 0x0 1 7 (-158563993521761) box27686_8_gram87 box27686_8_gram96
private theorem box27686_8_gram86_checked : box27686_8_gram86.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram85_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram86_run box27686_8_gram86_left_eq box27686_8_gram86_right_eq box27686_8_gram87_checked box27686_8_gram96_checked

private def box27686_8_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram85_right.bind (run row27686Orientation.signs 5 0x437575a354a1a451a351))).map Grid.toRows)
private def box27686_8_gram99_run0 : Option (Grid 12) := box27686_8_gram99_run0Rows.map Grid.ofRows
private theorem box27686_8_gram99_run0_eq : (box27686_8_gram85_right.bind (run row27686Orientation.signs 5 0x437575a354a1a451a351)) = box27686_8_gram99_run0 := by decide +kernel

private theorem box27686_8_gram99_run : box27686_8_gram85_right.bind (run row27686Orientation.signs 5 0x437575a354a1a451a351) = box27686_8_gram99_run0 :=
  box27686_8_gram99_run0_eq

private def box27686_8_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram99_run0 0 0 1 7 (-158563993521761) false).map Grid.toRows)
private def box27686_8_gram99_left : Option (Grid 12) := box27686_8_gram99_leftRows.map Grid.ofRows
private theorem box27686_8_gram99_left_eq : splitChild? row27686Orientation.signs box27686_8_gram99_run0 0 0 1 7 (-158563993521761) false = box27686_8_gram99_left := by decide +kernel

private def box27686_8_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram99_run0 0 0 1 7 (-158563993521761) true).map Grid.toRows)
private def box27686_8_gram99_right : Option (Grid 12) := box27686_8_gram99_rightRows.map Grid.ofRows
private theorem box27686_8_gram99_right_eq : splitChild? row27686Orientation.signs box27686_8_gram99_run0 0 0 1 7 (-158563993521761) true = box27686_8_gram99_right := by decide +kernel

private def box27686_8_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram99_left.bind (run row27686Orientation.signs 4 0x9541734143757541))).map Grid.toRows)
private def box27686_8_gram100_run0 : Option (Grid 12) := box27686_8_gram100_run0Rows.map Grid.ofRows
private theorem box27686_8_gram100_run0_eq : (box27686_8_gram99_left.bind (run row27686Orientation.signs 4 0x9541734143757541)) = box27686_8_gram100_run0 := by decide +kernel

private theorem box27686_8_gram100_run : box27686_8_gram99_left.bind (run row27686Orientation.signs 4 0x9541734143757541) = box27686_8_gram100_run0 :=
  box27686_8_gram100_run0_eq

private def box27686_8_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram100_run0 0 0 1 10 (182007169120735) false).map Grid.toRows)
private def box27686_8_gram100_left : Option (Grid 12) := box27686_8_gram100_leftRows.map Grid.ofRows
private theorem box27686_8_gram100_left_eq : splitChild? row27686Orientation.signs box27686_8_gram100_run0 0 0 1 10 (182007169120735) false = box27686_8_gram100_left := by decide +kernel

private def box27686_8_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram100_run0 0 0 1 10 (182007169120735) true).map Grid.toRows)
private def box27686_8_gram100_right : Option (Grid 12) := box27686_8_gram100_rightRows.map Grid.ofRows
private theorem box27686_8_gram100_right_eq : splitChild? row27686Orientation.signs box27686_8_gram100_run0 0 0 1 10 (182007169120735) true = box27686_8_gram100_right := by decide +kernel

private def box27686_8_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram100_left.bind (run row27686Orientation.signs 13 0x9870974087a380a3a341a04170414031437575a154a1a471a451))).map Grid.toRows)
private def box27686_8_gram101_run0 : Option (Grid 12) := box27686_8_gram101_run0Rows.map Grid.ofRows
private theorem box27686_8_gram101_run0_eq : (box27686_8_gram100_left.bind (run row27686Orientation.signs 13 0x9870974087a380a3a341a04170414031437575a154a1a471a451)) = box27686_8_gram101_run0 := by decide +kernel

private theorem box27686_8_gram101_run : box27686_8_gram100_left.bind (run row27686Orientation.signs 13 0x9870974087a380a3a341a04170414031437575a154a1a471a451) = box27686_8_gram101_run0 :=
  box27686_8_gram101_run0_eq

private def box27686_8_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram101_run0 0 0 1 7 (-182007169120736) false).map Grid.toRows)
private def box27686_8_gram101_left : Option (Grid 12) := box27686_8_gram101_leftRows.map Grid.ofRows
private theorem box27686_8_gram101_left_eq : splitChild? row27686Orientation.signs box27686_8_gram101_run0 0 0 1 7 (-182007169120736) false = box27686_8_gram101_left := by decide +kernel

private def box27686_8_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram101_run0 0 0 1 7 (-182007169120736) true).map Grid.toRows)
private def box27686_8_gram101_right : Option (Grid 12) := box27686_8_gram101_rightRows.map Grid.ofRows
private theorem box27686_8_gram101_right_eq : splitChild? row27686Orientation.signs box27686_8_gram101_run0 0 0 1 7 (-182007169120736) true = box27686_8_gram101_right := by decide +kernel

private def box27686_8_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram101_left.bind (run row27686Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27686_8_gram102_run0 : Option (Grid 12) := box27686_8_gram102_run0Rows.map Grid.ofRows
private theorem box27686_8_gram102_run0_eq : (box27686_8_gram101_left.bind (run row27686Orientation.signs 1 0x7210)) = box27686_8_gram102_run0 := by decide +kernel

private theorem box27686_8_gram102_run : box27686_8_gram101_left.bind (run row27686Orientation.signs 1 0x7210) = box27686_8_gram102_run0 :=
  box27686_8_gram102_run0_eq

def box27686_8_gram102 : Tree 12 := .close 1 0x7210
private theorem box27686_8_gram102_checked : box27686_8_gram102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram101_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram102_run (by decide +kernel)

private def box27686_8_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram101_right.bind (run row27686Orientation.signs 18 0x985385b995b885a787a38793987395738573974073a887a38793907375a1754173417031))).map Grid.toRows)
private def box27686_8_gram103_run0 : Option (Grid 12) := box27686_8_gram103_run0Rows.map Grid.ofRows
private theorem box27686_8_gram103_run0_eq : (box27686_8_gram101_right.bind (run row27686Orientation.signs 18 0x985385b995b885a787a38793987395738573974073a887a38793907375a1754173417031)) = box27686_8_gram103_run0 := by decide +kernel

private theorem box27686_8_gram103_run : box27686_8_gram101_right.bind (run row27686Orientation.signs 18 0x985385b995b885a787a38793987395738573974073a887a38793907375a1754173417031) = box27686_8_gram103_run0 :=
  box27686_8_gram103_run0_eq

def box27686_8_gram103 : Tree 12 := .close 18 0x985385b995b885a787a38793987395738573974073a887a38793907375a1754173417031
private theorem box27686_8_gram103_checked : box27686_8_gram103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram101_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram103_run (by decide +kernel)

def box27686_8_gram101 : Tree 12 := .split 13 0x9870974087a380a3a341a04170414031437575a154a1a471a451 1 7 (-182007169120736) box27686_8_gram102 box27686_8_gram103
private theorem box27686_8_gram101_checked : box27686_8_gram101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram100_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram101_run box27686_8_gram101_left_eq box27686_8_gram101_right_eq box27686_8_gram102_checked box27686_8_gram103_checked

private def box27686_8_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram100_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_8_gram104_run0 : Option (Grid 12) := box27686_8_gram104_run0Rows.map Grid.ofRows
private theorem box27686_8_gram104_run0_eq : (box27686_8_gram100_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_8_gram104_run0 := by decide +kernel

private theorem box27686_8_gram104_run : box27686_8_gram100_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_8_gram104_run0 :=
  box27686_8_gram104_run0_eq

def box27686_8_gram104 : Tree 12 := .close 1 0xa031
private theorem box27686_8_gram104_checked : box27686_8_gram104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram100_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram104_run (by decide +kernel)

def box27686_8_gram100 : Tree 12 := .split 4 0x9541734143757541 1 10 (182007169120735) box27686_8_gram101 box27686_8_gram104
private theorem box27686_8_gram100_checked : box27686_8_gram100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram99_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram100_run box27686_8_gram100_left_eq box27686_8_gram100_right_eq box27686_8_gram101_checked box27686_8_gram104_checked

private def box27686_8_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram99_right.bind (run row27686Orientation.signs 13 0x8793849380919831917397407031974173414031914343717341))).map Grid.toRows)
private def box27686_8_gram105_run0 : Option (Grid 12) := box27686_8_gram105_run0Rows.map Grid.ofRows
private theorem box27686_8_gram105_run0_eq : (box27686_8_gram99_right.bind (run row27686Orientation.signs 13 0x8793849380919831917397407031974173414031914343717341)) = box27686_8_gram105_run0 := by decide +kernel

private theorem box27686_8_gram105_run : box27686_8_gram99_right.bind (run row27686Orientation.signs 13 0x8793849380919831917397407031974173414031914343717341) = box27686_8_gram105_run0 :=
  box27686_8_gram105_run0_eq

private def box27686_8_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram105_run0 0 0 1 10 (182007169120735) false).map Grid.toRows)
private def box27686_8_gram105_left : Option (Grid 12) := box27686_8_gram105_leftRows.map Grid.ofRows
private theorem box27686_8_gram105_left_eq : splitChild? row27686Orientation.signs box27686_8_gram105_run0 0 0 1 10 (182007169120735) false = box27686_8_gram105_left := by decide +kernel

private def box27686_8_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram105_run0 0 0 1 10 (182007169120735) true).map Grid.toRows)
private def box27686_8_gram105_right : Option (Grid 12) := box27686_8_gram105_rightRows.map Grid.ofRows
private theorem box27686_8_gram105_right_eq : splitChild? row27686Orientation.signs box27686_8_gram105_run0 0 0 1 10 (182007169120735) true = box27686_8_gram105_right := by decide +kernel

private def box27686_8_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram105_left.bind (run row27686Orientation.signs 20 0x98408493847184a78793984084a787a380a387938493a341a041984084a787a380a3a471a451a031))).map Grid.toRows)
private def box27686_8_gram106_run0 : Option (Grid 12) := box27686_8_gram106_run0Rows.map Grid.ofRows
private theorem box27686_8_gram106_run0_eq : (box27686_8_gram105_left.bind (run row27686Orientation.signs 20 0x98408493847184a78793984084a787a380a387938493a341a041984084a787a380a3a471a451a031)) = box27686_8_gram106_run0 := by decide +kernel

private theorem box27686_8_gram106_run : box27686_8_gram105_left.bind (run row27686Orientation.signs 20 0x98408493847184a78793984084a787a380a387938493a341a041984084a787a380a3a471a451a031) = box27686_8_gram106_run0 :=
  box27686_8_gram106_run0_eq

private def box27686_8_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram106_run0 0 0 1 7 (-135120817922786) false).map Grid.toRows)
private def box27686_8_gram106_left : Option (Grid 12) := box27686_8_gram106_leftRows.map Grid.ofRows
private theorem box27686_8_gram106_left_eq : splitChild? row27686Orientation.signs box27686_8_gram106_run0 0 0 1 7 (-135120817922786) false = box27686_8_gram106_left := by decide +kernel

private def box27686_8_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram106_run0 0 0 1 7 (-135120817922786) true).map Grid.toRows)
private def box27686_8_gram106_right : Option (Grid 12) := box27686_8_gram106_rightRows.map Grid.ofRows
private theorem box27686_8_gram106_right_eq : splitChild? row27686Orientation.signs box27686_8_gram106_run0 0 0 1 7 (-135120817922786) true = box27686_8_gram106_right := by decide +kernel

private def box27686_8_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram106_left.bind (run row27686Orientation.signs 12 0x817487a3849398738173a38787a387939783974343717341))).map Grid.toRows)
private def box27686_8_gram107_run0 : Option (Grid 12) := box27686_8_gram107_run0Rows.map Grid.ofRows
private theorem box27686_8_gram107_run0_eq : (box27686_8_gram106_left.bind (run row27686Orientation.signs 12 0x817487a3849398738173a38787a387939783974343717341)) = box27686_8_gram107_run0 := by decide +kernel

private theorem box27686_8_gram107_run : box27686_8_gram106_left.bind (run row27686Orientation.signs 12 0x817487a3849398738173a38787a387939783974343717341) = box27686_8_gram107_run0 :=
  box27686_8_gram107_run0_eq

def box27686_8_gram107 : Tree 12 := .close 12 0x817487a3849398738173a38787a387939783974343717341
private theorem box27686_8_gram107_checked : box27686_8_gram107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram106_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram107_run (by decide +kernel)

private def box27686_8_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram106_right.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_8_gram108_run0 : Option (Grid 12) := box27686_8_gram108_run0Rows.map Grid.ofRows
private theorem box27686_8_gram108_run0_eq : (box27686_8_gram106_right.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_8_gram108_run0 := by decide +kernel

private theorem box27686_8_gram108_run : box27686_8_gram106_right.bind (run row27686Orientation.signs 2 0x71434371) = box27686_8_gram108_run0 :=
  box27686_8_gram108_run0_eq

def box27686_8_gram108 : Tree 12 := .close 2 0x71434371
private theorem box27686_8_gram108_checked : box27686_8_gram108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram106_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram108_run (by decide +kernel)

def box27686_8_gram106 : Tree 12 := .split 20 0x98408493847184a78793984084a787a380a387938493a341a041984084a787a380a3a471a451a031 1 7 (-135120817922786) box27686_8_gram107 box27686_8_gram108
private theorem box27686_8_gram106_checked : box27686_8_gram106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram105_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram106_run box27686_8_gram106_left_eq box27686_8_gram106_right_eq box27686_8_gram107_checked box27686_8_gram108_checked

private def box27686_8_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram105_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_8_gram109_run0 : Option (Grid 12) := box27686_8_gram109_run0Rows.map Grid.ofRows
private theorem box27686_8_gram109_run0_eq : (box27686_8_gram105_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_8_gram109_run0 := by decide +kernel

private theorem box27686_8_gram109_run : box27686_8_gram105_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_8_gram109_run0 :=
  box27686_8_gram109_run0_eq

def box27686_8_gram109 : Tree 12 := .close 1 0xa031
private theorem box27686_8_gram109_checked : box27686_8_gram109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram105_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram109_run (by decide +kernel)

def box27686_8_gram105 : Tree 12 := .split 13 0x8793849380919831917397407031974173414031914343717341 1 10 (182007169120735) box27686_8_gram106 box27686_8_gram109
private theorem box27686_8_gram105_checked : box27686_8_gram105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram99_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram105_run box27686_8_gram105_left_eq box27686_8_gram105_right_eq box27686_8_gram106_checked box27686_8_gram109_checked

def box27686_8_gram99 : Tree 12 := .split 5 0x437575a354a1a451a351 1 7 (-158563993521761) box27686_8_gram100 box27686_8_gram105
private theorem box27686_8_gram99_checked : box27686_8_gram99.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram85_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram99_run box27686_8_gram99_left_eq box27686_8_gram99_right_eq box27686_8_gram100_checked box27686_8_gram105_checked

def box27686_8_gram85 : Tree 12 := .split 0 0x0 1 10 (158563993521760) box27686_8_gram86 box27686_8_gram99
theorem box27686_8_gram85_checked : box27686_8_gram85.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram84_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram85_run box27686_8_gram85_left_eq box27686_8_gram85_right_eq box27686_8_gram86_checked box27686_8_gram99_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
