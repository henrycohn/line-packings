module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

/-! # Gram checks for row 27686 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_6_gram79_run : box27686_6_gram78_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram78_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram78_left

private def box27686_6_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram78_left 0 0 1 7 (-158017747898744) false).map Grid.toRows)
private def box27686_6_gram79_left : Option (Grid 12) := box27686_6_gram79_leftRows.map Grid.ofRows
private theorem box27686_6_gram79_left_eq : splitChild? row27686Orientation.signs box27686_6_gram78_left 0 0 1 7 (-158017747898744) false = box27686_6_gram79_left := by decide +kernel

private def box27686_6_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram78_left 0 0 1 7 (-158017747898744) true).map Grid.toRows)
private def box27686_6_gram79_right : Option (Grid 12) := box27686_6_gram79_rightRows.map Grid.ofRows
private theorem box27686_6_gram79_right_eq : splitChild? row27686Orientation.signs box27686_6_gram78_left 0 0 1 7 (-158017747898744) true = box27686_6_gram79_right := by decide +kernel

private def box27686_6_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram79_left.bind (run row27686Orientation.signs 7 0x9740957491745471974175417031))).map Grid.toRows)
private def box27686_6_gram80_run0 : Option (Grid 12) := box27686_6_gram80_run0Rows.map Grid.ofRows
private theorem box27686_6_gram80_run0_eq : (box27686_6_gram79_left.bind (run row27686Orientation.signs 7 0x9740957491745471974175417031)) = box27686_6_gram80_run0 := by decide +kernel

private theorem box27686_6_gram80_run : box27686_6_gram79_left.bind (run row27686Orientation.signs 7 0x9740957491745471974175417031) = box27686_6_gram80_run0 :=
  box27686_6_gram80_run0_eq

private def box27686_6_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram80_run0 0 0 1 10 (158017747898744) false).map Grid.toRows)
private def box27686_6_gram80_left : Option (Grid 12) := box27686_6_gram80_leftRows.map Grid.ofRows
private theorem box27686_6_gram80_left_eq : splitChild? row27686Orientation.signs box27686_6_gram80_run0 0 0 1 10 (158017747898744) false = box27686_6_gram80_left := by decide +kernel

private def box27686_6_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram80_run0 0 0 1 10 (158017747898744) true).map Grid.toRows)
private def box27686_6_gram80_right : Option (Grid 12) := box27686_6_gram80_rightRows.map Grid.ofRows
private theorem box27686_6_gram80_right_eq : splitChild? row27686Orientation.signs box27686_6_gram80_run0 0 0 1 10 (158017747898744) true = box27686_6_gram80_right := by decide +kernel

private def box27686_6_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram80_left.bind (run row27686Orientation.signs 4 0x4351a97454a1a471))).map Grid.toRows)
private def box27686_6_gram81_run0 : Option (Grid 12) := box27686_6_gram81_run0Rows.map Grid.ofRows
private theorem box27686_6_gram81_run0_eq : (box27686_6_gram80_left.bind (run row27686Orientation.signs 4 0x4351a97454a1a471)) = box27686_6_gram81_run0 := by decide +kernel

private theorem box27686_6_gram81_run : box27686_6_gram80_left.bind (run row27686Orientation.signs 4 0x4351a97454a1a471) = box27686_6_gram81_run0 :=
  box27686_6_gram81_run0_eq

private def box27686_6_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram81_run0 0 0 3 7 (-60601895148135) false).map Grid.toRows)
private def box27686_6_gram81_left : Option (Grid 12) := box27686_6_gram81_leftRows.map Grid.ofRows
private theorem box27686_6_gram81_left_eq : splitChild? row27686Orientation.signs box27686_6_gram81_run0 0 0 3 7 (-60601895148135) false = box27686_6_gram81_left := by decide +kernel

private def box27686_6_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram81_run0 0 0 3 7 (-60601895148135) true).map Grid.toRows)
private def box27686_6_gram81_right : Option (Grid 12) := box27686_6_gram81_rightRows.map Grid.ofRows
private theorem box27686_6_gram81_right_eq : splitChild? row27686Orientation.signs box27686_6_gram81_run0 0 0 3 7 (-60601895148135) true = box27686_6_gram81_right := by decide +kernel

private def box27686_6_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram81_left.bind (run row27686Orientation.signs 15 0x7341a041703171309173a073734197407130703140314371734143919173))).map Grid.toRows)
private def box27686_6_gram82_run0 : Option (Grid 12) := box27686_6_gram82_run0Rows.map Grid.ofRows
private theorem box27686_6_gram82_run0_eq : (box27686_6_gram81_left.bind (run row27686Orientation.signs 15 0x7341a041703171309173a073734197407130703140314371734143919173)) = box27686_6_gram82_run0 := by decide +kernel

private theorem box27686_6_gram82_run : box27686_6_gram81_left.bind (run row27686Orientation.signs 15 0x7341a041703171309173a073734197407130703140314371734143919173) = box27686_6_gram82_run0 :=
  box27686_6_gram82_run0_eq

private def box27686_6_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram82_run0 0 0 1 10 (134486167441727) false).map Grid.toRows)
private def box27686_6_gram82_left : Option (Grid 12) := box27686_6_gram82_leftRows.map Grid.ofRows
private theorem box27686_6_gram82_left_eq : splitChild? row27686Orientation.signs box27686_6_gram82_run0 0 0 1 10 (134486167441727) false = box27686_6_gram82_left := by decide +kernel

private def box27686_6_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram82_run0 0 0 1 10 (134486167441727) true).map Grid.toRows)
private def box27686_6_gram82_right : Option (Grid 12) := box27686_6_gram82_rightRows.map Grid.ofRows
private theorem box27686_6_gram82_right_eq : splitChild? row27686Orientation.signs box27686_6_gram82_run0 0 0 1 10 (134486167441727) true = box27686_6_gram82_right := by decide +kernel

private def box27686_6_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram82_left.bind (run row27686Orientation.signs 7 0x73a88793a34173419831a4707130))).map Grid.toRows)
private def box27686_6_gram83_run0 : Option (Grid 12) := box27686_6_gram83_run0Rows.map Grid.ofRows
private theorem box27686_6_gram83_run0_eq : (box27686_6_gram82_left.bind (run row27686Orientation.signs 7 0x73a88793a34173419831a4707130)) = box27686_6_gram83_run0 := by decide +kernel

private theorem box27686_6_gram83_run : box27686_6_gram82_left.bind (run row27686Orientation.signs 7 0x73a88793a34173419831a4707130) = box27686_6_gram83_run0 :=
  box27686_6_gram83_run0_eq

def box27686_6_gram83 : Tree 12 := .close 7 0x73a88793a34173419831a4707130
private theorem box27686_6_gram83_checked : box27686_6_gram83.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram82_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram83_run (by decide +kernel)

private def box27686_6_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram82_right.bind (run row27686Orientation.signs 13 0x73a88793734198709740713087a380a38091a351a041a4709140))).map Grid.toRows)
private def box27686_6_gram84_run0 : Option (Grid 12) := box27686_6_gram84_run0Rows.map Grid.ofRows
private theorem box27686_6_gram84_run0_eq : (box27686_6_gram82_right.bind (run row27686Orientation.signs 13 0x73a88793734198709740713087a380a38091a351a041a4709140)) = box27686_6_gram84_run0 := by decide +kernel

private theorem box27686_6_gram84_run : box27686_6_gram82_right.bind (run row27686Orientation.signs 13 0x73a88793734198709740713087a380a38091a351a041a4709140) = box27686_6_gram84_run0 :=
  box27686_6_gram84_run0_eq

def box27686_6_gram84 : Tree 12 := .close 13 0x73a88793734198709740713087a380a38091a351a041a4709140
private theorem box27686_6_gram84_checked : box27686_6_gram84.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram82_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram84_run (by decide +kernel)

def box27686_6_gram82 : Tree 12 := .split 15 0x7341a041703171309173a073734197407130703140314371734143919173 1 10 (134486167441727) box27686_6_gram83 box27686_6_gram84
private theorem box27686_6_gram82_checked : box27686_6_gram82.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram81_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram82_run box27686_6_gram82_left_eq box27686_6_gram82_right_eq box27686_6_gram83_checked box27686_6_gram84_checked

private def box27686_6_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram81_right.bind (run row27686Orientation.signs 8 0x70314031437071309073403143707031))).map Grid.toRows)
private def box27686_6_gram85_run0 : Option (Grid 12) := box27686_6_gram85_run0Rows.map Grid.ofRows
private theorem box27686_6_gram85_run0_eq : (box27686_6_gram81_right.bind (run row27686Orientation.signs 8 0x70314031437071309073403143707031)) = box27686_6_gram85_run0 := by decide +kernel

private theorem box27686_6_gram85_run : box27686_6_gram81_right.bind (run row27686Orientation.signs 8 0x70314031437071309073403143707031) = box27686_6_gram85_run0 :=
  box27686_6_gram85_run0_eq

private def box27686_6_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram85_run0 0 0 1 10 (134486167441727) false).map Grid.toRows)
private def box27686_6_gram85_left : Option (Grid 12) := box27686_6_gram85_leftRows.map Grid.ofRows
private theorem box27686_6_gram85_left_eq : splitChild? row27686Orientation.signs box27686_6_gram85_run0 0 0 1 10 (134486167441727) false = box27686_6_gram85_left := by decide +kernel

private def box27686_6_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram85_run0 0 0 1 10 (134486167441727) true).map Grid.toRows)
private def box27686_6_gram85_right : Option (Grid 12) := box27686_6_gram85_rightRows.map Grid.ofRows
private theorem box27686_6_gram85_right_eq : splitChild? row27686Orientation.signs box27686_6_gram85_run0 0 0 1 10 (134486167441727) true = box27686_6_gram85_right := by decide +kernel

private def box27686_6_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram85_left.bind (run row27686Orientation.signs 24 0x987080738793987080738793987080738793987080a3a041a47087a3a051a341a0415041437054a1a471403143709740))).map Grid.toRows)
private def box27686_6_gram86_run0 : Option (Grid 12) := box27686_6_gram86_run0Rows.map Grid.ofRows
private theorem box27686_6_gram86_run0_eq : (box27686_6_gram85_left.bind (run row27686Orientation.signs 24 0x987080738793987080738793987080738793987080a3a041a47087a3a051a341a0415041437054a1a471403143709740)) = box27686_6_gram86_run0 := by decide +kernel

private theorem box27686_6_gram86_run : box27686_6_gram85_left.bind (run row27686Orientation.signs 24 0x987080738793987080738793987080738793987080a3a041a47087a3a051a341a0415041437054a1a471403143709740) = box27686_6_gram86_run0 :=
  box27686_6_gram86_run0_eq

private def box27686_6_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram86_run0 0 0 1 7 (-181173292010407) false).map Grid.toRows)
private def box27686_6_gram86_left : Option (Grid 12) := box27686_6_gram86_leftRows.map Grid.ofRows
private theorem box27686_6_gram86_left_eq : splitChild? row27686Orientation.signs box27686_6_gram86_run0 0 0 1 7 (-181173292010407) false = box27686_6_gram86_left := by decide +kernel

private def box27686_6_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram86_run0 0 0 1 7 (-181173292010407) true).map Grid.toRows)
private def box27686_6_gram86_right : Option (Grid 12) := box27686_6_gram86_rightRows.map Grid.ofRows
private theorem box27686_6_gram86_right_eq : splitChild? row27686Orientation.signs box27686_6_gram86_run0 0 0 1 7 (-181173292010407) true = box27686_6_gram86_right := by decide +kernel

private def box27686_6_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram86_left.bind (run row27686Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27686_6_gram87_run0 : Option (Grid 12) := box27686_6_gram87_run0Rows.map Grid.ofRows
private theorem box27686_6_gram87_run0_eq : (box27686_6_gram86_left.bind (run row27686Orientation.signs 1 0x7210)) = box27686_6_gram87_run0 := by decide +kernel

private theorem box27686_6_gram87_run : box27686_6_gram86_left.bind (run row27686Orientation.signs 1 0x7210) = box27686_6_gram87_run0 :=
  box27686_6_gram87_run0_eq

def box27686_6_gram87 : Tree 12 := .close 1 0x7210
private theorem box27686_6_gram87_checked : box27686_6_gram87.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram86_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram87_run (by decide +kernel)

private def box27686_6_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram86_right.bind (run row27686Orientation.signs 18 0xa094a983a341a04198314031a490a97097409140a98391739073a471a371437173417031))).map Grid.toRows)
private def box27686_6_gram88_run0 : Option (Grid 12) := box27686_6_gram88_run0Rows.map Grid.ofRows
private theorem box27686_6_gram88_run0_eq : (box27686_6_gram86_right.bind (run row27686Orientation.signs 18 0xa094a983a341a04198314031a490a97097409140a98391739073a471a371437173417031)) = box27686_6_gram88_run0 := by decide +kernel

private theorem box27686_6_gram88_run : box27686_6_gram86_right.bind (run row27686Orientation.signs 18 0xa094a983a341a04198314031a490a97097409140a98391739073a471a371437173417031) = box27686_6_gram88_run0 :=
  box27686_6_gram88_run0_eq

def box27686_6_gram88 : Tree 12 := .close 18 0xa094a983a341a04198314031a490a97097409140a98391739073a471a371437173417031
private theorem box27686_6_gram88_checked : box27686_6_gram88.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram86_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram88_run (by decide +kernel)

def box27686_6_gram86 : Tree 12 := .split 24 0x987080738793987080738793987080738793987080a3a041a47087a3a051a341a0415041437054a1a471403143709740 1 7 (-181173292010407) box27686_6_gram87 box27686_6_gram88
private theorem box27686_6_gram86_checked : box27686_6_gram86.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram85_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram86_run box27686_6_gram86_left_eq box27686_6_gram86_right_eq box27686_6_gram87_checked box27686_6_gram88_checked

private def box27686_6_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram85_right.bind (run row27686Orientation.signs 26 0x73a8879373a88793987073a887938073987087a380a387938091a341a0419870a47087a380a39173a451a351a051a04150419740))).map Grid.toRows)
private def box27686_6_gram89_run0 : Option (Grid 12) := box27686_6_gram89_run0Rows.map Grid.ofRows
private theorem box27686_6_gram89_run0_eq : (box27686_6_gram85_right.bind (run row27686Orientation.signs 26 0x73a8879373a88793987073a887938073987087a380a387938091a341a0419870a47087a380a39173a451a351a051a04150419740)) = box27686_6_gram89_run0 := by decide +kernel

private theorem box27686_6_gram89_run : box27686_6_gram85_right.bind (run row27686Orientation.signs 26 0x73a8879373a88793987073a887938073987087a380a387938091a341a0419870a47087a380a39173a451a351a051a04150419740) = box27686_6_gram89_run0 :=
  box27686_6_gram89_run0_eq

def box27686_6_gram89 : Tree 12 := .close 26 0x73a8879373a88793987073a887938073987087a380a387938091a341a0419870a47087a380a39173a451a351a051a04150419740
private theorem box27686_6_gram89_checked : box27686_6_gram89.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram85_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram89_run (by decide +kernel)

def box27686_6_gram85 : Tree 12 := .split 8 0x70314031437071309073403143707031 1 10 (134486167441727) box27686_6_gram86 box27686_6_gram89
private theorem box27686_6_gram85_checked : box27686_6_gram85.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram81_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram85_run box27686_6_gram85_left_eq box27686_6_gram85_right_eq box27686_6_gram86_checked box27686_6_gram89_checked

def box27686_6_gram81 : Tree 12 := .split 4 0x4351a97454a1a471 3 7 (-60601895148135) box27686_6_gram82 box27686_6_gram85
private theorem box27686_6_gram81_checked : box27686_6_gram81.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram80_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram81_run box27686_6_gram81_left_eq box27686_6_gram81_right_eq box27686_6_gram82_checked box27686_6_gram85_checked

private def box27686_6_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram80_right.bind (run row27686Orientation.signs 11 0x9870974080a370317341a041437587a375a3a471a351))).map Grid.toRows)
private def box27686_6_gram90_run0 : Option (Grid 12) := box27686_6_gram90_run0Rows.map Grid.ofRows
private theorem box27686_6_gram90_run0_eq : (box27686_6_gram80_right.bind (run row27686Orientation.signs 11 0x9870974080a370317341a041437587a375a3a471a351)) = box27686_6_gram90_run0 := by decide +kernel

private theorem box27686_6_gram90_run : box27686_6_gram80_right.bind (run row27686Orientation.signs 11 0x9870974080a370317341a041437587a375a3a471a351) = box27686_6_gram90_run0 :=
  box27686_6_gram90_run0_eq

private def box27686_6_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram90_run0 0 0 1 7 (-181549328355761) false).map Grid.toRows)
private def box27686_6_gram90_left : Option (Grid 12) := box27686_6_gram90_leftRows.map Grid.ofRows
private theorem box27686_6_gram90_left_eq : splitChild? row27686Orientation.signs box27686_6_gram90_run0 0 0 1 7 (-181549328355761) false = box27686_6_gram90_left := by decide +kernel

private def box27686_6_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram90_run0 0 0 1 7 (-181549328355761) true).map Grid.toRows)
private def box27686_6_gram90_right : Option (Grid 12) := box27686_6_gram90_rightRows.map Grid.ofRows
private theorem box27686_6_gram90_right_eq : splitChild? row27686Orientation.signs box27686_6_gram90_run0 0 0 1 7 (-181549328355761) true = box27686_6_gram90_right := by decide +kernel

private def box27686_6_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram90_left.bind (run row27686Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27686_6_gram91_run0 : Option (Grid 12) := box27686_6_gram91_run0Rows.map Grid.ofRows
private theorem box27686_6_gram91_run0_eq : (box27686_6_gram90_left.bind (run row27686Orientation.signs 1 0x7210)) = box27686_6_gram91_run0 := by decide +kernel

private theorem box27686_6_gram91_run : box27686_6_gram90_left.bind (run row27686Orientation.signs 1 0x7210) = box27686_6_gram91_run0 :=
  box27686_6_gram91_run0_eq

def box27686_6_gram91 : Tree 12 := .close 1 0x7210
private theorem box27686_6_gram91_checked : box27686_6_gram91.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram90_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram91_run (by decide +kernel)

private def box27686_6_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram90_right.bind (run row27686Orientation.signs 19 0x85b995b885a787a375a387939873957385739870974073a8a38787a375a38793754173417031))).map Grid.toRows)
private def box27686_6_gram92_run0 : Option (Grid 12) := box27686_6_gram92_run0Rows.map Grid.ofRows
private theorem box27686_6_gram92_run0_eq : (box27686_6_gram90_right.bind (run row27686Orientation.signs 19 0x85b995b885a787a375a387939873957385739870974073a8a38787a375a38793754173417031)) = box27686_6_gram92_run0 := by decide +kernel

private theorem box27686_6_gram92_run : box27686_6_gram90_right.bind (run row27686Orientation.signs 19 0x85b995b885a787a375a387939873957385739870974073a8a38787a375a38793754173417031) = box27686_6_gram92_run0 :=
  box27686_6_gram92_run0_eq

def box27686_6_gram92 : Tree 12 := .close 19 0x85b995b885a787a375a387939873957385739870974073a8a38787a375a38793754173417031
private theorem box27686_6_gram92_checked : box27686_6_gram92.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram90_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram92_run (by decide +kernel)

def box27686_6_gram90 : Tree 12 := .split 11 0x9870974080a370317341a041437587a375a3a471a351 1 7 (-181549328355761) box27686_6_gram91 box27686_6_gram92
private theorem box27686_6_gram90_checked : box27686_6_gram90.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram80_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram90_run box27686_6_gram90_left_eq box27686_6_gram90_right_eq box27686_6_gram91_checked box27686_6_gram92_checked

def box27686_6_gram80 : Tree 12 := .split 7 0x9740957491745471974175417031 1 10 (158017747898744) box27686_6_gram81 box27686_6_gram90
private theorem box27686_6_gram80_checked : box27686_6_gram80.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram79_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram80_run box27686_6_gram80_left_eq box27686_6_gram80_right_eq box27686_6_gram81_checked box27686_6_gram90_checked

private theorem box27686_6_gram93_run : box27686_6_gram79_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram79_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram79_right

private def box27686_6_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram79_right 0 0 1 10 (158017747898744) false).map Grid.toRows)
private def box27686_6_gram93_left : Option (Grid 12) := box27686_6_gram93_leftRows.map Grid.ofRows
private theorem box27686_6_gram93_left_eq : splitChild? row27686Orientation.signs box27686_6_gram79_right 0 0 1 10 (158017747898744) false = box27686_6_gram93_left := by decide +kernel

private def box27686_6_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram79_right 0 0 1 10 (158017747898744) true).map Grid.toRows)
private def box27686_6_gram93_right : Option (Grid 12) := box27686_6_gram93_rightRows.map Grid.ofRows
private theorem box27686_6_gram93_right_eq : splitChild? row27686Orientation.signs box27686_6_gram79_right 0 0 1 10 (158017747898744) true = box27686_6_gram93_right := by decide +kernel

private def box27686_6_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram93_left.bind (run row27686Orientation.signs 15 0x41737341714343717341714343717341714343717341437575a154a1a471))).map Grid.toRows)
private def box27686_6_gram94_run0 : Option (Grid 12) := box27686_6_gram94_run0Rows.map Grid.ofRows
private theorem box27686_6_gram94_run0_eq : (box27686_6_gram93_left.bind (run row27686Orientation.signs 15 0x41737341714343717341714343717341714343717341437575a154a1a471)) = box27686_6_gram94_run0 := by decide +kernel

private theorem box27686_6_gram94_run : box27686_6_gram93_left.bind (run row27686Orientation.signs 15 0x41737341714343717341714343717341714343717341437575a154a1a471) = box27686_6_gram94_run0 :=
  box27686_6_gram94_run0_eq

def box27686_6_gram94 : Tree 12 := .close 15 0x41737341714343717341714343717341714343717341437575a154a1a471
private theorem box27686_6_gram94_checked : box27686_6_gram94.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram93_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram94_run (by decide +kernel)

private def box27686_6_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram93_right.bind (run row27686Orientation.signs 15 0x41734371734171434371734171434371714343717341437575a154a1a451))).map Grid.toRows)
private def box27686_6_gram95_run0 : Option (Grid 12) := box27686_6_gram95_run0Rows.map Grid.ofRows
private theorem box27686_6_gram95_run0_eq : (box27686_6_gram93_right.bind (run row27686Orientation.signs 15 0x41734371734171434371734171434371714343717341437575a154a1a451)) = box27686_6_gram95_run0 := by decide +kernel

private theorem box27686_6_gram95_run : box27686_6_gram93_right.bind (run row27686Orientation.signs 15 0x41734371734171434371734171434371714343717341437575a154a1a451) = box27686_6_gram95_run0 :=
  box27686_6_gram95_run0_eq

def box27686_6_gram95 : Tree 12 := .close 15 0x41734371734171434371734171434371714343717341437575a154a1a451
private theorem box27686_6_gram95_checked : box27686_6_gram95.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram93_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram95_run (by decide +kernel)

def box27686_6_gram93 : Tree 12 := .split 0 0x0 1 10 (158017747898744) box27686_6_gram94 box27686_6_gram95
private theorem box27686_6_gram93_checked : box27686_6_gram93.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram79_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram93_run box27686_6_gram93_left_eq box27686_6_gram93_right_eq box27686_6_gram94_checked box27686_6_gram95_checked

def box27686_6_gram79 : Tree 12 := .split 0 0x0 1 7 (-158017747898744) box27686_6_gram80 box27686_6_gram93
theorem box27686_6_gram79_checked : box27686_6_gram79.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram78_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram79_run box27686_6_gram79_left_eq box27686_6_gram79_right_eq box27686_6_gram80_checked box27686_6_gram93_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
