module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

/-! # Gram checks for row 27686 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_0_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram82_left.bind (run row27686Orientation.signs 2 0x97417541))).map Grid.toRows)
private def box27686_0_gram83_run0 : Option (Grid 12) := box27686_0_gram83_run0Rows.map Grid.ofRows
private theorem box27686_0_gram83_run0_eq : (box27686_0_gram82_left.bind (run row27686Orientation.signs 2 0x97417541)) = box27686_0_gram83_run0 := by decide +kernel

private theorem box27686_0_gram83_run : box27686_0_gram82_left.bind (run row27686Orientation.signs 2 0x97417541) = box27686_0_gram83_run0 :=
  box27686_0_gram83_run0_eq

private def box27686_0_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram83_run0 0 0 1 10 (156381920337462) false).map Grid.toRows)
private def box27686_0_gram83_left : Option (Grid 12) := box27686_0_gram83_leftRows.map Grid.ofRows
private theorem box27686_0_gram83_left_eq : splitChild? row27686Orientation.signs box27686_0_gram83_run0 0 0 1 10 (156381920337462) false = box27686_0_gram83_left := by decide +kernel

private def box27686_0_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram83_run0 0 0 1 10 (156381920337462) true).map Grid.toRows)
private def box27686_0_gram83_right : Option (Grid 12) := box27686_0_gram83_rightRows.map Grid.ofRows
private theorem box27686_0_gram83_right_eq : splitChild? row27686Orientation.signs box27686_0_gram83_run0 0 0 1 10 (156381920337462) true = box27686_0_gram83_right := by decide +kernel

private def box27686_0_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram83_left.bind (run row27686Orientation.signs 2 0xa974a471))).map Grid.toRows)
private def box27686_0_gram84_run0 : Option (Grid 12) := box27686_0_gram84_run0Rows.map Grid.ofRows
private theorem box27686_0_gram84_run0_eq : (box27686_0_gram83_left.bind (run row27686Orientation.signs 2 0xa974a471)) = box27686_0_gram84_run0 := by decide +kernel

private theorem box27686_0_gram84_run : box27686_0_gram83_left.bind (run row27686Orientation.signs 2 0xa974a471) = box27686_0_gram84_run0 :=
  box27686_0_gram84_run0_eq

private def box27686_0_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram84_run0 0 0 3 7 (-14848526844376) false).map Grid.toRows)
private def box27686_0_gram84_left : Option (Grid 12) := box27686_0_gram84_leftRows.map Grid.ofRows
private theorem box27686_0_gram84_left_eq : splitChild? row27686Orientation.signs box27686_0_gram84_run0 0 0 3 7 (-14848526844376) false = box27686_0_gram84_left := by decide +kernel

private def box27686_0_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram84_run0 0 0 3 7 (-14848526844376) true).map Grid.toRows)
private def box27686_0_gram84_right : Option (Grid 12) := box27686_0_gram84_rightRows.map Grid.ofRows
private theorem box27686_0_gram84_right_eq : splitChild? row27686Orientation.signs box27686_0_gram84_run0 0 0 3 7 (-14848526844376) true = box27686_0_gram84_right := by decide +kernel

private def box27686_0_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram84_left.bind (run row27686Orientation.signs 2 0x43707031))).map Grid.toRows)
private def box27686_0_gram85_run0 : Option (Grid 12) := box27686_0_gram85_run0Rows.map Grid.ofRows
private theorem box27686_0_gram85_run0_eq : (box27686_0_gram84_left.bind (run row27686Orientation.signs 2 0x43707031)) = box27686_0_gram85_run0 := by decide +kernel

private theorem box27686_0_gram85_run : box27686_0_gram84_left.bind (run row27686Orientation.signs 2 0x43707031) = box27686_0_gram85_run0 :=
  box27686_0_gram85_run0_eq

private def box27686_0_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram85_run0 0 0 1 7 (-180177260714722) false).map Grid.toRows)
private def box27686_0_gram85_left : Option (Grid 12) := box27686_0_gram85_leftRows.map Grid.ofRows
private theorem box27686_0_gram85_left_eq : splitChild? row27686Orientation.signs box27686_0_gram85_run0 0 0 1 7 (-180177260714722) false = box27686_0_gram85_left := by decide +kernel

private def box27686_0_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram85_run0 0 0 1 7 (-180177260714722) true).map Grid.toRows)
private def box27686_0_gram85_right : Option (Grid 12) := box27686_0_gram85_rightRows.map Grid.ofRows
private theorem box27686_0_gram85_right_eq : splitChild? row27686Orientation.signs box27686_0_gram85_run0 0 0 1 7 (-180177260714722) true = box27686_0_gram85_right := by decide +kernel

private def box27686_0_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram85_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_0_gram86_run0 : Option (Grid 12) := box27686_0_gram86_run0Rows.map Grid.ofRows
private theorem box27686_0_gram86_run0_eq : (box27686_0_gram85_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_0_gram86_run0 := by decide +kernel

private theorem box27686_0_gram86_run : box27686_0_gram85_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_0_gram86_run0 :=
  box27686_0_gram86_run0_eq

def box27686_0_gram86 : Tree 12 := .close 2 0x31203271
private theorem box27686_0_gram86_checked : box27686_0_gram86.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram85_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram86_run (by decide +kernel)

private def box27686_0_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram85_right.bind (run row27686Orientation.signs 16 0x9831a97091739073a0515041974090735471a0414031974075a1a47143717031))).map Grid.toRows)
private def box27686_0_gram87_run0 : Option (Grid 12) := box27686_0_gram87_run0Rows.map Grid.ofRows
private theorem box27686_0_gram87_run0_eq : (box27686_0_gram85_right.bind (run row27686Orientation.signs 16 0x9831a97091739073a0515041974090735471a0414031974075a1a47143717031)) = box27686_0_gram87_run0 := by decide +kernel

private theorem box27686_0_gram87_run : box27686_0_gram85_right.bind (run row27686Orientation.signs 16 0x9831a97091739073a0515041974090735471a0414031974075a1a47143717031) = box27686_0_gram87_run0 :=
  box27686_0_gram87_run0_eq

private def box27686_0_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram87_run0 0 0 1 10 (132586579960203) false).map Grid.toRows)
private def box27686_0_gram87_left : Option (Grid 12) := box27686_0_gram87_leftRows.map Grid.ofRows
private theorem box27686_0_gram87_left_eq : splitChild? row27686Orientation.signs box27686_0_gram87_run0 0 0 1 10 (132586579960203) false = box27686_0_gram87_left := by decide +kernel

private def box27686_0_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram87_run0 0 0 1 10 (132586579960203) true).map Grid.toRows)
private def box27686_0_gram87_right : Option (Grid 12) := box27686_0_gram87_rightRows.map Grid.ofRows
private theorem box27686_0_gram87_right_eq : splitChild? row27686Orientation.signs box27686_0_gram87_run0 0 0 1 10 (132586579960203) true = box27686_0_gram87_right := by decide +kernel

private def box27686_0_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram87_left.bind (run row27686Orientation.signs 9 0xa083a341a49080a9a097a983a471a051a341))).map Grid.toRows)
private def box27686_0_gram88_run0 : Option (Grid 12) := box27686_0_gram88_run0Rows.map Grid.ofRows
private theorem box27686_0_gram88_run0_eq : (box27686_0_gram87_left.bind (run row27686Orientation.signs 9 0xa083a341a49080a9a097a983a471a051a341)) = box27686_0_gram88_run0 := by decide +kernel

private theorem box27686_0_gram88_run : box27686_0_gram87_left.bind (run row27686Orientation.signs 9 0xa083a341a49080a9a097a983a471a051a341) = box27686_0_gram88_run0 :=
  box27686_0_gram88_run0_eq

def box27686_0_gram88 : Tree 12 := .close 9 0xa083a341a49080a9a097a983a471a051a341
private theorem box27686_0_gram88_checked : box27686_0_gram88.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram87_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram88_run (by decide +kernel)

private def box27686_0_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram87_right.bind (run row27686Orientation.signs 11 0x73a88793a37073a88793987087a380a3a351a051a041))).map Grid.toRows)
private def box27686_0_gram89_run0 : Option (Grid 12) := box27686_0_gram89_run0Rows.map Grid.ofRows
private theorem box27686_0_gram89_run0_eq : (box27686_0_gram87_right.bind (run row27686Orientation.signs 11 0x73a88793a37073a88793987087a380a3a351a051a041)) = box27686_0_gram89_run0 := by decide +kernel

private theorem box27686_0_gram89_run : box27686_0_gram87_right.bind (run row27686Orientation.signs 11 0x73a88793a37073a88793987087a380a3a351a051a041) = box27686_0_gram89_run0 :=
  box27686_0_gram89_run0_eq

def box27686_0_gram89 : Tree 12 := .close 11 0x73a88793a37073a88793987087a380a3a351a051a041
private theorem box27686_0_gram89_checked : box27686_0_gram89.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram87_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram89_run (by decide +kernel)

def box27686_0_gram87 : Tree 12 := .split 16 0x9831a97091739073a0515041974090735471a0414031974075a1a47143717031 1 10 (132586579960203) box27686_0_gram88 box27686_0_gram89
private theorem box27686_0_gram87_checked : box27686_0_gram87.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram85_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram87_run box27686_0_gram87_left_eq box27686_0_gram87_right_eq box27686_0_gram88_checked box27686_0_gram89_checked

def box27686_0_gram85 : Tree 12 := .split 2 0x43707031 1 7 (-180177260714722) box27686_0_gram86 box27686_0_gram87
private theorem box27686_0_gram85_checked : box27686_0_gram85.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram84_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram85_run box27686_0_gram85_left_eq box27686_0_gram85_right_eq box27686_0_gram86_checked box27686_0_gram87_checked

private def box27686_0_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram84_right.bind (run row27686Orientation.signs 12 0x9073507375a1a041a470a051703197407130507375a17031))).map Grid.toRows)
private def box27686_0_gram90_run0 : Option (Grid 12) := box27686_0_gram90_run0Rows.map Grid.ofRows
private theorem box27686_0_gram90_run0_eq : (box27686_0_gram84_right.bind (run row27686Orientation.signs 12 0x9073507375a1a041a470a051703197407130507375a17031)) = box27686_0_gram90_run0 := by decide +kernel

private theorem box27686_0_gram90_run : box27686_0_gram84_right.bind (run row27686Orientation.signs 12 0x9073507375a1a041a470a051703197407130507375a17031) = box27686_0_gram90_run0 :=
  box27686_0_gram90_run0_eq

private def box27686_0_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram90_run0 0 0 1 10 (132586579960203) false).map Grid.toRows)
private def box27686_0_gram90_left : Option (Grid 12) := box27686_0_gram90_leftRows.map Grid.ofRows
private theorem box27686_0_gram90_left_eq : splitChild? row27686Orientation.signs box27686_0_gram90_run0 0 0 1 10 (132586579960203) false = box27686_0_gram90_left := by decide +kernel

private def box27686_0_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram90_run0 0 0 1 10 (132586579960203) true).map Grid.toRows)
private def box27686_0_gram90_right : Option (Grid 12) := box27686_0_gram90_rightRows.map Grid.ofRows
private theorem box27686_0_gram90_right_eq : splitChild? row27686Orientation.signs box27686_0_gram90_run0 0 0 1 10 (132586579960203) true = box27686_0_gram90_right := by decide +kernel

private def box27686_0_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram90_left.bind (run row27686Orientation.signs 14 0xa097a094a983a341a490987087a380a3a983a041a470a370a051a341))).map Grid.toRows)
private def box27686_0_gram91_run0 : Option (Grid 12) := box27686_0_gram91_run0Rows.map Grid.ofRows
private theorem box27686_0_gram91_run0_eq : (box27686_0_gram90_left.bind (run row27686Orientation.signs 14 0xa097a094a983a341a490987087a380a3a983a041a470a370a051a341)) = box27686_0_gram91_run0 := by decide +kernel

private theorem box27686_0_gram91_run : box27686_0_gram90_left.bind (run row27686Orientation.signs 14 0xa097a094a983a341a490987087a380a3a983a041a470a370a051a341) = box27686_0_gram91_run0 :=
  box27686_0_gram91_run0_eq

def box27686_0_gram91 : Tree 12 := .close 14 0xa097a094a983a341a490987087a380a3a983a041a470a370a051a341
private theorem box27686_0_gram91_checked : box27686_0_gram91.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram90_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram91_run (by decide +kernel)

private def box27686_0_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram90_right.bind (run row27686Orientation.signs 13 0xa094a983a341a0419870a470a37087a380a3a451a351a051a041))).map Grid.toRows)
private def box27686_0_gram92_run0 : Option (Grid 12) := box27686_0_gram92_run0Rows.map Grid.ofRows
private theorem box27686_0_gram92_run0_eq : (box27686_0_gram90_right.bind (run row27686Orientation.signs 13 0xa094a983a341a0419870a470a37087a380a3a451a351a051a041)) = box27686_0_gram92_run0 := by decide +kernel

private theorem box27686_0_gram92_run : box27686_0_gram90_right.bind (run row27686Orientation.signs 13 0xa094a983a341a0419870a470a37087a380a3a451a351a051a041) = box27686_0_gram92_run0 :=
  box27686_0_gram92_run0_eq

def box27686_0_gram92 : Tree 12 := .close 13 0xa094a983a341a0419870a470a37087a380a3a451a351a051a041
private theorem box27686_0_gram92_checked : box27686_0_gram92.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram90_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram92_run (by decide +kernel)

def box27686_0_gram90 : Tree 12 := .split 12 0x9073507375a1a041a470a051703197407130507375a17031 1 10 (132586579960203) box27686_0_gram91 box27686_0_gram92
private theorem box27686_0_gram90_checked : box27686_0_gram90.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram84_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram90_run box27686_0_gram90_left_eq box27686_0_gram90_right_eq box27686_0_gram91_checked box27686_0_gram92_checked

def box27686_0_gram84 : Tree 12 := .split 2 0xa974a471 3 7 (-14848526844376) box27686_0_gram85 box27686_0_gram90
private theorem box27686_0_gram84_checked : box27686_0_gram84.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram83_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram84_run box27686_0_gram84_left_eq box27686_0_gram84_right_eq box27686_0_gram85_checked box27686_0_gram90_checked

private def box27686_0_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram83_right.bind (run row27686Orientation.signs 7 0x9870974087a37351704175a3a351))).map Grid.toRows)
private def box27686_0_gram93_run0 : Option (Grid 12) := box27686_0_gram93_run0Rows.map Grid.ofRows
private theorem box27686_0_gram93_run0_eq : (box27686_0_gram83_right.bind (run row27686Orientation.signs 7 0x9870974087a37351704175a3a351)) = box27686_0_gram93_run0 := by decide +kernel

private theorem box27686_0_gram93_run : box27686_0_gram83_right.bind (run row27686Orientation.signs 7 0x9870974087a37351704175a3a351) = box27686_0_gram93_run0 :=
  box27686_0_gram93_run0_eq

private def box27686_0_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram93_run0 0 0 1 10 (180177260714721) false).map Grid.toRows)
private def box27686_0_gram93_left : Option (Grid 12) := box27686_0_gram93_leftRows.map Grid.ofRows
private theorem box27686_0_gram93_left_eq : splitChild? row27686Orientation.signs box27686_0_gram93_run0 0 0 1 10 (180177260714721) false = box27686_0_gram93_left := by decide +kernel

private def box27686_0_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram93_run0 0 0 1 10 (180177260714721) true).map Grid.toRows)
private def box27686_0_gram93_right : Option (Grid 12) := box27686_0_gram93_rightRows.map Grid.ofRows
private theorem box27686_0_gram93_right_eq : splitChild? row27686Orientation.signs box27686_0_gram93_run0 0 0 1 10 (180177260714721) true = box27686_0_gram93_right := by decide +kernel

private def box27686_0_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram93_left.bind (run row27686Orientation.signs 1 0xa451))).map Grid.toRows)
private def box27686_0_gram94_run0 : Option (Grid 12) := box27686_0_gram94_run0Rows.map Grid.ofRows
private theorem box27686_0_gram94_run0_eq : (box27686_0_gram93_left.bind (run row27686Orientation.signs 1 0xa451)) = box27686_0_gram94_run0 := by decide +kernel

private theorem box27686_0_gram94_run : box27686_0_gram93_left.bind (run row27686Orientation.signs 1 0xa451) = box27686_0_gram94_run0 :=
  box27686_0_gram94_run0_eq

private def box27686_0_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram94_run0 0 0 1 7 (-180068876412031) false).map Grid.toRows)
private def box27686_0_gram94_left : Option (Grid 12) := box27686_0_gram94_leftRows.map Grid.ofRows
private theorem box27686_0_gram94_left_eq : splitChild? row27686Orientation.signs box27686_0_gram94_run0 0 0 1 7 (-180068876412031) false = box27686_0_gram94_left := by decide +kernel

private def box27686_0_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram94_run0 0 0 1 7 (-180068876412031) true).map Grid.toRows)
private def box27686_0_gram94_right : Option (Grid 12) := box27686_0_gram94_rightRows.map Grid.ofRows
private theorem box27686_0_gram94_right_eq : splitChild? row27686Orientation.signs box27686_0_gram94_run0 0 0 1 7 (-180068876412031) true = box27686_0_gram94_right := by decide +kernel

private def box27686_0_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram94_left.bind (run row27686Orientation.signs 4 0xa17571a4a4717531))).map Grid.toRows)
private def box27686_0_gram95_run0 : Option (Grid 12) := box27686_0_gram95_run0Rows.map Grid.ofRows
private theorem box27686_0_gram95_run0_eq : (box27686_0_gram94_left.bind (run row27686Orientation.signs 4 0xa17571a4a4717531)) = box27686_0_gram95_run0 := by decide +kernel

private theorem box27686_0_gram95_run : box27686_0_gram94_left.bind (run row27686Orientation.signs 4 0xa17571a4a4717531) = box27686_0_gram95_run0 :=
  box27686_0_gram95_run0_eq

def box27686_0_gram95 : Tree 12 := .close 4 0xa17571a4a4717531
private theorem box27686_0_gram95_checked : box27686_0_gram95.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram94_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram95_run (by decide +kernel)

private def box27686_0_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram94_right.bind (run row27686Orientation.signs 23 0x85a78793984084a787939840974084a78793907397408493735170414031437587a375a380a3a341a041a4715471))).map Grid.toRows)
private def box27686_0_gram96_run0 : Option (Grid 12) := box27686_0_gram96_run0Rows.map Grid.ofRows
private theorem box27686_0_gram96_run0_eq : (box27686_0_gram94_right.bind (run row27686Orientation.signs 23 0x85a78793984084a787939840974084a78793907397408493735170414031437587a375a380a3a341a041a4715471)) = box27686_0_gram96_run0 := by decide +kernel

private theorem box27686_0_gram96_run : box27686_0_gram94_right.bind (run row27686Orientation.signs 23 0x85a78793984084a787939840974084a78793907397408493735170414031437587a375a380a3a341a041a4715471) = box27686_0_gram96_run0 :=
  box27686_0_gram96_run0_eq

private def box27686_0_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram96_run0 0 0 3 7 (-17519829635979) false).map Grid.toRows)
private def box27686_0_gram96_left : Option (Grid 12) := box27686_0_gram96_leftRows.map Grid.ofRows
private theorem box27686_0_gram96_left_eq : splitChild? row27686Orientation.signs box27686_0_gram96_run0 0 0 3 7 (-17519829635979) false = box27686_0_gram96_left := by decide +kernel

private def box27686_0_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram96_run0 0 0 3 7 (-17519829635979) true).map Grid.toRows)
private def box27686_0_gram96_right : Option (Grid 12) := box27686_0_gram96_rightRows.map Grid.ofRows
private theorem box27686_0_gram96_right_eq : splitChild? row27686Orientation.signs box27686_0_gram96_run0 0 0 3 7 (-17519829635979) true = box27686_0_gram96_right := by decide +kernel

private def box27686_0_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram96_left.bind (run row27686Orientation.signs 13 0x53a885a7a387a37587a375a387938573753173a8a38787a38793))).map Grid.toRows)
private def box27686_0_gram97_run0 : Option (Grid 12) := box27686_0_gram97_run0Rows.map Grid.ofRows
private theorem box27686_0_gram97_run0_eq : (box27686_0_gram96_left.bind (run row27686Orientation.signs 13 0x53a885a7a387a37587a375a387938573753173a8a38787a38793)) = box27686_0_gram97_run0 := by decide +kernel

private theorem box27686_0_gram97_run : box27686_0_gram96_left.bind (run row27686Orientation.signs 13 0x53a885a7a387a37587a375a387938573753173a8a38787a38793) = box27686_0_gram97_run0 :=
  box27686_0_gram97_run0_eq

def box27686_0_gram97 : Tree 12 := .close 13 0x53a885a7a387a37587a375a387938573753173a8a38787a38793
private theorem box27686_0_gram97_checked : box27686_0_gram97.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram96_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram97_run (by decide +kernel)

private def box27686_0_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram96_right.bind (run row27686Orientation.signs 8 0xa38787a5a37575a38793857353717531))).map Grid.toRows)
private def box27686_0_gram98_run0 : Option (Grid 12) := box27686_0_gram98_run0Rows.map Grid.ofRows
private theorem box27686_0_gram98_run0_eq : (box27686_0_gram96_right.bind (run row27686Orientation.signs 8 0xa38787a5a37575a38793857353717531)) = box27686_0_gram98_run0 := by decide +kernel

private theorem box27686_0_gram98_run : box27686_0_gram96_right.bind (run row27686Orientation.signs 8 0xa38787a5a37575a38793857353717531) = box27686_0_gram98_run0 :=
  box27686_0_gram98_run0_eq

def box27686_0_gram98 : Tree 12 := .close 8 0xa38787a5a37575a38793857353717531
private theorem box27686_0_gram98_checked : box27686_0_gram98.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram96_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram98_run (by decide +kernel)

def box27686_0_gram96 : Tree 12 := .split 23 0x85a78793984084a787939840974084a78793907397408493735170414031437587a375a380a3a341a041a4715471 3 7 (-17519829635979) box27686_0_gram97 box27686_0_gram98
private theorem box27686_0_gram96_checked : box27686_0_gram96.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram94_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram96_run box27686_0_gram96_left_eq box27686_0_gram96_right_eq box27686_0_gram97_checked box27686_0_gram98_checked

def box27686_0_gram94 : Tree 12 := .split 1 0xa451 1 7 (-180068876412031) box27686_0_gram95 box27686_0_gram96
private theorem box27686_0_gram94_checked : box27686_0_gram94.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram93_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram94_run box27686_0_gram94_left_eq box27686_0_gram94_right_eq box27686_0_gram95_checked box27686_0_gram96_checked

private def box27686_0_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram93_right.bind (run row27686Orientation.signs 8 0x41a771a5a175715475a354a1a451a351))).map Grid.toRows)
private def box27686_0_gram99_run0 : Option (Grid 12) := box27686_0_gram99_run0Rows.map Grid.ofRows
private theorem box27686_0_gram99_run0_eq : (box27686_0_gram93_right.bind (run row27686Orientation.signs 8 0x41a771a5a175715475a354a1a451a351)) = box27686_0_gram99_run0 := by decide +kernel

private theorem box27686_0_gram99_run : box27686_0_gram93_right.bind (run row27686Orientation.signs 8 0x41a771a5a175715475a354a1a451a351) = box27686_0_gram99_run0 :=
  box27686_0_gram99_run0_eq

def box27686_0_gram99 : Tree 12 := .close 8 0x41a771a5a175715475a354a1a451a351
private theorem box27686_0_gram99_checked : box27686_0_gram99.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram93_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram99_run (by decide +kernel)

def box27686_0_gram93 : Tree 12 := .split 7 0x9870974087a37351704175a3a351 1 10 (180177260714721) box27686_0_gram94 box27686_0_gram99
private theorem box27686_0_gram93_checked : box27686_0_gram93.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram83_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram93_run box27686_0_gram93_left_eq box27686_0_gram93_right_eq box27686_0_gram94_checked box27686_0_gram99_checked

def box27686_0_gram83 : Tree 12 := .split 2 0x97417541 1 10 (156381920337462) box27686_0_gram84 box27686_0_gram93
theorem box27686_0_gram83_checked : box27686_0_gram83.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram82_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram83_run box27686_0_gram83_left_eq box27686_0_gram83_right_eq box27686_0_gram84_checked box27686_0_gram93_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
