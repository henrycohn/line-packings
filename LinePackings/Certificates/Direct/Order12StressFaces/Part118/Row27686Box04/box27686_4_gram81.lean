module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_4_gram81_run : box27686_4_gram80_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram80_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram80_left

private def box27686_4_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram80_left 0 0 1 10 (157471987160355) false).map Grid.toRows)
private def box27686_4_gram81_left : Option (Grid 12) := box27686_4_gram81_leftRows.map Grid.ofRows
private theorem box27686_4_gram81_left_eq : splitChild? row27686Orientation.signs box27686_4_gram80_left 0 0 1 10 (157471987160355) false = box27686_4_gram81_left := by decide +kernel

private def box27686_4_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram80_left 0 0 1 10 (157471987160355) true).map Grid.toRows)
private def box27686_4_gram81_right : Option (Grid 12) := box27686_4_gram81_rightRows.map Grid.ofRows
private theorem box27686_4_gram81_right_eq : splitChild? row27686Orientation.signs box27686_4_gram80_left 0 0 1 10 (157471987160355) true = box27686_4_gram81_right := by decide +kernel

private theorem box27686_4_gram82_run : box27686_4_gram81_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram81_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram81_left

private def box27686_4_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram81_left 0 0 1 7 (-157471987160356) false).map Grid.toRows)
private def box27686_4_gram82_left : Option (Grid 12) := box27686_4_gram82_leftRows.map Grid.ofRows
private theorem box27686_4_gram82_left_eq : splitChild? row27686Orientation.signs box27686_4_gram81_left 0 0 1 7 (-157471987160356) false = box27686_4_gram82_left := by decide +kernel

private def box27686_4_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram81_left 0 0 1 7 (-157471987160356) true).map Grid.toRows)
private def box27686_4_gram82_right : Option (Grid 12) := box27686_4_gram82_rightRows.map Grid.ofRows
private theorem box27686_4_gram82_right_eq : splitChild? row27686Orientation.signs box27686_4_gram81_left 0 0 1 7 (-157471987160356) true = box27686_4_gram82_right := by decide +kernel

private def box27686_4_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram82_left.bind (run row27686Orientation.signs 8 0x43519740a974917454a1a47197417031))).map Grid.toRows)
private def box27686_4_gram83_run0 : Option (Grid 12) := box27686_4_gram83_run0Rows.map Grid.ofRows
private theorem box27686_4_gram83_run0_eq : (box27686_4_gram82_left.bind (run row27686Orientation.signs 8 0x43519740a974917454a1a47197417031)) = box27686_4_gram83_run0 := by decide +kernel

private theorem box27686_4_gram83_run : box27686_4_gram82_left.bind (run row27686Orientation.signs 8 0x43519740a974917454a1a47197417031) = box27686_4_gram83_run0 :=
  box27686_4_gram83_run0_eq

private def box27686_4_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram83_run0 0 0 3 7 (-61565551112582) false).map Grid.toRows)
private def box27686_4_gram83_left : Option (Grid 12) := box27686_4_gram83_leftRows.map Grid.ofRows
private theorem box27686_4_gram83_left_eq : splitChild? row27686Orientation.signs box27686_4_gram83_run0 0 0 3 7 (-61565551112582) false = box27686_4_gram83_left := by decide +kernel

private def box27686_4_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram83_run0 0 0 3 7 (-61565551112582) true).map Grid.toRows)
private def box27686_4_gram83_right : Option (Grid 12) := box27686_4_gram83_rightRows.map Grid.ofRows
private theorem box27686_4_gram83_right_eq : splitChild? row27686Orientation.signs box27686_4_gram83_run0 0 0 3 7 (-61565551112582) true = box27686_4_gram83_right := by decide +kernel

private def box27686_4_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram83_left.bind (run row27686Orientation.signs 20 0x4371a0517341504170317130917354a173417031a47097407130703140317341a04143919173a073))).map Grid.toRows)
private def box27686_4_gram84_run0 : Option (Grid 12) := box27686_4_gram84_run0Rows.map Grid.ofRows
private theorem box27686_4_gram84_run0_eq : (box27686_4_gram83_left.bind (run row27686Orientation.signs 20 0x4371a0517341504170317130917354a173417031a47097407130703140317341a04143919173a073)) = box27686_4_gram84_run0 := by decide +kernel

private theorem box27686_4_gram84_run : box27686_4_gram83_left.bind (run row27686Orientation.signs 20 0x4371a0517341504170317130917354a173417031a47097407130703140317341a04143919173a073) = box27686_4_gram84_run0 :=
  box27686_4_gram84_run0_eq

private def box27686_4_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram84_run0 0 0 1 10 (133852244287610) false).map Grid.toRows)
private def box27686_4_gram84_left : Option (Grid 12) := box27686_4_gram84_leftRows.map Grid.ofRows
private theorem box27686_4_gram84_left_eq : splitChild? row27686Orientation.signs box27686_4_gram84_run0 0 0 1 10 (133852244287610) false = box27686_4_gram84_left := by decide +kernel

private def box27686_4_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram84_run0 0 0 1 10 (133852244287610) true).map Grid.toRows)
private def box27686_4_gram84_right : Option (Grid 12) := box27686_4_gram84_rightRows.map Grid.ofRows
private theorem box27686_4_gram84_right_eq : splitChild? row27686Orientation.signs box27686_4_gram84_run0 0 0 1 10 (133852244287610) true = box27686_4_gram84_right := by decide +kernel

private def box27686_4_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram84_left.bind (run row27686Orientation.signs 4 0x73a88793a3419831))).map Grid.toRows)
private def box27686_4_gram85_run0 : Option (Grid 12) := box27686_4_gram85_run0Rows.map Grid.ofRows
private theorem box27686_4_gram85_run0_eq : (box27686_4_gram84_left.bind (run row27686Orientation.signs 4 0x73a88793a3419831)) = box27686_4_gram85_run0 := by decide +kernel

private theorem box27686_4_gram85_run : box27686_4_gram84_left.bind (run row27686Orientation.signs 4 0x73a88793a3419831) = box27686_4_gram85_run0 :=
  box27686_4_gram85_run0_eq

def box27686_4_gram85 : Tree 12 := .close 4 0x73a88793a3419831
private theorem box27686_4_gram85_checked : box27686_4_gram85.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram84_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram85_run (by decide +kernel)

private def box27686_4_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram84_right.bind (run row27686Orientation.signs 22 0x41734371713073a887937341703198709740713087a380a38091a3517341a041983170314031a47091407130))).map Grid.toRows)
private def box27686_4_gram86_run0 : Option (Grid 12) := box27686_4_gram86_run0Rows.map Grid.ofRows
private theorem box27686_4_gram86_run0_eq : (box27686_4_gram84_right.bind (run row27686Orientation.signs 22 0x41734371713073a887937341703198709740713087a380a38091a3517341a041983170314031a47091407130)) = box27686_4_gram86_run0 := by decide +kernel

private theorem box27686_4_gram86_run : box27686_4_gram84_right.bind (run row27686Orientation.signs 22 0x41734371713073a887937341703198709740713087a380a38091a3517341a041983170314031a47091407130) = box27686_4_gram86_run0 :=
  box27686_4_gram86_run0_eq

def box27686_4_gram86 : Tree 12 := .close 22 0x41734371713073a887937341703198709740713087a380a38091a3517341a041983170314031a47091407130
private theorem box27686_4_gram86_checked : box27686_4_gram86.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram84_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram86_run (by decide +kernel)

def box27686_4_gram84 : Tree 12 := .split 20 0x4371a0517341504170317130917354a173417031a47097407130703140317341a04143919173a073 1 10 (133852244287610) box27686_4_gram85 box27686_4_gram86
private theorem box27686_4_gram84_checked : box27686_4_gram84.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram83_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram84_run box27686_4_gram84_left_eq box27686_4_gram84_right_eq box27686_4_gram85_checked box27686_4_gram86_checked

private def box27686_4_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram83_right.bind (run row27686Orientation.signs 8 0x40314370917390734031437097407031))).map Grid.toRows)
private def box27686_4_gram87_run0 : Option (Grid 12) := box27686_4_gram87_run0Rows.map Grid.ofRows
private theorem box27686_4_gram87_run0_eq : (box27686_4_gram83_right.bind (run row27686Orientation.signs 8 0x40314370917390734031437097407031)) = box27686_4_gram87_run0 := by decide +kernel

private theorem box27686_4_gram87_run : box27686_4_gram83_right.bind (run row27686Orientation.signs 8 0x40314370917390734031437097407031) = box27686_4_gram87_run0 :=
  box27686_4_gram87_run0_eq

private def box27686_4_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram87_run0 0 0 1 10 (133852244287610) false).map Grid.toRows)
private def box27686_4_gram87_left : Option (Grid 12) := box27686_4_gram87_leftRows.map Grid.ofRows
private theorem box27686_4_gram87_left_eq : splitChild? row27686Orientation.signs box27686_4_gram87_run0 0 0 1 10 (133852244287610) false = box27686_4_gram87_left := by decide +kernel

private def box27686_4_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram87_run0 0 0 1 10 (133852244287610) true).map Grid.toRows)
private def box27686_4_gram87_right : Option (Grid 12) := box27686_4_gram87_rightRows.map Grid.ofRows
private theorem box27686_4_gram87_right_eq : splitChild? row27686Orientation.signs box27686_4_gram87_run0 0 0 1 10 (133852244287610) true = box27686_4_gram87_right := by decide +kernel

private def box27686_4_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram87_left.bind (run row27686Orientation.signs 32 0x73a88793a341a490987087a380a3a983a341a490a983a341a490987087a380a3a9838073a341a4908793a983987080a3a041a970a47087a3a051a341a0415041437054a18091a471403143709740))).map Grid.toRows)
private def box27686_4_gram88_run0 : Option (Grid 12) := box27686_4_gram88_run0Rows.map Grid.ofRows
private theorem box27686_4_gram88_run0_eq : (box27686_4_gram87_left.bind (run row27686Orientation.signs 32 0x73a88793a341a490987087a380a3a983a341a490a983a341a490987087a380a3a9838073a341a4908793a983987080a3a041a970a47087a3a051a341a0415041437054a18091a471403143709740)) = box27686_4_gram88_run0 := by decide +kernel

private def box27686_4_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram88_run0.bind (run row27686Orientation.signs 7 0x73a88793a341a490987087a380a3))).map Grid.toRows)
private def box27686_4_gram88_run32 : Option (Grid 12) := box27686_4_gram88_run32Rows.map Grid.ofRows
private theorem box27686_4_gram88_run32_eq : (box27686_4_gram88_run0.bind (run row27686Orientation.signs 7 0x73a88793a341a490987087a380a3)) = box27686_4_gram88_run32 := by decide +kernel

private theorem box27686_4_gram88_run : box27686_4_gram87_left.bind (run row27686Orientation.signs 39 0x73a88793a341a490987087a380a3a983a341a490a983a341a490987087a380a3a9838073a341a4908793a983987080a3a041a970a47087a3a051a341a0415041437054a18091a471403143709740) = box27686_4_gram88_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x73a88793a341a490987087a380a3a983a341a490a983a341a490987087a380a3a9838073a341a4908793a983987080a3a041a970a47087a3a051a341a0415041437054a18091a471403143709740 box27686_4_gram88_run0_eq (box27686_4_gram88_run32_eq)

def box27686_4_gram88 : Tree 12 := .close 39 0x73a88793a341a490987087a380a3a983a341a490a983a341a490987087a380a3a9838073a341a4908793a983987080a3a041a970a47087a3a051a341a0415041437054a18091a471403143709740
private theorem box27686_4_gram88_checked : box27686_4_gram88.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram87_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram88_run (by decide +kernel)

private def box27686_4_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram87_right.bind (run row27686Orientation.signs 26 0x73a8879373a88793987073a880a38793a0419870a47080a780a38793a051a04150419870a47087a380a354a1a351a051a0415041))).map Grid.toRows)
private def box27686_4_gram89_run0 : Option (Grid 12) := box27686_4_gram89_run0Rows.map Grid.ofRows
private theorem box27686_4_gram89_run0_eq : (box27686_4_gram87_right.bind (run row27686Orientation.signs 26 0x73a8879373a88793987073a880a38793a0419870a47080a780a38793a051a04150419870a47087a380a354a1a351a051a0415041)) = box27686_4_gram89_run0 := by decide +kernel

private theorem box27686_4_gram89_run : box27686_4_gram87_right.bind (run row27686Orientation.signs 26 0x73a8879373a88793987073a880a38793a0419870a47080a780a38793a051a04150419870a47087a380a354a1a351a051a0415041) = box27686_4_gram89_run0 :=
  box27686_4_gram89_run0_eq

def box27686_4_gram89 : Tree 12 := .close 26 0x73a8879373a88793987073a880a38793a0419870a47080a780a38793a051a04150419870a47087a380a354a1a351a051a0415041
private theorem box27686_4_gram89_checked : box27686_4_gram89.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram87_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram89_run (by decide +kernel)

def box27686_4_gram87 : Tree 12 := .split 8 0x40314370917390734031437097407031 1 10 (133852244287610) box27686_4_gram88 box27686_4_gram89
private theorem box27686_4_gram87_checked : box27686_4_gram87.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram83_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram87_run box27686_4_gram87_left_eq box27686_4_gram87_right_eq box27686_4_gram88_checked box27686_4_gram89_checked

def box27686_4_gram83 : Tree 12 := .split 8 0x43519740a974917454a1a47197417031 3 7 (-61565551112582) box27686_4_gram84 box27686_4_gram87
private theorem box27686_4_gram83_checked : box27686_4_gram83.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram82_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram83_run box27686_4_gram83_left_eq box27686_4_gram83_right_eq box27686_4_gram84_checked box27686_4_gram87_checked

private def box27686_4_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram82_right.bind (run row27686Orientation.signs 9 0x41734371714343717341437575a154a1a471))).map Grid.toRows)
private def box27686_4_gram90_run0 : Option (Grid 12) := box27686_4_gram90_run0Rows.map Grid.ofRows
private theorem box27686_4_gram90_run0_eq : (box27686_4_gram82_right.bind (run row27686Orientation.signs 9 0x41734371714343717341437575a154a1a471)) = box27686_4_gram90_run0 := by decide +kernel

private theorem box27686_4_gram90_run : box27686_4_gram82_right.bind (run row27686Orientation.signs 9 0x41734371714343717341437575a154a1a471) = box27686_4_gram90_run0 :=
  box27686_4_gram90_run0_eq

def box27686_4_gram90 : Tree 12 := .close 9 0x41734371714343717341437575a154a1a471
private theorem box27686_4_gram90_checked : box27686_4_gram90.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram82_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram90_run (by decide +kernel)

def box27686_4_gram82 : Tree 12 := .split 0 0x0 1 7 (-157471987160356) box27686_4_gram83 box27686_4_gram90
private theorem box27686_4_gram82_checked : box27686_4_gram82.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram81_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram82_run box27686_4_gram82_left_eq box27686_4_gram82_right_eq box27686_4_gram83_checked box27686_4_gram90_checked

private def box27686_4_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram81_right.bind (run row27686Orientation.signs 6 0xa031437575a354a1a451a351))).map Grid.toRows)
private def box27686_4_gram91_run0 : Option (Grid 12) := box27686_4_gram91_run0Rows.map Grid.ofRows
private theorem box27686_4_gram91_run0_eq : (box27686_4_gram81_right.bind (run row27686Orientation.signs 6 0xa031437575a354a1a451a351)) = box27686_4_gram91_run0 := by decide +kernel

private theorem box27686_4_gram91_run : box27686_4_gram81_right.bind (run row27686Orientation.signs 6 0xa031437575a354a1a451a351) = box27686_4_gram91_run0 :=
  box27686_4_gram91_run0_eq

private def box27686_4_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram91_run0 0 0 1 7 (-157471987160356) false).map Grid.toRows)
private def box27686_4_gram91_left : Option (Grid 12) := box27686_4_gram91_leftRows.map Grid.ofRows
private theorem box27686_4_gram91_left_eq : splitChild? row27686Orientation.signs box27686_4_gram91_run0 0 0 1 7 (-157471987160356) false = box27686_4_gram91_left := by decide +kernel

private def box27686_4_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram91_run0 0 0 1 7 (-157471987160356) true).map Grid.toRows)
private def box27686_4_gram91_right : Option (Grid 12) := box27686_4_gram91_rightRows.map Grid.ofRows
private theorem box27686_4_gram91_right_eq : splitChild? row27686Orientation.signs box27686_4_gram91_run0 0 0 1 7 (-157471987160356) true = box27686_4_gram91_right := by decide +kernel

private def box27686_4_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram91_left.bind (run row27686Orientation.signs 32 0xb1a8ba98b198b19491749783a9739873974073a8a38787a387939073703140319870974073a8437575a3879370314031974073a8437575a3879370314031974073a8437575a3879370314031974073a8437575a3879370314031974073a8879373a8437575a387937031974073a88793703140319870a9409740437587a375a380a3a9417341703140314375a07475a3a073a4715471754173417031))).map Grid.toRows)
private def box27686_4_gram92_run0 : Option (Grid 12) := box27686_4_gram92_run0Rows.map Grid.ofRows
private theorem box27686_4_gram92_run0_eq : (box27686_4_gram91_left.bind (run row27686Orientation.signs 32 0xb1a8ba98b198b19491749783a9739873974073a8a38787a387939073703140319870974073a8437575a3879370314031974073a8437575a3879370314031974073a8437575a3879370314031974073a8437575a3879370314031974073a8879373a8437575a387937031974073a88793703140319870a9409740437587a375a380a3a9417341703140314375a07475a3a073a4715471754173417031)) = box27686_4_gram92_run0 := by decide +kernel

private def box27686_4_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram92_run0.bind (run row27686Orientation.signs 32 0xb1a8ba98b198b19491749783a9739873974073a8a38787a387939073703140319870974073a8437575a3879370314031974073a8437575a3879370314031974073a8437575a3879370314031974073a8437575a38793703140319740))).map Grid.toRows)
private def box27686_4_gram92_run32 : Option (Grid 12) := box27686_4_gram92_run32Rows.map Grid.ofRows
private theorem box27686_4_gram92_run32_eq : (box27686_4_gram92_run0.bind (run row27686Orientation.signs 32 0xb1a8ba98b198b19491749783a9739873974073a8a38787a387939073703140319870974073a8437575a3879370314031974073a8437575a3879370314031974073a8437575a3879370314031974073a8437575a38793703140319740)) = box27686_4_gram92_run32 := by decide +kernel

private def box27686_4_gram92_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram92_run32.bind (run row27686Orientation.signs 14 0xb1a8ba98b198b19491749783a9739873974073a8a38787a387939073))).map Grid.toRows)
private def box27686_4_gram92_run64 : Option (Grid 12) := box27686_4_gram92_run64Rows.map Grid.ofRows
private theorem box27686_4_gram92_run64_eq : (box27686_4_gram92_run32.bind (run row27686Orientation.signs 14 0xb1a8ba98b198b19491749783a9739873974073a8a38787a387939073)) = box27686_4_gram92_run64 := by decide +kernel

private theorem box27686_4_gram92_run : box27686_4_gram91_left.bind (run row27686Orientation.signs 78 0xb1a8ba98b198b19491749783a9739873974073a8a38787a387939073703140319870974073a8437575a3879370314031974073a8437575a3879370314031974073a8437575a3879370314031974073a8437575a3879370314031974073a8879373a8437575a387937031974073a88793703140319870a9409740437587a375a380a3a9417341703140314375a07475a3a073a4715471754173417031) = box27686_4_gram92_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0xb1a8ba98b198b19491749783a9739873974073a8a38787a387939073703140319870974073a8437575a3879370314031974073a8437575a3879370314031974073a8437575a3879370314031974073a8437575a3879370314031974073a8879373a8437575a387937031974073a88793703140319870a9409740437587a375a380a3a9417341703140314375a07475a3a073a4715471754173417031 box27686_4_gram92_run0_eq (run_from_eq row27686Orientation.signs 32 14 0xb1a8ba98b198b19491749783a9739873974073a8a38787a387939073703140319870974073a8437575a3879370314031974073a8437575a3879370314031974073a8437575a3879370314031974073a8437575a38793703140319740 box27686_4_gram92_run32_eq (box27686_4_gram92_run64_eq))

def box27686_4_gram92 : Tree 12 := .close 78 0xb1a8ba98b198b19491749783a9739873974073a8a38787a387939073703140319870974073a8437575a3879370314031974073a8437575a3879370314031974073a8437575a3879370314031974073a8437575a3879370314031974073a8879373a8437575a387937031974073a88793703140319870a9409740437587a375a380a3a9417341703140314375a07475a3a073a4715471754173417031
private theorem box27686_4_gram92_checked : box27686_4_gram92.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram91_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram92_run (by decide +kernel)

private def box27686_4_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram91_right.bind (run row27686Orientation.signs 5 0x41734371714343717341))).map Grid.toRows)
private def box27686_4_gram93_run0 : Option (Grid 12) := box27686_4_gram93_run0Rows.map Grid.ofRows
private theorem box27686_4_gram93_run0_eq : (box27686_4_gram91_right.bind (run row27686Orientation.signs 5 0x41734371714343717341)) = box27686_4_gram93_run0 := by decide +kernel

private theorem box27686_4_gram93_run : box27686_4_gram91_right.bind (run row27686Orientation.signs 5 0x41734371714343717341) = box27686_4_gram93_run0 :=
  box27686_4_gram93_run0_eq

def box27686_4_gram93 : Tree 12 := .close 5 0x41734371714343717341
private theorem box27686_4_gram93_checked : box27686_4_gram93.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram91_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram93_run (by decide +kernel)

def box27686_4_gram91 : Tree 12 := .split 6 0xa031437575a354a1a451a351 1 7 (-157471987160356) box27686_4_gram92 box27686_4_gram93
private theorem box27686_4_gram91_checked : box27686_4_gram91.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram81_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram91_run box27686_4_gram91_left_eq box27686_4_gram91_right_eq box27686_4_gram92_checked box27686_4_gram93_checked

def box27686_4_gram81 : Tree 12 := .split 0 0x0 1 10 (157471987160355) box27686_4_gram82 box27686_4_gram91
theorem box27686_4_gram81_checked : box27686_4_gram81.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram80_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram81_run box27686_4_gram81_left_eq box27686_4_gram81_right_eq box27686_4_gram82_checked box27686_4_gram91_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
