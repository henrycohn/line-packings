module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram100_left.bind (run row27686Orientation.signs 2 0x75a3a073))).map Grid.toRows)
private def box27686_17_gram101_run0 : Option (Grid 12) := box27686_17_gram101_run0Rows.map Grid.ofRows
private theorem box27686_17_gram101_run0_eq : (box27686_17_gram100_left.bind (run row27686Orientation.signs 2 0x75a3a073)) = box27686_17_gram101_run0 := by decide +kernel

private theorem box27686_17_gram101_run : box27686_17_gram100_left.bind (run row27686Orientation.signs 2 0x75a3a073) = box27686_17_gram101_run0 :=
  box27686_17_gram101_run0_eq

private def box27686_17_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram101_run0 0 0 1 7 (-161028099272604) false).map Grid.toRows)
private def box27686_17_gram101_left : Option (Grid 12) := box27686_17_gram101_leftRows.map Grid.ofRows
private theorem box27686_17_gram101_left_eq : splitChild? row27686Orientation.signs box27686_17_gram101_run0 0 0 1 7 (-161028099272604) false = box27686_17_gram101_left := by decide +kernel

private def box27686_17_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram101_run0 0 0 1 7 (-161028099272604) true).map Grid.toRows)
private def box27686_17_gram101_right : Option (Grid 12) := box27686_17_gram101_rightRows.map Grid.ofRows
private theorem box27686_17_gram101_right_eq : splitChild? row27686Orientation.signs box27686_17_gram101_run0 0 0 1 7 (-161028099272604) true = box27686_17_gram101_right := by decide +kernel

private def box27686_17_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram101_left.bind (run row27686Orientation.signs 8 0x4391a970a9749174a0419740a4717041))).map Grid.toRows)
private def box27686_17_gram102_run0 : Option (Grid 12) := box27686_17_gram102_run0Rows.map Grid.ofRows
private theorem box27686_17_gram102_run0_eq : (box27686_17_gram101_left.bind (run row27686Orientation.signs 8 0x4391a970a9749174a0419740a4717041)) = box27686_17_gram102_run0 := by decide +kernel

private theorem box27686_17_gram102_run : box27686_17_gram101_left.bind (run row27686Orientation.signs 8 0x4391a970a9749174a0419740a4717041) = box27686_17_gram102_run0 :=
  box27686_17_gram102_run0_eq

private def box27686_17_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram102_run0 0 0 1 10 (161028099272603) false).map Grid.toRows)
private def box27686_17_gram102_left : Option (Grid 12) := box27686_17_gram102_leftRows.map Grid.ofRows
private theorem box27686_17_gram102_left_eq : splitChild? row27686Orientation.signs box27686_17_gram102_run0 0 0 1 10 (161028099272603) false = box27686_17_gram102_left := by decide +kernel

private def box27686_17_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram102_run0 0 0 1 10 (161028099272603) true).map Grid.toRows)
private def box27686_17_gram102_right : Option (Grid 12) := box27686_17_gram102_rightRows.map Grid.ofRows
private theorem box27686_17_gram102_right_eq : splitChild? row27686Orientation.signs box27686_17_gram102_run0 0 0 1 10 (161028099272603) true = box27686_17_gram102_right := by decide +kernel

private def box27686_17_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram102_left.bind (run row27686Orientation.signs 2 0xa041a471))).map Grid.toRows)
private def box27686_17_gram103_run0 : Option (Grid 12) := box27686_17_gram103_run0Rows.map Grid.ofRows
private theorem box27686_17_gram103_run0_eq : (box27686_17_gram102_left.bind (run row27686Orientation.signs 2 0xa041a471)) = box27686_17_gram103_run0 := by decide +kernel

private theorem box27686_17_gram103_run : box27686_17_gram102_left.bind (run row27686Orientation.signs 2 0xa041a471) = box27686_17_gram103_run0 :=
  box27686_17_gram103_run0_eq

private def box27686_17_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram103_run0 0 0 3 7 (-55197468148198) false).map Grid.toRows)
private def box27686_17_gram103_left : Option (Grid 12) := box27686_17_gram103_leftRows.map Grid.ofRows
private theorem box27686_17_gram103_left_eq : splitChild? row27686Orientation.signs box27686_17_gram103_run0 0 0 3 7 (-55197468148198) false = box27686_17_gram103_left := by decide +kernel

private def box27686_17_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram103_run0 0 0 3 7 (-55197468148198) true).map Grid.toRows)
private def box27686_17_gram103_right : Option (Grid 12) := box27686_17_gram103_rightRows.map Grid.ofRows
private theorem box27686_17_gram103_right_eq : splitChild? row27686Orientation.signs box27686_17_gram103_run0 0 0 3 7 (-55197468148198) true = box27686_17_gram103_right := by decide +kernel

private def box27686_17_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram103_left.bind (run row27686Orientation.signs 31 0x73a88793734198709740713087a380a3907380917341a04170314031a470a37071309173a07343717341a04170314031a470437097407130a07370317130))).map Grid.toRows)
private def box27686_17_gram104_run0 : Option (Grid 12) := box27686_17_gram104_run0Rows.map Grid.ofRows
private theorem box27686_17_gram104_run0_eq : (box27686_17_gram103_left.bind (run row27686Orientation.signs 31 0x73a88793734198709740713087a380a3907380917341a04170314031a470a37071309173a07343717341a04170314031a470437097407130a07370317130)) = box27686_17_gram104_run0 := by decide +kernel

private theorem box27686_17_gram104_run : box27686_17_gram103_left.bind (run row27686Orientation.signs 31 0x73a88793734198709740713087a380a3907380917341a04170314031a470a37071309173a07343717341a04170314031a470437097407130a07370317130) = box27686_17_gram104_run0 :=
  box27686_17_gram104_run0_eq

def box27686_17_gram104 : Tree 12 := .close 31 0x73a88793734198709740713087a380a3907380917341a04170314031a470a37071309173a07343717341a04170314031a470437097407130a07370317130
private theorem box27686_17_gram104_checked : box27686_17_gram104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram103_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram104_run (by decide +kernel)

private def box27686_17_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram103_right.bind (run row27686Orientation.signs 16 0x70319740713090738091a4717031403197404371713091737031403143707130))).map Grid.toRows)
private def box27686_17_gram105_run0 : Option (Grid 12) := box27686_17_gram105_run0Rows.map Grid.ofRows
private theorem box27686_17_gram105_run0_eq : (box27686_17_gram103_right.bind (run row27686Orientation.signs 16 0x70319740713090738091a4717031403197404371713091737031403143707130)) = box27686_17_gram105_run0 := by decide +kernel

private theorem box27686_17_gram105_run : box27686_17_gram103_right.bind (run row27686Orientation.signs 16 0x70319740713090738091a4717031403197404371713091737031403143707130) = box27686_17_gram105_run0 :=
  box27686_17_gram105_run0_eq

private def box27686_17_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram105_run0 0 0 1 10 (137985745758451) false).map Grid.toRows)
private def box27686_17_gram105_left : Option (Grid 12) := box27686_17_gram105_leftRows.map Grid.ofRows
private theorem box27686_17_gram105_left_eq : splitChild? row27686Orientation.signs box27686_17_gram105_run0 0 0 1 10 (137985745758451) false = box27686_17_gram105_left := by decide +kernel

private def box27686_17_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram105_run0 0 0 1 10 (137985745758451) true).map Grid.toRows)
private def box27686_17_gram105_right : Option (Grid 12) := box27686_17_gram105_rightRows.map Grid.ofRows
private theorem box27686_17_gram105_right_eq : splitChild? row27686Orientation.signs box27686_17_gram105_run0 0 0 1 10 (137985745758451) true = box27686_17_gram105_right := by decide +kernel

private def box27686_17_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram105_left.bind (run row27686Orientation.signs 15 0x73a88793987073a880a78793987087a380a3a051a341a041504154a1a471))).map Grid.toRows)
private def box27686_17_gram106_run0 : Option (Grid 12) := box27686_17_gram106_run0Rows.map Grid.ofRows
private theorem box27686_17_gram106_run0_eq : (box27686_17_gram105_left.bind (run row27686Orientation.signs 15 0x73a88793987073a880a78793987087a380a3a051a341a041504154a1a471)) = box27686_17_gram106_run0 := by decide +kernel

private theorem box27686_17_gram106_run : box27686_17_gram105_left.bind (run row27686Orientation.signs 15 0x73a88793987073a880a78793987087a380a3a051a341a041504154a1a471) = box27686_17_gram106_run0 :=
  box27686_17_gram106_run0_eq

def box27686_17_gram106 : Tree 12 := .close 15 0x73a88793987073a880a78793987087a380a3a051a341a041504154a1a471
private theorem box27686_17_gram106_checked : box27686_17_gram106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram105_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram106_run (by decide +kernel)

private def box27686_17_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram105_right.bind (run row27686Orientation.signs 32 0x73a88793974073a88793703140319740713073a887934371703140319740713073a887939073437170319740713073a887934031974073a887939073437173a88793987087a380a3a341a041))).map Grid.toRows)
private def box27686_17_gram107_run0 : Option (Grid 12) := box27686_17_gram107_run0Rows.map Grid.ofRows
private theorem box27686_17_gram107_run0_eq : (box27686_17_gram105_right.bind (run row27686Orientation.signs 32 0x73a88793974073a88793703140319740713073a887934371703140319740713073a887939073437170319740713073a887934031974073a887939073437173a88793987087a380a3a341a041)) = box27686_17_gram107_run0 := by decide +kernel

private def box27686_17_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram107_run0.bind (run row27686Orientation.signs 6 0x73a88793974073a887937031))).map Grid.toRows)
private def box27686_17_gram107_run32 : Option (Grid 12) := box27686_17_gram107_run32Rows.map Grid.ofRows
private theorem box27686_17_gram107_run32_eq : (box27686_17_gram107_run0.bind (run row27686Orientation.signs 6 0x73a88793974073a887937031)) = box27686_17_gram107_run32 := by decide +kernel

private theorem box27686_17_gram107_run : box27686_17_gram105_right.bind (run row27686Orientation.signs 38 0x73a88793974073a88793703140319740713073a887934371703140319740713073a887939073437170319740713073a887934031974073a887939073437173a88793987087a380a3a341a041) = box27686_17_gram107_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x73a88793974073a88793703140319740713073a887934371703140319740713073a887939073437170319740713073a887934031974073a887939073437173a88793987087a380a3a341a041 box27686_17_gram107_run0_eq (box27686_17_gram107_run32_eq)

def box27686_17_gram107 : Tree 12 := .close 38 0x73a88793974073a88793703140319740713073a887934371703140319740713073a887939073437170319740713073a887934031974073a887939073437173a88793987087a380a3a341a041
private theorem box27686_17_gram107_checked : box27686_17_gram107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram105_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram107_run (by decide +kernel)

def box27686_17_gram105 : Tree 12 := .split 16 0x70319740713090738091a4717031403197404371713091737031403143707130 1 10 (137985745758451) box27686_17_gram106 box27686_17_gram107
private theorem box27686_17_gram105_checked : box27686_17_gram105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram103_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram105_run box27686_17_gram105_left_eq box27686_17_gram105_right_eq box27686_17_gram106_checked box27686_17_gram107_checked

def box27686_17_gram103 : Tree 12 := .split 2 0xa041a471 3 7 (-55197468148198) box27686_17_gram104 box27686_17_gram105
private theorem box27686_17_gram103_checked : box27686_17_gram103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram102_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram103_run box27686_17_gram103_left_eq box27686_17_gram103_right_eq box27686_17_gram104_checked box27686_17_gram105_checked

private def box27686_17_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram102_right.bind (run row27686Orientation.signs 11 0x987087939870437587a375a380a354a1a451a351a041))).map Grid.toRows)
private def box27686_17_gram108_run0 : Option (Grid 12) := box27686_17_gram108_run0Rows.map Grid.ofRows
private theorem box27686_17_gram108_run0_eq : (box27686_17_gram102_right.bind (run row27686Orientation.signs 11 0x987087939870437587a375a380a354a1a451a351a041)) = box27686_17_gram108_run0 := by decide +kernel

private theorem box27686_17_gram108_run : box27686_17_gram102_right.bind (run row27686Orientation.signs 11 0x987087939870437587a375a380a354a1a451a351a041) = box27686_17_gram108_run0 :=
  box27686_17_gram108_run0_eq

private def box27686_17_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram108_run0 0 0 3 7 (-55197468148198) false).map Grid.toRows)
private def box27686_17_gram108_left : Option (Grid 12) := box27686_17_gram108_leftRows.map Grid.ofRows
private theorem box27686_17_gram108_left_eq : splitChild? row27686Orientation.signs box27686_17_gram108_run0 0 0 3 7 (-55197468148198) false = box27686_17_gram108_left := by decide +kernel

private def box27686_17_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram108_run0 0 0 3 7 (-55197468148198) true).map Grid.toRows)
private def box27686_17_gram108_right : Option (Grid 12) := box27686_17_gram108_rightRows.map Grid.ofRows
private theorem box27686_17_gram108_right_eq : splitChild? row27686Orientation.signs box27686_17_gram108_run0 0 0 3 7 (-55197468148198) true = box27686_17_gram108_right := by decide +kernel

private def box27686_17_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram108_left.bind (run row27686Orientation.signs 32 0x807487a380a387938493987380734073437170314031a3709740713073a8879343717341a041703140319870a4709740713087a3a073437173417031403143707130))).map Grid.toRows)
private def box27686_17_gram109_run0 : Option (Grid 12) := box27686_17_gram109_run0Rows.map Grid.ofRows
private theorem box27686_17_gram109_run0_eq : (box27686_17_gram108_left.bind (run row27686Orientation.signs 32 0x807487a380a387938493987380734073437170314031a3709740713073a8879343717341a041703140319870a4709740713087a3a073437173417031403143707130)) = box27686_17_gram109_run0 := by decide +kernel

private def box27686_17_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram109_run0.bind (run row27686Orientation.signs 1 0x8074))).map Grid.toRows)
private def box27686_17_gram109_run32 : Option (Grid 12) := box27686_17_gram109_run32Rows.map Grid.ofRows
private theorem box27686_17_gram109_run32_eq : (box27686_17_gram109_run0.bind (run row27686Orientation.signs 1 0x8074)) = box27686_17_gram109_run32 := by decide +kernel

private theorem box27686_17_gram109_run : box27686_17_gram108_left.bind (run row27686Orientation.signs 33 0x807487a380a387938493987380734073437170314031a3709740713073a8879343717341a041703140319870a4709740713087a3a073437173417031403143707130) = box27686_17_gram109_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x807487a380a387938493987380734073437170314031a3709740713073a8879343717341a041703140319870a4709740713087a3a073437173417031403143707130 box27686_17_gram109_run0_eq (box27686_17_gram109_run32_eq)

def box27686_17_gram109 : Tree 12 := .close 33 0x807487a380a387938493987380734073437170314031a3709740713073a8879343717341a041703140319870a4709740713087a3a073437173417031403143707130
private theorem box27686_17_gram109_checked : box27686_17_gram109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram108_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram109_run (by decide +kernel)

private def box27686_17_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram108_right.bind (run row27686Orientation.signs 22 0x73a9a9b8ba81b198b193b398a9739873917398709740713087a380a38793a073907380737031403143707130))).map Grid.toRows)
private def box27686_17_gram110_run0 : Option (Grid 12) := box27686_17_gram110_run0Rows.map Grid.ofRows
private theorem box27686_17_gram110_run0_eq : (box27686_17_gram108_right.bind (run row27686Orientation.signs 22 0x73a9a9b8ba81b198b193b398a9739873917398709740713087a380a38793a073907380737031403143707130)) = box27686_17_gram110_run0 := by decide +kernel

private theorem box27686_17_gram110_run : box27686_17_gram108_right.bind (run row27686Orientation.signs 22 0x73a9a9b8ba81b198b193b398a9739873917398709740713087a380a38793a073907380737031403143707130) = box27686_17_gram110_run0 :=
  box27686_17_gram110_run0_eq

def box27686_17_gram110 : Tree 12 := .close 22 0x73a9a9b8ba81b198b193b398a9739873917398709740713087a380a38793a073907380737031403143707130
private theorem box27686_17_gram110_checked : box27686_17_gram110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram108_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram110_run (by decide +kernel)

def box27686_17_gram108 : Tree 12 := .split 11 0x987087939870437587a375a380a354a1a451a351a041 3 7 (-55197468148198) box27686_17_gram109 box27686_17_gram110
private theorem box27686_17_gram108_checked : box27686_17_gram108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram102_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram108_run box27686_17_gram108_left_eq box27686_17_gram108_right_eq box27686_17_gram109_checked box27686_17_gram110_checked

def box27686_17_gram102 : Tree 12 := .split 8 0x4391a970a9749174a0419740a4717041 1 10 (161028099272603) box27686_17_gram103 box27686_17_gram108
private theorem box27686_17_gram102_checked : box27686_17_gram102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram101_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram102_run box27686_17_gram102_left_eq box27686_17_gram102_right_eq box27686_17_gram103_checked box27686_17_gram108_checked

private theorem box27686_17_gram111_run : box27686_17_gram101_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram101_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram101_right

private def box27686_17_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram101_right 0 0 1 10 (161028099272603) false).map Grid.toRows)
private def box27686_17_gram111_left : Option (Grid 12) := box27686_17_gram111_leftRows.map Grid.ofRows
private theorem box27686_17_gram111_left_eq : splitChild? row27686Orientation.signs box27686_17_gram101_right 0 0 1 10 (161028099272603) false = box27686_17_gram111_left := by decide +kernel

private def box27686_17_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram101_right 0 0 1 10 (161028099272603) true).map Grid.toRows)
private def box27686_17_gram111_right : Option (Grid 12) := box27686_17_gram111_rightRows.map Grid.ofRows
private theorem box27686_17_gram111_right_eq : splitChild? row27686Orientation.signs box27686_17_gram101_right 0 0 1 10 (161028099272603) true = box27686_17_gram111_right := by decide +kernel

private def box27686_17_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram111_left.bind (run row27686Orientation.signs 10 0xa941974195419143437173414375547175a1a471))).map Grid.toRows)
private def box27686_17_gram112_run0 : Option (Grid 12) := box27686_17_gram112_run0Rows.map Grid.ofRows
private theorem box27686_17_gram112_run0_eq : (box27686_17_gram111_left.bind (run row27686Orientation.signs 10 0xa941974195419143437173414375547175a1a471)) = box27686_17_gram112_run0 := by decide +kernel

private theorem box27686_17_gram112_run : box27686_17_gram111_left.bind (run row27686Orientation.signs 10 0xa941974195419143437173414375547175a1a471) = box27686_17_gram112_run0 :=
  box27686_17_gram112_run0_eq

private def box27686_17_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram112_run0 0 0 1 7 (-137985745758452) false).map Grid.toRows)
private def box27686_17_gram112_left : Option (Grid 12) := box27686_17_gram112_leftRows.map Grid.ofRows
private theorem box27686_17_gram112_left_eq : splitChild? row27686Orientation.signs box27686_17_gram112_run0 0 0 1 7 (-137985745758452) false = box27686_17_gram112_left := by decide +kernel

private def box27686_17_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram112_run0 0 0 1 7 (-137985745758452) true).map Grid.toRows)
private def box27686_17_gram112_right : Option (Grid 12) := box27686_17_gram112_rightRows.map Grid.ofRows
private theorem box27686_17_gram112_right_eq : splitChild? row27686Orientation.signs box27686_17_gram112_run0 0 0 1 7 (-137985745758452) true = box27686_17_gram112_right := by decide +kernel

private def box27686_17_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram112_left.bind (run row27686Orientation.signs 11 0x98319140917397409073703140319740437173417031))).map Grid.toRows)
private def box27686_17_gram113_run0 : Option (Grid 12) := box27686_17_gram113_run0Rows.map Grid.ofRows
private theorem box27686_17_gram113_run0_eq : (box27686_17_gram112_left.bind (run row27686Orientation.signs 11 0x98319140917397409073703140319740437173417031)) = box27686_17_gram113_run0 := by decide +kernel

private theorem box27686_17_gram113_run : box27686_17_gram112_left.bind (run row27686Orientation.signs 11 0x98319140917397409073703140319740437173417031) = box27686_17_gram113_run0 :=
  box27686_17_gram113_run0_eq

private def box27686_17_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram113_run0 0 0 1 10 (137985745758451) false).map Grid.toRows)
private def box27686_17_gram113_left : Option (Grid 12) := box27686_17_gram113_leftRows.map Grid.ofRows
private theorem box27686_17_gram113_left_eq : splitChild? row27686Orientation.signs box27686_17_gram113_run0 0 0 1 10 (137985745758451) false = box27686_17_gram113_left := by decide +kernel

private def box27686_17_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram113_run0 0 0 1 10 (137985745758451) true).map Grid.toRows)
private def box27686_17_gram113_right : Option (Grid 12) := box27686_17_gram113_rightRows.map Grid.ofRows
private theorem box27686_17_gram113_right_eq : splitChild? row27686Orientation.signs box27686_17_gram113_run0 0 0 1 10 (137985745758451) true = box27686_17_gram113_right := by decide +kernel

private def box27686_17_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram113_left.bind (run row27686Orientation.signs 2 0xa041a471))).map Grid.toRows)
private def box27686_17_gram114_run0 : Option (Grid 12) := box27686_17_gram114_run0Rows.map Grid.ofRows
private theorem box27686_17_gram114_run0_eq : (box27686_17_gram113_left.bind (run row27686Orientation.signs 2 0xa041a471)) = box27686_17_gram114_run0 := by decide +kernel

private theorem box27686_17_gram114_run : box27686_17_gram113_left.bind (run row27686Orientation.signs 2 0xa041a471) = box27686_17_gram114_run0 :=
  box27686_17_gram114_run0_eq

private def box27686_17_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram114_run0 0 0 1 7 (-149506922515528) false).map Grid.toRows)
private def box27686_17_gram114_left : Option (Grid 12) := box27686_17_gram114_leftRows.map Grid.ofRows
private theorem box27686_17_gram114_left_eq : splitChild? row27686Orientation.signs box27686_17_gram114_run0 0 0 1 7 (-149506922515528) false = box27686_17_gram114_left := by decide +kernel

private def box27686_17_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram114_run0 0 0 1 7 (-149506922515528) true).map Grid.toRows)
private def box27686_17_gram114_right : Option (Grid 12) := box27686_17_gram114_rightRows.map Grid.ofRows
private theorem box27686_17_gram114_right_eq : splitChild? row27686Orientation.signs box27686_17_gram114_run0 0 0 1 7 (-149506922515528) true = box27686_17_gram114_right := by decide +kernel

private def box27686_17_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram114_left.bind (run row27686Orientation.signs 5 0xa094a983a471a3717341))).map Grid.toRows)
private def box27686_17_gram115_run0 : Option (Grid 12) := box27686_17_gram115_run0Rows.map Grid.ofRows
private theorem box27686_17_gram115_run0_eq : (box27686_17_gram114_left.bind (run row27686Orientation.signs 5 0xa094a983a471a3717341)) = box27686_17_gram115_run0 := by decide +kernel

private theorem box27686_17_gram115_run : box27686_17_gram114_left.bind (run row27686Orientation.signs 5 0xa094a983a471a3717341) = box27686_17_gram115_run0 :=
  box27686_17_gram115_run0_eq

def box27686_17_gram115 : Tree 12 := .close 5 0xa094a983a471a3717341
private theorem box27686_17_gram115_checked : box27686_17_gram115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram114_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram115_run (by decide +kernel)

private def box27686_17_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram114_right.bind (run row27686Orientation.signs 5 0xa094a983a471a3717341))).map Grid.toRows)
private def box27686_17_gram116_run0 : Option (Grid 12) := box27686_17_gram116_run0Rows.map Grid.ofRows
private theorem box27686_17_gram116_run0_eq : (box27686_17_gram114_right.bind (run row27686Orientation.signs 5 0xa094a983a471a3717341)) = box27686_17_gram116_run0 := by decide +kernel

private theorem box27686_17_gram116_run : box27686_17_gram114_right.bind (run row27686Orientation.signs 5 0xa094a983a471a3717341) = box27686_17_gram116_run0 :=
  box27686_17_gram116_run0_eq

def box27686_17_gram116 : Tree 12 := .close 5 0xa094a983a471a3717341
private theorem box27686_17_gram116_checked : box27686_17_gram116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram114_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram116_run (by decide +kernel)

def box27686_17_gram114 : Tree 12 := .split 2 0xa041a471 1 7 (-149506922515528) box27686_17_gram115 box27686_17_gram116
private theorem box27686_17_gram114_checked : box27686_17_gram114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram113_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram114_run box27686_17_gram114_left_eq box27686_17_gram114_right_eq box27686_17_gram115_checked box27686_17_gram116_checked

private def box27686_17_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram113_right.bind (run row27686Orientation.signs 6 0x981080a38091a341a041a471))).map Grid.toRows)
private def box27686_17_gram117_run0 : Option (Grid 12) := box27686_17_gram117_run0Rows.map Grid.ofRows
private theorem box27686_17_gram117_run0_eq : (box27686_17_gram113_right.bind (run row27686Orientation.signs 6 0x981080a38091a341a041a471)) = box27686_17_gram117_run0 := by decide +kernel

private theorem box27686_17_gram117_run : box27686_17_gram113_right.bind (run row27686Orientation.signs 6 0x981080a38091a341a041a471) = box27686_17_gram117_run0 :=
  box27686_17_gram117_run0_eq

private def box27686_17_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram117_run0 0 0 1 7 (-149506922515528) false).map Grid.toRows)
private def box27686_17_gram117_left : Option (Grid 12) := box27686_17_gram117_leftRows.map Grid.ofRows
private theorem box27686_17_gram117_left_eq : splitChild? row27686Orientation.signs box27686_17_gram117_run0 0 0 1 7 (-149506922515528) false = box27686_17_gram117_left := by decide +kernel

private def box27686_17_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram117_run0 0 0 1 7 (-149506922515528) true).map Grid.toRows)
private def box27686_17_gram117_right : Option (Grid 12) := box27686_17_gram117_rightRows.map Grid.ofRows
private theorem box27686_17_gram117_right_eq : splitChild? row27686Orientation.signs box27686_17_gram117_run0 0 0 1 7 (-149506922515528) true = box27686_17_gram117_right := by decide +kernel

private def box27686_17_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram117_left.bind (run row27686Orientation.signs 32 0x8573758185b975b995b8b7a873a885a487a387938493ba83b78397839873b57395738573817353719740b7a873a8b398a38787a38793b783987354717031403198709740a38787a3879375a1a471a3714371754173417031))).map Grid.toRows)
private def box27686_17_gram118_run0 : Option (Grid 12) := box27686_17_gram118_run0Rows.map Grid.ofRows
private theorem box27686_17_gram118_run0_eq : (box27686_17_gram117_left.bind (run row27686Orientation.signs 32 0x8573758185b975b995b8b7a873a885a487a387938493ba83b78397839873b57395738573817353719740b7a873a8b398a38787a38793b783987354717031403198709740a38787a3879375a1a471a3714371754173417031)) = box27686_17_gram118_run0 := by decide +kernel

private def box27686_17_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram118_run0.bind (run row27686Orientation.signs 12 0x8573758185b975b995b8b7a873a885a487a387938493ba83))).map Grid.toRows)
private def box27686_17_gram118_run32 : Option (Grid 12) := box27686_17_gram118_run32Rows.map Grid.ofRows
private theorem box27686_17_gram118_run32_eq : (box27686_17_gram118_run0.bind (run row27686Orientation.signs 12 0x8573758185b975b995b8b7a873a885a487a387938493ba83)) = box27686_17_gram118_run32 := by decide +kernel

private theorem box27686_17_gram118_run : box27686_17_gram117_left.bind (run row27686Orientation.signs 44 0x8573758185b975b995b8b7a873a885a487a387938493ba83b78397839873b57395738573817353719740b7a873a8b398a38787a38793b783987354717031403198709740a38787a3879375a1a471a3714371754173417031) = box27686_17_gram118_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x8573758185b975b995b8b7a873a885a487a387938493ba83b78397839873b57395738573817353719740b7a873a8b398a38787a38793b783987354717031403198709740a38787a3879375a1a471a3714371754173417031 box27686_17_gram118_run0_eq (box27686_17_gram118_run32_eq)

def box27686_17_gram118 : Tree 12 := .close 44 0x8573758185b975b995b8b7a873a885a487a387938493ba83b78397839873b57395738573817353719740b7a873a8b398a38787a38793b783987354717031403198709740a38787a3879375a1a471a3714371754173417031
private theorem box27686_17_gram118_checked : box27686_17_gram118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram117_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram118_run (by decide +kernel)

private def box27686_17_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram117_right.bind (run row27686Orientation.signs 19 0xb9a8a9739873ba81b198a38787a38793b193a983987391739740a38787a38793a37173417031))).map Grid.toRows)
private def box27686_17_gram119_run0 : Option (Grid 12) := box27686_17_gram119_run0Rows.map Grid.ofRows
private theorem box27686_17_gram119_run0_eq : (box27686_17_gram117_right.bind (run row27686Orientation.signs 19 0xb9a8a9739873ba81b198a38787a38793b193a983987391739740a38787a38793a37173417031)) = box27686_17_gram119_run0 := by decide +kernel

private theorem box27686_17_gram119_run : box27686_17_gram117_right.bind (run row27686Orientation.signs 19 0xb9a8a9739873ba81b198a38787a38793b193a983987391739740a38787a38793a37173417031) = box27686_17_gram119_run0 :=
  box27686_17_gram119_run0_eq

def box27686_17_gram119 : Tree 12 := .close 19 0xb9a8a9739873ba81b198a38787a38793b193a983987391739740a38787a38793a37173417031
private theorem box27686_17_gram119_checked : box27686_17_gram119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram117_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram119_run (by decide +kernel)

def box27686_17_gram117 : Tree 12 := .split 6 0x981080a38091a341a041a471 1 7 (-149506922515528) box27686_17_gram118 box27686_17_gram119
private theorem box27686_17_gram117_checked : box27686_17_gram117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram113_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram117_run box27686_17_gram117_left_eq box27686_17_gram117_right_eq box27686_17_gram118_checked box27686_17_gram119_checked

def box27686_17_gram113 : Tree 12 := .split 11 0x98319140917397409073703140319740437173417031 1 10 (137985745758451) box27686_17_gram114 box27686_17_gram117
private theorem box27686_17_gram113_checked : box27686_17_gram113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram112_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram113_run box27686_17_gram113_left_eq box27686_17_gram113_right_eq box27686_17_gram114_checked box27686_17_gram117_checked

private def box27686_17_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram112_right.bind (run row27686Orientation.signs 32 0xb198a38787a3b1939873b398a38787a3879398739743714398714371734197319140a38787a39173974371434371734190414031a38787a38793917397437143a971987143717341a38787a38793974371439871a37143717341914087a3917397437143a37143717341903140319173974371434371734191407143437173419031403191409173974371434371714343717341714343717341403197407143437173417031))).map Grid.toRows)
private def box27686_17_gram120_run0 : Option (Grid 12) := box27686_17_gram120_run0Rows.map Grid.ofRows
private theorem box27686_17_gram120_run0_eq : (box27686_17_gram112_right.bind (run row27686Orientation.signs 32 0xb198a38787a3b1939873b398a38787a3879398739743714398714371734197319140a38787a39173974371434371734190414031a38787a38793917397437143a971987143717341a38787a38793974371439871a37143717341914087a3917397437143a37143717341903140319173974371434371734191407143437173419031403191409173974371434371714343717341714343717341403197407143437173417031)) = box27686_17_gram120_run0 := by decide +kernel

private def box27686_17_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram120_run0.bind (run row27686Orientation.signs 32 0xb198a38787a3b1939873b398a38787a3879398739743714398714371734197319140a38787a39173974371434371734190414031a38787a38793917397437143a971987143717341a38787a38793974371439871a37143717341914087a3917397437143a371))).map Grid.toRows)
private def box27686_17_gram120_run32 : Option (Grid 12) := box27686_17_gram120_run32Rows.map Grid.ofRows
private theorem box27686_17_gram120_run32_eq : (box27686_17_gram120_run0.bind (run row27686Orientation.signs 32 0xb198a38787a3b1939873b398a38787a3879398739743714398714371734197319140a38787a39173974371434371734190414031a38787a38793917397437143a971987143717341a38787a38793974371439871a37143717341914087a3917397437143a371)) = box27686_17_gram120_run32 := by decide +kernel

private def box27686_17_gram120_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram120_run32.bind (run row27686Orientation.signs 19 0xb198a38787a3b1939873b398a38787a3879398739743714398714371734197319140a38787a3))).map Grid.toRows)
private def box27686_17_gram120_run64 : Option (Grid 12) := box27686_17_gram120_run64Rows.map Grid.ofRows
private theorem box27686_17_gram120_run64_eq : (box27686_17_gram120_run32.bind (run row27686Orientation.signs 19 0xb198a38787a3b1939873b398a38787a3879398739743714398714371734197319140a38787a3)) = box27686_17_gram120_run64 := by decide +kernel

private theorem box27686_17_gram120_run : box27686_17_gram112_right.bind (run row27686Orientation.signs 83 0xb198a38787a3b1939873b398a38787a3879398739743714398714371734197319140a38787a39173974371434371734190414031a38787a38793917397437143a971987143717341a38787a38793974371439871a37143717341914087a3917397437143a37143717341903140319173974371434371734191407143437173419031403191409173974371434371714343717341714343717341403197407143437173417031) = box27686_17_gram120_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0xb198a38787a3b1939873b398a38787a3879398739743714398714371734197319140a38787a39173974371434371734190414031a38787a38793917397437143a971987143717341a38787a38793974371439871a37143717341914087a3917397437143a37143717341903140319173974371434371734191407143437173419031403191409173974371434371714343717341714343717341403197407143437173417031 box27686_17_gram120_run0_eq (run_from_eq row27686Orientation.signs 32 19 0xb198a38787a3b1939873b398a38787a3879398739743714398714371734197319140a38787a39173974371434371734190414031a38787a38793917397437143a971987143717341a38787a38793974371439871a37143717341914087a3917397437143a371 box27686_17_gram120_run32_eq (box27686_17_gram120_run64_eq))

private def box27686_17_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram120_run64 0 0 1 10 (137985745758451) false).map Grid.toRows)
private def box27686_17_gram120_left : Option (Grid 12) := box27686_17_gram120_leftRows.map Grid.ofRows
private theorem box27686_17_gram120_left_eq : splitChild? row27686Orientation.signs box27686_17_gram120_run64 0 0 1 10 (137985745758451) false = box27686_17_gram120_left := by decide +kernel

private def box27686_17_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram120_run64 0 0 1 10 (137985745758451) true).map Grid.toRows)
private def box27686_17_gram120_right : Option (Grid 12) := box27686_17_gram120_rightRows.map Grid.ofRows
private theorem box27686_17_gram120_right_eq : splitChild? row27686Orientation.signs box27686_17_gram120_run64 0 0 1 10 (137985745758451) true = box27686_17_gram120_right := by decide +kernel

private def box27686_17_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram120_left.bind (run row27686Orientation.signs 4 0x937497a3a983a371))).map Grid.toRows)
private def box27686_17_gram121_run0 : Option (Grid 12) := box27686_17_gram121_run0Rows.map Grid.ofRows
private theorem box27686_17_gram121_run0_eq : (box27686_17_gram120_left.bind (run row27686Orientation.signs 4 0x937497a3a983a371)) = box27686_17_gram121_run0 := by decide +kernel

private theorem box27686_17_gram121_run : box27686_17_gram120_left.bind (run row27686Orientation.signs 4 0x937497a3a983a371) = box27686_17_gram121_run0 :=
  box27686_17_gram121_run0_eq

def box27686_17_gram121 : Tree 12 := .close 4 0x937497a3a983a371
private theorem box27686_17_gram121_checked : box27686_17_gram121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram120_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram121_run (by decide +kernel)

private def box27686_17_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram120_right.bind (run row27686Orientation.signs 8 0x73a9a9b8a97398739743ba8143717341))).map Grid.toRows)
private def box27686_17_gram122_run0 : Option (Grid 12) := box27686_17_gram122_run0Rows.map Grid.ofRows
private theorem box27686_17_gram122_run0_eq : (box27686_17_gram120_right.bind (run row27686Orientation.signs 8 0x73a9a9b8a97398739743ba8143717341)) = box27686_17_gram122_run0 := by decide +kernel

private theorem box27686_17_gram122_run : box27686_17_gram120_right.bind (run row27686Orientation.signs 8 0x73a9a9b8a97398739743ba8143717341) = box27686_17_gram122_run0 :=
  box27686_17_gram122_run0_eq

def box27686_17_gram122 : Tree 12 := .close 8 0x73a9a9b8a97398739743ba8143717341
private theorem box27686_17_gram122_checked : box27686_17_gram122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram120_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram122_run (by decide +kernel)

def box27686_17_gram120 : Tree 12 := .split 83 0xb198a38787a3b1939873b398a38787a3879398739743714398714371734197319140a38787a39173974371434371734190414031a38787a38793917397437143a971987143717341a38787a38793974371439871a37143717341914087a3917397437143a37143717341903140319173974371434371734191407143437173419031403191409173974371434371714343717341714343717341403197407143437173417031 1 10 (137985745758451) box27686_17_gram121 box27686_17_gram122
private theorem box27686_17_gram120_checked : box27686_17_gram120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram112_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram120_run box27686_17_gram120_left_eq box27686_17_gram120_right_eq box27686_17_gram121_checked box27686_17_gram122_checked

def box27686_17_gram112 : Tree 12 := .split 10 0xa941974195419143437173414375547175a1a471 1 7 (-137985745758452) box27686_17_gram113 box27686_17_gram120
private theorem box27686_17_gram112_checked : box27686_17_gram112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram111_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram112_run box27686_17_gram112_left_eq box27686_17_gram112_right_eq box27686_17_gram113_checked box27686_17_gram120_checked

private def box27686_17_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram111_right.bind (run row27686Orientation.signs 20 0x80919173987097409741a9317031403187a380a38073914343717341a031437575a154a1a451a351))).map Grid.toRows)
private def box27686_17_gram123_run0 : Option (Grid 12) := box27686_17_gram123_run0Rows.map Grid.ofRows
private theorem box27686_17_gram123_run0_eq : (box27686_17_gram111_right.bind (run row27686Orientation.signs 20 0x80919173987097409741a9317031403187a380a38073914343717341a031437575a154a1a451a351)) = box27686_17_gram123_run0 := by decide +kernel

private theorem box27686_17_gram123_run : box27686_17_gram111_right.bind (run row27686Orientation.signs 20 0x80919173987097409741a9317031403187a380a38073914343717341a031437575a154a1a451a351) = box27686_17_gram123_run0 :=
  box27686_17_gram123_run0_eq

private def box27686_17_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram123_run0 0 0 1 7 (-137985745758452) false).map Grid.toRows)
private def box27686_17_gram123_left : Option (Grid 12) := box27686_17_gram123_leftRows.map Grid.ofRows
private theorem box27686_17_gram123_left_eq : splitChild? row27686Orientation.signs box27686_17_gram123_run0 0 0 1 7 (-137985745758452) false = box27686_17_gram123_left := by decide +kernel

private def box27686_17_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram123_run0 0 0 1 7 (-137985745758452) true).map Grid.toRows)
private def box27686_17_gram123_right : Option (Grid 12) := box27686_17_gram123_rightRows.map Grid.ofRows
private theorem box27686_17_gram123_right_eq : splitChild? row27686Orientation.signs box27686_17_gram123_run0 0 0 1 7 (-137985745758452) true = box27686_17_gram123_right := by decide +kernel

private def box27686_17_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram123_left.bind (run row27686Orientation.signs 22 0x73a9a9b8ba81b198b193b398a9739873984097408493847187414031a9709870843087a38493437173417031))).map Grid.toRows)
private def box27686_17_gram124_run0 : Option (Grid 12) := box27686_17_gram124_run0Rows.map Grid.ofRows
private theorem box27686_17_gram124_run0_eq : (box27686_17_gram123_left.bind (run row27686Orientation.signs 22 0x73a9a9b8ba81b198b193b398a9739873984097408493847187414031a9709870843087a38493437173417031)) = box27686_17_gram124_run0 := by decide +kernel

private theorem box27686_17_gram124_run : box27686_17_gram123_left.bind (run row27686Orientation.signs 22 0x73a9a9b8ba81b198b193b398a9739873984097408493847187414031a9709870843087a38493437173417031) = box27686_17_gram124_run0 :=
  box27686_17_gram124_run0_eq

def box27686_17_gram124 : Tree 12 := .close 22 0x73a9a9b8ba81b198b193b398a9739873984097408493847187414031a9709870843087a38493437173417031
private theorem box27686_17_gram124_checked : box27686_17_gram124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram123_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram124_run (by decide +kernel)

private def box27686_17_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram123_right.bind (run row27686Orientation.signs 29 0xb783b75375a1b3a9a9b8b7a88793ba83a973a17397437341b398a9839873974371439871a37143717341974087a391437143a371437173417031))).map Grid.toRows)
private def box27686_17_gram125_run0 : Option (Grid 12) := box27686_17_gram125_run0Rows.map Grid.ofRows
private theorem box27686_17_gram125_run0_eq : (box27686_17_gram123_right.bind (run row27686Orientation.signs 29 0xb783b75375a1b3a9a9b8b7a88793ba83a973a17397437341b398a9839873974371439871a37143717341974087a391437143a371437173417031)) = box27686_17_gram125_run0 := by decide +kernel

private theorem box27686_17_gram125_run : box27686_17_gram123_right.bind (run row27686Orientation.signs 29 0xb783b75375a1b3a9a9b8b7a88793ba83a973a17397437341b398a9839873974371439871a37143717341974087a391437143a371437173417031) = box27686_17_gram125_run0 :=
  box27686_17_gram125_run0_eq

def box27686_17_gram125 : Tree 12 := .close 29 0xb783b75375a1b3a9a9b8b7a88793ba83a973a17397437341b398a9839873974371439871a37143717341974087a391437143a371437173417031
private theorem box27686_17_gram125_checked : box27686_17_gram125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram123_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram125_run (by decide +kernel)

def box27686_17_gram123 : Tree 12 := .split 20 0x80919173987097409741a9317031403187a380a38073914343717341a031437575a154a1a451a351 1 7 (-137985745758452) box27686_17_gram124 box27686_17_gram125
private theorem box27686_17_gram123_checked : box27686_17_gram123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram111_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram123_run box27686_17_gram123_left_eq box27686_17_gram123_right_eq box27686_17_gram124_checked box27686_17_gram125_checked

def box27686_17_gram111 : Tree 12 := .split 0 0x0 1 10 (161028099272603) box27686_17_gram112 box27686_17_gram123
private theorem box27686_17_gram111_checked : box27686_17_gram111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram101_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram111_run box27686_17_gram111_left_eq box27686_17_gram111_right_eq box27686_17_gram112_checked box27686_17_gram123_checked

def box27686_17_gram101 : Tree 12 := .split 2 0x75a3a073 1 7 (-161028099272604) box27686_17_gram102 box27686_17_gram111
theorem box27686_17_gram101_checked : box27686_17_gram101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram100_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram101_run box27686_17_gram101_left_eq box27686_17_gram101_right_eq box27686_17_gram102_checked box27686_17_gram111_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
