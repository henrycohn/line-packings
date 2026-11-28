module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram106_left.bind (run row27686Orientation.signs 2 0x75a3a073))).map Grid.toRows)
private def box27686_21_gram107_run0 : Option (Grid 12) := box27686_21_gram107_run0Rows.map Grid.ofRows
private theorem box27686_21_gram107_run0_eq : (box27686_21_gram106_left.bind (run row27686Orientation.signs 2 0x75a3a073)) = box27686_21_gram107_run0 := by decide +kernel

private theorem box27686_21_gram107_run : box27686_21_gram106_left.bind (run row27686Orientation.signs 2 0x75a3a073) = box27686_21_gram107_run0 :=
  box27686_21_gram107_run0_eq

private def box27686_21_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram107_run0 0 0 1 7 (-162126409134171) false).map Grid.toRows)
private def box27686_21_gram107_left : Option (Grid 12) := box27686_21_gram107_leftRows.map Grid.ofRows
private theorem box27686_21_gram107_left_eq : splitChild? row27686Orientation.signs box27686_21_gram107_run0 0 0 1 7 (-162126409134171) false = box27686_21_gram107_left := by decide +kernel

private def box27686_21_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram107_run0 0 0 1 7 (-162126409134171) true).map Grid.toRows)
private def box27686_21_gram107_right : Option (Grid 12) := box27686_21_gram107_rightRows.map Grid.ofRows
private theorem box27686_21_gram107_right_eq : splitChild? row27686Orientation.signs box27686_21_gram107_run0 0 0 1 7 (-162126409134171) true = box27686_21_gram107_right := by decide +kernel

private def box27686_21_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram107_left.bind (run row27686Orientation.signs 8 0xa970a974a471a0515021217097407041))).map Grid.toRows)
private def box27686_21_gram108_run0 : Option (Grid 12) := box27686_21_gram108_run0Rows.map Grid.ofRows
private theorem box27686_21_gram108_run0_eq : (box27686_21_gram107_left.bind (run row27686Orientation.signs 8 0xa970a974a471a0515021217097407041)) = box27686_21_gram108_run0 := by decide +kernel

private theorem box27686_21_gram108_run : box27686_21_gram107_left.bind (run row27686Orientation.signs 8 0xa970a974a471a0515021217097407041) = box27686_21_gram108_run0 :=
  box27686_21_gram108_run0_eq

private def box27686_21_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram108_run0 0 0 1 10 (162126409134170) false).map Grid.toRows)
private def box27686_21_gram108_left : Option (Grid 12) := box27686_21_gram108_leftRows.map Grid.ofRows
private theorem box27686_21_gram108_left_eq : splitChild? row27686Orientation.signs box27686_21_gram108_run0 0 0 1 10 (162126409134170) false = box27686_21_gram108_left := by decide +kernel

private def box27686_21_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram108_run0 0 0 1 10 (162126409134170) true).map Grid.toRows)
private def box27686_21_gram108_right : Option (Grid 12) := box27686_21_gram108_rightRows.map Grid.ofRows
private theorem box27686_21_gram108_right_eq : splitChild? row27686Orientation.signs box27686_21_gram108_run0 0 0 1 10 (162126409134170) true = box27686_21_gram108_right := by decide +kernel

private def box27686_21_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram108_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_21_gram109_run0 : Option (Grid 12) := box27686_21_gram109_run0Rows.map Grid.ofRows
private theorem box27686_21_gram109_run0_eq : (box27686_21_gram108_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_21_gram109_run0 := by decide +kernel

private theorem box27686_21_gram109_run : box27686_21_gram108_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_21_gram109_run0 :=
  box27686_21_gram109_run0_eq

private def box27686_21_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram109_run0 0 0 3 7 (-53188228579910) false).map Grid.toRows)
private def box27686_21_gram109_left : Option (Grid 12) := box27686_21_gram109_leftRows.map Grid.ofRows
private theorem box27686_21_gram109_left_eq : splitChild? row27686Orientation.signs box27686_21_gram109_run0 0 0 3 7 (-53188228579910) false = box27686_21_gram109_left := by decide +kernel

private def box27686_21_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram109_run0 0 0 3 7 (-53188228579910) true).map Grid.toRows)
private def box27686_21_gram109_right : Option (Grid 12) := box27686_21_gram109_rightRows.map Grid.ofRows
private theorem box27686_21_gram109_right_eq : splitChild? row27686Orientation.signs box27686_21_gram109_run0 0 0 3 7 (-53188228579910) true = box27686_21_gram109_right := by decide +kernel

private def box27686_21_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram109_left.bind (run row27686Orientation.signs 27 0x73a88793734198709740713087a380a390737341a0417031a470a370974071307341a04170314031a47043707130a073807370317130))).map Grid.toRows)
private def box27686_21_gram110_run0 : Option (Grid 12) := box27686_21_gram110_run0Rows.map Grid.ofRows
private theorem box27686_21_gram110_run0_eq : (box27686_21_gram109_left.bind (run row27686Orientation.signs 27 0x73a88793734198709740713087a380a390737341a0417031a470a370974071307341a04170314031a47043707130a073807370317130)) = box27686_21_gram110_run0 := by decide +kernel

private theorem box27686_21_gram110_run : box27686_21_gram109_left.bind (run row27686Orientation.signs 27 0x73a88793734198709740713087a380a390737341a0417031a470a370974071307341a04170314031a47043707130a073807370317130) = box27686_21_gram110_run0 :=
  box27686_21_gram110_run0_eq

def box27686_21_gram110 : Tree 12 := .close 27 0x73a88793734198709740713087a380a390737341a0417031a470a370974071307341a04170314031a47043707130a073807370317130
private theorem box27686_21_gram110_checked : box27686_21_gram110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram109_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram110_run (by decide +kernel)

private def box27686_21_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram109_right.bind (run row27686Orientation.signs 13 0xa041a47143717031403197407130907380734371703143707130))).map Grid.toRows)
private def box27686_21_gram111_run0 : Option (Grid 12) := box27686_21_gram111_run0Rows.map Grid.ofRows
private theorem box27686_21_gram111_run0_eq : (box27686_21_gram109_right.bind (run row27686Orientation.signs 13 0xa041a47143717031403197407130907380734371703143707130)) = box27686_21_gram111_run0 := by decide +kernel

private theorem box27686_21_gram111_run : box27686_21_gram109_right.bind (run row27686Orientation.signs 13 0xa041a47143717031403197407130907380734371703143707130) = box27686_21_gram111_run0 :=
  box27686_21_gram111_run0_eq

private def box27686_21_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram111_run0 0 0 1 10 (139263774643868) false).map Grid.toRows)
private def box27686_21_gram111_left : Option (Grid 12) := box27686_21_gram111_leftRows.map Grid.ofRows
private theorem box27686_21_gram111_left_eq : splitChild? row27686Orientation.signs box27686_21_gram111_run0 0 0 1 10 (139263774643868) false = box27686_21_gram111_left := by decide +kernel

private def box27686_21_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram111_run0 0 0 1 10 (139263774643868) true).map Grid.toRows)
private def box27686_21_gram111_right : Option (Grid 12) := box27686_21_gram111_rightRows.map Grid.ofRows
private theorem box27686_21_gram111_right_eq : splitChild? row27686Orientation.signs box27686_21_gram111_run0 0 0 1 10 (139263774643868) true = box27686_21_gram111_right := by decide +kernel

private def box27686_21_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram111_left.bind (run row27686Orientation.signs 20 0x73a88793987073a880a78793987087a380a38793a051a341a041987087a380a3507375a1a471a341))).map Grid.toRows)
private def box27686_21_gram112_run0 : Option (Grid 12) := box27686_21_gram112_run0Rows.map Grid.ofRows
private theorem box27686_21_gram112_run0_eq : (box27686_21_gram111_left.bind (run row27686Orientation.signs 20 0x73a88793987073a880a78793987087a380a38793a051a341a041987087a380a3507375a1a471a341)) = box27686_21_gram112_run0 := by decide +kernel

private theorem box27686_21_gram112_run : box27686_21_gram111_left.bind (run row27686Orientation.signs 20 0x73a88793987073a880a78793987087a380a38793a051a341a041987087a380a3507375a1a471a341) = box27686_21_gram112_run0 :=
  box27686_21_gram112_run0_eq

def box27686_21_gram112 : Tree 12 := .close 20 0x73a88793987073a880a78793987087a380a38793a051a341a041987087a380a3507375a1a471a341
private theorem box27686_21_gram112_checked : box27686_21_gram112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram111_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram112_run (by decide +kernel)

private def box27686_21_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram111_right.bind (run row27686Orientation.signs 1 0xa041))).map Grid.toRows)
private def box27686_21_gram113_run0 : Option (Grid 12) := box27686_21_gram113_run0Rows.map Grid.ofRows
private theorem box27686_21_gram113_run0_eq : (box27686_21_gram111_right.bind (run row27686Orientation.signs 1 0xa041)) = box27686_21_gram113_run0 := by decide +kernel

private theorem box27686_21_gram113_run : box27686_21_gram111_right.bind (run row27686Orientation.signs 1 0xa041) = box27686_21_gram113_run0 :=
  box27686_21_gram113_run0_eq

private def box27686_21_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram113_run0 0 0 1 7 (-174970293972043) false).map Grid.toRows)
private def box27686_21_gram113_left : Option (Grid 12) := box27686_21_gram113_leftRows.map Grid.ofRows
private theorem box27686_21_gram113_left_eq : splitChild? row27686Orientation.signs box27686_21_gram113_run0 0 0 1 7 (-174970293972043) false = box27686_21_gram113_left := by decide +kernel

private def box27686_21_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram113_run0 0 0 1 7 (-174970293972043) true).map Grid.toRows)
private def box27686_21_gram113_right : Option (Grid 12) := box27686_21_gram113_rightRows.map Grid.ofRows
private theorem box27686_21_gram113_right_eq : splitChild? row27686Orientation.signs box27686_21_gram113_run0 0 0 1 7 (-174970293972043) true = box27686_21_gram113_right := by decide +kernel

private def box27686_21_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram113_left.bind (run row27686Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27686_21_gram114_run0 : Option (Grid 12) := box27686_21_gram114_run0Rows.map Grid.ofRows
private theorem box27686_21_gram114_run0_eq : (box27686_21_gram113_left.bind (run row27686Orientation.signs 1 0x7210)) = box27686_21_gram114_run0 := by decide +kernel

private theorem box27686_21_gram114_run : box27686_21_gram113_left.bind (run row27686Orientation.signs 1 0x7210) = box27686_21_gram114_run0 :=
  box27686_21_gram114_run0_eq

def box27686_21_gram114 : Tree 12 := .close 1 0x7210
private theorem box27686_21_gram114_checked : box27686_21_gram114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram113_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram114_run (by decide +kernel)

private def box27686_21_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram113_right.bind (run row27686Orientation.signs 32 0x53a7a38787a387937531974073a8a38787a38793a3717031974073a887937031974073a887937031974073a887937031974073a88793703140319870974087a380a39073a371437173417031))).map Grid.toRows)
private def box27686_21_gram115_run0 : Option (Grid 12) := box27686_21_gram115_run0Rows.map Grid.ofRows
private theorem box27686_21_gram115_run0_eq : (box27686_21_gram113_right.bind (run row27686Orientation.signs 32 0x53a7a38787a387937531974073a8a38787a38793a3717031974073a887937031974073a887937031974073a887937031974073a88793703140319870974087a380a39073a371437173417031)) = box27686_21_gram115_run0 := by decide +kernel

private def box27686_21_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram115_run0.bind (run row27686Orientation.signs 6 0x53a7a38787a3879375319740))).map Grid.toRows)
private def box27686_21_gram115_run32 : Option (Grid 12) := box27686_21_gram115_run32Rows.map Grid.ofRows
private theorem box27686_21_gram115_run32_eq : (box27686_21_gram115_run0.bind (run row27686Orientation.signs 6 0x53a7a38787a3879375319740)) = box27686_21_gram115_run32 := by decide +kernel

private theorem box27686_21_gram115_run : box27686_21_gram113_right.bind (run row27686Orientation.signs 38 0x53a7a38787a387937531974073a8a38787a38793a3717031974073a887937031974073a887937031974073a887937031974073a88793703140319870974087a380a39073a371437173417031) = box27686_21_gram115_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x53a7a38787a387937531974073a8a38787a38793a3717031974073a887937031974073a887937031974073a887937031974073a88793703140319870974087a380a39073a371437173417031 box27686_21_gram115_run0_eq (box27686_21_gram115_run32_eq)

def box27686_21_gram115 : Tree 12 := .close 38 0x53a7a38787a387937531974073a8a38787a38793a3717031974073a887937031974073a887937031974073a887937031974073a88793703140319870974087a380a39073a371437173417031
private theorem box27686_21_gram115_checked : box27686_21_gram115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram113_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram115_run (by decide +kernel)

def box27686_21_gram113 : Tree 12 := .split 1 0xa041 1 7 (-174970293972043) box27686_21_gram114 box27686_21_gram115
private theorem box27686_21_gram113_checked : box27686_21_gram113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram111_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram113_run box27686_21_gram113_left_eq box27686_21_gram113_right_eq box27686_21_gram114_checked box27686_21_gram115_checked

def box27686_21_gram111 : Tree 12 := .split 13 0xa041a47143717031403197407130907380734371703143707130 1 10 (139263774643868) box27686_21_gram112 box27686_21_gram113
private theorem box27686_21_gram111_checked : box27686_21_gram111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram109_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram111_run box27686_21_gram111_left_eq box27686_21_gram111_right_eq box27686_21_gram112_checked box27686_21_gram113_checked

def box27686_21_gram109 : Tree 12 := .split 3 0x435154a1a471 3 7 (-53188228579910) box27686_21_gram110 box27686_21_gram111
private theorem box27686_21_gram109_checked : box27686_21_gram109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram108_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram109_run box27686_21_gram109_left_eq box27686_21_gram109_right_eq box27686_21_gram110_checked box27686_21_gram111_checked

private def box27686_21_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram108_right.bind (run row27686Orientation.signs 5 0x437575a354a1a451a351))).map Grid.toRows)
private def box27686_21_gram116_run0 : Option (Grid 12) := box27686_21_gram116_run0Rows.map Grid.ofRows
private theorem box27686_21_gram116_run0_eq : (box27686_21_gram108_right.bind (run row27686Orientation.signs 5 0x437575a354a1a451a351)) = box27686_21_gram116_run0 := by decide +kernel

private theorem box27686_21_gram116_run : box27686_21_gram108_right.bind (run row27686Orientation.signs 5 0x437575a354a1a451a351) = box27686_21_gram116_run0 :=
  box27686_21_gram116_run0_eq

private def box27686_21_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram116_run0 0 0 3 7 (-53188228579910) false).map Grid.toRows)
private def box27686_21_gram116_left : Option (Grid 12) := box27686_21_gram116_leftRows.map Grid.ofRows
private theorem box27686_21_gram116_left_eq : splitChild? row27686Orientation.signs box27686_21_gram116_run0 0 0 3 7 (-53188228579910) false = box27686_21_gram116_left := by decide +kernel

private def box27686_21_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram116_run0 0 0 3 7 (-53188228579910) true).map Grid.toRows)
private def box27686_21_gram116_right : Option (Grid 12) := box27686_21_gram116_rightRows.map Grid.ofRows
private theorem box27686_21_gram116_right_eq : splitChild? row27686Orientation.signs box27686_21_gram116_run0 0 0 3 7 (-53188228579910) true = box27686_21_gram116_right := by decide +kernel

private def box27686_21_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram116_left.bind (run row27686Orientation.signs 28 0x807487a380a387938493807343714031a370713073a884a7879343717341a04170319870a4709740713087a380a3a0737031403143707130))).map Grid.toRows)
private def box27686_21_gram117_run0 : Option (Grid 12) := box27686_21_gram117_run0Rows.map Grid.ofRows
private theorem box27686_21_gram117_run0_eq : (box27686_21_gram116_left.bind (run row27686Orientation.signs 28 0x807487a380a387938493807343714031a370713073a884a7879343717341a04170319870a4709740713087a380a3a0737031403143707130)) = box27686_21_gram117_run0 := by decide +kernel

private theorem box27686_21_gram117_run : box27686_21_gram116_left.bind (run row27686Orientation.signs 28 0x807487a380a387938493807343714031a370713073a884a7879343717341a04170319870a4709740713087a380a3a0737031403143707130) = box27686_21_gram117_run0 :=
  box27686_21_gram117_run0_eq

def box27686_21_gram117 : Tree 12 := .close 28 0x807487a380a387938493807343714031a370713073a884a7879343717341a04170319870a4709740713087a380a3a0737031403143707130
private theorem box27686_21_gram117_checked : box27686_21_gram117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram116_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram117_run (by decide +kernel)

private def box27686_21_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram116_right.bind (run row27686Orientation.signs 18 0x73a9a9b8ba81b198b193b398a9739873917398709740713087a380a3a073907370317130))).map Grid.toRows)
private def box27686_21_gram118_run0 : Option (Grid 12) := box27686_21_gram118_run0Rows.map Grid.ofRows
private theorem box27686_21_gram118_run0_eq : (box27686_21_gram116_right.bind (run row27686Orientation.signs 18 0x73a9a9b8ba81b198b193b398a9739873917398709740713087a380a3a073907370317130)) = box27686_21_gram118_run0 := by decide +kernel

private theorem box27686_21_gram118_run : box27686_21_gram116_right.bind (run row27686Orientation.signs 18 0x73a9a9b8ba81b198b193b398a9739873917398709740713087a380a3a073907370317130) = box27686_21_gram118_run0 :=
  box27686_21_gram118_run0_eq

def box27686_21_gram118 : Tree 12 := .close 18 0x73a9a9b8ba81b198b193b398a9739873917398709740713087a380a3a073907370317130
private theorem box27686_21_gram118_checked : box27686_21_gram118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram116_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram118_run (by decide +kernel)

def box27686_21_gram116 : Tree 12 := .split 5 0x437575a354a1a451a351 3 7 (-53188228579910) box27686_21_gram117 box27686_21_gram118
private theorem box27686_21_gram116_checked : box27686_21_gram116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram108_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram116_run box27686_21_gram116_left_eq box27686_21_gram116_right_eq box27686_21_gram117_checked box27686_21_gram118_checked

def box27686_21_gram108 : Tree 12 := .split 8 0xa970a974a471a0515021217097407041 1 10 (162126409134170) box27686_21_gram109 box27686_21_gram116
private theorem box27686_21_gram108_checked : box27686_21_gram108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram107_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram108_run box27686_21_gram108_left_eq box27686_21_gram108_right_eq box27686_21_gram109_checked box27686_21_gram116_checked

private theorem box27686_21_gram119_run : box27686_21_gram107_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram107_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram107_right

private def box27686_21_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram107_right 0 0 1 10 (162126409134170) false).map Grid.toRows)
private def box27686_21_gram119_left : Option (Grid 12) := box27686_21_gram119_leftRows.map Grid.ofRows
private theorem box27686_21_gram119_left_eq : splitChild? row27686Orientation.signs box27686_21_gram107_right 0 0 1 10 (162126409134170) false = box27686_21_gram119_left := by decide +kernel

private def box27686_21_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram107_right 0 0 1 10 (162126409134170) true).map Grid.toRows)
private def box27686_21_gram119_right : Option (Grid 12) := box27686_21_gram119_rightRows.map Grid.ofRows
private theorem box27686_21_gram119_right_eq : splitChild? row27686Orientation.signs box27686_21_gram107_right 0 0 1 10 (162126409134170) true = box27686_21_gram119_right := by decide +kernel

private def box27686_21_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram119_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_21_gram120_run0 : Option (Grid 12) := box27686_21_gram120_run0Rows.map Grid.ofRows
private theorem box27686_21_gram120_run0_eq : (box27686_21_gram119_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_21_gram120_run0 := by decide +kernel

private theorem box27686_21_gram120_run : box27686_21_gram119_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_21_gram120_run0 :=
  box27686_21_gram120_run0_eq

private def box27686_21_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram120_run0 0 0 1 7 (-139263774643869) false).map Grid.toRows)
private def box27686_21_gram120_left : Option (Grid 12) := box27686_21_gram120_leftRows.map Grid.ofRows
private theorem box27686_21_gram120_left_eq : splitChild? row27686Orientation.signs box27686_21_gram120_run0 0 0 1 7 (-139263774643869) false = box27686_21_gram120_left := by decide +kernel

private def box27686_21_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram120_run0 0 0 1 7 (-139263774643869) true).map Grid.toRows)
private def box27686_21_gram120_right : Option (Grid 12) := box27686_21_gram120_rightRows.map Grid.ofRows
private theorem box27686_21_gram120_right_eq : splitChild? row27686Orientation.signs box27686_21_gram120_run0 0 0 1 7 (-139263774643869) true = box27686_21_gram120_right := by decide +kernel

private def box27686_21_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram120_left.bind (run row27686Orientation.signs 13 0x80919831974091409173703140319740a9744371974173417031))).map Grid.toRows)
private def box27686_21_gram121_run0 : Option (Grid 12) := box27686_21_gram121_run0Rows.map Grid.ofRows
private theorem box27686_21_gram121_run0_eq : (box27686_21_gram120_left.bind (run row27686Orientation.signs 13 0x80919831974091409173703140319740a9744371974173417031)) = box27686_21_gram121_run0 := by decide +kernel

private theorem box27686_21_gram121_run : box27686_21_gram120_left.bind (run row27686Orientation.signs 13 0x80919831974091409173703140319740a9744371974173417031) = box27686_21_gram121_run0 :=
  box27686_21_gram121_run0_eq

private def box27686_21_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram121_run0 0 0 1 10 (139263774643868) false).map Grid.toRows)
private def box27686_21_gram121_left : Option (Grid 12) := box27686_21_gram121_leftRows.map Grid.ofRows
private theorem box27686_21_gram121_left_eq : splitChild? row27686Orientation.signs box27686_21_gram121_run0 0 0 1 10 (139263774643868) false = box27686_21_gram121_left := by decide +kernel

private def box27686_21_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram121_run0 0 0 1 10 (139263774643868) true).map Grid.toRows)
private def box27686_21_gram121_right : Option (Grid 12) := box27686_21_gram121_rightRows.map Grid.ofRows
private theorem box27686_21_gram121_right_eq : splitChild? row27686Orientation.signs box27686_21_gram121_run0 0 0 1 10 (139263774643868) true = box27686_21_gram121_right := by decide +kernel

private def box27686_21_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram121_left.bind (run row27686Orientation.signs 5 0xa051a041504154a1a471))).map Grid.toRows)
private def box27686_21_gram122_run0 : Option (Grid 12) := box27686_21_gram122_run0Rows.map Grid.ofRows
private theorem box27686_21_gram122_run0_eq : (box27686_21_gram121_left.bind (run row27686Orientation.signs 5 0xa051a041504154a1a471)) = box27686_21_gram122_run0 := by decide +kernel

private theorem box27686_21_gram122_run : box27686_21_gram121_left.bind (run row27686Orientation.signs 5 0xa051a041504154a1a471) = box27686_21_gram122_run0 :=
  box27686_21_gram122_run0_eq

private def box27686_21_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram122_run0 0 0 1 7 (-150695091889020) false).map Grid.toRows)
private def box27686_21_gram122_left : Option (Grid 12) := box27686_21_gram122_leftRows.map Grid.ofRows
private theorem box27686_21_gram122_left_eq : splitChild? row27686Orientation.signs box27686_21_gram122_run0 0 0 1 7 (-150695091889020) false = box27686_21_gram122_left := by decide +kernel

private def box27686_21_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram122_run0 0 0 1 7 (-150695091889020) true).map Grid.toRows)
private def box27686_21_gram122_right : Option (Grid 12) := box27686_21_gram122_rightRows.map Grid.ofRows
private theorem box27686_21_gram122_right_eq : splitChild? row27686Orientation.signs box27686_21_gram122_run0 0 0 1 7 (-150695091889020) true = box27686_21_gram122_right := by decide +kernel

private def box27686_21_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram122_left.bind (run row27686Orientation.signs 20 0xa09790a4a094a983a341a0417031a4909870a940974087a380a3a9839073a471a371437173417031))).map Grid.toRows)
private def box27686_21_gram123_run0 : Option (Grid 12) := box27686_21_gram123_run0Rows.map Grid.ofRows
private theorem box27686_21_gram123_run0_eq : (box27686_21_gram122_left.bind (run row27686Orientation.signs 20 0xa09790a4a094a983a341a0417031a4909870a940974087a380a3a9839073a471a371437173417031)) = box27686_21_gram123_run0 := by decide +kernel

private theorem box27686_21_gram123_run : box27686_21_gram122_left.bind (run row27686Orientation.signs 20 0xa09790a4a094a983a341a0417031a4909870a940974087a380a3a9839073a471a371437173417031) = box27686_21_gram123_run0 :=
  box27686_21_gram123_run0_eq

def box27686_21_gram123 : Tree 12 := .close 20 0xa09790a4a094a983a341a0417031a4909870a940974087a380a3a9839073a471a371437173417031
private theorem box27686_21_gram123_checked : box27686_21_gram123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram122_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram123_run (by decide +kernel)

private def box27686_21_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram122_right.bind (run row27686Orientation.signs 15 0xa09790a4a094a983a04170319870a940974087a380a3a471a37173417031))).map Grid.toRows)
private def box27686_21_gram124_run0 : Option (Grid 12) := box27686_21_gram124_run0Rows.map Grid.ofRows
private theorem box27686_21_gram124_run0_eq : (box27686_21_gram122_right.bind (run row27686Orientation.signs 15 0xa09790a4a094a983a04170319870a940974087a380a3a471a37173417031)) = box27686_21_gram124_run0 := by decide +kernel

private theorem box27686_21_gram124_run : box27686_21_gram122_right.bind (run row27686Orientation.signs 15 0xa09790a4a094a983a04170319870a940974087a380a3a471a37173417031) = box27686_21_gram124_run0 :=
  box27686_21_gram124_run0_eq

def box27686_21_gram124 : Tree 12 := .close 15 0xa09790a4a094a983a04170319870a940974087a380a3a471a37173417031
private theorem box27686_21_gram124_checked : box27686_21_gram124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram122_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram124_run (by decide +kernel)

def box27686_21_gram122 : Tree 12 := .split 5 0xa051a041504154a1a471 1 7 (-150695091889020) box27686_21_gram123 box27686_21_gram124
private theorem box27686_21_gram122_checked : box27686_21_gram122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram121_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram122_run box27686_21_gram122_left_eq box27686_21_gram122_right_eq box27686_21_gram123_checked box27686_21_gram124_checked

private def box27686_21_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram121_right.bind (run row27686Orientation.signs 2 0xa041a471))).map Grid.toRows)
private def box27686_21_gram125_run0 : Option (Grid 12) := box27686_21_gram125_run0Rows.map Grid.ofRows
private theorem box27686_21_gram125_run0_eq : (box27686_21_gram121_right.bind (run row27686Orientation.signs 2 0xa041a471)) = box27686_21_gram125_run0 := by decide +kernel

private theorem box27686_21_gram125_run : box27686_21_gram121_right.bind (run row27686Orientation.signs 2 0xa041a471) = box27686_21_gram125_run0 :=
  box27686_21_gram125_run0_eq

private def box27686_21_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram125_run0 0 0 1 7 (-150695091889020) false).map Grid.toRows)
private def box27686_21_gram125_left : Option (Grid 12) := box27686_21_gram125_leftRows.map Grid.ofRows
private theorem box27686_21_gram125_left_eq : splitChild? row27686Orientation.signs box27686_21_gram125_run0 0 0 1 7 (-150695091889020) false = box27686_21_gram125_left := by decide +kernel

private def box27686_21_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram125_run0 0 0 1 7 (-150695091889020) true).map Grid.toRows)
private def box27686_21_gram125_right : Option (Grid 12) := box27686_21_gram125_rightRows.map Grid.ofRows
private theorem box27686_21_gram125_right_eq : splitChild? row27686Orientation.signs box27686_21_gram125_run0 0 0 1 7 (-150695091889020) true = box27686_21_gram125_right := by decide +kernel

private def box27686_21_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram125_left.bind (run row27686Orientation.signs 19 0x40a9a9b8ba81a940b198b19391739073b3989873a0419870974087a380a3a471a37173417031))).map Grid.toRows)
private def box27686_21_gram126_run0 : Option (Grid 12) := box27686_21_gram126_run0Rows.map Grid.ofRows
private theorem box27686_21_gram126_run0_eq : (box27686_21_gram125_left.bind (run row27686Orientation.signs 19 0x40a9a9b8ba81a940b198b19391739073b3989873a0419870974087a380a3a471a37173417031)) = box27686_21_gram126_run0 := by decide +kernel

private theorem box27686_21_gram126_run : box27686_21_gram125_left.bind (run row27686Orientation.signs 19 0x40a9a9b8ba81a940b198b19391739073b3989873a0419870974087a380a3a471a37173417031) = box27686_21_gram126_run0 :=
  box27686_21_gram126_run0_eq

def box27686_21_gram126 : Tree 12 := .close 19 0x40a9a9b8ba81a940b198b19391739073b3989873a0419870974087a380a3a471a37173417031
private theorem box27686_21_gram126_checked : box27686_21_gram126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram125_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram126_run (by decide +kernel)

private def box27686_21_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram125_right.bind (run row27686Orientation.signs 26 0x40a9a9b89083a97398738091ba81a9409740b198b193b39898739173a041703140319870974087a380a3a471a371437173417031))).map Grid.toRows)
private def box27686_21_gram127_run0 : Option (Grid 12) := box27686_21_gram127_run0Rows.map Grid.ofRows
private theorem box27686_21_gram127_run0_eq : (box27686_21_gram125_right.bind (run row27686Orientation.signs 26 0x40a9a9b89083a97398738091ba81a9409740b198b193b39898739173a041703140319870974087a380a3a471a371437173417031)) = box27686_21_gram127_run0 := by decide +kernel

private theorem box27686_21_gram127_run : box27686_21_gram125_right.bind (run row27686Orientation.signs 26 0x40a9a9b89083a97398738091ba81a9409740b198b193b39898739173a041703140319870974087a380a3a471a371437173417031) = box27686_21_gram127_run0 :=
  box27686_21_gram127_run0_eq

def box27686_21_gram127 : Tree 12 := .close 26 0x40a9a9b89083a97398738091ba81a9409740b198b193b39898739173a041703140319870974087a380a3a471a371437173417031
private theorem box27686_21_gram127_checked : box27686_21_gram127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram125_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram127_run (by decide +kernel)

def box27686_21_gram125 : Tree 12 := .split 2 0xa041a471 1 7 (-150695091889020) box27686_21_gram126 box27686_21_gram127
private theorem box27686_21_gram125_checked : box27686_21_gram125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram121_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram125_run box27686_21_gram125_left_eq box27686_21_gram125_right_eq box27686_21_gram126_checked box27686_21_gram127_checked

def box27686_21_gram121 : Tree 12 := .split 13 0x80919831974091409173703140319740a9744371974173417031 1 10 (139263774643868) box27686_21_gram122 box27686_21_gram125
private theorem box27686_21_gram121_checked : box27686_21_gram121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram120_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram121_run box27686_21_gram121_left_eq box27686_21_gram121_right_eq box27686_21_gram122_checked box27686_21_gram125_checked

private def box27686_21_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram120_right.bind (run row27686Orientation.signs 15 0x84718793849398719740914087a397417341703140319143a37143717341))).map Grid.toRows)
private def box27686_21_gram128_run0 : Option (Grid 12) := box27686_21_gram128_run0Rows.map Grid.ofRows
private theorem box27686_21_gram128_run0_eq : (box27686_21_gram120_right.bind (run row27686Orientation.signs 15 0x84718793849398719740914087a397417341703140319143a37143717341)) = box27686_21_gram128_run0 := by decide +kernel

private theorem box27686_21_gram128_run : box27686_21_gram120_right.bind (run row27686Orientation.signs 15 0x84718793849398719740914087a397417341703140319143a37143717341) = box27686_21_gram128_run0 :=
  box27686_21_gram128_run0_eq

private def box27686_21_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram128_run0 0 0 1 10 (139263774643868) false).map Grid.toRows)
private def box27686_21_gram128_left : Option (Grid 12) := box27686_21_gram128_leftRows.map Grid.ofRows
private theorem box27686_21_gram128_left_eq : splitChild? row27686Orientation.signs box27686_21_gram128_run0 0 0 1 10 (139263774643868) false = box27686_21_gram128_left := by decide +kernel

private def box27686_21_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram128_run0 0 0 1 10 (139263774643868) true).map Grid.toRows)
private def box27686_21_gram128_right : Option (Grid 12) := box27686_21_gram128_rightRows.map Grid.ofRows
private theorem box27686_21_gram128_right_eq : splitChild? row27686Orientation.signs box27686_21_gram128_run0 0 0 1 10 (139263774643868) true = box27686_21_gram128_right := by decide +kernel

private def box27686_21_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram128_left.bind (run row27686Orientation.signs 8 0x984080a384938091a04198319173a471))).map Grid.toRows)
private def box27686_21_gram129_run0 : Option (Grid 12) := box27686_21_gram129_run0Rows.map Grid.ofRows
private theorem box27686_21_gram129_run0_eq : (box27686_21_gram128_left.bind (run row27686Orientation.signs 8 0x984080a384938091a04198319173a471)) = box27686_21_gram129_run0 := by decide +kernel

private theorem box27686_21_gram129_run : box27686_21_gram128_left.bind (run row27686Orientation.signs 8 0x984080a384938091a04198319173a471) = box27686_21_gram129_run0 :=
  box27686_21_gram129_run0_eq

private def box27686_21_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram129_run0 0 0 1 7 (-127832457398718) false).map Grid.toRows)
private def box27686_21_gram129_left : Option (Grid 12) := box27686_21_gram129_leftRows.map Grid.ofRows
private theorem box27686_21_gram129_left_eq : splitChild? row27686Orientation.signs box27686_21_gram129_run0 0 0 1 7 (-127832457398718) false = box27686_21_gram129_left := by decide +kernel

private def box27686_21_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram129_run0 0 0 1 7 (-127832457398718) true).map Grid.toRows)
private def box27686_21_gram129_right : Option (Grid 12) := box27686_21_gram129_rightRows.map Grid.ofRows
private theorem box27686_21_gram129_right_eq : splitChild? row27686Orientation.signs box27686_21_gram129_run0 0 0 1 7 (-127832457398718) true = box27686_21_gram129_right := by decide +kernel

private def box27686_21_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram129_left.bind (run row27686Orientation.signs 6 0x73a887939743a37143717341))).map Grid.toRows)
private def box27686_21_gram130_run0 : Option (Grid 12) := box27686_21_gram130_run0Rows.map Grid.ofRows
private theorem box27686_21_gram130_run0_eq : (box27686_21_gram129_left.bind (run row27686Orientation.signs 6 0x73a887939743a37143717341)) = box27686_21_gram130_run0 := by decide +kernel

private theorem box27686_21_gram130_run : box27686_21_gram129_left.bind (run row27686Orientation.signs 6 0x73a887939743a37143717341) = box27686_21_gram130_run0 :=
  box27686_21_gram130_run0_eq

def box27686_21_gram130 : Tree 12 := .close 6 0x73a887939743a37143717341
private theorem box27686_21_gram130_checked : box27686_21_gram130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram129_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram130_run (by decide +kernel)

private def box27686_21_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram129_right.bind (run row27686Orientation.signs 6 0x73a887939743a37143717341))).map Grid.toRows)
private def box27686_21_gram131_run0 : Option (Grid 12) := box27686_21_gram131_run0Rows.map Grid.ofRows
private theorem box27686_21_gram131_run0_eq : (box27686_21_gram129_right.bind (run row27686Orientation.signs 6 0x73a887939743a37143717341)) = box27686_21_gram131_run0 := by decide +kernel

private theorem box27686_21_gram131_run : box27686_21_gram129_right.bind (run row27686Orientation.signs 6 0x73a887939743a37143717341) = box27686_21_gram131_run0 :=
  box27686_21_gram131_run0_eq

def box27686_21_gram131 : Tree 12 := .close 6 0x73a887939743a37143717341
private theorem box27686_21_gram131_checked : box27686_21_gram131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram129_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram131_run (by decide +kernel)

def box27686_21_gram129 : Tree 12 := .split 8 0x984080a384938091a04198319173a471 1 7 (-127832457398718) box27686_21_gram130 box27686_21_gram131
private theorem box27686_21_gram129_checked : box27686_21_gram129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram128_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram129_run box27686_21_gram129_left_eq box27686_21_gram129_right_eq box27686_21_gram130_checked box27686_21_gram131_checked

private def box27686_21_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram128_right.bind (run row27686Orientation.signs 10 0x984080a380918471a04187a3917375a1a471a371))).map Grid.toRows)
private def box27686_21_gram132_run0 : Option (Grid 12) := box27686_21_gram132_run0Rows.map Grid.ofRows
private theorem box27686_21_gram132_run0_eq : (box27686_21_gram128_right.bind (run row27686Orientation.signs 10 0x984080a380918471a04187a3917375a1a471a371)) = box27686_21_gram132_run0 := by decide +kernel

private theorem box27686_21_gram132_run : box27686_21_gram128_right.bind (run row27686Orientation.signs 10 0x984080a380918471a04187a3917375a1a471a371) = box27686_21_gram132_run0 :=
  box27686_21_gram132_run0_eq

private def box27686_21_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram132_run0 0 0 1 7 (-127832457398718) false).map Grid.toRows)
private def box27686_21_gram132_left : Option (Grid 12) := box27686_21_gram132_leftRows.map Grid.ofRows
private theorem box27686_21_gram132_left_eq : splitChild? row27686Orientation.signs box27686_21_gram132_run0 0 0 1 7 (-127832457398718) false = box27686_21_gram132_left := by decide +kernel

private def box27686_21_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram132_run0 0 0 1 7 (-127832457398718) true).map Grid.toRows)
private def box27686_21_gram132_right : Option (Grid 12) := box27686_21_gram132_rightRows.map Grid.ofRows
private theorem box27686_21_gram132_right_eq : splitChild? row27686Orientation.signs box27686_21_gram132_run0 0 0 1 7 (-127832457398718) true = box27686_21_gram132_right := by decide +kernel

private def box27686_21_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram132_left.bind (run row27686Orientation.signs 19 0x71a9a9b898739173ba819740b198b193987370314031b39887a3987397439143a37143717341))).map Grid.toRows)
private def box27686_21_gram133_run0 : Option (Grid 12) := box27686_21_gram133_run0Rows.map Grid.ofRows
private theorem box27686_21_gram133_run0_eq : (box27686_21_gram132_left.bind (run row27686Orientation.signs 19 0x71a9a9b898739173ba819740b198b193987370314031b39887a3987397439143a37143717341)) = box27686_21_gram133_run0 := by decide +kernel

private theorem box27686_21_gram133_run : box27686_21_gram132_left.bind (run row27686Orientation.signs 19 0x71a9a9b898739173ba819740b198b193987370314031b39887a3987397439143a37143717341) = box27686_21_gram133_run0 :=
  box27686_21_gram133_run0_eq

def box27686_21_gram133 : Tree 12 := .close 19 0x71a9a9b898739173ba819740b198b193987370314031b39887a3987397439143a37143717341
private theorem box27686_21_gram133_checked : box27686_21_gram133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram132_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram133_run (by decide +kernel)

private def box27686_21_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram132_right.bind (run row27686Orientation.signs 32 0x75b3b7a3b793b573ba90b7a8b398b375b794b0848493b093ba83b783b483a9739873b573a073809197419041b398a387b794917487a387938493a983b78398739173974375a1a37153714371734197317031))).map Grid.toRows)
private def box27686_21_gram134_run0 : Option (Grid 12) := box27686_21_gram134_run0Rows.map Grid.ofRows
private theorem box27686_21_gram134_run0_eq : (box27686_21_gram132_right.bind (run row27686Orientation.signs 32 0x75b3b7a3b793b573ba90b7a8b398b375b794b0848493b093ba83b783b483a9739873b573a073809197419041b398a387b794917487a387938493a983b78398739173974375a1a37153714371734197317031)) = box27686_21_gram134_run0 := by decide +kernel

private def box27686_21_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram134_run0.bind (run row27686Orientation.signs 9 0x75b3b7a3b793b573ba90b7a8b398b375b794))).map Grid.toRows)
private def box27686_21_gram134_run32 : Option (Grid 12) := box27686_21_gram134_run32Rows.map Grid.ofRows
private theorem box27686_21_gram134_run32_eq : (box27686_21_gram134_run0.bind (run row27686Orientation.signs 9 0x75b3b7a3b793b573ba90b7a8b398b375b794)) = box27686_21_gram134_run32 := by decide +kernel

private theorem box27686_21_gram134_run : box27686_21_gram132_right.bind (run row27686Orientation.signs 41 0x75b3b7a3b793b573ba90b7a8b398b375b794b0848493b093ba83b783b483a9739873b573a073809197419041b398a387b794917487a387938493a983b78398739173974375a1a37153714371734197317031) = box27686_21_gram134_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x75b3b7a3b793b573ba90b7a8b398b375b794b0848493b093ba83b783b483a9739873b573a073809197419041b398a387b794917487a387938493a983b78398739173974375a1a37153714371734197317031 box27686_21_gram134_run0_eq (box27686_21_gram134_run32_eq)

def box27686_21_gram134 : Tree 12 := .close 41 0x75b3b7a3b793b573ba90b7a8b398b375b794b0848493b093ba83b783b483a9739873b573a073809197419041b398a387b794917487a387938493a983b78398739173974375a1a37153714371734197317031
private theorem box27686_21_gram134_checked : box27686_21_gram134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram132_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram134_run (by decide +kernel)

def box27686_21_gram132 : Tree 12 := .split 10 0x984080a380918471a04187a3917375a1a471a371 1 7 (-127832457398718) box27686_21_gram133 box27686_21_gram134
private theorem box27686_21_gram132_checked : box27686_21_gram132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram128_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram132_run box27686_21_gram132_left_eq box27686_21_gram132_right_eq box27686_21_gram133_checked box27686_21_gram134_checked

def box27686_21_gram128 : Tree 12 := .split 15 0x84718793849398719740914087a397417341703140319143a37143717341 1 10 (139263774643868) box27686_21_gram129 box27686_21_gram132
private theorem box27686_21_gram128_checked : box27686_21_gram128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram120_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram128_run box27686_21_gram128_left_eq box27686_21_gram128_right_eq box27686_21_gram129_checked box27686_21_gram132_checked

def box27686_21_gram120 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-139263774643869) box27686_21_gram121 box27686_21_gram128
private theorem box27686_21_gram120_checked : box27686_21_gram120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram119_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram120_run box27686_21_gram120_left_eq box27686_21_gram120_right_eq box27686_21_gram121_checked box27686_21_gram128_checked

private def box27686_21_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram119_right.bind (run row27686Orientation.signs 14 0x809191739740974170314031914343717341437571a375a154a1a451))).map Grid.toRows)
private def box27686_21_gram135_run0 : Option (Grid 12) := box27686_21_gram135_run0Rows.map Grid.ofRows
private theorem box27686_21_gram135_run0_eq : (box27686_21_gram119_right.bind (run row27686Orientation.signs 14 0x809191739740974170314031914343717341437571a375a154a1a451)) = box27686_21_gram135_run0 := by decide +kernel

private theorem box27686_21_gram135_run : box27686_21_gram119_right.bind (run row27686Orientation.signs 14 0x809191739740974170314031914343717341437571a375a154a1a451) = box27686_21_gram135_run0 :=
  box27686_21_gram135_run0_eq

private def box27686_21_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram135_run0 0 0 1 10 (184989043624472) false).map Grid.toRows)
private def box27686_21_gram135_left : Option (Grid 12) := box27686_21_gram135_leftRows.map Grid.ofRows
private theorem box27686_21_gram135_left_eq : splitChild? row27686Orientation.signs box27686_21_gram135_run0 0 0 1 10 (184989043624472) false = box27686_21_gram135_left := by decide +kernel

private def box27686_21_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram135_run0 0 0 1 10 (184989043624472) true).map Grid.toRows)
private def box27686_21_gram135_right : Option (Grid 12) := box27686_21_gram135_rightRows.map Grid.ofRows
private theorem box27686_21_gram135_right_eq : splitChild? row27686Orientation.signs box27686_21_gram135_run0 0 0 1 10 (184989043624472) true = box27686_21_gram135_right := by decide +kernel

private def box27686_21_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram135_left.bind (run row27686Orientation.signs 9 0x80a3a031981080a3a341a031a451a341a931))).map Grid.toRows)
private def box27686_21_gram136_run0 : Option (Grid 12) := box27686_21_gram136_run0Rows.map Grid.ofRows
private theorem box27686_21_gram136_run0_eq : (box27686_21_gram135_left.bind (run row27686Orientation.signs 9 0x80a3a031981080a3a341a031a451a341a931)) = box27686_21_gram136_run0 := by decide +kernel

private theorem box27686_21_gram136_run : box27686_21_gram135_left.bind (run row27686Orientation.signs 9 0x80a3a031981080a3a341a031a451a341a931) = box27686_21_gram136_run0 :=
  box27686_21_gram136_run0_eq

private def box27686_21_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram136_run0 0 0 1 7 (-141277555365808) false).map Grid.toRows)
private def box27686_21_gram136_left : Option (Grid 12) := box27686_21_gram136_leftRows.map Grid.ofRows
private theorem box27686_21_gram136_left_eq : splitChild? row27686Orientation.signs box27686_21_gram136_run0 0 0 1 7 (-141277555365808) false = box27686_21_gram136_left := by decide +kernel

private def box27686_21_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram136_run0 0 0 1 7 (-141277555365808) true).map Grid.toRows)
private def box27686_21_gram136_right : Option (Grid 12) := box27686_21_gram136_rightRows.map Grid.ofRows
private theorem box27686_21_gram136_right_eq : splitChild? row27686Orientation.signs box27686_21_gram136_run0 0 0 1 7 (-141277555365808) true = box27686_21_gram136_right := by decide +kernel

private def box27686_21_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram136_left.bind (run row27686Orientation.signs 17 0x73a9a9b8ba81b198b193a97391739740b398987370319870974087a3879373417031))).map Grid.toRows)
private def box27686_21_gram137_run0 : Option (Grid 12) := box27686_21_gram137_run0Rows.map Grid.ofRows
private theorem box27686_21_gram137_run0_eq : (box27686_21_gram136_left.bind (run row27686Orientation.signs 17 0x73a9a9b8ba81b198b193a97391739740b398987370319870974087a3879373417031)) = box27686_21_gram137_run0 := by decide +kernel

private theorem box27686_21_gram137_run : box27686_21_gram136_left.bind (run row27686Orientation.signs 17 0x73a9a9b8ba81b198b193a97391739740b398987370319870974087a3879373417031) = box27686_21_gram137_run0 :=
  box27686_21_gram137_run0_eq

def box27686_21_gram137 : Tree 12 := .close 17 0x73a9a9b8ba81b198b193a97391739740b398987370319870974087a3879373417031
private theorem box27686_21_gram137_checked : box27686_21_gram137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram136_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram137_run (by decide +kernel)

private def box27686_21_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram136_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b8b7a8ba98ba81b19881a78793b193a97398735273917332709740b3989783987370314031981087a3914375a1a37143717341))).map Grid.toRows)
private def box27686_21_gram138_run0 : Option (Grid 12) := box27686_21_gram138_run0Rows.map Grid.ofRows
private theorem box27686_21_gram138_run0_eq : (box27686_21_gram136_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b8b7a8ba98ba81b19881a78793b193a97398735273917332709740b3989783987370314031981087a3914375a1a37143717341)) = box27686_21_gram138_run0 := by decide +kernel

private theorem box27686_21_gram138_run : box27686_21_gram136_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b8b7a8ba98ba81b19881a78793b193a97398735273917332709740b3989783987370314031981087a3914375a1a37143717341) = box27686_21_gram138_run0 :=
  box27686_21_gram138_run0_eq

def box27686_21_gram138 : Tree 12 := .close 32 0x52b6b265b573b273b753b3a9a9b8b7a8ba98ba81b19881a78793b193a97398735273917332709740b3989783987370314031981087a3914375a1a37143717341
private theorem box27686_21_gram138_checked : box27686_21_gram138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram136_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram138_run (by decide +kernel)

def box27686_21_gram136 : Tree 12 := .split 9 0x80a3a031981080a3a341a031a451a341a931 1 7 (-141277555365808) box27686_21_gram137 box27686_21_gram138
private theorem box27686_21_gram136_checked : box27686_21_gram136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram135_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram136_run box27686_21_gram136_left_eq box27686_21_gram136_right_eq box27686_21_gram137_checked box27686_21_gram138_checked

private def box27686_21_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram135_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_21_gram139_run0 : Option (Grid 12) := box27686_21_gram139_run0Rows.map Grid.ofRows
private theorem box27686_21_gram139_run0_eq : (box27686_21_gram135_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_21_gram139_run0 := by decide +kernel

private theorem box27686_21_gram139_run : box27686_21_gram135_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_21_gram139_run0 :=
  box27686_21_gram139_run0_eq

def box27686_21_gram139 : Tree 12 := .close 1 0xa031
private theorem box27686_21_gram139_checked : box27686_21_gram139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram135_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram139_run (by decide +kernel)

def box27686_21_gram135 : Tree 12 := .split 14 0x809191739740974170314031914343717341437571a375a154a1a451 1 10 (184989043624472) box27686_21_gram136 box27686_21_gram139
private theorem box27686_21_gram135_checked : box27686_21_gram135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram119_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram135_run box27686_21_gram135_left_eq box27686_21_gram135_right_eq box27686_21_gram136_checked box27686_21_gram139_checked

def box27686_21_gram119 : Tree 12 := .split 0 0x0 1 10 (162126409134170) box27686_21_gram120 box27686_21_gram135
private theorem box27686_21_gram119_checked : box27686_21_gram119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram107_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram119_run box27686_21_gram119_left_eq box27686_21_gram119_right_eq box27686_21_gram120_checked box27686_21_gram135_checked

def box27686_21_gram107 : Tree 12 := .split 2 0x75a3a073 1 7 (-162126409134171) box27686_21_gram108 box27686_21_gram119
theorem box27686_21_gram107_checked : box27686_21_gram107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram106_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram107_run box27686_21_gram107_left_eq box27686_21_gram107_right_eq box27686_21_gram108_checked box27686_21_gram119_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
