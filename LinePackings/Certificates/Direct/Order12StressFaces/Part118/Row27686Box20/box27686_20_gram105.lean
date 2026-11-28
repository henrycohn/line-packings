module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram104_left.bind (run row27686Orientation.signs 1 0xa073))).map Grid.toRows)
private def box27686_20_gram105_run0 : Option (Grid 12) := box27686_20_gram105_run0Rows.map Grid.ofRows
private theorem box27686_20_gram105_run0_eq : (box27686_20_gram104_left.bind (run row27686Orientation.signs 1 0xa073)) = box27686_20_gram105_run0 := by decide +kernel

private theorem box27686_20_gram105_run : box27686_20_gram104_left.bind (run row27686Orientation.signs 1 0xa073) = box27686_20_gram105_run0 :=
  box27686_20_gram105_run0_eq

private def box27686_20_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram105_run0 0 0 1 10 (161851649837042) false).map Grid.toRows)
private def box27686_20_gram105_left : Option (Grid 12) := box27686_20_gram105_leftRows.map Grid.ofRows
private theorem box27686_20_gram105_left_eq : splitChild? row27686Orientation.signs box27686_20_gram105_run0 0 0 1 10 (161851649837042) false = box27686_20_gram105_left := by decide +kernel

private def box27686_20_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram105_run0 0 0 1 10 (161851649837042) true).map Grid.toRows)
private def box27686_20_gram105_right : Option (Grid 12) := box27686_20_gram105_rightRows.map Grid.ofRows
private theorem box27686_20_gram105_right_eq : splitChild? row27686Orientation.signs box27686_20_gram105_run0 0 0 1 10 (161851649837042) true = box27686_20_gram105_right := by decide +kernel

private theorem box27686_20_gram106_run : box27686_20_gram105_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram105_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram105_left

private def box27686_20_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram105_left 0 0 1 7 (-161851649837043) false).map Grid.toRows)
private def box27686_20_gram106_left : Option (Grid 12) := box27686_20_gram106_leftRows.map Grid.ofRows
private theorem box27686_20_gram106_left_eq : splitChild? row27686Orientation.signs box27686_20_gram105_left 0 0 1 7 (-161851649837043) false = box27686_20_gram106_left := by decide +kernel

private def box27686_20_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram105_left 0 0 1 7 (-161851649837043) true).map Grid.toRows)
private def box27686_20_gram106_right : Option (Grid 12) := box27686_20_gram106_rightRows.map Grid.ofRows
private theorem box27686_20_gram106_right_eq : splitChild? row27686Orientation.signs box27686_20_gram105_left 0 0 1 7 (-161851649837043) true = box27686_20_gram106_right := by decide +kernel

private def box27686_20_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram106_left.bind (run row27686Orientation.signs 4 0x435154a1a4717031))).map Grid.toRows)
private def box27686_20_gram107_run0 : Option (Grid 12) := box27686_20_gram107_run0Rows.map Grid.ofRows
private theorem box27686_20_gram107_run0_eq : (box27686_20_gram106_left.bind (run row27686Orientation.signs 4 0x435154a1a4717031)) = box27686_20_gram107_run0 := by decide +kernel

private theorem box27686_20_gram107_run : box27686_20_gram106_left.bind (run row27686Orientation.signs 4 0x435154a1a4717031) = box27686_20_gram107_run0 :=
  box27686_20_gram107_run0_eq

private def box27686_20_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram107_run0 0 0 3 7 (-53692747327481) false).map Grid.toRows)
private def box27686_20_gram107_left : Option (Grid 12) := box27686_20_gram107_leftRows.map Grid.ofRows
private theorem box27686_20_gram107_left_eq : splitChild? row27686Orientation.signs box27686_20_gram107_run0 0 0 3 7 (-53692747327481) false = box27686_20_gram107_left := by decide +kernel

private def box27686_20_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram107_run0 0 0 3 7 (-53692747327481) true).map Grid.toRows)
private def box27686_20_gram107_right : Option (Grid 12) := box27686_20_gram107_rightRows.map Grid.ofRows
private theorem box27686_20_gram107_right_eq : splitChild? row27686Orientation.signs box27686_20_gram107_run0 0 0 3 7 (-53692747327481) true = box27686_20_gram107_right := by decide +kernel

private def box27686_20_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram107_left.bind (run row27686Orientation.signs 28 0x73a88793734198709740713087a380a3907380917341a0417031a470a37071309173a0737341a04170314031437097407130a47170317130))).map Grid.toRows)
private def box27686_20_gram108_run0 : Option (Grid 12) := box27686_20_gram108_run0Rows.map Grid.ofRows
private theorem box27686_20_gram108_run0_eq : (box27686_20_gram107_left.bind (run row27686Orientation.signs 28 0x73a88793734198709740713087a380a3907380917341a0417031a470a37071309173a0737341a04170314031437097407130a47170317130)) = box27686_20_gram108_run0 := by decide +kernel

private theorem box27686_20_gram108_run : box27686_20_gram107_left.bind (run row27686Orientation.signs 28 0x73a88793734198709740713087a380a3907380917341a0417031a470a37071309173a0737341a04170314031437097407130a47170317130) = box27686_20_gram108_run0 :=
  box27686_20_gram108_run0_eq

def box27686_20_gram108 : Tree 12 := .close 28 0x73a88793734198709740713087a380a3907380917341a0417031a470a37071309173a0737341a04170314031437097407130a47170317130
private theorem box27686_20_gram108_checked : box27686_20_gram108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram107_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram108_run (by decide +kernel)

private def box27686_20_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram107_right.bind (run row27686Orientation.signs 9 0x974090734371703197407130703143707130))).map Grid.toRows)
private def box27686_20_gram109_run0 : Option (Grid 12) := box27686_20_gram109_run0Rows.map Grid.ofRows
private theorem box27686_20_gram109_run0_eq : (box27686_20_gram107_right.bind (run row27686Orientation.signs 9 0x974090734371703197407130703143707130)) = box27686_20_gram109_run0 := by decide +kernel

private theorem box27686_20_gram109_run : box27686_20_gram107_right.bind (run row27686Orientation.signs 9 0x974090734371703197407130703143707130) = box27686_20_gram109_run0 :=
  box27686_20_gram109_run0_eq

private def box27686_20_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram109_run0 0 0 1 10 (138943994674910) false).map Grid.toRows)
private def box27686_20_gram109_left : Option (Grid 12) := box27686_20_gram109_leftRows.map Grid.ofRows
private theorem box27686_20_gram109_left_eq : splitChild? row27686Orientation.signs box27686_20_gram109_run0 0 0 1 10 (138943994674910) false = box27686_20_gram109_left := by decide +kernel

private def box27686_20_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram109_run0 0 0 1 10 (138943994674910) true).map Grid.toRows)
private def box27686_20_gram109_right : Option (Grid 12) := box27686_20_gram109_rightRows.map Grid.ofRows
private theorem box27686_20_gram109_right_eq : splitChild? row27686Orientation.signs box27686_20_gram109_run0 0 0 1 10 (138943994674910) true = box27686_20_gram109_right := by decide +kernel

private def box27686_20_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram109_left.bind (run row27686Orientation.signs 15 0x73a88793987073a880a78793987087a380a3a051a341a041504154a1a471))).map Grid.toRows)
private def box27686_20_gram110_run0 : Option (Grid 12) := box27686_20_gram110_run0Rows.map Grid.ofRows
private theorem box27686_20_gram110_run0_eq : (box27686_20_gram109_left.bind (run row27686Orientation.signs 15 0x73a88793987073a880a78793987087a380a3a051a341a041504154a1a471)) = box27686_20_gram110_run0 := by decide +kernel

private theorem box27686_20_gram110_run : box27686_20_gram109_left.bind (run row27686Orientation.signs 15 0x73a88793987073a880a78793987087a380a3a051a341a041504154a1a471) = box27686_20_gram110_run0 :=
  box27686_20_gram110_run0_eq

def box27686_20_gram110 : Tree 12 := .close 15 0x73a88793987073a880a78793987087a380a3a051a341a041504154a1a471
private theorem box27686_20_gram110_checked : box27686_20_gram110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram109_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram110_run (by decide +kernel)

private def box27686_20_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram109_right.bind (run row27686Orientation.signs 1 0xa041))).map Grid.toRows)
private def box27686_20_gram111_run0 : Option (Grid 12) := box27686_20_gram111_run0Rows.map Grid.ofRows
private theorem box27686_20_gram111_run0_eq : (box27686_20_gram109_right.bind (run row27686Orientation.signs 1 0xa041)) = box27686_20_gram111_run0 := by decide +kernel

private theorem box27686_20_gram111_run : box27686_20_gram109_right.bind (run row27686Orientation.signs 1 0xa041) = box27686_20_gram111_run0 :=
  box27686_20_gram111_run0_eq

private def box27686_20_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram111_run0 0 0 1 7 (-175407447013767) false).map Grid.toRows)
private def box27686_20_gram111_left : Option (Grid 12) := box27686_20_gram111_leftRows.map Grid.ofRows
private theorem box27686_20_gram111_left_eq : splitChild? row27686Orientation.signs box27686_20_gram111_run0 0 0 1 7 (-175407447013767) false = box27686_20_gram111_left := by decide +kernel

private def box27686_20_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram111_run0 0 0 1 7 (-175407447013767) true).map Grid.toRows)
private def box27686_20_gram111_right : Option (Grid 12) := box27686_20_gram111_rightRows.map Grid.ofRows
private theorem box27686_20_gram111_right_eq : splitChild? row27686Orientation.signs box27686_20_gram111_run0 0 0 1 7 (-175407447013767) true = box27686_20_gram111_right := by decide +kernel

private def box27686_20_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram111_left.bind (run row27686Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27686_20_gram112_run0 : Option (Grid 12) := box27686_20_gram112_run0Rows.map Grid.ofRows
private theorem box27686_20_gram112_run0_eq : (box27686_20_gram111_left.bind (run row27686Orientation.signs 1 0x7210)) = box27686_20_gram112_run0 := by decide +kernel

private theorem box27686_20_gram112_run : box27686_20_gram111_left.bind (run row27686Orientation.signs 1 0x7210) = box27686_20_gram112_run0 :=
  box27686_20_gram112_run0_eq

def box27686_20_gram112 : Tree 12 := .close 1 0x7210
private theorem box27686_20_gram112_checked : box27686_20_gram112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram111_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram112_run (by decide +kernel)

private def box27686_20_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram111_right.bind (run row27686Orientation.signs 25 0x73a88793974073a887937031974073a88793703173a88793974073a88793703140319870974087a380a3a371437173417031))).map Grid.toRows)
private def box27686_20_gram113_run0 : Option (Grid 12) := box27686_20_gram113_run0Rows.map Grid.ofRows
private theorem box27686_20_gram113_run0_eq : (box27686_20_gram111_right.bind (run row27686Orientation.signs 25 0x73a88793974073a887937031974073a88793703173a88793974073a88793703140319870974087a380a3a371437173417031)) = box27686_20_gram113_run0 := by decide +kernel

private theorem box27686_20_gram113_run : box27686_20_gram111_right.bind (run row27686Orientation.signs 25 0x73a88793974073a887937031974073a88793703173a88793974073a88793703140319870974087a380a3a371437173417031) = box27686_20_gram113_run0 :=
  box27686_20_gram113_run0_eq

def box27686_20_gram113 : Tree 12 := .close 25 0x73a88793974073a887937031974073a88793703173a88793974073a88793703140319870974087a380a3a371437173417031
private theorem box27686_20_gram113_checked : box27686_20_gram113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram111_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram113_run (by decide +kernel)

def box27686_20_gram111 : Tree 12 := .split 1 0xa041 1 7 (-175407447013767) box27686_20_gram112 box27686_20_gram113
private theorem box27686_20_gram111_checked : box27686_20_gram111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram109_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram111_run box27686_20_gram111_left_eq box27686_20_gram111_right_eq box27686_20_gram112_checked box27686_20_gram113_checked

def box27686_20_gram109 : Tree 12 := .split 9 0x974090734371703197407130703143707130 1 10 (138943994674910) box27686_20_gram110 box27686_20_gram111
private theorem box27686_20_gram109_checked : box27686_20_gram109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram107_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram109_run box27686_20_gram109_left_eq box27686_20_gram109_right_eq box27686_20_gram110_checked box27686_20_gram111_checked

def box27686_20_gram107 : Tree 12 := .split 4 0x435154a1a4717031 3 7 (-53692747327481) box27686_20_gram108 box27686_20_gram109
private theorem box27686_20_gram107_checked : box27686_20_gram107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram106_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram107_run box27686_20_gram107_left_eq box27686_20_gram107_right_eq box27686_20_gram108_checked box27686_20_gram109_checked

private def box27686_20_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram106_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_20_gram114_run0 : Option (Grid 12) := box27686_20_gram114_run0Rows.map Grid.ofRows
private theorem box27686_20_gram114_run0_eq : (box27686_20_gram106_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_20_gram114_run0 := by decide +kernel

private theorem box27686_20_gram114_run : box27686_20_gram106_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_20_gram114_run0 :=
  box27686_20_gram114_run0_eq

private def box27686_20_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram114_run0 0 0 1 7 (-138943994674911) false).map Grid.toRows)
private def box27686_20_gram114_left : Option (Grid 12) := box27686_20_gram114_leftRows.map Grid.ofRows
private theorem box27686_20_gram114_left_eq : splitChild? row27686Orientation.signs box27686_20_gram114_run0 0 0 1 7 (-138943994674911) false = box27686_20_gram114_left := by decide +kernel

private def box27686_20_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram114_run0 0 0 1 7 (-138943994674911) true).map Grid.toRows)
private def box27686_20_gram114_right : Option (Grid 12) := box27686_20_gram114_rightRows.map Grid.ofRows
private theorem box27686_20_gram114_right_eq : splitChild? row27686Orientation.signs box27686_20_gram114_run0 0 0 1 7 (-138943994674911) true = box27686_20_gram114_right := by decide +kernel

private def box27686_20_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram114_left.bind (run row27686Orientation.signs 14 0x80919831917397409140907370319740a94173417031403143719741))).map Grid.toRows)
private def box27686_20_gram115_run0 : Option (Grid 12) := box27686_20_gram115_run0Rows.map Grid.ofRows
private theorem box27686_20_gram115_run0_eq : (box27686_20_gram114_left.bind (run row27686Orientation.signs 14 0x80919831917397409140907370319740a94173417031403143719741)) = box27686_20_gram115_run0 := by decide +kernel

private theorem box27686_20_gram115_run : box27686_20_gram114_left.bind (run row27686Orientation.signs 14 0x80919831917397409140907370319740a94173417031403143719741) = box27686_20_gram115_run0 :=
  box27686_20_gram115_run0_eq

private def box27686_20_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram115_run0 0 0 1 10 (138943994674910) false).map Grid.toRows)
private def box27686_20_gram115_left : Option (Grid 12) := box27686_20_gram115_leftRows.map Grid.ofRows
private theorem box27686_20_gram115_left_eq : splitChild? row27686Orientation.signs box27686_20_gram115_run0 0 0 1 10 (138943994674910) false = box27686_20_gram115_left := by decide +kernel

private def box27686_20_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram115_run0 0 0 1 10 (138943994674910) true).map Grid.toRows)
private def box27686_20_gram115_right : Option (Grid 12) := box27686_20_gram115_rightRows.map Grid.ofRows
private theorem box27686_20_gram115_right_eq : splitChild? row27686Orientation.signs box27686_20_gram115_run0 0 0 1 10 (138943994674910) true = box27686_20_gram115_right := by decide +kernel

private def box27686_20_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram115_left.bind (run row27686Orientation.signs 2 0xa041a471))).map Grid.toRows)
private def box27686_20_gram116_run0 : Option (Grid 12) := box27686_20_gram116_run0Rows.map Grid.ofRows
private theorem box27686_20_gram116_run0_eq : (box27686_20_gram115_left.bind (run row27686Orientation.signs 2 0xa041a471)) = box27686_20_gram116_run0 := by decide +kernel

private theorem box27686_20_gram116_run : box27686_20_gram115_left.bind (run row27686Orientation.signs 2 0xa041a471) = box27686_20_gram116_run0 :=
  box27686_20_gram116_run0_eq

private def box27686_20_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram116_run0 0 0 1 7 (-150397822255977) false).map Grid.toRows)
private def box27686_20_gram116_left : Option (Grid 12) := box27686_20_gram116_leftRows.map Grid.ofRows
private theorem box27686_20_gram116_left_eq : splitChild? row27686Orientation.signs box27686_20_gram116_run0 0 0 1 7 (-150397822255977) false = box27686_20_gram116_left := by decide +kernel

private def box27686_20_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram116_run0 0 0 1 7 (-150397822255977) true).map Grid.toRows)
private def box27686_20_gram116_right : Option (Grid 12) := box27686_20_gram116_rightRows.map Grid.ofRows
private theorem box27686_20_gram116_right_eq : splitChild? row27686Orientation.signs box27686_20_gram116_run0 0 0 1 7 (-150397822255977) true = box27686_20_gram116_right := by decide +kernel

private def box27686_20_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram116_left.bind (run row27686Orientation.signs 16 0xa983a341a490a97098709740a09487a3a983a0839073a471a371437173417031))).map Grid.toRows)
private def box27686_20_gram117_run0 : Option (Grid 12) := box27686_20_gram117_run0Rows.map Grid.ofRows
private theorem box27686_20_gram117_run0_eq : (box27686_20_gram116_left.bind (run row27686Orientation.signs 16 0xa983a341a490a97098709740a09487a3a983a0839073a471a371437173417031)) = box27686_20_gram117_run0 := by decide +kernel

private theorem box27686_20_gram117_run : box27686_20_gram116_left.bind (run row27686Orientation.signs 16 0xa983a341a490a97098709740a09487a3a983a0839073a471a371437173417031) = box27686_20_gram117_run0 :=
  box27686_20_gram117_run0_eq

def box27686_20_gram117 : Tree 12 := .close 16 0xa983a341a490a97098709740a09487a3a983a0839073a471a371437173417031
private theorem box27686_20_gram117_checked : box27686_20_gram117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram116_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram117_run (by decide +kernel)

private def box27686_20_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram116_right.bind (run row27686Orientation.signs 14 0xa983a34198a0a490a940a09480a3a983a0839073a471a37143717341))).map Grid.toRows)
private def box27686_20_gram118_run0 : Option (Grid 12) := box27686_20_gram118_run0Rows.map Grid.ofRows
private theorem box27686_20_gram118_run0_eq : (box27686_20_gram116_right.bind (run row27686Orientation.signs 14 0xa983a34198a0a490a940a09480a3a983a0839073a471a37143717341)) = box27686_20_gram118_run0 := by decide +kernel

private theorem box27686_20_gram118_run : box27686_20_gram116_right.bind (run row27686Orientation.signs 14 0xa983a34198a0a490a940a09480a3a983a0839073a471a37143717341) = box27686_20_gram118_run0 :=
  box27686_20_gram118_run0_eq

def box27686_20_gram118 : Tree 12 := .close 14 0xa983a34198a0a490a940a09480a3a983a0839073a471a37143717341
private theorem box27686_20_gram118_checked : box27686_20_gram118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram116_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram118_run (by decide +kernel)

def box27686_20_gram116 : Tree 12 := .split 2 0xa041a471 1 7 (-150397822255977) box27686_20_gram117 box27686_20_gram118
private theorem box27686_20_gram116_checked : box27686_20_gram116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram115_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram116_run box27686_20_gram116_left_eq box27686_20_gram116_right_eq box27686_20_gram117_checked box27686_20_gram118_checked

private def box27686_20_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram115_right.bind (run row27686Orientation.signs 2 0xa041a471))).map Grid.toRows)
private def box27686_20_gram119_run0 : Option (Grid 12) := box27686_20_gram119_run0Rows.map Grid.ofRows
private theorem box27686_20_gram119_run0_eq : (box27686_20_gram115_right.bind (run row27686Orientation.signs 2 0xa041a471)) = box27686_20_gram119_run0 := by decide +kernel

private theorem box27686_20_gram119_run : box27686_20_gram115_right.bind (run row27686Orientation.signs 2 0xa041a471) = box27686_20_gram119_run0 :=
  box27686_20_gram119_run0_eq

private def box27686_20_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram119_run0 0 0 1 7 (-150397822255977) false).map Grid.toRows)
private def box27686_20_gram119_left : Option (Grid 12) := box27686_20_gram119_leftRows.map Grid.ofRows
private theorem box27686_20_gram119_left_eq : splitChild? row27686Orientation.signs box27686_20_gram119_run0 0 0 1 7 (-150397822255977) false = box27686_20_gram119_left := by decide +kernel

private def box27686_20_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram119_run0 0 0 1 7 (-150397822255977) true).map Grid.toRows)
private def box27686_20_gram119_right : Option (Grid 12) := box27686_20_gram119_rightRows.map Grid.ofRows
private theorem box27686_20_gram119_right_eq : splitChild? row27686Orientation.signs box27686_20_gram119_run0 0 0 1 7 (-150397822255977) true = box27686_20_gram119_right := by decide +kernel

private def box27686_20_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram119_left.bind (run row27686Orientation.signs 17 0x40a9a9b89073ba81a940b198b193b39898739870974087a380a3a471a37173417031))).map Grid.toRows)
private def box27686_20_gram120_run0 : Option (Grid 12) := box27686_20_gram120_run0Rows.map Grid.ofRows
private theorem box27686_20_gram120_run0_eq : (box27686_20_gram119_left.bind (run row27686Orientation.signs 17 0x40a9a9b89073ba81a940b198b193b39898739870974087a380a3a471a37173417031)) = box27686_20_gram120_run0 := by decide +kernel

private theorem box27686_20_gram120_run : box27686_20_gram119_left.bind (run row27686Orientation.signs 17 0x40a9a9b89073ba81a940b198b193b39898739870974087a380a3a471a37173417031) = box27686_20_gram120_run0 :=
  box27686_20_gram120_run0_eq

def box27686_20_gram120 : Tree 12 := .close 17 0x40a9a9b89073ba81a940b198b193b39898739870974087a380a3a471a37173417031
private theorem box27686_20_gram120_checked : box27686_20_gram120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram119_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram120_run (by decide +kernel)

private def box27686_20_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram119_right.bind (run row27686Orientation.signs 17 0x40a9a9b8ba81b198b193b398987391739870a940974087a380a3a471a37173417031))).map Grid.toRows)
private def box27686_20_gram121_run0 : Option (Grid 12) := box27686_20_gram121_run0Rows.map Grid.ofRows
private theorem box27686_20_gram121_run0_eq : (box27686_20_gram119_right.bind (run row27686Orientation.signs 17 0x40a9a9b8ba81b198b193b398987391739870a940974087a380a3a471a37173417031)) = box27686_20_gram121_run0 := by decide +kernel

private theorem box27686_20_gram121_run : box27686_20_gram119_right.bind (run row27686Orientation.signs 17 0x40a9a9b8ba81b198b193b398987391739870a940974087a380a3a471a37173417031) = box27686_20_gram121_run0 :=
  box27686_20_gram121_run0_eq

def box27686_20_gram121 : Tree 12 := .close 17 0x40a9a9b8ba81b198b193b398987391739870a940974087a380a3a471a37173417031
private theorem box27686_20_gram121_checked : box27686_20_gram121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram119_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram121_run (by decide +kernel)

def box27686_20_gram119 : Tree 12 := .split 2 0xa041a471 1 7 (-150397822255977) box27686_20_gram120 box27686_20_gram121
private theorem box27686_20_gram119_checked : box27686_20_gram119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram115_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram119_run box27686_20_gram119_left_eq box27686_20_gram119_right_eq box27686_20_gram120_checked box27686_20_gram121_checked

def box27686_20_gram115 : Tree 12 := .split 14 0x80919831917397409140907370319740a94173417031403143719741 1 10 (138943994674910) box27686_20_gram116 box27686_20_gram119
private theorem box27686_20_gram115_checked : box27686_20_gram115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram114_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram115_run box27686_20_gram115_left_eq box27686_20_gram115_right_eq box27686_20_gram116_checked box27686_20_gram119_checked

private def box27686_20_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram114_right.bind (run row27686Orientation.signs 6 0x403191434371974173417031))).map Grid.toRows)
private def box27686_20_gram122_run0 : Option (Grid 12) := box27686_20_gram122_run0Rows.map Grid.ofRows
private theorem box27686_20_gram122_run0_eq : (box27686_20_gram114_right.bind (run row27686Orientation.signs 6 0x403191434371974173417031)) = box27686_20_gram122_run0 := by decide +kernel

private theorem box27686_20_gram122_run : box27686_20_gram114_right.bind (run row27686Orientation.signs 6 0x403191434371974173417031) = box27686_20_gram122_run0 :=
  box27686_20_gram122_run0_eq

private def box27686_20_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram122_run0 0 0 1 10 (138943994674910) false).map Grid.toRows)
private def box27686_20_gram122_left : Option (Grid 12) := box27686_20_gram122_leftRows.map Grid.ofRows
private theorem box27686_20_gram122_left_eq : splitChild? row27686Orientation.signs box27686_20_gram122_run0 0 0 1 10 (138943994674910) false = box27686_20_gram122_left := by decide +kernel

private def box27686_20_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram122_run0 0 0 1 10 (138943994674910) true).map Grid.toRows)
private def box27686_20_gram122_right : Option (Grid 12) := box27686_20_gram122_rightRows.map Grid.ofRows
private theorem box27686_20_gram122_right_eq : splitChild? row27686Orientation.signs box27686_20_gram122_run0 0 0 1 10 (138943994674910) true = box27686_20_gram122_right := by decide +kernel

private def box27686_20_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram122_left.bind (run row27686Orientation.signs 13 0x98408091847187a380a387938493a341a04198319173a4719740))).map Grid.toRows)
private def box27686_20_gram123_run0 : Option (Grid 12) := box27686_20_gram123_run0Rows.map Grid.ofRows
private theorem box27686_20_gram123_run0_eq : (box27686_20_gram122_left.bind (run row27686Orientation.signs 13 0x98408091847187a380a387938493a341a04198319173a4719740)) = box27686_20_gram123_run0 := by decide +kernel

private theorem box27686_20_gram123_run : box27686_20_gram122_left.bind (run row27686Orientation.signs 13 0x98408091847187a380a387938493a341a04198319173a4719740) = box27686_20_gram123_run0 :=
  box27686_20_gram123_run0_eq

private def box27686_20_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram123_run0 0 0 1 7 (-127490167093845) false).map Grid.toRows)
private def box27686_20_gram123_left : Option (Grid 12) := box27686_20_gram123_leftRows.map Grid.ofRows
private theorem box27686_20_gram123_left_eq : splitChild? row27686Orientation.signs box27686_20_gram123_run0 0 0 1 7 (-127490167093845) false = box27686_20_gram123_left := by decide +kernel

private def box27686_20_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram123_run0 0 0 1 7 (-127490167093845) true).map Grid.toRows)
private def box27686_20_gram123_right : Option (Grid 12) := box27686_20_gram123_rightRows.map Grid.ofRows
private theorem box27686_20_gram123_right_eq : splitChild? row27686Orientation.signs box27686_20_gram123_run0 0 0 1 7 (-127490167093845) true = box27686_20_gram123_right := by decide +kernel

private def box27686_20_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram123_left.bind (run row27686Orientation.signs 6 0x73a887939743a37143717341))).map Grid.toRows)
private def box27686_20_gram124_run0 : Option (Grid 12) := box27686_20_gram124_run0Rows.map Grid.ofRows
private theorem box27686_20_gram124_run0_eq : (box27686_20_gram123_left.bind (run row27686Orientation.signs 6 0x73a887939743a37143717341)) = box27686_20_gram124_run0 := by decide +kernel

private theorem box27686_20_gram124_run : box27686_20_gram123_left.bind (run row27686Orientation.signs 6 0x73a887939743a37143717341) = box27686_20_gram124_run0 :=
  box27686_20_gram124_run0_eq

def box27686_20_gram124 : Tree 12 := .close 6 0x73a887939743a37143717341
private theorem box27686_20_gram124_checked : box27686_20_gram124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram123_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram124_run (by decide +kernel)

private def box27686_20_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram123_right.bind (run row27686Orientation.signs 2 0x41737341))).map Grid.toRows)
private def box27686_20_gram125_run0 : Option (Grid 12) := box27686_20_gram125_run0Rows.map Grid.ofRows
private theorem box27686_20_gram125_run0_eq : (box27686_20_gram123_right.bind (run row27686Orientation.signs 2 0x41737341)) = box27686_20_gram125_run0 := by decide +kernel

private theorem box27686_20_gram125_run : box27686_20_gram123_right.bind (run row27686Orientation.signs 2 0x41737341) = box27686_20_gram125_run0 :=
  box27686_20_gram125_run0_eq

def box27686_20_gram125 : Tree 12 := .close 2 0x41737341
private theorem box27686_20_gram125_checked : box27686_20_gram125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram123_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram125_run (by decide +kernel)

def box27686_20_gram123 : Tree 12 := .split 13 0x98408091847187a380a387938493a341a04198319173a4719740 1 7 (-127490167093845) box27686_20_gram124 box27686_20_gram125
private theorem box27686_20_gram123_checked : box27686_20_gram123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram122_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram123_run box27686_20_gram123_left_eq box27686_20_gram123_right_eq box27686_20_gram124_checked box27686_20_gram125_checked

private def box27686_20_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram122_right.bind (run row27686Orientation.signs 15 0x984080918493984080a391738471a04187a387938493a471a37198319740))).map Grid.toRows)
private def box27686_20_gram126_run0 : Option (Grid 12) := box27686_20_gram126_run0Rows.map Grid.ofRows
private theorem box27686_20_gram126_run0_eq : (box27686_20_gram122_right.bind (run row27686Orientation.signs 15 0x984080918493984080a391738471a04187a387938493a471a37198319740)) = box27686_20_gram126_run0 := by decide +kernel

private theorem box27686_20_gram126_run : box27686_20_gram122_right.bind (run row27686Orientation.signs 15 0x984080918493984080a391738471a04187a387938493a471a37198319740) = box27686_20_gram126_run0 :=
  box27686_20_gram126_run0_eq

private def box27686_20_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram126_run0 0 0 1 7 (-127490167093845) false).map Grid.toRows)
private def box27686_20_gram126_left : Option (Grid 12) := box27686_20_gram126_leftRows.map Grid.ofRows
private theorem box27686_20_gram126_left_eq : splitChild? row27686Orientation.signs box27686_20_gram126_run0 0 0 1 7 (-127490167093845) false = box27686_20_gram126_left := by decide +kernel

private def box27686_20_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram126_run0 0 0 1 7 (-127490167093845) true).map Grid.toRows)
private def box27686_20_gram126_right : Option (Grid 12) := box27686_20_gram126_rightRows.map Grid.ofRows
private theorem box27686_20_gram126_right_eq : splitChild? row27686Orientation.signs box27686_20_gram126_run0 0 0 1 7 (-127490167093845) true = box27686_20_gram126_right := by decide +kernel

private def box27686_20_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram126_left.bind (run row27686Orientation.signs 18 0x71a9a9b898739173ba819740b19887a3b19370314031b398987391739743a37143717341))).map Grid.toRows)
private def box27686_20_gram127_run0 : Option (Grid 12) := box27686_20_gram127_run0Rows.map Grid.ofRows
private theorem box27686_20_gram127_run0_eq : (box27686_20_gram126_left.bind (run row27686Orientation.signs 18 0x71a9a9b898739173ba819740b19887a3b19370314031b398987391739743a37143717341)) = box27686_20_gram127_run0 := by decide +kernel

private theorem box27686_20_gram127_run : box27686_20_gram126_left.bind (run row27686Orientation.signs 18 0x71a9a9b898739173ba819740b19887a3b19370314031b398987391739743a37143717341) = box27686_20_gram127_run0 :=
  box27686_20_gram127_run0_eq

def box27686_20_gram127 : Tree 12 := .close 18 0x71a9a9b898739173ba819740b19887a3b19370314031b398987391739743a37143717341
private theorem box27686_20_gram127_checked : box27686_20_gram127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram126_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram127_run (by decide +kernel)

private def box27686_20_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram126_right.bind (run row27686Orientation.signs 2 0x41737341))).map Grid.toRows)
private def box27686_20_gram128_run0 : Option (Grid 12) := box27686_20_gram128_run0Rows.map Grid.ofRows
private theorem box27686_20_gram128_run0_eq : (box27686_20_gram126_right.bind (run row27686Orientation.signs 2 0x41737341)) = box27686_20_gram128_run0 := by decide +kernel

private theorem box27686_20_gram128_run : box27686_20_gram126_right.bind (run row27686Orientation.signs 2 0x41737341) = box27686_20_gram128_run0 :=
  box27686_20_gram128_run0_eq

def box27686_20_gram128 : Tree 12 := .close 2 0x41737341
private theorem box27686_20_gram128_checked : box27686_20_gram128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram126_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram128_run (by decide +kernel)

def box27686_20_gram126 : Tree 12 := .split 15 0x984080918493984080a391738471a04187a387938493a471a37198319740 1 7 (-127490167093845) box27686_20_gram127 box27686_20_gram128
private theorem box27686_20_gram126_checked : box27686_20_gram126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram122_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram126_run box27686_20_gram126_left_eq box27686_20_gram126_right_eq box27686_20_gram127_checked box27686_20_gram128_checked

def box27686_20_gram122 : Tree 12 := .split 6 0x403191434371974173417031 1 10 (138943994674910) box27686_20_gram123 box27686_20_gram126
private theorem box27686_20_gram122_checked : box27686_20_gram122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram114_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram122_run box27686_20_gram122_left_eq box27686_20_gram122_right_eq box27686_20_gram123_checked box27686_20_gram126_checked

def box27686_20_gram114 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-138943994674911) box27686_20_gram115 box27686_20_gram122
private theorem box27686_20_gram114_checked : box27686_20_gram114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram106_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram114_run box27686_20_gram114_left_eq box27686_20_gram114_right_eq box27686_20_gram115_checked box27686_20_gram122_checked

def box27686_20_gram106 : Tree 12 := .split 0 0x0 1 7 (-161851649837043) box27686_20_gram107 box27686_20_gram114
private theorem box27686_20_gram106_checked : box27686_20_gram106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram105_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram106_run box27686_20_gram106_left_eq box27686_20_gram106_right_eq box27686_20_gram107_checked box27686_20_gram114_checked

private def box27686_20_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram105_right.bind (run row27686Orientation.signs 5 0xa931a03175a371a3a351))).map Grid.toRows)
private def box27686_20_gram129_run0 : Option (Grid 12) := box27686_20_gram129_run0Rows.map Grid.ofRows
private theorem box27686_20_gram129_run0_eq : (box27686_20_gram105_right.bind (run row27686Orientation.signs 5 0xa931a03175a371a3a351)) = box27686_20_gram129_run0 := by decide +kernel

private theorem box27686_20_gram129_run : box27686_20_gram105_right.bind (run row27686Orientation.signs 5 0xa931a03175a371a3a351) = box27686_20_gram129_run0 :=
  box27686_20_gram129_run0_eq

private def box27686_20_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram129_run0 0 0 1 7 (-162896190814940) false).map Grid.toRows)
private def box27686_20_gram129_left : Option (Grid 12) := box27686_20_gram129_leftRows.map Grid.ofRows
private theorem box27686_20_gram129_left_eq : splitChild? row27686Orientation.signs box27686_20_gram129_run0 0 0 1 7 (-162896190814940) false = box27686_20_gram129_left := by decide +kernel

private def box27686_20_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram129_run0 0 0 1 7 (-162896190814940) true).map Grid.toRows)
private def box27686_20_gram129_right : Option (Grid 12) := box27686_20_gram129_rightRows.map Grid.ofRows
private theorem box27686_20_gram129_right_eq : splitChild? row27686Orientation.signs box27686_20_gram129_run0 0 0 1 7 (-162896190814940) true = box27686_20_gram129_right := by decide +kernel

private def box27686_20_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram129_left.bind (run row27686Orientation.signs 5 0xa9404375a47154717041))).map Grid.toRows)
private def box27686_20_gram130_run0 : Option (Grid 12) := box27686_20_gram130_run0Rows.map Grid.ofRows
private theorem box27686_20_gram130_run0_eq : (box27686_20_gram129_left.bind (run row27686Orientation.signs 5 0xa9404375a47154717041)) = box27686_20_gram130_run0 := by decide +kernel

private theorem box27686_20_gram130_run : box27686_20_gram129_left.bind (run row27686Orientation.signs 5 0xa9404375a47154717041) = box27686_20_gram130_run0 :=
  box27686_20_gram130_run0_eq

private def box27686_20_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram130_run0 0 0 3 7 (-53692747327481) false).map Grid.toRows)
private def box27686_20_gram130_left : Option (Grid 12) := box27686_20_gram130_leftRows.map Grid.ofRows
private theorem box27686_20_gram130_left_eq : splitChild? row27686Orientation.signs box27686_20_gram130_run0 0 0 3 7 (-53692747327481) false = box27686_20_gram130_left := by decide +kernel

private def box27686_20_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram130_run0 0 0 3 7 (-53692747327481) true).map Grid.toRows)
private def box27686_20_gram130_right : Option (Grid 12) := box27686_20_gram130_rightRows.map Grid.ofRows
private theorem box27686_20_gram130_right_eq : splitChild? row27686Orientation.signs box27686_20_gram130_run0 0 0 3 7 (-53692747327481) true = box27686_20_gram130_right := by decide +kernel

private def box27686_20_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram130_left.bind (run row27686Orientation.signs 17 0x41734371713073a887937341703198709740713087a380a373417031403143707130))).map Grid.toRows)
private def box27686_20_gram131_run0 : Option (Grid 12) := box27686_20_gram131_run0Rows.map Grid.ofRows
private theorem box27686_20_gram131_run0_eq : (box27686_20_gram130_left.bind (run row27686Orientation.signs 17 0x41734371713073a887937341703198709740713087a380a373417031403143707130)) = box27686_20_gram131_run0 := by decide +kernel

private theorem box27686_20_gram131_run : box27686_20_gram130_left.bind (run row27686Orientation.signs 17 0x41734371713073a887937341703198709740713087a380a373417031403143707130) = box27686_20_gram131_run0 :=
  box27686_20_gram131_run0_eq

def box27686_20_gram131 : Tree 12 := .close 17 0x41734371713073a887937341703198709740713087a380a373417031403143707130
private theorem box27686_20_gram131_checked : box27686_20_gram131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram130_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram131_run (by decide +kernel)

private def box27686_20_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram130_right.bind (run row27686Orientation.signs 16 0x73a9a9b8ba81b198b193b398a9739873917398709740713087a380a370317130))).map Grid.toRows)
private def box27686_20_gram132_run0 : Option (Grid 12) := box27686_20_gram132_run0Rows.map Grid.ofRows
private theorem box27686_20_gram132_run0_eq : (box27686_20_gram130_right.bind (run row27686Orientation.signs 16 0x73a9a9b8ba81b198b193b398a9739873917398709740713087a380a370317130)) = box27686_20_gram132_run0 := by decide +kernel

private theorem box27686_20_gram132_run : box27686_20_gram130_right.bind (run row27686Orientation.signs 16 0x73a9a9b8ba81b198b193b398a9739873917398709740713087a380a370317130) = box27686_20_gram132_run0 :=
  box27686_20_gram132_run0_eq

def box27686_20_gram132 : Tree 12 := .close 16 0x73a9a9b8ba81b198b193b398a9739873917398709740713087a380a370317130
private theorem box27686_20_gram132_checked : box27686_20_gram132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram130_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram132_run (by decide +kernel)

def box27686_20_gram130 : Tree 12 := .split 5 0xa9404375a47154717041 3 7 (-53692747327481) box27686_20_gram131 box27686_20_gram132
private theorem box27686_20_gram130_checked : box27686_20_gram130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram129_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram130_run box27686_20_gram130_left_eq box27686_20_gram130_right_eq box27686_20_gram131_checked box27686_20_gram132_checked

private def box27686_20_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram129_right.bind (run row27686Orientation.signs 6 0x974191434371734143755471))).map Grid.toRows)
private def box27686_20_gram133_run0 : Option (Grid 12) := box27686_20_gram133_run0Rows.map Grid.ofRows
private theorem box27686_20_gram133_run0_eq : (box27686_20_gram129_right.bind (run row27686Orientation.signs 6 0x974191434371734143755471)) = box27686_20_gram133_run0 := by decide +kernel

private theorem box27686_20_gram133_run : box27686_20_gram129_right.bind (run row27686Orientation.signs 6 0x974191434371734143755471) = box27686_20_gram133_run0 :=
  box27686_20_gram133_run0_eq

private def box27686_20_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram133_run0 0 0 1 10 (184759304999174) false).map Grid.toRows)
private def box27686_20_gram133_left : Option (Grid 12) := box27686_20_gram133_leftRows.map Grid.ofRows
private theorem box27686_20_gram133_left_eq : splitChild? row27686Orientation.signs box27686_20_gram133_run0 0 0 1 10 (184759304999174) false = box27686_20_gram133_left := by decide +kernel

private def box27686_20_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram133_run0 0 0 1 10 (184759304999174) true).map Grid.toRows)
private def box27686_20_gram133_right : Option (Grid 12) := box27686_20_gram133_rightRows.map Grid.ofRows
private theorem box27686_20_gram133_right_eq : splitChild? row27686Orientation.signs box27686_20_gram133_run0 0 0 1 10 (184759304999174) true = box27686_20_gram133_right := by decide +kernel

private def box27686_20_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram133_left.bind (run row27686Orientation.signs 2 0xa931a031))).map Grid.toRows)
private def box27686_20_gram134_run0 : Option (Grid 12) := box27686_20_gram134_run0Rows.map Grid.ofRows
private theorem box27686_20_gram134_run0_eq : (box27686_20_gram133_left.bind (run row27686Orientation.signs 2 0xa931a031)) = box27686_20_gram134_run0 := by decide +kernel

private theorem box27686_20_gram134_run : box27686_20_gram133_left.bind (run row27686Orientation.signs 2 0xa931a031) = box27686_20_gram134_run0 :=
  box27686_20_gram134_run0_eq

private def box27686_20_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram134_run0 0 0 1 7 (-140510806141757) false).map Grid.toRows)
private def box27686_20_gram134_left : Option (Grid 12) := box27686_20_gram134_leftRows.map Grid.ofRows
private theorem box27686_20_gram134_left_eq : splitChild? row27686Orientation.signs box27686_20_gram134_run0 0 0 1 7 (-140510806141757) false = box27686_20_gram134_left := by decide +kernel

private def box27686_20_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram134_run0 0 0 1 7 (-140510806141757) true).map Grid.toRows)
private def box27686_20_gram134_right : Option (Grid 12) := box27686_20_gram134_rightRows.map Grid.ofRows
private theorem box27686_20_gram134_right_eq : splitChild? row27686Orientation.signs box27686_20_gram134_run0 0 0 1 7 (-140510806141757) true = box27686_20_gram134_right := by decide +kernel

private def box27686_20_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram134_left.bind (run row27686Orientation.signs 19 0x73a9a9b8ba81b198b193b398a973987391739870974087a380a3a04170314031a940a4717341))).map Grid.toRows)
private def box27686_20_gram135_run0 : Option (Grid 12) := box27686_20_gram135_run0Rows.map Grid.ofRows
private theorem box27686_20_gram135_run0_eq : (box27686_20_gram134_left.bind (run row27686Orientation.signs 19 0x73a9a9b8ba81b198b193b398a973987391739870974087a380a3a04170314031a940a4717341)) = box27686_20_gram135_run0 := by decide +kernel

private theorem box27686_20_gram135_run : box27686_20_gram134_left.bind (run row27686Orientation.signs 19 0x73a9a9b8ba81b198b193b398a973987391739870974087a380a3a04170314031a940a4717341) = box27686_20_gram135_run0 :=
  box27686_20_gram135_run0_eq

def box27686_20_gram135 : Tree 12 := .close 19 0x73a9a9b8ba81b198b193b398a973987391739870974087a380a3a04170314031a940a4717341
private theorem box27686_20_gram135_checked : box27686_20_gram135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram134_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram135_run (by decide +kernel)

private def box27686_20_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram134_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b8b7a8ba9852b6b375b7a3b573ba81b781b7a8b398b19881a78793b193ba83a97398735273917332709740b398908398738091703140319740981097a387a380a3a983914375a1a371437173417031))).map Grid.toRows)
private def box27686_20_gram136_run0 : Option (Grid 12) := box27686_20_gram136_run0Rows.map Grid.ofRows
private theorem box27686_20_gram136_run0_eq : (box27686_20_gram134_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b8b7a8ba9852b6b375b7a3b573ba81b781b7a8b398b19881a78793b193ba83a97398735273917332709740b398908398738091703140319740981097a387a380a3a983914375a1a371437173417031)) = box27686_20_gram136_run0 := by decide +kernel

private def box27686_20_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram136_run0.bind (run row27686Orientation.signs 14 0x52b6b265b573b273b753b3a9a9b8b7a8ba9852b6b375b7a3b573ba81))).map Grid.toRows)
private def box27686_20_gram136_run32 : Option (Grid 12) := box27686_20_gram136_run32Rows.map Grid.ofRows
private theorem box27686_20_gram136_run32_eq : (box27686_20_gram136_run0.bind (run row27686Orientation.signs 14 0x52b6b265b573b273b753b3a9a9b8b7a8ba9852b6b375b7a3b573ba81)) = box27686_20_gram136_run32 := by decide +kernel

private theorem box27686_20_gram136_run : box27686_20_gram134_right.bind (run row27686Orientation.signs 46 0x52b6b265b573b273b753b3a9a9b8b7a8ba9852b6b375b7a3b573ba81b781b7a8b398b19881a78793b193ba83a97398735273917332709740b398908398738091703140319740981097a387a380a3a983914375a1a371437173417031) = box27686_20_gram136_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x52b6b265b573b273b753b3a9a9b8b7a8ba9852b6b375b7a3b573ba81b781b7a8b398b19881a78793b193ba83a97398735273917332709740b398908398738091703140319740981097a387a380a3a983914375a1a371437173417031 box27686_20_gram136_run0_eq (box27686_20_gram136_run32_eq)

def box27686_20_gram136 : Tree 12 := .close 46 0x52b6b265b573b273b753b3a9a9b8b7a8ba9852b6b375b7a3b573ba81b781b7a8b398b19881a78793b193ba83a97398735273917332709740b398908398738091703140319740981097a387a380a3a983914375a1a371437173417031
private theorem box27686_20_gram136_checked : box27686_20_gram136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram134_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram136_run (by decide +kernel)

def box27686_20_gram134 : Tree 12 := .split 2 0xa931a031 1 7 (-140510806141757) box27686_20_gram135 box27686_20_gram136
private theorem box27686_20_gram134_checked : box27686_20_gram134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram133_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram134_run box27686_20_gram134_left_eq box27686_20_gram134_right_eq box27686_20_gram135_checked box27686_20_gram136_checked

private def box27686_20_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram133_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_20_gram137_run0 : Option (Grid 12) := box27686_20_gram137_run0Rows.map Grid.ofRows
private theorem box27686_20_gram137_run0_eq : (box27686_20_gram133_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_20_gram137_run0 := by decide +kernel

private theorem box27686_20_gram137_run : box27686_20_gram133_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_20_gram137_run0 :=
  box27686_20_gram137_run0_eq

def box27686_20_gram137 : Tree 12 := .close 1 0xa031
private theorem box27686_20_gram137_checked : box27686_20_gram137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram133_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram137_run (by decide +kernel)

def box27686_20_gram133 : Tree 12 := .split 6 0x974191434371734143755471 1 10 (184759304999174) box27686_20_gram134 box27686_20_gram137
private theorem box27686_20_gram133_checked : box27686_20_gram133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram129_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram133_run box27686_20_gram133_left_eq box27686_20_gram133_right_eq box27686_20_gram134_checked box27686_20_gram137_checked

def box27686_20_gram129 : Tree 12 := .split 5 0xa931a03175a371a3a351 1 7 (-162896190814940) box27686_20_gram130 box27686_20_gram133
private theorem box27686_20_gram129_checked : box27686_20_gram129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram105_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram129_run box27686_20_gram129_left_eq box27686_20_gram129_right_eq box27686_20_gram130_checked box27686_20_gram133_checked

def box27686_20_gram105 : Tree 12 := .split 1 0xa073 1 10 (161851649837042) box27686_20_gram106 box27686_20_gram129
theorem box27686_20_gram105_checked : box27686_20_gram105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram104_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram105_run box27686_20_gram105_left_eq box27686_20_gram105_right_eq box27686_20_gram106_checked box27686_20_gram129_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
