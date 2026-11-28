module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_19_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram104_left.bind (run row27686Orientation.signs 2 0x75a3a073))).map Grid.toRows)
private def box27686_19_gram105_run0 : Option (Grid 12) := box27686_19_gram105_run0Rows.map Grid.ofRows
private theorem box27686_19_gram105_run0_eq : (box27686_19_gram104_left.bind (run row27686Orientation.signs 2 0x75a3a073)) = box27686_19_gram105_run0 := by decide +kernel

private theorem box27686_19_gram105_run : box27686_19_gram104_left.bind (run row27686Orientation.signs 2 0x75a3a073) = box27686_19_gram105_run0 :=
  box27686_19_gram105_run0_eq

private def box27686_19_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram105_run0 0 0 1 10 (161577011761072) false).map Grid.toRows)
private def box27686_19_gram105_left : Option (Grid 12) := box27686_19_gram105_leftRows.map Grid.ofRows
private theorem box27686_19_gram105_left_eq : splitChild? row27686Orientation.signs box27686_19_gram105_run0 0 0 1 10 (161577011761072) false = box27686_19_gram105_left := by decide +kernel

private def box27686_19_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram105_run0 0 0 1 10 (161577011761072) true).map Grid.toRows)
private def box27686_19_gram105_right : Option (Grid 12) := box27686_19_gram105_rightRows.map Grid.ofRows
private theorem box27686_19_gram105_right_eq : splitChild? row27686Orientation.signs box27686_19_gram105_run0 0 0 1 10 (161577011761072) true = box27686_19_gram105_right := by decide +kernel

private theorem box27686_19_gram106_run : box27686_19_gram105_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram105_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram105_left

private def box27686_19_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram105_left 0 0 1 7 (-161577011761073) false).map Grid.toRows)
private def box27686_19_gram106_left : Option (Grid 12) := box27686_19_gram106_leftRows.map Grid.ofRows
private theorem box27686_19_gram106_left_eq : splitChild? row27686Orientation.signs box27686_19_gram105_left 0 0 1 7 (-161577011761073) false = box27686_19_gram106_left := by decide +kernel

private def box27686_19_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram105_left 0 0 1 7 (-161577011761073) true).map Grid.toRows)
private def box27686_19_gram106_right : Option (Grid 12) := box27686_19_gram106_rightRows.map Grid.ofRows
private theorem box27686_19_gram106_right_eq : splitChild? row27686Orientation.signs box27686_19_gram105_left 0 0 1 7 (-161577011761073) true = box27686_19_gram106_right := by decide +kernel

private def box27686_19_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram106_left.bind (run row27686Orientation.signs 5 0x4351a04154a1a4717031))).map Grid.toRows)
private def box27686_19_gram107_run0 : Option (Grid 12) := box27686_19_gram107_run0Rows.map Grid.ofRows
private theorem box27686_19_gram107_run0_eq : (box27686_19_gram106_left.bind (run row27686Orientation.signs 5 0x4351a04154a1a4717031)) = box27686_19_gram107_run0 := by decide +kernel

private theorem box27686_19_gram107_run : box27686_19_gram106_left.bind (run row27686Orientation.signs 5 0x4351a04154a1a4717031) = box27686_19_gram107_run0 :=
  box27686_19_gram107_run0_eq

private def box27686_19_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram107_run0 0 0 3 7 (-54195792629854) false).map Grid.toRows)
private def box27686_19_gram107_left : Option (Grid 12) := box27686_19_gram107_leftRows.map Grid.ofRows
private theorem box27686_19_gram107_left_eq : splitChild? row27686Orientation.signs box27686_19_gram107_run0 0 0 3 7 (-54195792629854) false = box27686_19_gram107_left := by decide +kernel

private def box27686_19_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram107_run0 0 0 3 7 (-54195792629854) true).map Grid.toRows)
private def box27686_19_gram107_right : Option (Grid 12) := box27686_19_gram107_rightRows.map Grid.ofRows
private theorem box27686_19_gram107_right_eq : splitChild? row27686Orientation.signs box27686_19_gram107_run0 0 0 3 7 (-54195792629854) true = box27686_19_gram107_right := by decide +kernel

private def box27686_19_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram107_left.bind (run row27686Orientation.signs 25 0x73a88793734198709740713087a380a3907373417031a370974071307341a04170314031a47043707130a073807370317130))).map Grid.toRows)
private def box27686_19_gram108_run0 : Option (Grid 12) := box27686_19_gram108_run0Rows.map Grid.ofRows
private theorem box27686_19_gram108_run0_eq : (box27686_19_gram107_left.bind (run row27686Orientation.signs 25 0x73a88793734198709740713087a380a3907373417031a370974071307341a04170314031a47043707130a073807370317130)) = box27686_19_gram108_run0 := by decide +kernel

private theorem box27686_19_gram108_run : box27686_19_gram107_left.bind (run row27686Orientation.signs 25 0x73a88793734198709740713087a380a3907373417031a370974071307341a04170314031a47043707130a073807370317130) = box27686_19_gram108_run0 :=
  box27686_19_gram108_run0_eq

def box27686_19_gram108 : Tree 12 := .close 25 0x73a88793734198709740713087a380a3907373417031a370974071307341a04170314031a47043707130a073807370317130
private theorem box27686_19_gram108_checked : box27686_19_gram108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram107_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram108_run (by decide +kernel)

private def box27686_19_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram107_right.bind (run row27686Orientation.signs 11 0x70319740907343714031974071304371703143707130))).map Grid.toRows)
private def box27686_19_gram109_run0 : Option (Grid 12) := box27686_19_gram109_run0Rows.map Grid.ofRows
private theorem box27686_19_gram109_run0_eq : (box27686_19_gram107_right.bind (run row27686Orientation.signs 11 0x70319740907343714031974071304371703143707130)) = box27686_19_gram109_run0 := by decide +kernel

private theorem box27686_19_gram109_run : box27686_19_gram107_right.bind (run row27686Orientation.signs 11 0x70319740907343714031974071304371703143707130) = box27686_19_gram109_run0 :=
  box27686_19_gram109_run0_eq

private def box27686_19_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram109_run0 0 0 1 10 (138624396537688) false).map Grid.toRows)
private def box27686_19_gram109_left : Option (Grid 12) := box27686_19_gram109_leftRows.map Grid.ofRows
private theorem box27686_19_gram109_left_eq : splitChild? row27686Orientation.signs box27686_19_gram109_run0 0 0 1 10 (138624396537688) false = box27686_19_gram109_left := by decide +kernel

private def box27686_19_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram109_run0 0 0 1 10 (138624396537688) true).map Grid.toRows)
private def box27686_19_gram109_right : Option (Grid 12) := box27686_19_gram109_rightRows.map Grid.ofRows
private theorem box27686_19_gram109_right_eq : splitChild? row27686Orientation.signs box27686_19_gram109_run0 0 0 1 10 (138624396537688) true = box27686_19_gram109_right := by decide +kernel

private def box27686_19_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram109_left.bind (run row27686Orientation.signs 15 0x73a88793987073a880a78793987087a380a3a051a341a041507375a1a471))).map Grid.toRows)
private def box27686_19_gram110_run0 : Option (Grid 12) := box27686_19_gram110_run0Rows.map Grid.ofRows
private theorem box27686_19_gram110_run0_eq : (box27686_19_gram109_left.bind (run row27686Orientation.signs 15 0x73a88793987073a880a78793987087a380a3a051a341a041507375a1a471)) = box27686_19_gram110_run0 := by decide +kernel

private theorem box27686_19_gram110_run : box27686_19_gram109_left.bind (run row27686Orientation.signs 15 0x73a88793987073a880a78793987087a380a3a051a341a041507375a1a471) = box27686_19_gram110_run0 :=
  box27686_19_gram110_run0_eq

def box27686_19_gram110 : Tree 12 := .close 15 0x73a88793987073a880a78793987087a380a3a051a341a041507375a1a471
private theorem box27686_19_gram110_checked : box27686_19_gram110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram109_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram110_run (by decide +kernel)

private def box27686_19_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram109_right.bind (run row27686Orientation.signs 1 0xa041))).map Grid.toRows)
private def box27686_19_gram111_run0 : Option (Grid 12) := box27686_19_gram111_run0Rows.map Grid.ofRows
private theorem box27686_19_gram111_run0_eq : (box27686_19_gram109_right.bind (run row27686Orientation.signs 1 0xa041)) = box27686_19_gram111_run0 := by decide +kernel

private theorem box27686_19_gram111_run : box27686_19_gram109_right.bind (run row27686Orientation.signs 1 0xa041) = box27686_19_gram111_run0 :=
  box27686_19_gram111_run0_eq

private def box27686_19_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram111_run0 0 0 1 7 (-175841077511775) false).map Grid.toRows)
private def box27686_19_gram111_left : Option (Grid 12) := box27686_19_gram111_leftRows.map Grid.ofRows
private theorem box27686_19_gram111_left_eq : splitChild? row27686Orientation.signs box27686_19_gram111_run0 0 0 1 7 (-175841077511775) false = box27686_19_gram111_left := by decide +kernel

private def box27686_19_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram111_run0 0 0 1 7 (-175841077511775) true).map Grid.toRows)
private def box27686_19_gram111_right : Option (Grid 12) := box27686_19_gram111_rightRows.map Grid.ofRows
private theorem box27686_19_gram111_right_eq : splitChild? row27686Orientation.signs box27686_19_gram111_run0 0 0 1 7 (-175841077511775) true = box27686_19_gram111_right := by decide +kernel

private def box27686_19_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram111_left.bind (run row27686Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27686_19_gram112_run0 : Option (Grid 12) := box27686_19_gram112_run0Rows.map Grid.ofRows
private theorem box27686_19_gram112_run0_eq : (box27686_19_gram111_left.bind (run row27686Orientation.signs 1 0x7210)) = box27686_19_gram112_run0 := by decide +kernel

private theorem box27686_19_gram112_run : box27686_19_gram111_left.bind (run row27686Orientation.signs 1 0x7210) = box27686_19_gram112_run0 :=
  box27686_19_gram112_run0_eq

def box27686_19_gram112 : Tree 12 := .close 1 0x7210
private theorem box27686_19_gram112_checked : box27686_19_gram112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram111_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram112_run (by decide +kernel)

private def box27686_19_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram111_right.bind (run row27686Orientation.signs 22 0x73a88793974073a887937031974073a887937031974073a8879340319870974087a380a3a371437173417031))).map Grid.toRows)
private def box27686_19_gram113_run0 : Option (Grid 12) := box27686_19_gram113_run0Rows.map Grid.ofRows
private theorem box27686_19_gram113_run0_eq : (box27686_19_gram111_right.bind (run row27686Orientation.signs 22 0x73a88793974073a887937031974073a887937031974073a8879340319870974087a380a3a371437173417031)) = box27686_19_gram113_run0 := by decide +kernel

private theorem box27686_19_gram113_run : box27686_19_gram111_right.bind (run row27686Orientation.signs 22 0x73a88793974073a887937031974073a887937031974073a8879340319870974087a380a3a371437173417031) = box27686_19_gram113_run0 :=
  box27686_19_gram113_run0_eq

def box27686_19_gram113 : Tree 12 := .close 22 0x73a88793974073a887937031974073a887937031974073a8879340319870974087a380a3a371437173417031
private theorem box27686_19_gram113_checked : box27686_19_gram113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram111_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram113_run (by decide +kernel)

def box27686_19_gram111 : Tree 12 := .split 1 0xa041 1 7 (-175841077511775) box27686_19_gram112 box27686_19_gram113
private theorem box27686_19_gram111_checked : box27686_19_gram111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram109_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram111_run box27686_19_gram111_left_eq box27686_19_gram111_right_eq box27686_19_gram112_checked box27686_19_gram113_checked

def box27686_19_gram109 : Tree 12 := .split 11 0x70319740907343714031974071304371703143707130 1 10 (138624396537688) box27686_19_gram110 box27686_19_gram111
private theorem box27686_19_gram109_checked : box27686_19_gram109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram107_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram109_run box27686_19_gram109_left_eq box27686_19_gram109_right_eq box27686_19_gram110_checked box27686_19_gram111_checked

def box27686_19_gram107 : Tree 12 := .split 5 0x4351a04154a1a4717031 3 7 (-54195792629854) box27686_19_gram108 box27686_19_gram109
private theorem box27686_19_gram107_checked : box27686_19_gram107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram106_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram107_run box27686_19_gram107_left_eq box27686_19_gram107_right_eq box27686_19_gram108_checked box27686_19_gram109_checked

private def box27686_19_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram106_right.bind (run row27686Orientation.signs 5 0x9541437575a154a1a471))).map Grid.toRows)
private def box27686_19_gram114_run0 : Option (Grid 12) := box27686_19_gram114_run0Rows.map Grid.ofRows
private theorem box27686_19_gram114_run0_eq : (box27686_19_gram106_right.bind (run row27686Orientation.signs 5 0x9541437575a154a1a471)) = box27686_19_gram114_run0 := by decide +kernel

private theorem box27686_19_gram114_run : box27686_19_gram106_right.bind (run row27686Orientation.signs 5 0x9541437575a154a1a471) = box27686_19_gram114_run0 :=
  box27686_19_gram114_run0_eq

private def box27686_19_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram114_run0 0 0 1 7 (-138624396537689) false).map Grid.toRows)
private def box27686_19_gram114_left : Option (Grid 12) := box27686_19_gram114_leftRows.map Grid.ofRows
private theorem box27686_19_gram114_left_eq : splitChild? row27686Orientation.signs box27686_19_gram114_run0 0 0 1 7 (-138624396537689) false = box27686_19_gram114_left := by decide +kernel

private def box27686_19_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram114_run0 0 0 1 7 (-138624396537689) true).map Grid.toRows)
private def box27686_19_gram114_right : Option (Grid 12) := box27686_19_gram114_rightRows.map Grid.ofRows
private theorem box27686_19_gram114_right_eq : splitChild? row27686Orientation.signs box27686_19_gram114_run0 0 0 1 7 (-138624396537689) true = box27686_19_gram114_right := by decide +kernel

private def box27686_19_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram114_left.bind (run row27686Orientation.signs 13 0x9831914091739740907370319740a94173417031403143719741))).map Grid.toRows)
private def box27686_19_gram115_run0 : Option (Grid 12) := box27686_19_gram115_run0Rows.map Grid.ofRows
private theorem box27686_19_gram115_run0_eq : (box27686_19_gram114_left.bind (run row27686Orientation.signs 13 0x9831914091739740907370319740a94173417031403143719741)) = box27686_19_gram115_run0 := by decide +kernel

private theorem box27686_19_gram115_run : box27686_19_gram114_left.bind (run row27686Orientation.signs 13 0x9831914091739740907370319740a94173417031403143719741) = box27686_19_gram115_run0 :=
  box27686_19_gram115_run0_eq

private def box27686_19_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram115_run0 0 0 1 10 (138624396537688) false).map Grid.toRows)
private def box27686_19_gram115_left : Option (Grid 12) := box27686_19_gram115_leftRows.map Grid.ofRows
private theorem box27686_19_gram115_left_eq : splitChild? row27686Orientation.signs box27686_19_gram115_run0 0 0 1 10 (138624396537688) false = box27686_19_gram115_left := by decide +kernel

private def box27686_19_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram115_run0 0 0 1 10 (138624396537688) true).map Grid.toRows)
private def box27686_19_gram115_right : Option (Grid 12) := box27686_19_gram115_rightRows.map Grid.ofRows
private theorem box27686_19_gram115_right_eq : splitChild? row27686Orientation.signs box27686_19_gram115_run0 0 0 1 10 (138624396537688) true = box27686_19_gram115_right := by decide +kernel

private def box27686_19_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram115_left.bind (run row27686Orientation.signs 4 0xa051a0415073a471))).map Grid.toRows)
private def box27686_19_gram116_run0 : Option (Grid 12) := box27686_19_gram116_run0Rows.map Grid.ofRows
private theorem box27686_19_gram116_run0_eq : (box27686_19_gram115_left.bind (run row27686Orientation.signs 4 0xa051a0415073a471)) = box27686_19_gram116_run0 := by decide +kernel

private theorem box27686_19_gram116_run : box27686_19_gram115_left.bind (run row27686Orientation.signs 4 0xa051a0415073a471) = box27686_19_gram116_run0 :=
  box27686_19_gram116_run0_eq

private def box27686_19_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram116_run0 0 0 1 7 (-150100704149381) false).map Grid.toRows)
private def box27686_19_gram116_left : Option (Grid 12) := box27686_19_gram116_leftRows.map Grid.ofRows
private theorem box27686_19_gram116_left_eq : splitChild? row27686Orientation.signs box27686_19_gram116_run0 0 0 1 7 (-150100704149381) false = box27686_19_gram116_left := by decide +kernel

private def box27686_19_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram116_run0 0 0 1 7 (-150100704149381) true).map Grid.toRows)
private def box27686_19_gram116_right : Option (Grid 12) := box27686_19_gram116_rightRows.map Grid.ofRows
private theorem box27686_19_gram116_right_eq : splitChild? row27686Orientation.signs box27686_19_gram116_run0 0 0 1 7 (-150100704149381) true = box27686_19_gram116_right := by decide +kernel

private def box27686_19_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram116_left.bind (run row27686Orientation.signs 14 0x8073703187a073a880a7a09480a38793a9839073a471a37173417031))).map Grid.toRows)
private def box27686_19_gram117_run0 : Option (Grid 12) := box27686_19_gram117_run0Rows.map Grid.ofRows
private theorem box27686_19_gram117_run0_eq : (box27686_19_gram116_left.bind (run row27686Orientation.signs 14 0x8073703187a073a880a7a09480a38793a9839073a471a37173417031)) = box27686_19_gram117_run0 := by decide +kernel

private theorem box27686_19_gram117_run : box27686_19_gram116_left.bind (run row27686Orientation.signs 14 0x8073703187a073a880a7a09480a38793a9839073a471a37173417031) = box27686_19_gram117_run0 :=
  box27686_19_gram117_run0_eq

def box27686_19_gram117 : Tree 12 := .close 14 0x8073703187a073a880a7a09480a38793a9839073a471a37173417031
private theorem box27686_19_gram117_checked : box27686_19_gram117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram116_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram117_run (by decide +kernel)

private def box27686_19_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram116_right.bind (run row27686Orientation.signs 9 0xa09790a4a094a9839073a471a37173417031))).map Grid.toRows)
private def box27686_19_gram118_run0 : Option (Grid 12) := box27686_19_gram118_run0Rows.map Grid.ofRows
private theorem box27686_19_gram118_run0_eq : (box27686_19_gram116_right.bind (run row27686Orientation.signs 9 0xa09790a4a094a9839073a471a37173417031)) = box27686_19_gram118_run0 := by decide +kernel

private theorem box27686_19_gram118_run : box27686_19_gram116_right.bind (run row27686Orientation.signs 9 0xa09790a4a094a9839073a471a37173417031) = box27686_19_gram118_run0 :=
  box27686_19_gram118_run0_eq

def box27686_19_gram118 : Tree 12 := .close 9 0xa09790a4a094a9839073a471a37173417031
private theorem box27686_19_gram118_checked : box27686_19_gram118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram116_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram118_run (by decide +kernel)

def box27686_19_gram116 : Tree 12 := .split 4 0xa051a0415073a471 1 7 (-150100704149381) box27686_19_gram117 box27686_19_gram118
private theorem box27686_19_gram116_checked : box27686_19_gram116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram115_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram116_run box27686_19_gram116_left_eq box27686_19_gram116_right_eq box27686_19_gram117_checked box27686_19_gram118_checked

private def box27686_19_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram115_right.bind (run row27686Orientation.signs 8 0x981080a38091a051a341a0415073a471))).map Grid.toRows)
private def box27686_19_gram119_run0 : Option (Grid 12) := box27686_19_gram119_run0Rows.map Grid.ofRows
private theorem box27686_19_gram119_run0_eq : (box27686_19_gram115_right.bind (run row27686Orientation.signs 8 0x981080a38091a051a341a0415073a471)) = box27686_19_gram119_run0 := by decide +kernel

private theorem box27686_19_gram119_run : box27686_19_gram115_right.bind (run row27686Orientation.signs 8 0x981080a38091a051a341a0415073a471) = box27686_19_gram119_run0 :=
  box27686_19_gram119_run0_eq

private def box27686_19_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram119_run0 0 0 1 7 (-150100704149381) false).map Grid.toRows)
private def box27686_19_gram119_left : Option (Grid 12) := box27686_19_gram119_leftRows.map Grid.ofRows
private theorem box27686_19_gram119_left_eq : splitChild? row27686Orientation.signs box27686_19_gram119_run0 0 0 1 7 (-150100704149381) false = box27686_19_gram119_left := by decide +kernel

private def box27686_19_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram119_run0 0 0 1 7 (-150100704149381) true).map Grid.toRows)
private def box27686_19_gram119_right : Option (Grid 12) := box27686_19_gram119_rightRows.map Grid.ofRows
private theorem box27686_19_gram119_right_eq : splitChild? row27686Orientation.signs box27686_19_gram119_run0 0 0 1 7 (-150100704149381) true = box27686_19_gram119_right := by decide +kernel

private def box27686_19_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram119_left.bind (run row27686Orientation.signs 31 0xa9b8ba98a9839873ba81a94073a8b198a38787a38793b193917381739740b398a387879398739073a041703140319870974087a3a471a371437173417031))).map Grid.toRows)
private def box27686_19_gram120_run0 : Option (Grid 12) := box27686_19_gram120_run0Rows.map Grid.ofRows
private theorem box27686_19_gram120_run0_eq : (box27686_19_gram119_left.bind (run row27686Orientation.signs 31 0xa9b8ba98a9839873ba81a94073a8b198a38787a38793b193917381739740b398a387879398739073a041703140319870974087a3a471a371437173417031)) = box27686_19_gram120_run0 := by decide +kernel

private theorem box27686_19_gram120_run : box27686_19_gram119_left.bind (run row27686Orientation.signs 31 0xa9b8ba98a9839873ba81a94073a8b198a38787a38793b193917381739740b398a387879398739073a041703140319870974087a3a471a371437173417031) = box27686_19_gram120_run0 :=
  box27686_19_gram120_run0_eq

def box27686_19_gram120 : Tree 12 := .close 31 0xa9b8ba98a9839873ba81a94073a8b198a38787a38793b193917381739740b398a387879398739073a041703140319870974087a3a471a371437173417031
private theorem box27686_19_gram120_checked : box27686_19_gram120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram119_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram120_run (by decide +kernel)

private def box27686_19_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram119_right.bind (run row27686Orientation.signs 32 0xb783b753758185b975b9b3a9a9b895b8b7a8b59885a487a38793ba83b783a9739873b5739573857381735471a9409740b7a8b398a38787a387938493b78398737031403198709740a38787a3879375a1a471a371437173417031))).map Grid.toRows)
private def box27686_19_gram121_run0 : Option (Grid 12) := box27686_19_gram121_run0Rows.map Grid.ofRows
private theorem box27686_19_gram121_run0_eq : (box27686_19_gram119_right.bind (run row27686Orientation.signs 32 0xb783b753758185b975b9b3a9a9b895b8b7a8b59885a487a38793ba83b783a9739873b5739573857381735471a9409740b7a8b398a38787a387938493b78398737031403198709740a38787a3879375a1a471a371437173417031)) = box27686_19_gram121_run0 := by decide +kernel

private def box27686_19_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram121_run0.bind (run row27686Orientation.signs 13 0xb783b753758185b975b9b3a9a9b895b8b7a8b59885a487a38793))).map Grid.toRows)
private def box27686_19_gram121_run32 : Option (Grid 12) := box27686_19_gram121_run32Rows.map Grid.ofRows
private theorem box27686_19_gram121_run32_eq : (box27686_19_gram121_run0.bind (run row27686Orientation.signs 13 0xb783b753758185b975b9b3a9a9b895b8b7a8b59885a487a38793)) = box27686_19_gram121_run32 := by decide +kernel

private theorem box27686_19_gram121_run : box27686_19_gram119_right.bind (run row27686Orientation.signs 45 0xb783b753758185b975b9b3a9a9b895b8b7a8b59885a487a38793ba83b783a9739873b5739573857381735471a9409740b7a8b398a38787a387938493b78398737031403198709740a38787a3879375a1a471a371437173417031) = box27686_19_gram121_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0xb783b753758185b975b9b3a9a9b895b8b7a8b59885a487a38793ba83b783a9739873b5739573857381735471a9409740b7a8b398a38787a387938493b78398737031403198709740a38787a3879375a1a471a371437173417031 box27686_19_gram121_run0_eq (box27686_19_gram121_run32_eq)

def box27686_19_gram121 : Tree 12 := .close 45 0xb783b753758185b975b9b3a9a9b895b8b7a8b59885a487a38793ba83b783a9739873b5739573857381735471a9409740b7a8b398a38787a387938493b78398737031403198709740a38787a3879375a1a471a371437173417031
private theorem box27686_19_gram121_checked : box27686_19_gram121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram119_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram121_run (by decide +kernel)

def box27686_19_gram119 : Tree 12 := .split 8 0x981080a38091a051a341a0415073a471 1 7 (-150100704149381) box27686_19_gram120 box27686_19_gram121
private theorem box27686_19_gram119_checked : box27686_19_gram119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram115_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram119_run box27686_19_gram119_left_eq box27686_19_gram119_right_eq box27686_19_gram120_checked box27686_19_gram121_checked

def box27686_19_gram115 : Tree 12 := .split 13 0x9831914091739740907370319740a94173417031403143719741 1 10 (138624396537688) box27686_19_gram116 box27686_19_gram119
private theorem box27686_19_gram115_checked : box27686_19_gram115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram114_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram115_run box27686_19_gram115_left_eq box27686_19_gram115_right_eq box27686_19_gram116_checked box27686_19_gram119_checked

private def box27686_19_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram114_right.bind (run row27686Orientation.signs 21 0x91739831974090319173a0739743a97170319740914097417341843170314031a9539543914354714371))).map Grid.toRows)
private def box27686_19_gram122_run0 : Option (Grid 12) := box27686_19_gram122_run0Rows.map Grid.ofRows
private theorem box27686_19_gram122_run0_eq : (box27686_19_gram114_right.bind (run row27686Orientation.signs 21 0x91739831974090319173a0739743a97170319740914097417341843170314031a9539543914354714371)) = box27686_19_gram122_run0 := by decide +kernel

private theorem box27686_19_gram122_run : box27686_19_gram114_right.bind (run row27686Orientation.signs 21 0x91739831974090319173a0739743a97170319740914097417341843170314031a9539543914354714371) = box27686_19_gram122_run0 :=
  box27686_19_gram122_run0_eq

private def box27686_19_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram122_run0 0 0 1 10 (138624396537688) false).map Grid.toRows)
private def box27686_19_gram122_left : Option (Grid 12) := box27686_19_gram122_leftRows.map Grid.ofRows
private theorem box27686_19_gram122_left_eq : splitChild? row27686Orientation.signs box27686_19_gram122_run0 0 0 1 10 (138624396537688) false = box27686_19_gram122_left := by decide +kernel

private def box27686_19_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram122_run0 0 0 1 10 (138624396537688) true).map Grid.toRows)
private def box27686_19_gram122_right : Option (Grid 12) := box27686_19_gram122_rightRows.map Grid.ofRows
private theorem box27686_19_gram122_right_eq : splitChild? row27686Orientation.signs box27686_19_gram122_run0 0 0 1 10 (138624396537688) true = box27686_19_gram122_right := by decide +kernel

private def box27686_19_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram122_left.bind (run row27686Orientation.signs 2 0xa041a471))).map Grid.toRows)
private def box27686_19_gram123_run0 : Option (Grid 12) := box27686_19_gram123_run0Rows.map Grid.ofRows
private theorem box27686_19_gram123_run0_eq : (box27686_19_gram122_left.bind (run row27686Orientation.signs 2 0xa041a471)) = box27686_19_gram123_run0 := by decide +kernel

private theorem box27686_19_gram123_run : box27686_19_gram122_left.bind (run row27686Orientation.signs 2 0xa041a471) = box27686_19_gram123_run0 :=
  box27686_19_gram123_run0_eq

private def box27686_19_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram123_run0 0 0 1 7 (-127148088925997) false).map Grid.toRows)
private def box27686_19_gram123_left : Option (Grid 12) := box27686_19_gram123_leftRows.map Grid.ofRows
private theorem box27686_19_gram123_left_eq : splitChild? row27686Orientation.signs box27686_19_gram123_run0 0 0 1 7 (-127148088925997) false = box27686_19_gram123_left := by decide +kernel

private def box27686_19_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram123_run0 0 0 1 7 (-127148088925997) true).map Grid.toRows)
private def box27686_19_gram123_right : Option (Grid 12) := box27686_19_gram123_rightRows.map Grid.ofRows
private theorem box27686_19_gram123_right_eq : splitChild? row27686Orientation.signs box27686_19_gram123_run0 0 0 1 7 (-127148088925997) true = box27686_19_gram123_right := by decide +kernel

private def box27686_19_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram123_left.bind (run row27686Orientation.signs 11 0xa09790a4a09497a3a9839743a471a371437173417031))).map Grid.toRows)
private def box27686_19_gram124_run0 : Option (Grid 12) := box27686_19_gram124_run0Rows.map Grid.ofRows
private theorem box27686_19_gram124_run0_eq : (box27686_19_gram123_left.bind (run row27686Orientation.signs 11 0xa09790a4a09497a3a9839743a471a371437173417031)) = box27686_19_gram124_run0 := by decide +kernel

private theorem box27686_19_gram124_run : box27686_19_gram123_left.bind (run row27686Orientation.signs 11 0xa09790a4a09497a3a9839743a471a371437173417031) = box27686_19_gram124_run0 :=
  box27686_19_gram124_run0_eq

def box27686_19_gram124 : Tree 12 := .close 11 0xa09790a4a09497a3a9839743a471a371437173417031
private theorem box27686_19_gram124_checked : box27686_19_gram124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram123_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram124_run (by decide +kernel)

private def box27686_19_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram123_right.bind (run row27686Orientation.signs 1 0x4173))).map Grid.toRows)
private def box27686_19_gram125_run0 : Option (Grid 12) := box27686_19_gram125_run0Rows.map Grid.ofRows
private theorem box27686_19_gram125_run0_eq : (box27686_19_gram123_right.bind (run row27686Orientation.signs 1 0x4173)) = box27686_19_gram125_run0 := by decide +kernel

private theorem box27686_19_gram125_run : box27686_19_gram123_right.bind (run row27686Orientation.signs 1 0x4173) = box27686_19_gram125_run0 :=
  box27686_19_gram125_run0_eq

def box27686_19_gram125 : Tree 12 := .close 1 0x4173
private theorem box27686_19_gram125_checked : box27686_19_gram125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram123_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram125_run (by decide +kernel)

def box27686_19_gram123 : Tree 12 := .split 2 0xa041a471 1 7 (-127148088925997) box27686_19_gram124 box27686_19_gram125
private theorem box27686_19_gram123_checked : box27686_19_gram123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram122_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram123_run box27686_19_gram123_left_eq box27686_19_gram123_right_eq box27686_19_gram124_checked box27686_19_gram125_checked

private def box27686_19_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram122_right.bind (run row27686Orientation.signs 32 0xb7a8b397b1a597a387a3b783b573b173ba81a341a490a9b8b7a8b397b37597a387a3b78390839873b173ba81a341a490a9b8b7a8b198b397b37597a387a380a3b7839873b573ba81a341a490a9b8b7a8b198b39797a387a3b7839873a341a490a9b8b7a8b39797a387a3ba81b781a341a490a9b8b398b19890839873b7a887a3a341a490a9b88091ba819140b198b193b3988793908398738091984080a3849380918471a04187a375a1a471a3719731))).map Grid.toRows)
private def box27686_19_gram126_run0 : Option (Grid 12) := box27686_19_gram126_run0Rows.map Grid.ofRows
private theorem box27686_19_gram126_run0_eq : (box27686_19_gram122_right.bind (run row27686Orientation.signs 32 0xb7a8b397b1a597a387a3b783b573b173ba81a341a490a9b8b7a8b397b37597a387a3b78390839873b173ba81a341a490a9b8b7a8b198b397b37597a387a380a3b7839873b573ba81a341a490a9b8b7a8b198b39797a387a3b7839873a341a490a9b8b7a8b39797a387a3ba81b781a341a490a9b8b398b19890839873b7a887a3a341a490a9b88091ba819140b198b193b3988793908398738091984080a3849380918471a04187a375a1a471a3719731)) = box27686_19_gram126_run0 := by decide +kernel

private def box27686_19_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram126_run0.bind (run row27686Orientation.signs 32 0xb7a8b397b1a597a387a3b783b573b173ba81a341a490a9b8b7a8b397b37597a387a3b78390839873b173ba81a341a490a9b8b7a8b198b397b37597a387a380a3b7839873b573ba81a341a490a9b8b7a8b198b39797a387a3b7839873a341a490a9b8b7a8b39797a387a3ba81b781a341))).map Grid.toRows)
private def box27686_19_gram126_run32 : Option (Grid 12) := box27686_19_gram126_run32Rows.map Grid.ofRows
private theorem box27686_19_gram126_run32_eq : (box27686_19_gram126_run0.bind (run row27686Orientation.signs 32 0xb7a8b397b1a597a387a3b783b573b173ba81a341a490a9b8b7a8b397b37597a387a3b78390839873b173ba81a341a490a9b8b7a8b198b397b37597a387a380a3b7839873b573ba81a341a490a9b8b7a8b198b39797a387a3b7839873a341a490a9b8b7a8b39797a387a3ba81b781a341)) = box27686_19_gram126_run32 := by decide +kernel

private def box27686_19_gram126_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram126_run32.bind (run row27686Orientation.signs 24 0xb7a8b397b1a597a387a3b783b573b173ba81a341a490a9b8b7a8b397b37597a387a3b78390839873b173ba81a341a490))).map Grid.toRows)
private def box27686_19_gram126_run64 : Option (Grid 12) := box27686_19_gram126_run64Rows.map Grid.ofRows
private theorem box27686_19_gram126_run64_eq : (box27686_19_gram126_run32.bind (run row27686Orientation.signs 24 0xb7a8b397b1a597a387a3b783b573b173ba81a341a490a9b8b7a8b397b37597a387a3b78390839873b173ba81a341a490)) = box27686_19_gram126_run64 := by decide +kernel

private theorem box27686_19_gram126_run : box27686_19_gram122_right.bind (run row27686Orientation.signs 88 0xb7a8b397b1a597a387a3b783b573b173ba81a341a490a9b8b7a8b397b37597a387a3b78390839873b173ba81a341a490a9b8b7a8b198b397b37597a387a380a3b7839873b573ba81a341a490a9b8b7a8b198b39797a387a3b7839873a341a490a9b8b7a8b39797a387a3ba81b781a341a490a9b8b398b19890839873b7a887a3a341a490a9b88091ba819140b198b193b3988793908398738091984080a3849380918471a04187a375a1a471a3719731) = box27686_19_gram126_run64 :=
  run_from_eq row27686Orientation.signs 32 56 0xb7a8b397b1a597a387a3b783b573b173ba81a341a490a9b8b7a8b397b37597a387a3b78390839873b173ba81a341a490a9b8b7a8b198b397b37597a387a380a3b7839873b573ba81a341a490a9b8b7a8b198b39797a387a3b7839873a341a490a9b8b7a8b39797a387a3ba81b781a341a490a9b8b398b19890839873b7a887a3a341a490a9b88091ba819140b198b193b3988793908398738091984080a3849380918471a04187a375a1a471a3719731 box27686_19_gram126_run0_eq (run_from_eq row27686Orientation.signs 32 24 0xb7a8b397b1a597a387a3b783b573b173ba81a341a490a9b8b7a8b397b37597a387a3b78390839873b173ba81a341a490a9b8b7a8b198b397b37597a387a380a3b7839873b573ba81a341a490a9b8b7a8b198b39797a387a3b7839873a341a490a9b8b7a8b39797a387a3ba81b781a341 box27686_19_gram126_run32_eq (box27686_19_gram126_run64_eq))

private def box27686_19_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram126_run64 0 0 1 7 (-127148088925997) false).map Grid.toRows)
private def box27686_19_gram126_left : Option (Grid 12) := box27686_19_gram126_leftRows.map Grid.ofRows
private theorem box27686_19_gram126_left_eq : splitChild? row27686Orientation.signs box27686_19_gram126_run64 0 0 1 7 (-127148088925997) false = box27686_19_gram126_left := by decide +kernel

private def box27686_19_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram126_run64 0 0 1 7 (-127148088925997) true).map Grid.toRows)
private def box27686_19_gram126_right : Option (Grid 12) := box27686_19_gram126_rightRows.map Grid.ofRows
private theorem box27686_19_gram126_right_eq : splitChild? row27686Orientation.signs box27686_19_gram126_run64 0 0 1 7 (-127148088925997) true = box27686_19_gram126_right := by decide +kernel

private def box27686_19_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram126_left.bind (run row27686Orientation.signs 17 0x803181b991b8b1a59873b573917381738073974375a1ba81b3715371437173417031))).map Grid.toRows)
private def box27686_19_gram127_run0 : Option (Grid 12) := box27686_19_gram127_run0Rows.map Grid.ofRows
private theorem box27686_19_gram127_run0_eq : (box27686_19_gram126_left.bind (run row27686Orientation.signs 17 0x803181b991b8b1a59873b573917381738073974375a1ba81b3715371437173417031)) = box27686_19_gram127_run0 := by decide +kernel

private theorem box27686_19_gram127_run : box27686_19_gram126_left.bind (run row27686Orientation.signs 17 0x803181b991b8b1a59873b573917381738073974375a1ba81b3715371437173417031) = box27686_19_gram127_run0 :=
  box27686_19_gram127_run0_eq

def box27686_19_gram127 : Tree 12 := .close 17 0x803181b991b8b1a59873b573917381738073974375a1ba81b3715371437173417031
private theorem box27686_19_gram127_checked : box27686_19_gram127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram126_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram127_run (by decide +kernel)

private def box27686_19_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram126_right.bind (run row27686Orientation.signs 1 0x4173))).map Grid.toRows)
private def box27686_19_gram128_run0 : Option (Grid 12) := box27686_19_gram128_run0Rows.map Grid.ofRows
private theorem box27686_19_gram128_run0_eq : (box27686_19_gram126_right.bind (run row27686Orientation.signs 1 0x4173)) = box27686_19_gram128_run0 := by decide +kernel

private theorem box27686_19_gram128_run : box27686_19_gram126_right.bind (run row27686Orientation.signs 1 0x4173) = box27686_19_gram128_run0 :=
  box27686_19_gram128_run0_eq

def box27686_19_gram128 : Tree 12 := .close 1 0x4173
private theorem box27686_19_gram128_checked : box27686_19_gram128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram126_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram128_run (by decide +kernel)

def box27686_19_gram126 : Tree 12 := .split 88 0xb7a8b397b1a597a387a3b783b573b173ba81a341a490a9b8b7a8b397b37597a387a3b78390839873b173ba81a341a490a9b8b7a8b198b397b37597a387a380a3b7839873b573ba81a341a490a9b8b7a8b198b39797a387a3b7839873a341a490a9b8b7a8b39797a387a3ba81b781a341a490a9b8b398b19890839873b7a887a3a341a490a9b88091ba819140b198b193b3988793908398738091984080a3849380918471a04187a375a1a471a3719731 1 7 (-127148088925997) box27686_19_gram127 box27686_19_gram128
private theorem box27686_19_gram126_checked : box27686_19_gram126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram122_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram126_run box27686_19_gram126_left_eq box27686_19_gram126_right_eq box27686_19_gram127_checked box27686_19_gram128_checked

def box27686_19_gram122 : Tree 12 := .split 21 0x91739831974090319173a0739743a97170319740914097417341843170314031a9539543914354714371 1 10 (138624396537688) box27686_19_gram123 box27686_19_gram126
private theorem box27686_19_gram122_checked : box27686_19_gram122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram114_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram122_run box27686_19_gram122_left_eq box27686_19_gram122_right_eq box27686_19_gram123_checked box27686_19_gram126_checked

def box27686_19_gram114 : Tree 12 := .split 5 0x9541437575a154a1a471 1 7 (-138624396537689) box27686_19_gram115 box27686_19_gram122
private theorem box27686_19_gram114_checked : box27686_19_gram114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram106_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram114_run box27686_19_gram114_left_eq box27686_19_gram114_right_eq box27686_19_gram115_checked box27686_19_gram122_checked

def box27686_19_gram106 : Tree 12 := .split 0 0x0 1 7 (-161577011761073) box27686_19_gram107 box27686_19_gram114
private theorem box27686_19_gram106_checked : box27686_19_gram106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram105_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram106_run box27686_19_gram106_left_eq box27686_19_gram106_right_eq box27686_19_gram107_checked box27686_19_gram114_checked

private def box27686_19_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram105_right.bind (run row27686Orientation.signs 4 0xa931a03175a3a351))).map Grid.toRows)
private def box27686_19_gram129_run0 : Option (Grid 12) := box27686_19_gram129_run0Rows.map Grid.ofRows
private theorem box27686_19_gram129_run0_eq : (box27686_19_gram105_right.bind (run row27686Orientation.signs 4 0xa931a03175a3a351)) = box27686_19_gram129_run0 := by decide +kernel

private theorem box27686_19_gram129_run : box27686_19_gram105_right.bind (run row27686Orientation.signs 4 0xa931a03175a3a351) = box27686_19_gram129_run0 :=
  box27686_19_gram129_run0_eq

private def box27686_19_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram129_run0 0 0 1 7 (-161699401569453) false).map Grid.toRows)
private def box27686_19_gram129_left : Option (Grid 12) := box27686_19_gram129_leftRows.map Grid.ofRows
private theorem box27686_19_gram129_left_eq : splitChild? row27686Orientation.signs box27686_19_gram129_run0 0 0 1 7 (-161699401569453) false = box27686_19_gram129_left := by decide +kernel

private def box27686_19_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram129_run0 0 0 1 7 (-161699401569453) true).map Grid.toRows)
private def box27686_19_gram129_right : Option (Grid 12) := box27686_19_gram129_rightRows.map Grid.ofRows
private theorem box27686_19_gram129_right_eq : splitChild? row27686Orientation.signs box27686_19_gram129_run0 0 0 1 7 (-161699401569453) true = box27686_19_gram129_right := by decide +kernel

private def box27686_19_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram129_left.bind (run row27686Orientation.signs 5 0xa9709740437554717041))).map Grid.toRows)
private def box27686_19_gram130_run0 : Option (Grid 12) := box27686_19_gram130_run0Rows.map Grid.ofRows
private theorem box27686_19_gram130_run0_eq : (box27686_19_gram129_left.bind (run row27686Orientation.signs 5 0xa9709740437554717041)) = box27686_19_gram130_run0 := by decide +kernel

private theorem box27686_19_gram130_run : box27686_19_gram129_left.bind (run row27686Orientation.signs 5 0xa9709740437554717041) = box27686_19_gram130_run0 :=
  box27686_19_gram130_run0_eq

private def box27686_19_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram130_run0 0 0 3 7 (-54195792629854) false).map Grid.toRows)
private def box27686_19_gram130_left : Option (Grid 12) := box27686_19_gram130_leftRows.map Grid.ofRows
private theorem box27686_19_gram130_left_eq : splitChild? row27686Orientation.signs box27686_19_gram130_run0 0 0 3 7 (-54195792629854) false = box27686_19_gram130_left := by decide +kernel

private def box27686_19_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram130_run0 0 0 3 7 (-54195792629854) true).map Grid.toRows)
private def box27686_19_gram130_right : Option (Grid 12) := box27686_19_gram130_rightRows.map Grid.ofRows
private theorem box27686_19_gram130_right_eq : splitChild? row27686Orientation.signs box27686_19_gram130_run0 0 0 3 7 (-54195792629854) true = box27686_19_gram130_right := by decide +kernel

private def box27686_19_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram130_left.bind (run row27686Orientation.signs 30 0x807487a380a38793849380734073437170314031a370713073a884a787a38793a4517341a0419870a4709740713087a3a07380734371734170317130))).map Grid.toRows)
private def box27686_19_gram131_run0 : Option (Grid 12) := box27686_19_gram131_run0Rows.map Grid.ofRows
private theorem box27686_19_gram131_run0_eq : (box27686_19_gram130_left.bind (run row27686Orientation.signs 30 0x807487a380a38793849380734073437170314031a370713073a884a787a38793a4517341a0419870a4709740713087a3a07380734371734170317130)) = box27686_19_gram131_run0 := by decide +kernel

private theorem box27686_19_gram131_run : box27686_19_gram130_left.bind (run row27686Orientation.signs 30 0x807487a380a38793849380734073437170314031a370713073a884a787a38793a4517341a0419870a4709740713087a3a07380734371734170317130) = box27686_19_gram131_run0 :=
  box27686_19_gram131_run0_eq

def box27686_19_gram131 : Tree 12 := .close 30 0x807487a380a38793849380734073437170314031a370713073a884a787a38793a4517341a0419870a4709740713087a3a07380734371734170317130
private theorem box27686_19_gram131_checked : box27686_19_gram131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram130_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram131_run (by decide +kernel)

private def box27686_19_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram130_right.bind (run row27686Orientation.signs 19 0x73a9a9b8a973ba81b198b1939873917397407130b398987390739870974087a380a370317130))).map Grid.toRows)
private def box27686_19_gram132_run0 : Option (Grid 12) := box27686_19_gram132_run0Rows.map Grid.ofRows
private theorem box27686_19_gram132_run0_eq : (box27686_19_gram130_right.bind (run row27686Orientation.signs 19 0x73a9a9b8a973ba81b198b1939873917397407130b398987390739870974087a380a370317130)) = box27686_19_gram132_run0 := by decide +kernel

private theorem box27686_19_gram132_run : box27686_19_gram130_right.bind (run row27686Orientation.signs 19 0x73a9a9b8a973ba81b198b1939873917397407130b398987390739870974087a380a370317130) = box27686_19_gram132_run0 :=
  box27686_19_gram132_run0_eq

def box27686_19_gram132 : Tree 12 := .close 19 0x73a9a9b8a973ba81b198b1939873917397407130b398987390739870974087a380a370317130
private theorem box27686_19_gram132_checked : box27686_19_gram132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram130_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram132_run (by decide +kernel)

def box27686_19_gram130 : Tree 12 := .split 5 0xa9709740437554717041 3 7 (-54195792629854) box27686_19_gram131 box27686_19_gram132
private theorem box27686_19_gram130_checked : box27686_19_gram130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram129_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram130_run box27686_19_gram130_left_eq box27686_19_gram130_right_eq box27686_19_gram131_checked box27686_19_gram132_checked

private def box27686_19_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram129_right.bind (run row27686Orientation.signs 5 0x97419143437143755471))).map Grid.toRows)
private def box27686_19_gram133_run0 : Option (Grid 12) := box27686_19_gram133_run0Rows.map Grid.ofRows
private theorem box27686_19_gram133_run0_eq : (box27686_19_gram129_right.bind (run row27686Orientation.signs 5 0x97419143437143755471)) = box27686_19_gram133_run0 := by decide +kernel

private theorem box27686_19_gram133_run : box27686_19_gram129_right.bind (run row27686Orientation.signs 5 0x97419143437143755471) = box27686_19_gram133_run0 :=
  box27686_19_gram133_run0_eq

private def box27686_19_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram133_run0 0 0 1 10 (184529626984456) false).map Grid.toRows)
private def box27686_19_gram133_left : Option (Grid 12) := box27686_19_gram133_leftRows.map Grid.ofRows
private theorem box27686_19_gram133_left_eq : splitChild? row27686Orientation.signs box27686_19_gram133_run0 0 0 1 10 (184529626984456) false = box27686_19_gram133_left := by decide +kernel

private def box27686_19_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram133_run0 0 0 1 10 (184529626984456) true).map Grid.toRows)
private def box27686_19_gram133_right : Option (Grid 12) := box27686_19_gram133_rightRows.map Grid.ofRows
private theorem box27686_19_gram133_right_eq : splitChild? row27686Orientation.signs box27686_19_gram133_run0 0 0 1 10 (184529626984456) true = box27686_19_gram133_right := by decide +kernel

private def box27686_19_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram133_left.bind (run row27686Orientation.signs 2 0xa931a031))).map Grid.toRows)
private def box27686_19_gram134_run0 : Option (Grid 12) := box27686_19_gram134_run0Rows.map Grid.ofRows
private theorem box27686_19_gram134_run0_eq : (box27686_19_gram133_left.bind (run row27686Orientation.signs 2 0xa931a031)) = box27686_19_gram134_run0 := by decide +kernel

private theorem box27686_19_gram134_run : box27686_19_gram133_left.bind (run row27686Orientation.signs 2 0xa931a031) = box27686_19_gram134_run0 :=
  box27686_19_gram134_run0_eq

private def box27686_19_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram134_run0 0 0 1 7 (-138807981250259) false).map Grid.toRows)
private def box27686_19_gram134_left : Option (Grid 12) := box27686_19_gram134_leftRows.map Grid.ofRows
private theorem box27686_19_gram134_left_eq : splitChild? row27686Orientation.signs box27686_19_gram134_run0 0 0 1 7 (-138807981250259) false = box27686_19_gram134_left := by decide +kernel

private def box27686_19_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram134_run0 0 0 1 7 (-138807981250259) true).map Grid.toRows)
private def box27686_19_gram134_right : Option (Grid 12) := box27686_19_gram134_rightRows.map Grid.ofRows
private theorem box27686_19_gram134_right_eq : splitChild? row27686Orientation.signs box27686_19_gram134_run0 0 0 1 7 (-138807981250259) true = box27686_19_gram134_right := by decide +kernel

private def box27686_19_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram134_left.bind (run row27686Orientation.signs 21 0x73a9a9b8ba81b198b193b39898739740981087a380a3a9739173a04170314031a9409740a47173417031))).map Grid.toRows)
private def box27686_19_gram135_run0 : Option (Grid 12) := box27686_19_gram135_run0Rows.map Grid.ofRows
private theorem box27686_19_gram135_run0_eq : (box27686_19_gram134_left.bind (run row27686Orientation.signs 21 0x73a9a9b8ba81b198b193b39898739740981087a380a3a9739173a04170314031a9409740a47173417031)) = box27686_19_gram135_run0 := by decide +kernel

private theorem box27686_19_gram135_run : box27686_19_gram134_left.bind (run row27686Orientation.signs 21 0x73a9a9b8ba81b198b193b39898739740981087a380a3a9739173a04170314031a9409740a47173417031) = box27686_19_gram135_run0 :=
  box27686_19_gram135_run0_eq

def box27686_19_gram135 : Tree 12 := .close 21 0x73a9a9b8ba81b198b193b39898739740981087a380a3a9739173a04170314031a9409740a47173417031
private theorem box27686_19_gram135_checked : box27686_19_gram135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram134_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram135_run (by decide +kernel)

private def box27686_19_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram134_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b8b7a8ba98ba81b1988793b193a9739873527332709740b3989873703140319740981097a387a380a3a983914375a1a371437173417031))).map Grid.toRows)
private def box27686_19_gram136_run0 : Option (Grid 12) := box27686_19_gram136_run0Rows.map Grid.ofRows
private theorem box27686_19_gram136_run0_eq : (box27686_19_gram134_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b8b7a8ba98ba81b1988793b193a9739873527332709740b3989873703140319740981097a387a380a3a983914375a1a371437173417031)) = box27686_19_gram136_run0 := by decide +kernel

private def box27686_19_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram136_run0.bind (run row27686Orientation.signs 2 0x52b6b265))).map Grid.toRows)
private def box27686_19_gram136_run32 : Option (Grid 12) := box27686_19_gram136_run32Rows.map Grid.ofRows
private theorem box27686_19_gram136_run32_eq : (box27686_19_gram136_run0.bind (run row27686Orientation.signs 2 0x52b6b265)) = box27686_19_gram136_run32 := by decide +kernel

private theorem box27686_19_gram136_run : box27686_19_gram134_right.bind (run row27686Orientation.signs 34 0x52b6b265b573b273b753b3a9a9b8b7a8ba98ba81b1988793b193a9739873527332709740b3989873703140319740981097a387a380a3a983914375a1a371437173417031) = box27686_19_gram136_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x52b6b265b573b273b753b3a9a9b8b7a8ba98ba81b1988793b193a9739873527332709740b3989873703140319740981097a387a380a3a983914375a1a371437173417031 box27686_19_gram136_run0_eq (box27686_19_gram136_run32_eq)

def box27686_19_gram136 : Tree 12 := .close 34 0x52b6b265b573b273b753b3a9a9b8b7a8ba98ba81b1988793b193a9739873527332709740b3989873703140319740981097a387a380a3a983914375a1a371437173417031
private theorem box27686_19_gram136_checked : box27686_19_gram136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram134_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram136_run (by decide +kernel)

def box27686_19_gram134 : Tree 12 := .split 2 0xa931a031 1 7 (-138807981250259) box27686_19_gram135 box27686_19_gram136
private theorem box27686_19_gram134_checked : box27686_19_gram134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram133_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram134_run box27686_19_gram134_left_eq box27686_19_gram134_right_eq box27686_19_gram135_checked box27686_19_gram136_checked

private def box27686_19_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram133_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_19_gram137_run0 : Option (Grid 12) := box27686_19_gram137_run0Rows.map Grid.ofRows
private theorem box27686_19_gram137_run0_eq : (box27686_19_gram133_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_19_gram137_run0 := by decide +kernel

private theorem box27686_19_gram137_run : box27686_19_gram133_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_19_gram137_run0 :=
  box27686_19_gram137_run0_eq

def box27686_19_gram137 : Tree 12 := .close 1 0xa031
private theorem box27686_19_gram137_checked : box27686_19_gram137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram133_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram137_run (by decide +kernel)

def box27686_19_gram133 : Tree 12 := .split 5 0x97419143437143755471 1 10 (184529626984456) box27686_19_gram134 box27686_19_gram137
private theorem box27686_19_gram133_checked : box27686_19_gram133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram129_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram133_run box27686_19_gram133_left_eq box27686_19_gram133_right_eq box27686_19_gram134_checked box27686_19_gram137_checked

def box27686_19_gram129 : Tree 12 := .split 4 0xa931a03175a3a351 1 7 (-161699401569453) box27686_19_gram130 box27686_19_gram133
private theorem box27686_19_gram129_checked : box27686_19_gram129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram105_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram129_run box27686_19_gram129_left_eq box27686_19_gram129_right_eq box27686_19_gram130_checked box27686_19_gram133_checked

def box27686_19_gram105 : Tree 12 := .split 2 0x75a3a073 1 10 (161577011761072) box27686_19_gram106 box27686_19_gram129
theorem box27686_19_gram105_checked : box27686_19_gram105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram104_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram105_run box27686_19_gram105_left_eq box27686_19_gram105_right_eq box27686_19_gram106_checked box27686_19_gram129_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
