module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram118_left.bind (run row27686Orientation.signs 2 0x75a3a073))).map Grid.toRows)
private def box27686_25_gram119_run0 : Option (Grid 12) := box27686_25_gram119_run0Rows.map Grid.ofRows
private theorem box27686_25_gram119_run0_eq : (box27686_25_gram118_left.bind (run row27686Orientation.signs 2 0x75a3a073)) = box27686_25_gram119_run0 := by decide +kernel

private theorem box27686_25_gram119_run : box27686_25_gram118_left.bind (run row27686Orientation.signs 2 0x75a3a073) = box27686_25_gram119_run0 :=
  box27686_25_gram119_run0_eq

private def box27686_25_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram119_run0 0 0 1 7 (-163226658534250) false).map Grid.toRows)
private def box27686_25_gram119_left : Option (Grid 12) := box27686_25_gram119_leftRows.map Grid.ofRows
private theorem box27686_25_gram119_left_eq : splitChild? row27686Orientation.signs box27686_25_gram119_run0 0 0 1 7 (-163226658534250) false = box27686_25_gram119_left := by decide +kernel

private def box27686_25_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram119_run0 0 0 1 7 (-163226658534250) true).map Grid.toRows)
private def box27686_25_gram119_right : Option (Grid 12) := box27686_25_gram119_rightRows.map Grid.ofRows
private theorem box27686_25_gram119_right_eq : splitChild? row27686Orientation.signs box27686_25_gram119_run0 0 0 1 7 (-163226658534250) true = box27686_25_gram119_right := by decide +kernel

private def box27686_25_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram119_left.bind (run row27686Orientation.signs 10 0xa970a470a974a471a05150212170974071307041))).map Grid.toRows)
private def box27686_25_gram120_run0 : Option (Grid 12) := box27686_25_gram120_run0Rows.map Grid.ofRows
private theorem box27686_25_gram120_run0_eq : (box27686_25_gram119_left.bind (run row27686Orientation.signs 10 0xa970a470a974a471a05150212170974071307041)) = box27686_25_gram120_run0 := by decide +kernel

private theorem box27686_25_gram120_run : box27686_25_gram119_left.bind (run row27686Orientation.signs 10 0xa970a470a974a471a05150212170974071307041) = box27686_25_gram120_run0 :=
  box27686_25_gram120_run0_eq

private def box27686_25_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram120_run0 0 0 1 10 (163226658534249) false).map Grid.toRows)
private def box27686_25_gram120_left : Option (Grid 12) := box27686_25_gram120_leftRows.map Grid.ofRows
private theorem box27686_25_gram120_left_eq : splitChild? row27686Orientation.signs box27686_25_gram120_run0 0 0 1 10 (163226658534249) false = box27686_25_gram120_left := by decide +kernel

private def box27686_25_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram120_run0 0 0 1 10 (163226658534249) true).map Grid.toRows)
private def box27686_25_gram120_right : Option (Grid 12) := box27686_25_gram120_rightRows.map Grid.ofRows
private theorem box27686_25_gram120_right_eq : splitChild? row27686Orientation.signs box27686_25_gram120_run0 0 0 1 10 (163226658534249) true = box27686_25_gram120_right := by decide +kernel

private def box27686_25_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram120_left.bind (run row27686Orientation.signs 4 0x4351a04154a1a471))).map Grid.toRows)
private def box27686_25_gram121_run0 : Option (Grid 12) := box27686_25_gram121_run0Rows.map Grid.ofRows
private theorem box27686_25_gram121_run0_eq : (box27686_25_gram120_left.bind (run row27686Orientation.signs 4 0x4351a04154a1a471)) = box27686_25_gram121_run0 := by decide +kernel

private theorem box27686_25_gram121_run : box27686_25_gram120_left.bind (run row27686Orientation.signs 4 0x4351a04154a1a471) = box27686_25_gram121_run0 :=
  box27686_25_gram121_run0_eq

private def box27686_25_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram121_run0 0 0 3 7 (-51155392891709) false).map Grid.toRows)
private def box27686_25_gram121_left : Option (Grid 12) := box27686_25_gram121_leftRows.map Grid.ofRows
private theorem box27686_25_gram121_left_eq : splitChild? row27686Orientation.signs box27686_25_gram121_run0 0 0 3 7 (-51155392891709) false = box27686_25_gram121_left := by decide +kernel

private def box27686_25_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram121_run0 0 0 3 7 (-51155392891709) true).map Grid.toRows)
private def box27686_25_gram121_right : Option (Grid 12) := box27686_25_gram121_rightRows.map Grid.ofRows
private theorem box27686_25_gram121_right_eq : splitChild? row27686Orientation.signs box27686_25_gram121_run0 0 0 3 7 (-51155392891709) true = box27686_25_gram121_right := by decide +kernel

private def box27686_25_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram121_left.bind (run row27686Orientation.signs 23 0x73a88793734198709740713087a380a390738091a3417341a04170314031a47071309173a0739143437170317130))).map Grid.toRows)
private def box27686_25_gram122_run0 : Option (Grid 12) := box27686_25_gram122_run0Rows.map Grid.ofRows
private theorem box27686_25_gram122_run0_eq : (box27686_25_gram121_left.bind (run row27686Orientation.signs 23 0x73a88793734198709740713087a380a390738091a3417341a04170314031a47071309173a0739143437170317130)) = box27686_25_gram122_run0 := by decide +kernel

private theorem box27686_25_gram122_run : box27686_25_gram121_left.bind (run row27686Orientation.signs 23 0x73a88793734198709740713087a380a390738091a3417341a04170314031a47071309173a0739143437170317130) = box27686_25_gram122_run0 :=
  box27686_25_gram122_run0_eq

def box27686_25_gram122 : Tree 12 := .close 23 0x73a88793734198709740713087a380a390738091a3417341a04170314031a47071309173a0739143437170317130
private theorem box27686_25_gram122_checked : box27686_25_gram122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram121_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram122_run (by decide +kernel)

private def box27686_25_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram121_right.bind (run row27686Orientation.signs 12 0x403197409073437170314031713043717031713070317130))).map Grid.toRows)
private def box27686_25_gram123_run0 : Option (Grid 12) := box27686_25_gram123_run0Rows.map Grid.ofRows
private theorem box27686_25_gram123_run0_eq : (box27686_25_gram121_right.bind (run row27686Orientation.signs 12 0x403197409073437170314031713043717031713070317130)) = box27686_25_gram123_run0 := by decide +kernel

private theorem box27686_25_gram123_run : box27686_25_gram121_right.bind (run row27686Orientation.signs 12 0x403197409073437170314031713043717031713070317130) = box27686_25_gram123_run0 :=
  box27686_25_gram123_run0_eq

private def box27686_25_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram123_run0 0 0 1 10 (140544712837054) false).map Grid.toRows)
private def box27686_25_gram123_left : Option (Grid 12) := box27686_25_gram123_leftRows.map Grid.ofRows
private theorem box27686_25_gram123_left_eq : splitChild? row27686Orientation.signs box27686_25_gram123_run0 0 0 1 10 (140544712837054) false = box27686_25_gram123_left := by decide +kernel

private def box27686_25_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram123_run0 0 0 1 10 (140544712837054) true).map Grid.toRows)
private def box27686_25_gram123_right : Option (Grid 12) := box27686_25_gram123_rightRows.map Grid.ofRows
private theorem box27686_25_gram123_right_eq : splitChild? row27686Orientation.signs box27686_25_gram123_run0 0 0 1 10 (140544712837054) true = box27686_25_gram123_right := by decide +kernel

private def box27686_25_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram123_left.bind (run row27686Orientation.signs 7 0x8793987087a380a38073a341a041))).map Grid.toRows)
private def box27686_25_gram124_run0 : Option (Grid 12) := box27686_25_gram124_run0Rows.map Grid.ofRows
private theorem box27686_25_gram124_run0_eq : (box27686_25_gram123_left.bind (run row27686Orientation.signs 7 0x8793987087a380a38073a341a041)) = box27686_25_gram124_run0 := by decide +kernel

private theorem box27686_25_gram124_run : box27686_25_gram123_left.bind (run row27686Orientation.signs 7 0x8793987087a380a38073a341a041) = box27686_25_gram124_run0 :=
  box27686_25_gram124_run0_eq

private def box27686_25_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram124_run0 0 0 3 7 (-39348759127148) false).map Grid.toRows)
private def box27686_25_gram124_left : Option (Grid 12) := box27686_25_gram124_leftRows.map Grid.ofRows
private theorem box27686_25_gram124_left_eq : splitChild? row27686Orientation.signs box27686_25_gram124_run0 0 0 3 7 (-39348759127148) false = box27686_25_gram124_left := by decide +kernel

private def box27686_25_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram124_run0 0 0 3 7 (-39348759127148) true).map Grid.toRows)
private def box27686_25_gram124_right : Option (Grid 12) := box27686_25_gram124_rightRows.map Grid.ofRows
private theorem box27686_25_gram124_right_eq : splitChild? row27686Orientation.signs box27686_25_gram124_run0 0 0 3 7 (-39348759127148) true = box27686_25_gram124_right := by decide +kernel

private def box27686_25_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram124_left.bind (run row27686Orientation.signs 12 0x73a88793a37198709740713087a387939073807370317130))).map Grid.toRows)
private def box27686_25_gram125_run0 : Option (Grid 12) := box27686_25_gram125_run0Rows.map Grid.ofRows
private theorem box27686_25_gram125_run0_eq : (box27686_25_gram124_left.bind (run row27686Orientation.signs 12 0x73a88793a37198709740713087a387939073807370317130)) = box27686_25_gram125_run0 := by decide +kernel

private theorem box27686_25_gram125_run : box27686_25_gram124_left.bind (run row27686Orientation.signs 12 0x73a88793a37198709740713087a387939073807370317130) = box27686_25_gram125_run0 :=
  box27686_25_gram125_run0_eq

def box27686_25_gram125 : Tree 12 := .close 12 0x73a88793a37198709740713087a387939073807370317130
private theorem box27686_25_gram125_checked : box27686_25_gram125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram124_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram125_run (by decide +kernel)

private def box27686_25_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram124_right.bind (run row27686Orientation.signs 9 0x73a88793a37198709740713087a370317130))).map Grid.toRows)
private def box27686_25_gram126_run0 : Option (Grid 12) := box27686_25_gram126_run0Rows.map Grid.ofRows
private theorem box27686_25_gram126_run0_eq : (box27686_25_gram124_right.bind (run row27686Orientation.signs 9 0x73a88793a37198709740713087a370317130)) = box27686_25_gram126_run0 := by decide +kernel

private theorem box27686_25_gram126_run : box27686_25_gram124_right.bind (run row27686Orientation.signs 9 0x73a88793a37198709740713087a370317130) = box27686_25_gram126_run0 :=
  box27686_25_gram126_run0_eq

def box27686_25_gram126 : Tree 12 := .close 9 0x73a88793a37198709740713087a370317130
private theorem box27686_25_gram126_checked : box27686_25_gram126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram124_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram126_run (by decide +kernel)

def box27686_25_gram124 : Tree 12 := .split 7 0x8793987087a380a38073a341a041 3 7 (-39348759127148) box27686_25_gram125 box27686_25_gram126
private theorem box27686_25_gram124_checked : box27686_25_gram124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram123_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram124_run box27686_25_gram124_left_eq box27686_25_gram124_right_eq box27686_25_gram125_checked box27686_25_gram126_checked

private def box27686_25_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram123_right.bind (run row27686Orientation.signs 5 0x987087a380a3a341a041))).map Grid.toRows)
private def box27686_25_gram127_run0 : Option (Grid 12) := box27686_25_gram127_run0Rows.map Grid.ofRows
private theorem box27686_25_gram127_run0_eq : (box27686_25_gram123_right.bind (run row27686Orientation.signs 5 0x987087a380a3a341a041)) = box27686_25_gram127_run0 := by decide +kernel

private theorem box27686_25_gram127_run : box27686_25_gram123_right.bind (run row27686Orientation.signs 5 0x987087a380a3a341a041) = box27686_25_gram127_run0 :=
  box27686_25_gram127_run0_eq

private def box27686_25_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram127_run0 0 0 3 7 (-39348759127148) false).map Grid.toRows)
private def box27686_25_gram127_left : Option (Grid 12) := box27686_25_gram127_leftRows.map Grid.ofRows
private theorem box27686_25_gram127_left_eq : splitChild? row27686Orientation.signs box27686_25_gram127_run0 0 0 3 7 (-39348759127148) false = box27686_25_gram127_left := by decide +kernel

private def box27686_25_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram127_run0 0 0 3 7 (-39348759127148) true).map Grid.toRows)
private def box27686_25_gram127_right : Option (Grid 12) := box27686_25_gram127_rightRows.map Grid.ofRows
private theorem box27686_25_gram127_right_eq : splitChild? row27686Orientation.signs box27686_25_gram127_run0 0 0 3 7 (-39348759127148) true = box27686_25_gram127_right := by decide +kernel

private def box27686_25_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram127_left.bind (run row27686Orientation.signs 6 0x73a88793974073a887937031))).map Grid.toRows)
private def box27686_25_gram128_run0 : Option (Grid 12) := box27686_25_gram128_run0Rows.map Grid.ofRows
private theorem box27686_25_gram128_run0_eq : (box27686_25_gram127_left.bind (run row27686Orientation.signs 6 0x73a88793974073a887937031)) = box27686_25_gram128_run0 := by decide +kernel

private theorem box27686_25_gram128_run : box27686_25_gram127_left.bind (run row27686Orientation.signs 6 0x73a88793974073a887937031) = box27686_25_gram128_run0 :=
  box27686_25_gram128_run0_eq

def box27686_25_gram128 : Tree 12 := .close 6 0x73a88793974073a887937031
private theorem box27686_25_gram128_checked : box27686_25_gram128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram127_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram128_run (by decide +kernel)

private def box27686_25_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram127_right.bind (run row27686Orientation.signs 14 0x73a88793974073a88793703140319740713073a88793437170317130))).map Grid.toRows)
private def box27686_25_gram129_run0 : Option (Grid 12) := box27686_25_gram129_run0Rows.map Grid.ofRows
private theorem box27686_25_gram129_run0_eq : (box27686_25_gram127_right.bind (run row27686Orientation.signs 14 0x73a88793974073a88793703140319740713073a88793437170317130)) = box27686_25_gram129_run0 := by decide +kernel

private theorem box27686_25_gram129_run : box27686_25_gram127_right.bind (run row27686Orientation.signs 14 0x73a88793974073a88793703140319740713073a88793437170317130) = box27686_25_gram129_run0 :=
  box27686_25_gram129_run0_eq

def box27686_25_gram129 : Tree 12 := .close 14 0x73a88793974073a88793703140319740713073a88793437170317130
private theorem box27686_25_gram129_checked : box27686_25_gram129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram127_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram129_run (by decide +kernel)

def box27686_25_gram127 : Tree 12 := .split 5 0x987087a380a3a341a041 3 7 (-39348759127148) box27686_25_gram128 box27686_25_gram129
private theorem box27686_25_gram127_checked : box27686_25_gram127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram123_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram127_run box27686_25_gram127_left_eq box27686_25_gram127_right_eq box27686_25_gram128_checked box27686_25_gram129_checked

def box27686_25_gram123 : Tree 12 := .split 12 0x403197409073437170314031713043717031713070317130 1 10 (140544712837054) box27686_25_gram124 box27686_25_gram127
private theorem box27686_25_gram123_checked : box27686_25_gram123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram121_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram123_run box27686_25_gram123_left_eq box27686_25_gram123_right_eq box27686_25_gram124_checked box27686_25_gram127_checked

def box27686_25_gram121 : Tree 12 := .split 4 0x4351a04154a1a471 3 7 (-51155392891709) box27686_25_gram122 box27686_25_gram123
private theorem box27686_25_gram121_checked : box27686_25_gram121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram120_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram121_run box27686_25_gram121_left_eq box27686_25_gram121_right_eq box27686_25_gram122_checked box27686_25_gram123_checked

private def box27686_25_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram120_right.bind (run row27686Orientation.signs 4 0x43a7a983a451a351))).map Grid.toRows)
private def box27686_25_gram130_run0 : Option (Grid 12) := box27686_25_gram130_run0Rows.map Grid.ofRows
private theorem box27686_25_gram130_run0_eq : (box27686_25_gram120_right.bind (run row27686Orientation.signs 4 0x43a7a983a451a351)) = box27686_25_gram130_run0 := by decide +kernel

private theorem box27686_25_gram130_run : box27686_25_gram120_right.bind (run row27686Orientation.signs 4 0x43a7a983a451a351) = box27686_25_gram130_run0 :=
  box27686_25_gram130_run0_eq

private def box27686_25_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram130_run0 0 0 3 7 (-51155392891709) false).map Grid.toRows)
private def box27686_25_gram130_left : Option (Grid 12) := box27686_25_gram130_leftRows.map Grid.ofRows
private theorem box27686_25_gram130_left_eq : splitChild? row27686Orientation.signs box27686_25_gram130_run0 0 0 3 7 (-51155392891709) false = box27686_25_gram130_left := by decide +kernel

private def box27686_25_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram130_run0 0 0 3 7 (-51155392891709) true).map Grid.toRows)
private def box27686_25_gram130_right : Option (Grid 12) := box27686_25_gram130_rightRows.map Grid.ofRows
private theorem box27686_25_gram130_right_eq : splitChild? row27686Orientation.signs box27686_25_gram130_run0 0 0 3 7 (-51155392891709) true = box27686_25_gram130_right := by decide +kernel

private def box27686_25_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram130_left.bind (run row27686Orientation.signs 27 0xa983a973974073a8a3748793a4734371a451a3417341703140319870a4709740a130713087a380a3a073907343717341a04170317130))).map Grid.toRows)
private def box27686_25_gram131_run0 : Option (Grid 12) := box27686_25_gram131_run0Rows.map Grid.ofRows
private theorem box27686_25_gram131_run0_eq : (box27686_25_gram130_left.bind (run row27686Orientation.signs 27 0xa983a973974073a8a3748793a4734371a451a3417341703140319870a4709740a130713087a380a3a073907343717341a04170317130)) = box27686_25_gram131_run0 := by decide +kernel

private theorem box27686_25_gram131_run : box27686_25_gram130_left.bind (run row27686Orientation.signs 27 0xa983a973974073a8a3748793a4734371a451a3417341703140319870a4709740a130713087a380a3a073907343717341a04170317130) = box27686_25_gram131_run0 :=
  box27686_25_gram131_run0_eq

def box27686_25_gram131 : Tree 12 := .close 27 0xa983a973974073a8a3748793a4734371a451a3417341703140319870a4709740a130713087a380a3a073907343717341a04170317130
private theorem box27686_25_gram131_checked : box27686_25_gram131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram130_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram131_run (by decide +kernel)

private def box27686_25_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram130_right.bind (run row27686Orientation.signs 32 0x73a9a9b8a9739873ba809740b0a9a9b8b098b093ba83a973987390738073a0414031a4709740b3a9b3988793a973987390734371703198709740713087a380a3a0739073a0417031403143707130))).map Grid.toRows)
private def box27686_25_gram132_run0 : Option (Grid 12) := box27686_25_gram132_run0Rows.map Grid.ofRows
private theorem box27686_25_gram132_run0_eq : (box27686_25_gram130_right.bind (run row27686Orientation.signs 32 0x73a9a9b8a9739873ba809740b0a9a9b8b098b093ba83a973987390738073a0414031a4709740b3a9b3988793a973987390734371703198709740713087a380a3a0739073a0417031403143707130)) = box27686_25_gram132_run0 := by decide +kernel

private def box27686_25_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram132_run0.bind (run row27686Orientation.signs 7 0x73a9a9b8a9739873ba809740b0a9))).map Grid.toRows)
private def box27686_25_gram132_run32 : Option (Grid 12) := box27686_25_gram132_run32Rows.map Grid.ofRows
private theorem box27686_25_gram132_run32_eq : (box27686_25_gram132_run0.bind (run row27686Orientation.signs 7 0x73a9a9b8a9739873ba809740b0a9)) = box27686_25_gram132_run32 := by decide +kernel

private theorem box27686_25_gram132_run : box27686_25_gram130_right.bind (run row27686Orientation.signs 39 0x73a9a9b8a9739873ba809740b0a9a9b8b098b093ba83a973987390738073a0414031a4709740b3a9b3988793a973987390734371703198709740713087a380a3a0739073a0417031403143707130) = box27686_25_gram132_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x73a9a9b8a9739873ba809740b0a9a9b8b098b093ba83a973987390738073a0414031a4709740b3a9b3988793a973987390734371703198709740713087a380a3a0739073a0417031403143707130 box27686_25_gram132_run0_eq (box27686_25_gram132_run32_eq)

def box27686_25_gram132 : Tree 12 := .close 39 0x73a9a9b8a9739873ba809740b0a9a9b8b098b093ba83a973987390738073a0414031a4709740b3a9b3988793a973987390734371703198709740713087a380a3a0739073a0417031403143707130
private theorem box27686_25_gram132_checked : box27686_25_gram132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram130_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram132_run (by decide +kernel)

def box27686_25_gram130 : Tree 12 := .split 4 0x43a7a983a451a351 3 7 (-51155392891709) box27686_25_gram131 box27686_25_gram132
private theorem box27686_25_gram130_checked : box27686_25_gram130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram120_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram130_run box27686_25_gram130_left_eq box27686_25_gram130_right_eq box27686_25_gram131_checked box27686_25_gram132_checked

def box27686_25_gram120 : Tree 12 := .split 10 0xa970a470a974a471a05150212170974071307041 1 10 (163226658534249) box27686_25_gram121 box27686_25_gram130
private theorem box27686_25_gram120_checked : box27686_25_gram120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram119_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram120_run box27686_25_gram120_left_eq box27686_25_gram120_right_eq box27686_25_gram121_checked box27686_25_gram130_checked

private theorem box27686_25_gram133_run : box27686_25_gram119_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram119_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram119_right

private def box27686_25_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram119_right 0 0 1 10 (163226658534249) false).map Grid.toRows)
private def box27686_25_gram133_left : Option (Grid 12) := box27686_25_gram133_leftRows.map Grid.ofRows
private theorem box27686_25_gram133_left_eq : splitChild? row27686Orientation.signs box27686_25_gram119_right 0 0 1 10 (163226658534249) false = box27686_25_gram133_left := by decide +kernel

private def box27686_25_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram119_right 0 0 1 10 (163226658534249) true).map Grid.toRows)
private def box27686_25_gram133_right : Option (Grid 12) := box27686_25_gram133_rightRows.map Grid.ofRows
private theorem box27686_25_gram133_right_eq : splitChild? row27686Orientation.signs box27686_25_gram119_right 0 0 1 10 (163226658534249) true = box27686_25_gram133_right := by decide +kernel

private def box27686_25_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram133_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_25_gram134_run0 : Option (Grid 12) := box27686_25_gram134_run0Rows.map Grid.ofRows
private theorem box27686_25_gram134_run0_eq : (box27686_25_gram133_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_25_gram134_run0 := by decide +kernel

private theorem box27686_25_gram134_run : box27686_25_gram133_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_25_gram134_run0 :=
  box27686_25_gram134_run0_eq

private def box27686_25_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram134_run0 0 0 1 7 (-140544712837055) false).map Grid.toRows)
private def box27686_25_gram134_left : Option (Grid 12) := box27686_25_gram134_leftRows.map Grid.ofRows
private theorem box27686_25_gram134_left_eq : splitChild? row27686Orientation.signs box27686_25_gram134_run0 0 0 1 7 (-140544712837055) false = box27686_25_gram134_left := by decide +kernel

private def box27686_25_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram134_run0 0 0 1 7 (-140544712837055) true).map Grid.toRows)
private def box27686_25_gram134_right : Option (Grid 12) := box27686_25_gram134_rightRows.map Grid.ofRows
private theorem box27686_25_gram134_right_eq : splitChild? row27686Orientation.signs box27686_25_gram134_run0 0 0 1 7 (-140544712837055) true = box27686_25_gram134_right := by decide +kernel

private def box27686_25_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram134_left.bind (run row27686Orientation.signs 2 0x73414371))).map Grid.toRows)
private def box27686_25_gram135_run0 : Option (Grid 12) := box27686_25_gram135_run0Rows.map Grid.ofRows
private theorem box27686_25_gram135_run0_eq : (box27686_25_gram134_left.bind (run row27686Orientation.signs 2 0x73414371)) = box27686_25_gram135_run0 := by decide +kernel

private theorem box27686_25_gram135_run : box27686_25_gram134_left.bind (run row27686Orientation.signs 2 0x73414371) = box27686_25_gram135_run0 :=
  box27686_25_gram135_run0_eq

private def box27686_25_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram135_run0 0 0 1 10 (140544712837054) false).map Grid.toRows)
private def box27686_25_gram135_left : Option (Grid 12) := box27686_25_gram135_leftRows.map Grid.ofRows
private theorem box27686_25_gram135_left_eq : splitChild? row27686Orientation.signs box27686_25_gram135_run0 0 0 1 10 (140544712837054) false = box27686_25_gram135_left := by decide +kernel

private def box27686_25_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram135_run0 0 0 1 10 (140544712837054) true).map Grid.toRows)
private def box27686_25_gram135_right : Option (Grid 12) := box27686_25_gram135_rightRows.map Grid.ofRows
private theorem box27686_25_gram135_right_eq : splitChild? row27686Orientation.signs box27686_25_gram135_run0 0 0 1 10 (140544712837054) true = box27686_25_gram135_right := by decide +kernel

private def box27686_25_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram135_left.bind (run row27686Orientation.signs 2 0xa041a471))).map Grid.toRows)
private def box27686_25_gram136_run0 : Option (Grid 12) := box27686_25_gram136_run0Rows.map Grid.ofRows
private theorem box27686_25_gram136_run0_eq : (box27686_25_gram135_left.bind (run row27686Orientation.signs 2 0xa041a471)) = box27686_25_gram136_run0 := by decide +kernel

private theorem box27686_25_gram136_run : box27686_25_gram135_left.bind (run row27686Orientation.signs 2 0xa041a471) = box27686_25_gram136_run0 :=
  box27686_25_gram136_run0_eq

private def box27686_25_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram136_run0 0 0 3 7 (-39687460575911) false).map Grid.toRows)
private def box27686_25_gram136_left : Option (Grid 12) := box27686_25_gram136_leftRows.map Grid.ofRows
private theorem box27686_25_gram136_left_eq : splitChild? row27686Orientation.signs box27686_25_gram136_run0 0 0 3 7 (-39687460575911) false = box27686_25_gram136_left := by decide +kernel

private def box27686_25_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram136_run0 0 0 3 7 (-39687460575911) true).map Grid.toRows)
private def box27686_25_gram136_right : Option (Grid 12) := box27686_25_gram136_rightRows.map Grid.ofRows
private theorem box27686_25_gram136_right_eq : splitChild? row27686Orientation.signs box27686_25_gram136_run0 0 0 3 7 (-39687460575911) true = box27686_25_gram136_right := by decide +kernel

private def box27686_25_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram136_left.bind (run row27686Orientation.signs 12 0x9870879390739870974087a380a3a341a041403143717031))).map Grid.toRows)
private def box27686_25_gram137_run0 : Option (Grid 12) := box27686_25_gram137_run0Rows.map Grid.ofRows
private theorem box27686_25_gram137_run0_eq : (box27686_25_gram136_left.bind (run row27686Orientation.signs 12 0x9870879390739870974087a380a3a341a041403143717031)) = box27686_25_gram137_run0 := by decide +kernel

private theorem box27686_25_gram137_run : box27686_25_gram136_left.bind (run row27686Orientation.signs 12 0x9870879390739870974087a380a3a341a041403143717031) = box27686_25_gram137_run0 :=
  box27686_25_gram137_run0_eq

private def box27686_25_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram137_run0 0 0 1 7 (-151885685685653) false).map Grid.toRows)
private def box27686_25_gram137_left : Option (Grid 12) := box27686_25_gram137_leftRows.map Grid.ofRows
private theorem box27686_25_gram137_left_eq : splitChild? row27686Orientation.signs box27686_25_gram137_run0 0 0 1 7 (-151885685685653) false = box27686_25_gram137_left := by decide +kernel

private def box27686_25_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram137_run0 0 0 1 7 (-151885685685653) true).map Grid.toRows)
private def box27686_25_gram137_right : Option (Grid 12) := box27686_25_gram137_rightRows.map Grid.ofRows
private theorem box27686_25_gram137_right_eq : splitChild? row27686Orientation.signs box27686_25_gram137_run0 0 0 1 7 (-151885685685653) true = box27686_25_gram137_right := by decide +kernel

private def box27686_25_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram137_left.bind (run row27686Orientation.signs 4 0x73a88793a3717341))).map Grid.toRows)
private def box27686_25_gram138_run0 : Option (Grid 12) := box27686_25_gram138_run0Rows.map Grid.ofRows
private theorem box27686_25_gram138_run0_eq : (box27686_25_gram137_left.bind (run row27686Orientation.signs 4 0x73a88793a3717341)) = box27686_25_gram138_run0 := by decide +kernel

private theorem box27686_25_gram138_run : box27686_25_gram137_left.bind (run row27686Orientation.signs 4 0x73a88793a3717341) = box27686_25_gram138_run0 :=
  box27686_25_gram138_run0_eq

def box27686_25_gram138 : Tree 12 := .close 4 0x73a88793a3717341
private theorem box27686_25_gram138_checked : box27686_25_gram138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram137_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram138_run (by decide +kernel)

private def box27686_25_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram137_right.bind (run row27686Orientation.signs 3 0x417343717341))).map Grid.toRows)
private def box27686_25_gram139_run0 : Option (Grid 12) := box27686_25_gram139_run0Rows.map Grid.ofRows
private theorem box27686_25_gram139_run0_eq : (box27686_25_gram137_right.bind (run row27686Orientation.signs 3 0x417343717341)) = box27686_25_gram139_run0 := by decide +kernel

private theorem box27686_25_gram139_run : box27686_25_gram137_right.bind (run row27686Orientation.signs 3 0x417343717341) = box27686_25_gram139_run0 :=
  box27686_25_gram139_run0_eq

def box27686_25_gram139 : Tree 12 := .close 3 0x417343717341
private theorem box27686_25_gram139_checked : box27686_25_gram139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram137_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram139_run (by decide +kernel)

def box27686_25_gram137 : Tree 12 := .split 12 0x9870879390739870974087a380a3a341a041403143717031 1 7 (-151885685685653) box27686_25_gram138 box27686_25_gram139
private theorem box27686_25_gram137_checked : box27686_25_gram137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram136_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram137_run box27686_25_gram137_left_eq box27686_25_gram137_right_eq box27686_25_gram138_checked box27686_25_gram139_checked

private theorem box27686_25_gram140_run : box27686_25_gram136_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram136_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram136_right

private def box27686_25_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram136_right 0 0 1 7 (-151885685685653) false).map Grid.toRows)
private def box27686_25_gram140_left : Option (Grid 12) := box27686_25_gram140_leftRows.map Grid.ofRows
private theorem box27686_25_gram140_left_eq : splitChild? row27686Orientation.signs box27686_25_gram136_right 0 0 1 7 (-151885685685653) false = box27686_25_gram140_left := by decide +kernel

private def box27686_25_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram136_right 0 0 1 7 (-151885685685653) true).map Grid.toRows)
private def box27686_25_gram140_right : Option (Grid 12) := box27686_25_gram140_rightRows.map Grid.ofRows
private theorem box27686_25_gram140_right_eq : splitChild? row27686Orientation.signs box27686_25_gram136_right 0 0 1 7 (-151885685685653) true = box27686_25_gram140_right := by decide +kernel

private def box27686_25_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram140_left.bind (run row27686Orientation.signs 8 0x73a887939870974087a380a3a3717031))).map Grid.toRows)
private def box27686_25_gram141_run0 : Option (Grid 12) := box27686_25_gram141_run0Rows.map Grid.ofRows
private theorem box27686_25_gram141_run0_eq : (box27686_25_gram140_left.bind (run row27686Orientation.signs 8 0x73a887939870974087a380a3a3717031)) = box27686_25_gram141_run0 := by decide +kernel

private theorem box27686_25_gram141_run : box27686_25_gram140_left.bind (run row27686Orientation.signs 8 0x73a887939870974087a380a3a3717031) = box27686_25_gram141_run0 :=
  box27686_25_gram141_run0_eq

def box27686_25_gram141 : Tree 12 := .close 8 0x73a887939870974087a380a3a3717031
private theorem box27686_25_gram141_checked : box27686_25_gram141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram140_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram141_run (by decide +kernel)

private def box27686_25_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram140_right.bind (run row27686Orientation.signs 8 0x73a887939870974087a380a3a3717031))).map Grid.toRows)
private def box27686_25_gram142_run0 : Option (Grid 12) := box27686_25_gram142_run0Rows.map Grid.ofRows
private theorem box27686_25_gram142_run0_eq : (box27686_25_gram140_right.bind (run row27686Orientation.signs 8 0x73a887939870974087a380a3a3717031)) = box27686_25_gram142_run0 := by decide +kernel

private theorem box27686_25_gram142_run : box27686_25_gram140_right.bind (run row27686Orientation.signs 8 0x73a887939870974087a380a3a3717031) = box27686_25_gram142_run0 :=
  box27686_25_gram142_run0_eq

def box27686_25_gram142 : Tree 12 := .close 8 0x73a887939870974087a380a3a3717031
private theorem box27686_25_gram142_checked : box27686_25_gram142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram140_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram142_run (by decide +kernel)

def box27686_25_gram140 : Tree 12 := .split 0 0x0 1 7 (-151885685685653) box27686_25_gram141 box27686_25_gram142
private theorem box27686_25_gram140_checked : box27686_25_gram140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram136_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram140_run box27686_25_gram140_left_eq box27686_25_gram140_right_eq box27686_25_gram141_checked box27686_25_gram142_checked

def box27686_25_gram136 : Tree 12 := .split 2 0xa041a471 3 7 (-39687460575911) box27686_25_gram137 box27686_25_gram140
private theorem box27686_25_gram136_checked : box27686_25_gram136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram135_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram136_run box27686_25_gram136_left_eq box27686_25_gram136_right_eq box27686_25_gram137_checked box27686_25_gram140_checked

private def box27686_25_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram135_right.bind (run row27686Orientation.signs 2 0xa041a471))).map Grid.toRows)
private def box27686_25_gram143_run0 : Option (Grid 12) := box27686_25_gram143_run0Rows.map Grid.ofRows
private theorem box27686_25_gram143_run0_eq : (box27686_25_gram135_right.bind (run row27686Orientation.signs 2 0xa041a471)) = box27686_25_gram143_run0 := by decide +kernel

private theorem box27686_25_gram143_run : box27686_25_gram135_right.bind (run row27686Orientation.signs 2 0xa041a471) = box27686_25_gram143_run0 :=
  box27686_25_gram143_run0_eq

private def box27686_25_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram143_run0 0 0 3 7 (-39687460575911) false).map Grid.toRows)
private def box27686_25_gram143_left : Option (Grid 12) := box27686_25_gram143_leftRows.map Grid.ofRows
private theorem box27686_25_gram143_left_eq : splitChild? row27686Orientation.signs box27686_25_gram143_run0 0 0 3 7 (-39687460575911) false = box27686_25_gram143_left := by decide +kernel

private def box27686_25_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram143_run0 0 0 3 7 (-39687460575911) true).map Grid.toRows)
private def box27686_25_gram143_right : Option (Grid 12) := box27686_25_gram143_rightRows.map Grid.ofRows
private theorem box27686_25_gram143_right_eq : splitChild? row27686Orientation.signs box27686_25_gram143_run0 0 0 3 7 (-39687460575911) true = box27686_25_gram143_right := by decide +kernel

private def box27686_25_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram143_left.bind (run row27686Orientation.signs 8 0x9870974080a3403187a38073a3717031))).map Grid.toRows)
private def box27686_25_gram144_run0 : Option (Grid 12) := box27686_25_gram144_run0Rows.map Grid.ofRows
private theorem box27686_25_gram144_run0_eq : (box27686_25_gram143_left.bind (run row27686Orientation.signs 8 0x9870974080a3403187a38073a3717031)) = box27686_25_gram144_run0 := by decide +kernel

private theorem box27686_25_gram144_run : box27686_25_gram143_left.bind (run row27686Orientation.signs 8 0x9870974080a3403187a38073a3717031) = box27686_25_gram144_run0 :=
  box27686_25_gram144_run0_eq

private def box27686_25_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram144_run0 0 0 1 7 (-151885685685653) false).map Grid.toRows)
private def box27686_25_gram144_left : Option (Grid 12) := box27686_25_gram144_leftRows.map Grid.ofRows
private theorem box27686_25_gram144_left_eq : splitChild? row27686Orientation.signs box27686_25_gram144_run0 0 0 1 7 (-151885685685653) false = box27686_25_gram144_left := by decide +kernel

private def box27686_25_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram144_run0 0 0 1 7 (-151885685685653) true).map Grid.toRows)
private def box27686_25_gram144_right : Option (Grid 12) := box27686_25_gram144_rightRows.map Grid.ofRows
private theorem box27686_25_gram144_right_eq : splitChild? row27686Orientation.signs box27686_25_gram144_run0 0 0 1 7 (-151885685685653) true = box27686_25_gram144_right := by decide +kernel

private def box27686_25_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram144_left.bind (run row27686Orientation.signs 26 0xba98a9739873ba81974073a8b198a38787a38793b193a98398739173703140319740a38787a3879390739743a371437173417031))).map Grid.toRows)
private def box27686_25_gram145_run0 : Option (Grid 12) := box27686_25_gram145_run0Rows.map Grid.ofRows
private theorem box27686_25_gram145_run0_eq : (box27686_25_gram144_left.bind (run row27686Orientation.signs 26 0xba98a9739873ba81974073a8b198a38787a38793b193a98398739173703140319740a38787a3879390739743a371437173417031)) = box27686_25_gram145_run0 := by decide +kernel

private theorem box27686_25_gram145_run : box27686_25_gram144_left.bind (run row27686Orientation.signs 26 0xba98a9739873ba81974073a8b198a38787a38793b193a98398739173703140319740a38787a3879390739743a371437173417031) = box27686_25_gram145_run0 :=
  box27686_25_gram145_run0_eq

def box27686_25_gram145 : Tree 12 := .close 26 0xba98a9739873ba81974073a8b198a38787a38793b193a98398739173703140319740a38787a3879390739743a371437173417031
private theorem box27686_25_gram145_checked : box27686_25_gram145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram144_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram145_run (by decide +kernel)

private def box27686_25_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram144_right.bind (run row27686Orientation.signs 3 0x417343717341))).map Grid.toRows)
private def box27686_25_gram146_run0 : Option (Grid 12) := box27686_25_gram146_run0Rows.map Grid.ofRows
private theorem box27686_25_gram146_run0_eq : (box27686_25_gram144_right.bind (run row27686Orientation.signs 3 0x417343717341)) = box27686_25_gram146_run0 := by decide +kernel

private theorem box27686_25_gram146_run : box27686_25_gram144_right.bind (run row27686Orientation.signs 3 0x417343717341) = box27686_25_gram146_run0 :=
  box27686_25_gram146_run0_eq

def box27686_25_gram146 : Tree 12 := .close 3 0x417343717341
private theorem box27686_25_gram146_checked : box27686_25_gram146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram144_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram146_run (by decide +kernel)

def box27686_25_gram144 : Tree 12 := .split 8 0x9870974080a3403187a38073a3717031 1 7 (-151885685685653) box27686_25_gram145 box27686_25_gram146
private theorem box27686_25_gram144_checked : box27686_25_gram144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram143_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram144_run box27686_25_gram144_left_eq box27686_25_gram144_right_eq box27686_25_gram145_checked box27686_25_gram146_checked

private theorem box27686_25_gram147_run : box27686_25_gram143_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram143_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram143_right

private def box27686_25_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram143_right 0 0 1 7 (-151885685685653) false).map Grid.toRows)
private def box27686_25_gram147_left : Option (Grid 12) := box27686_25_gram147_leftRows.map Grid.ofRows
private theorem box27686_25_gram147_left_eq : splitChild? row27686Orientation.signs box27686_25_gram143_right 0 0 1 7 (-151885685685653) false = box27686_25_gram147_left := by decide +kernel

private def box27686_25_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram143_right 0 0 1 7 (-151885685685653) true).map Grid.toRows)
private def box27686_25_gram147_right : Option (Grid 12) := box27686_25_gram147_rightRows.map Grid.ofRows
private theorem box27686_25_gram147_right_eq : splitChild? row27686Orientation.signs box27686_25_gram143_right 0 0 1 7 (-151885685685653) true = box27686_25_gram147_right := by decide +kernel

private def box27686_25_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram147_left.bind (run row27686Orientation.signs 19 0x40a9a9b8ba81a940b198b1939173b398a9739873a04140319870974087a380a3a471a3717031))).map Grid.toRows)
private def box27686_25_gram148_run0 : Option (Grid 12) := box27686_25_gram148_run0Rows.map Grid.ofRows
private theorem box27686_25_gram148_run0_eq : (box27686_25_gram147_left.bind (run row27686Orientation.signs 19 0x40a9a9b8ba81a940b198b1939173b398a9739873a04140319870974087a380a3a471a3717031)) = box27686_25_gram148_run0 := by decide +kernel

private theorem box27686_25_gram148_run : box27686_25_gram147_left.bind (run row27686Orientation.signs 19 0x40a9a9b8ba81a940b198b1939173b398a9739873a04140319870974087a380a3a471a3717031) = box27686_25_gram148_run0 :=
  box27686_25_gram148_run0_eq

def box27686_25_gram148 : Tree 12 := .close 19 0x40a9a9b8ba81a940b198b1939173b398a9739873a04140319870974087a380a3a471a3717031
private theorem box27686_25_gram148_checked : box27686_25_gram148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram147_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram148_run (by decide +kernel)

private def box27686_25_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram147_right.bind (run row27686Orientation.signs 18 0x71a9a9b8ba81b198b193987391739740b398987340319870974087a380a3a37143717031))).map Grid.toRows)
private def box27686_25_gram149_run0 : Option (Grid 12) := box27686_25_gram149_run0Rows.map Grid.ofRows
private theorem box27686_25_gram149_run0_eq : (box27686_25_gram147_right.bind (run row27686Orientation.signs 18 0x71a9a9b8ba81b198b193987391739740b398987340319870974087a380a3a37143717031)) = box27686_25_gram149_run0 := by decide +kernel

private theorem box27686_25_gram149_run : box27686_25_gram147_right.bind (run row27686Orientation.signs 18 0x71a9a9b8ba81b198b193987391739740b398987340319870974087a380a3a37143717031) = box27686_25_gram149_run0 :=
  box27686_25_gram149_run0_eq

def box27686_25_gram149 : Tree 12 := .close 18 0x71a9a9b8ba81b198b193987391739740b398987340319870974087a380a3a37143717031
private theorem box27686_25_gram149_checked : box27686_25_gram149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram147_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram149_run (by decide +kernel)

def box27686_25_gram147 : Tree 12 := .split 0 0x0 1 7 (-151885685685653) box27686_25_gram148 box27686_25_gram149
private theorem box27686_25_gram147_checked : box27686_25_gram147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram143_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram147_run box27686_25_gram147_left_eq box27686_25_gram147_right_eq box27686_25_gram148_checked box27686_25_gram149_checked

def box27686_25_gram143 : Tree 12 := .split 2 0xa041a471 3 7 (-39687460575911) box27686_25_gram144 box27686_25_gram147
private theorem box27686_25_gram143_checked : box27686_25_gram143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram135_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram143_run box27686_25_gram143_left_eq box27686_25_gram143_right_eq box27686_25_gram144_checked box27686_25_gram147_checked

def box27686_25_gram135 : Tree 12 := .split 2 0x73414371 1 10 (140544712837054) box27686_25_gram136 box27686_25_gram143
private theorem box27686_25_gram135_checked : box27686_25_gram135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram134_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram135_run box27686_25_gram135_left_eq box27686_25_gram135_right_eq box27686_25_gram136_checked box27686_25_gram143_checked

private def box27686_25_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram134_right.bind (run row27686Orientation.signs 8 0x9740a941974173414031914343717031))).map Grid.toRows)
private def box27686_25_gram150_run0 : Option (Grid 12) := box27686_25_gram150_run0Rows.map Grid.ofRows
private theorem box27686_25_gram150_run0_eq : (box27686_25_gram134_right.bind (run row27686Orientation.signs 8 0x9740a941974173414031914343717031)) = box27686_25_gram150_run0 := by decide +kernel

private theorem box27686_25_gram150_run : box27686_25_gram134_right.bind (run row27686Orientation.signs 8 0x9740a941974173414031914343717031) = box27686_25_gram150_run0 :=
  box27686_25_gram150_run0_eq

private def box27686_25_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram150_run0 0 0 1 10 (140544712837054) false).map Grid.toRows)
private def box27686_25_gram150_left : Option (Grid 12) := box27686_25_gram150_leftRows.map Grid.ofRows
private theorem box27686_25_gram150_left_eq : splitChild? row27686Orientation.signs box27686_25_gram150_run0 0 0 1 10 (140544712837054) false = box27686_25_gram150_left := by decide +kernel

private def box27686_25_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram150_run0 0 0 1 10 (140544712837054) true).map Grid.toRows)
private def box27686_25_gram150_right : Option (Grid 12) := box27686_25_gram150_rightRows.map Grid.ofRows
private theorem box27686_25_gram150_right_eq : splitChild? row27686Orientation.signs box27686_25_gram150_run0 0 0 1 10 (140544712837054) true = box27686_25_gram150_right := by decide +kernel

private theorem box27686_25_gram151_run : box27686_25_gram150_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram150_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram150_left

private def box27686_25_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram150_left 0 0 1 7 (-129203739988457) false).map Grid.toRows)
private def box27686_25_gram151_left : Option (Grid 12) := box27686_25_gram151_leftRows.map Grid.ofRows
private theorem box27686_25_gram151_left_eq : splitChild? row27686Orientation.signs box27686_25_gram150_left 0 0 1 7 (-129203739988457) false = box27686_25_gram151_left := by decide +kernel

private def box27686_25_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram150_left 0 0 1 7 (-129203739988457) true).map Grid.toRows)
private def box27686_25_gram151_right : Option (Grid 12) := box27686_25_gram151_rightRows.map Grid.ofRows
private theorem box27686_25_gram151_right_eq : splitChild? row27686Orientation.signs box27686_25_gram150_left 0 0 1 7 (-129203739988457) true = box27686_25_gram151_right := by decide +kernel

private def box27686_25_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram151_left.bind (run row27686Orientation.signs 24 0x30a7a397a094a983a3717031a940974073a887939871a041703140319740914087a390739143a471a371437173417031))).map Grid.toRows)
private def box27686_25_gram152_run0 : Option (Grid 12) := box27686_25_gram152_run0Rows.map Grid.ofRows
private theorem box27686_25_gram152_run0_eq : (box27686_25_gram151_left.bind (run row27686Orientation.signs 24 0x30a7a397a094a983a3717031a940974073a887939871a041703140319740914087a390739143a471a371437173417031)) = box27686_25_gram152_run0 := by decide +kernel

private theorem box27686_25_gram152_run : box27686_25_gram151_left.bind (run row27686Orientation.signs 24 0x30a7a397a094a983a3717031a940974073a887939871a041703140319740914087a390739143a471a371437173417031) = box27686_25_gram152_run0 :=
  box27686_25_gram152_run0_eq

def box27686_25_gram152 : Tree 12 := .close 24 0x30a7a397a094a983a3717031a940974073a887939871a041703140319740914087a390739143a471a371437173417031
private theorem box27686_25_gram152_checked : box27686_25_gram152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram151_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram152_run (by decide +kernel)

private def box27686_25_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram151_right.bind (run row27686Orientation.signs 12 0x84938091987197319740914087a3a471a371437173417031))).map Grid.toRows)
private def box27686_25_gram153_run0 : Option (Grid 12) := box27686_25_gram153_run0Rows.map Grid.ofRows
private theorem box27686_25_gram153_run0_eq : (box27686_25_gram151_right.bind (run row27686Orientation.signs 12 0x84938091987197319740914087a3a471a371437173417031)) = box27686_25_gram153_run0 := by decide +kernel

private theorem box27686_25_gram153_run : box27686_25_gram151_right.bind (run row27686Orientation.signs 12 0x84938091987197319740914087a3a471a371437173417031) = box27686_25_gram153_run0 :=
  box27686_25_gram153_run0_eq

private def box27686_25_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram153_run0 0 0 1 10 (129203739988456) false).map Grid.toRows)
private def box27686_25_gram153_left : Option (Grid 12) := box27686_25_gram153_leftRows.map Grid.ofRows
private theorem box27686_25_gram153_left_eq : splitChild? row27686Orientation.signs box27686_25_gram153_run0 0 0 1 10 (129203739988456) false = box27686_25_gram153_left := by decide +kernel

private def box27686_25_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram153_run0 0 0 1 10 (129203739988456) true).map Grid.toRows)
private def box27686_25_gram153_right : Option (Grid 12) := box27686_25_gram153_rightRows.map Grid.ofRows
private theorem box27686_25_gram153_right_eq : splitChild? row27686Orientation.signs box27686_25_gram153_run0 0 0 1 10 (129203739988456) true = box27686_25_gram153_right := by decide +kernel

private def box27686_25_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram153_left.bind (run row27686Orientation.signs 8 0xa094a08480a3a9839073a471a341a041))).map Grid.toRows)
private def box27686_25_gram154_run0 : Option (Grid 12) := box27686_25_gram154_run0Rows.map Grid.ofRows
private theorem box27686_25_gram154_run0_eq : (box27686_25_gram153_left.bind (run row27686Orientation.signs 8 0xa094a08480a3a9839073a471a341a041)) = box27686_25_gram154_run0 := by decide +kernel

private theorem box27686_25_gram154_run : box27686_25_gram153_left.bind (run row27686Orientation.signs 8 0xa094a08480a3a9839073a471a341a041) = box27686_25_gram154_run0 :=
  box27686_25_gram154_run0_eq

def box27686_25_gram154 : Tree 12 := .close 8 0xa094a08480a3a9839073a471a341a041
private theorem box27686_25_gram154_checked : box27686_25_gram154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram153_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram154_run (by decide +kernel)

private def box27686_25_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram153_right.bind (run row27686Orientation.signs 8 0x73a887939873a34187a3a471a371a341))).map Grid.toRows)
private def box27686_25_gram155_run0 : Option (Grid 12) := box27686_25_gram155_run0Rows.map Grid.ofRows
private theorem box27686_25_gram155_run0_eq : (box27686_25_gram153_right.bind (run row27686Orientation.signs 8 0x73a887939873a34187a3a471a371a341)) = box27686_25_gram155_run0 := by decide +kernel

private theorem box27686_25_gram155_run : box27686_25_gram153_right.bind (run row27686Orientation.signs 8 0x73a887939873a34187a3a471a371a341) = box27686_25_gram155_run0 :=
  box27686_25_gram155_run0_eq

def box27686_25_gram155 : Tree 12 := .close 8 0x73a887939873a34187a3a471a371a341
private theorem box27686_25_gram155_checked : box27686_25_gram155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram153_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram155_run (by decide +kernel)

def box27686_25_gram153 : Tree 12 := .split 12 0x84938091987197319740914087a3a471a371437173417031 1 10 (129203739988456) box27686_25_gram154 box27686_25_gram155
private theorem box27686_25_gram153_checked : box27686_25_gram153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram151_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram153_run box27686_25_gram153_left_eq box27686_25_gram153_right_eq box27686_25_gram154_checked box27686_25_gram155_checked

def box27686_25_gram151 : Tree 12 := .split 0 0x0 1 7 (-129203739988457) box27686_25_gram152 box27686_25_gram153
private theorem box27686_25_gram151_checked : box27686_25_gram151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram150_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram151_run box27686_25_gram151_left_eq box27686_25_gram151_right_eq box27686_25_gram152_checked box27686_25_gram153_checked

private def box27686_25_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram150_right.bind (run row27686Orientation.signs 8 0x84939871a04187a375a1a971a471a371))).map Grid.toRows)
private def box27686_25_gram156_run0 : Option (Grid 12) := box27686_25_gram156_run0Rows.map Grid.ofRows
private theorem box27686_25_gram156_run0_eq : (box27686_25_gram150_right.bind (run row27686Orientation.signs 8 0x84939871a04187a375a1a971a471a371)) = box27686_25_gram156_run0 := by decide +kernel

private theorem box27686_25_gram156_run : box27686_25_gram150_right.bind (run row27686Orientation.signs 8 0x84939871a04187a375a1a971a471a371) = box27686_25_gram156_run0 :=
  box27686_25_gram156_run0_eq

private def box27686_25_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram156_run0 0 0 1 7 (-129203739988457) false).map Grid.toRows)
private def box27686_25_gram156_left : Option (Grid 12) := box27686_25_gram156_leftRows.map Grid.ofRows
private theorem box27686_25_gram156_left_eq : splitChild? row27686Orientation.signs box27686_25_gram156_run0 0 0 1 7 (-129203739988457) false = box27686_25_gram156_left := by decide +kernel

private def box27686_25_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram156_run0 0 0 1 7 (-129203739988457) true).map Grid.toRows)
private def box27686_25_gram156_right : Option (Grid 12) := box27686_25_gram156_rightRows.map Grid.ofRows
private theorem box27686_25_gram156_right_eq : splitChild? row27686Orientation.signs box27686_25_gram156_run0 0 0 1 7 (-129203739988457) true = box27686_25_gram156_right := by decide +kernel

private def box27686_25_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram156_left.bind (run row27686Orientation.signs 32 0x71b991b8b7a8ba98b1a5917497a39873b573b3a973a9a9b8b7a8ba81b781b1988793b193a9739873917381739740b39887939873703140319840974087a380a384938471a371437173417031))).map Grid.toRows)
private def box27686_25_gram157_run0 : Option (Grid 12) := box27686_25_gram157_run0Rows.map Grid.ofRows
private theorem box27686_25_gram157_run0_eq : (box27686_25_gram156_left.bind (run row27686Orientation.signs 32 0x71b991b8b7a8ba98b1a5917497a39873b573b3a973a9a9b8b7a8ba81b781b1988793b193a9739873917381739740b39887939873703140319840974087a380a384938471a371437173417031)) = box27686_25_gram157_run0 := by decide +kernel

private def box27686_25_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram157_run0.bind (run row27686Orientation.signs 6 0x71b991b8b7a8ba98b1a59174))).map Grid.toRows)
private def box27686_25_gram157_run32 : Option (Grid 12) := box27686_25_gram157_run32Rows.map Grid.ofRows
private theorem box27686_25_gram157_run32_eq : (box27686_25_gram157_run0.bind (run row27686Orientation.signs 6 0x71b991b8b7a8ba98b1a59174)) = box27686_25_gram157_run32 := by decide +kernel

private theorem box27686_25_gram157_run : box27686_25_gram156_left.bind (run row27686Orientation.signs 38 0x71b991b8b7a8ba98b1a5917497a39873b573b3a973a9a9b8b7a8ba81b781b1988793b193a9739873917381739740b39887939873703140319840974087a380a384938471a371437173417031) = box27686_25_gram157_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x71b991b8b7a8ba98b1a5917497a39873b573b3a973a9a9b8b7a8ba81b781b1988793b193a9739873917381739740b39887939873703140319840974087a380a384938471a371437173417031 box27686_25_gram157_run0_eq (box27686_25_gram157_run32_eq)

def box27686_25_gram157 : Tree 12 := .close 38 0x71b991b8b7a8ba98b1a5917497a39873b573b3a973a9a9b8b7a8ba81b781b1988793b193a9739873917381739740b39887939873703140319840974087a380a384938471a371437173417031
private theorem box27686_25_gram157_checked : box27686_25_gram157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram156_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram157_run (by decide +kernel)

private def box27686_25_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram156_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781b7a8b1988793b193ba83a97391739740b398987352737031403132709840974087a380a375a18471a3715371437173417031))).map Grid.toRows)
private def box27686_25_gram158_run0 : Option (Grid 12) := box27686_25_gram158_run0Rows.map Grid.ofRows
private theorem box27686_25_gram158_run0_eq : (box27686_25_gram156_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781b7a8b1988793b193ba83a97391739740b398987352737031403132709840974087a380a375a18471a3715371437173417031)) = box27686_25_gram158_run0 := by decide +kernel

private def box27686_25_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram158_run0.bind (run row27686Orientation.signs 4 0x52b6b265b573b273))).map Grid.toRows)
private def box27686_25_gram158_run32 : Option (Grid 12) := box27686_25_gram158_run32Rows.map Grid.ofRows
private theorem box27686_25_gram158_run32_eq : (box27686_25_gram158_run0.bind (run row27686Orientation.signs 4 0x52b6b265b573b273)) = box27686_25_gram158_run32 := by decide +kernel

private theorem box27686_25_gram158_run : box27686_25_gram156_right.bind (run row27686Orientation.signs 36 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781b7a8b1988793b193ba83a97391739740b398987352737031403132709840974087a380a375a18471a3715371437173417031) = box27686_25_gram158_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781b7a8b1988793b193ba83a97391739740b398987352737031403132709840974087a380a375a18471a3715371437173417031 box27686_25_gram158_run0_eq (box27686_25_gram158_run32_eq)

def box27686_25_gram158 : Tree 12 := .close 36 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781b7a8b1988793b193ba83a97391739740b398987352737031403132709840974087a380a375a18471a3715371437173417031
private theorem box27686_25_gram158_checked : box27686_25_gram158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram156_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram158_run (by decide +kernel)

def box27686_25_gram156 : Tree 12 := .split 8 0x84939871a04187a375a1a971a471a371 1 7 (-129203739988457) box27686_25_gram157 box27686_25_gram158
private theorem box27686_25_gram156_checked : box27686_25_gram156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram150_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram156_run box27686_25_gram156_left_eq box27686_25_gram156_right_eq box27686_25_gram157_checked box27686_25_gram158_checked

def box27686_25_gram150 : Tree 12 := .split 8 0x9740a941974173414031914343717031 1 10 (140544712837054) box27686_25_gram151 box27686_25_gram156
private theorem box27686_25_gram150_checked : box27686_25_gram150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram134_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram150_run box27686_25_gram150_left_eq box27686_25_gram150_right_eq box27686_25_gram151_checked box27686_25_gram156_checked

def box27686_25_gram134 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-140544712837055) box27686_25_gram135 box27686_25_gram150
private theorem box27686_25_gram134_checked : box27686_25_gram134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram133_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram134_run box27686_25_gram134_left_eq box27686_25_gram134_right_eq box27686_25_gram135_checked box27686_25_gram150_checked

private def box27686_25_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram133_right.bind (run row27686Orientation.signs 22 0x879384939810917397404031a94080a3437197417341a03170314375917471a375a154a1a471a451a351a931))).map Grid.toRows)
private def box27686_25_gram159_run0 : Option (Grid 12) := box27686_25_gram159_run0Rows.map Grid.ofRows
private theorem box27686_25_gram159_run0_eq : (box27686_25_gram133_right.bind (run row27686Orientation.signs 22 0x879384939810917397404031a94080a3437197417341a03170314375917471a375a154a1a471a451a351a931)) = box27686_25_gram159_run0 := by decide +kernel

private theorem box27686_25_gram159_run : box27686_25_gram133_right.bind (run row27686Orientation.signs 22 0x879384939810917397404031a94080a3437197417341a03170314375917471a375a154a1a471a451a351a931) = box27686_25_gram159_run0 :=
  box27686_25_gram159_run0_eq

private def box27686_25_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram159_run0 0 0 1 10 (185908604231444) false).map Grid.toRows)
private def box27686_25_gram159_left : Option (Grid 12) := box27686_25_gram159_leftRows.map Grid.ofRows
private theorem box27686_25_gram159_left_eq : splitChild? row27686Orientation.signs box27686_25_gram159_run0 0 0 1 10 (185908604231444) false = box27686_25_gram159_left := by decide +kernel

private def box27686_25_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram159_run0 0 0 1 10 (185908604231444) true).map Grid.toRows)
private def box27686_25_gram159_right : Option (Grid 12) := box27686_25_gram159_rightRows.map Grid.ofRows
private theorem box27686_25_gram159_right_eq : splitChild? row27686Orientation.signs box27686_25_gram159_run0 0 0 1 10 (185908604231444) true = box27686_25_gram159_right := by decide +kernel

private def box27686_25_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram159_left.bind (run row27686Orientation.signs 8 0x984080a38471a03187a381a3a341a451))).map Grid.toRows)
private def box27686_25_gram160_run0 : Option (Grid 12) := box27686_25_gram160_run0Rows.map Grid.ofRows
private theorem box27686_25_gram160_run0_eq : (box27686_25_gram159_left.bind (run row27686Orientation.signs 8 0x984080a38471a03187a381a3a341a451)) = box27686_25_gram160_run0 := by decide +kernel

private theorem box27686_25_gram160_run : box27686_25_gram159_left.bind (run row27686Orientation.signs 8 0x984080a38471a03187a381a3a341a451) = box27686_25_gram160_run0 :=
  box27686_25_gram160_run0_eq

private def box27686_25_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram160_run0 0 0 1 7 (-147105649034047) false).map Grid.toRows)
private def box27686_25_gram160_left : Option (Grid 12) := box27686_25_gram160_leftRows.map Grid.ofRows
private theorem box27686_25_gram160_left_eq : splitChild? row27686Orientation.signs box27686_25_gram160_run0 0 0 1 7 (-147105649034047) false = box27686_25_gram160_left := by decide +kernel

private def box27686_25_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram160_run0 0 0 1 7 (-147105649034047) true).map Grid.toRows)
private def box27686_25_gram160_right : Option (Grid 12) := box27686_25_gram160_rightRows.map Grid.ofRows
private theorem box27686_25_gram160_right_eq : splitChild? row27686Orientation.signs box27686_25_gram160_run0 0 0 1 7 (-147105649034047) true = box27686_25_gram160_right := by decide +kernel

private def box27686_25_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram160_left.bind (run row27686Orientation.signs 20 0x73a9a9b8ba81b198b1939740b39898739173907370314031a94098409740a4718471437173417031))).map Grid.toRows)
private def box27686_25_gram161_run0 : Option (Grid 12) := box27686_25_gram161_run0Rows.map Grid.ofRows
private theorem box27686_25_gram161_run0_eq : (box27686_25_gram160_left.bind (run row27686Orientation.signs 20 0x73a9a9b8ba81b198b1939740b39898739173907370314031a94098409740a4718471437173417031)) = box27686_25_gram161_run0 := by decide +kernel

private theorem box27686_25_gram161_run : box27686_25_gram160_left.bind (run row27686Orientation.signs 20 0x73a9a9b8ba81b198b1939740b39898739173907370314031a94098409740a4718471437173417031) = box27686_25_gram161_run0 :=
  box27686_25_gram161_run0_eq

def box27686_25_gram161 : Tree 12 := .close 20 0x73a9a9b8ba81b198b1939740b39898739173907370314031a94098409740a4718471437173417031
private theorem box27686_25_gram161_checked : box27686_25_gram161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram160_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram161_run (by decide +kernel)

private def box27686_25_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram160_right.bind (run row27686Orientation.signs 32 0x71a5a175719475b397a375a391a3b783a973b753a341a490b3a973a9a9b8b7a887939083a9739873ba8180419740b198b19398739173a07390737031403197409140b39887a381a39873a371437173417031))).map Grid.toRows)
private def box27686_25_gram162_run0 : Option (Grid 12) := box27686_25_gram162_run0Rows.map Grid.ofRows
private theorem box27686_25_gram162_run0_eq : (box27686_25_gram160_right.bind (run row27686Orientation.signs 32 0x71a5a175719475b397a375a391a3b783a973b753a341a490b3a973a9a9b8b7a887939083a9739873ba8180419740b198b19398739173a07390737031403197409140b39887a381a39873a371437173417031)) = box27686_25_gram162_run0 := by decide +kernel

private def box27686_25_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram162_run0.bind (run row27686Orientation.signs 9 0x71a5a175719475b397a375a391a3b783a973))).map Grid.toRows)
private def box27686_25_gram162_run32 : Option (Grid 12) := box27686_25_gram162_run32Rows.map Grid.ofRows
private theorem box27686_25_gram162_run32_eq : (box27686_25_gram162_run0.bind (run row27686Orientation.signs 9 0x71a5a175719475b397a375a391a3b783a973)) = box27686_25_gram162_run32 := by decide +kernel

private theorem box27686_25_gram162_run : box27686_25_gram160_right.bind (run row27686Orientation.signs 41 0x71a5a175719475b397a375a391a3b783a973b753a341a490b3a973a9a9b8b7a887939083a9739873ba8180419740b198b19398739173a07390737031403197409140b39887a381a39873a371437173417031) = box27686_25_gram162_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x71a5a175719475b397a375a391a3b783a973b753a341a490b3a973a9a9b8b7a887939083a9739873ba8180419740b198b19398739173a07390737031403197409140b39887a381a39873a371437173417031 box27686_25_gram162_run0_eq (box27686_25_gram162_run32_eq)

def box27686_25_gram162 : Tree 12 := .close 41 0x71a5a175719475b397a375a391a3b783a973b753a341a490b3a973a9a9b8b7a887939083a9739873ba8180419740b198b19398739173a07390737031403197409140b39887a381a39873a371437173417031
private theorem box27686_25_gram162_checked : box27686_25_gram162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram160_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram162_run (by decide +kernel)

def box27686_25_gram160 : Tree 12 := .split 8 0x984080a38471a03187a381a3a341a451 1 7 (-147105649034047) box27686_25_gram161 box27686_25_gram162
private theorem box27686_25_gram160_checked : box27686_25_gram160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram159_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram160_run box27686_25_gram160_left_eq box27686_25_gram160_right_eq box27686_25_gram161_checked box27686_25_gram162_checked

private def box27686_25_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram159_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_25_gram163_run0 : Option (Grid 12) := box27686_25_gram163_run0Rows.map Grid.ofRows
private theorem box27686_25_gram163_run0_eq : (box27686_25_gram159_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_25_gram163_run0 := by decide +kernel

private theorem box27686_25_gram163_run : box27686_25_gram159_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_25_gram163_run0 :=
  box27686_25_gram163_run0_eq

def box27686_25_gram163 : Tree 12 := .close 1 0xa031
private theorem box27686_25_gram163_checked : box27686_25_gram163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram159_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram163_run (by decide +kernel)

def box27686_25_gram159 : Tree 12 := .split 22 0x879384939810917397404031a94080a3437197417341a03170314375917471a375a154a1a471a451a351a931 1 10 (185908604231444) box27686_25_gram160 box27686_25_gram163
private theorem box27686_25_gram159_checked : box27686_25_gram159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram133_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram159_run box27686_25_gram159_left_eq box27686_25_gram159_right_eq box27686_25_gram160_checked box27686_25_gram163_checked

def box27686_25_gram133 : Tree 12 := .split 0 0x0 1 10 (163226658534249) box27686_25_gram134 box27686_25_gram159
private theorem box27686_25_gram133_checked : box27686_25_gram133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram119_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram133_run box27686_25_gram133_left_eq box27686_25_gram133_right_eq box27686_25_gram134_checked box27686_25_gram159_checked

def box27686_25_gram119 : Tree 12 := .split 2 0x75a3a073 1 7 (-163226658534250) box27686_25_gram120 box27686_25_gram133
theorem box27686_25_gram119_checked : box27686_25_gram119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram118_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram119_run box27686_25_gram119_left_eq box27686_25_gram119_right_eq box27686_25_gram120_checked box27686_25_gram133_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
