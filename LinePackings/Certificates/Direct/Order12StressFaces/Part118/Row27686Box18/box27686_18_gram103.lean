module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_18_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram102_left.bind (run row27686Orientation.signs 2 0x75a3a073))).map Grid.toRows)
private def box27686_18_gram103_run0 : Option (Grid 12) := box27686_18_gram103_run0Rows.map Grid.ofRows
private theorem box27686_18_gram103_run0_eq : (box27686_18_gram102_left.bind (run row27686Orientation.signs 2 0x75a3a073)) = box27686_18_gram103_run0 := by decide +kernel

private theorem box27686_18_gram103_run : box27686_18_gram102_left.bind (run row27686Orientation.signs 2 0x75a3a073) = box27686_18_gram103_run0 :=
  box27686_18_gram103_run0_eq

private def box27686_18_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram103_run0 0 0 1 7 (-161302494906259) false).map Grid.toRows)
private def box27686_18_gram103_left : Option (Grid 12) := box27686_18_gram103_leftRows.map Grid.ofRows
private theorem box27686_18_gram103_left_eq : splitChild? row27686Orientation.signs box27686_18_gram103_run0 0 0 1 7 (-161302494906259) false = box27686_18_gram103_left := by decide +kernel

private def box27686_18_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram103_run0 0 0 1 7 (-161302494906259) true).map Grid.toRows)
private def box27686_18_gram103_right : Option (Grid 12) := box27686_18_gram103_rightRows.map Grid.ofRows
private theorem box27686_18_gram103_right_eq : splitChild? row27686Orientation.signs box27686_18_gram103_run0 0 0 1 7 (-161302494906259) true = box27686_18_gram103_right := by decide +kernel

private def box27686_18_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram103_left.bind (run row27686Orientation.signs 6 0xa970a974a0419740a4717041))).map Grid.toRows)
private def box27686_18_gram104_run0 : Option (Grid 12) := box27686_18_gram104_run0Rows.map Grid.ofRows
private theorem box27686_18_gram104_run0_eq : (box27686_18_gram103_left.bind (run row27686Orientation.signs 6 0xa970a974a0419740a4717041)) = box27686_18_gram104_run0 := by decide +kernel

private theorem box27686_18_gram104_run : box27686_18_gram103_left.bind (run row27686Orientation.signs 6 0xa970a974a0419740a4717041) = box27686_18_gram104_run0 :=
  box27686_18_gram104_run0_eq

private def box27686_18_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram104_run0 0 0 1 10 (161302494906259) false).map Grid.toRows)
private def box27686_18_gram104_left : Option (Grid 12) := box27686_18_gram104_leftRows.map Grid.ofRows
private theorem box27686_18_gram104_left_eq : splitChild? row27686Orientation.signs box27686_18_gram104_run0 0 0 1 10 (161302494906259) false = box27686_18_gram104_left := by decide +kernel

private def box27686_18_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram104_run0 0 0 1 10 (161302494906259) true).map Grid.toRows)
private def box27686_18_gram104_right : Option (Grid 12) := box27686_18_gram104_rightRows.map Grid.ofRows
private theorem box27686_18_gram104_right_eq : splitChild? row27686Orientation.signs box27686_18_gram104_run0 0 0 1 10 (161302494906259) true = box27686_18_gram104_right := by decide +kernel

private def box27686_18_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram104_left.bind (run row27686Orientation.signs 4 0x4351a04154a1a471))).map Grid.toRows)
private def box27686_18_gram105_run0 : Option (Grid 12) := box27686_18_gram105_run0Rows.map Grid.ofRows
private theorem box27686_18_gram105_run0_eq : (box27686_18_gram104_left.bind (run row27686Orientation.signs 4 0x4351a04154a1a471)) = box27686_18_gram105_run0 := by decide +kernel

private theorem box27686_18_gram105_run : box27686_18_gram104_left.bind (run row27686Orientation.signs 4 0x4351a04154a1a471) = box27686_18_gram105_run0 :=
  box27686_18_gram105_run0_eq

private def box27686_18_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram105_run0 0 0 3 7 (-54697365799326) false).map Grid.toRows)
private def box27686_18_gram105_left : Option (Grid 12) := box27686_18_gram105_leftRows.map Grid.ofRows
private theorem box27686_18_gram105_left_eq : splitChild? row27686Orientation.signs box27686_18_gram105_run0 0 0 3 7 (-54697365799326) false = box27686_18_gram105_left := by decide +kernel

private def box27686_18_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram105_run0 0 0 3 7 (-54697365799326) true).map Grid.toRows)
private def box27686_18_gram105_right : Option (Grid 12) := box27686_18_gram105_rightRows.map Grid.ofRows
private theorem box27686_18_gram105_right_eq : splitChild? row27686Orientation.signs box27686_18_gram105_run0 0 0 3 7 (-54697365799326) true = box27686_18_gram105_right := by decide +kernel

private def box27686_18_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram105_left.bind (run row27686Orientation.signs 27 0x73a88793734198709740713087a380a3907380917341a04170314031a370713043717341a0417031a470437071309173a07370317130))).map Grid.toRows)
private def box27686_18_gram106_run0 : Option (Grid 12) := box27686_18_gram106_run0Rows.map Grid.ofRows
private theorem box27686_18_gram106_run0_eq : (box27686_18_gram105_left.bind (run row27686Orientation.signs 27 0x73a88793734198709740713087a380a3907380917341a04170314031a370713043717341a0417031a470437071309173a07370317130)) = box27686_18_gram106_run0 := by decide +kernel

private theorem box27686_18_gram106_run : box27686_18_gram105_left.bind (run row27686Orientation.signs 27 0x73a88793734198709740713087a380a3907380917341a04170314031a370713043717341a0417031a470437071309173a07370317130) = box27686_18_gram106_run0 :=
  box27686_18_gram106_run0_eq

def box27686_18_gram106 : Tree 12 := .close 27 0x73a88793734198709740713087a380a3907380917341a04170314031a370713043717341a0417031a470437071309173a07370317130
private theorem box27686_18_gram106_checked : box27686_18_gram106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram105_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram106_run (by decide +kernel)

private def box27686_18_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram105_right.bind (run row27686Orientation.signs 19 0x97409073a4714031974090734371703140319740713070317130437170317130703143707130))).map Grid.toRows)
private def box27686_18_gram107_run0 : Option (Grid 12) := box27686_18_gram107_run0Rows.map Grid.ofRows
private theorem box27686_18_gram107_run0_eq : (box27686_18_gram105_right.bind (run row27686Orientation.signs 19 0x97409073a4714031974090734371703140319740713070317130437170317130703143707130)) = box27686_18_gram107_run0 := by decide +kernel

private theorem box27686_18_gram107_run : box27686_18_gram105_right.bind (run row27686Orientation.signs 19 0x97409073a4714031974090734371703140319740713070317130437170317130703143707130) = box27686_18_gram107_run0 :=
  box27686_18_gram107_run0_eq

private def box27686_18_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram107_run0 0 0 1 10 (138304980232201) false).map Grid.toRows)
private def box27686_18_gram107_left : Option (Grid 12) := box27686_18_gram107_leftRows.map Grid.ofRows
private theorem box27686_18_gram107_left_eq : splitChild? row27686Orientation.signs box27686_18_gram107_run0 0 0 1 10 (138304980232201) false = box27686_18_gram107_left := by decide +kernel

private def box27686_18_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram107_run0 0 0 1 10 (138304980232201) true).map Grid.toRows)
private def box27686_18_gram107_right : Option (Grid 12) := box27686_18_gram107_rightRows.map Grid.ofRows
private theorem box27686_18_gram107_right_eq : splitChild? row27686Orientation.signs box27686_18_gram107_run0 0 0 1 10 (138304980232201) true = box27686_18_gram107_right := by decide +kernel

private def box27686_18_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram107_left.bind (run row27686Orientation.signs 10 0x73a8879373a88793987087a380a3a341a041a471))).map Grid.toRows)
private def box27686_18_gram108_run0 : Option (Grid 12) := box27686_18_gram108_run0Rows.map Grid.ofRows
private theorem box27686_18_gram108_run0_eq : (box27686_18_gram107_left.bind (run row27686Orientation.signs 10 0x73a8879373a88793987087a380a3a341a041a471)) = box27686_18_gram108_run0 := by decide +kernel

private theorem box27686_18_gram108_run : box27686_18_gram107_left.bind (run row27686Orientation.signs 10 0x73a8879373a88793987087a380a3a341a041a471) = box27686_18_gram108_run0 :=
  box27686_18_gram108_run0_eq

def box27686_18_gram108 : Tree 12 := .close 10 0x73a8879373a88793987087a380a3a341a041a471
private theorem box27686_18_gram108_checked : box27686_18_gram108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram107_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram108_run (by decide +kernel)

private def box27686_18_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram107_right.bind (run row27686Orientation.signs 32 0x53a7a38787a387937531974073a8a38787a38793a34170314031a4709740713073a887934371703140319740713073a887934371703140319740713073a887934371703140319740713073a8879390734371703140319740713073a8879390734371703140319740713073a88793907343717031713073a88793a051987050a487a380a3a451a341a041))).map Grid.toRows)
private def box27686_18_gram109_run0 : Option (Grid 12) := box27686_18_gram109_run0Rows.map Grid.ofRows
private theorem box27686_18_gram109_run0_eq : (box27686_18_gram107_right.bind (run row27686Orientation.signs 32 0x53a7a38787a387937531974073a8a38787a38793a34170314031a4709740713073a887934371703140319740713073a887934371703140319740713073a887934371703140319740713073a8879390734371703140319740713073a8879390734371703140319740713073a88793907343717031713073a88793a051987050a487a380a3a451a341a041)) = box27686_18_gram109_run0 := by decide +kernel

private def box27686_18_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram109_run0.bind (run row27686Orientation.signs 32 0x53a7a38787a387937531974073a8a38787a38793a34170314031a4709740713073a887934371703140319740713073a887934371703140319740713073a8879343717031403197407130))).map Grid.toRows)
private def box27686_18_gram109_run32 : Option (Grid 12) := box27686_18_gram109_run32Rows.map Grid.ofRows
private theorem box27686_18_gram109_run32_eq : (box27686_18_gram109_run0.bind (run row27686Orientation.signs 32 0x53a7a38787a387937531974073a8a38787a38793a34170314031a4709740713073a887934371703140319740713073a887934371703140319740713073a8879343717031403197407130)) = box27686_18_gram109_run32 := by decide +kernel

private def box27686_18_gram109_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram109_run32.bind (run row27686Orientation.signs 5 0x53a7a38787a387937531))).map Grid.toRows)
private def box27686_18_gram109_run64 : Option (Grid 12) := box27686_18_gram109_run64Rows.map Grid.ofRows
private theorem box27686_18_gram109_run64_eq : (box27686_18_gram109_run32.bind (run row27686Orientation.signs 5 0x53a7a38787a387937531)) = box27686_18_gram109_run64 := by decide +kernel

private theorem box27686_18_gram109_run : box27686_18_gram107_right.bind (run row27686Orientation.signs 69 0x53a7a38787a387937531974073a8a38787a38793a34170314031a4709740713073a887934371703140319740713073a887934371703140319740713073a887934371703140319740713073a8879390734371703140319740713073a8879390734371703140319740713073a88793907343717031713073a88793a051987050a487a380a3a451a341a041) = box27686_18_gram109_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x53a7a38787a387937531974073a8a38787a38793a34170314031a4709740713073a887934371703140319740713073a887934371703140319740713073a887934371703140319740713073a8879390734371703140319740713073a8879390734371703140319740713073a88793907343717031713073a88793a051987050a487a380a3a451a341a041 box27686_18_gram109_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x53a7a38787a387937531974073a8a38787a38793a34170314031a4709740713073a887934371703140319740713073a887934371703140319740713073a8879343717031403197407130 box27686_18_gram109_run32_eq (box27686_18_gram109_run64_eq))

def box27686_18_gram109 : Tree 12 := .close 69 0x53a7a38787a387937531974073a8a38787a38793a34170314031a4709740713073a887934371703140319740713073a887934371703140319740713073a887934371703140319740713073a8879390734371703140319740713073a8879390734371703140319740713073a88793907343717031713073a88793a051987050a487a380a3a451a341a041
private theorem box27686_18_gram109_checked : box27686_18_gram109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram107_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram109_run (by decide +kernel)

def box27686_18_gram107 : Tree 12 := .split 19 0x97409073a4714031974090734371703140319740713070317130437170317130703143707130 1 10 (138304980232201) box27686_18_gram108 box27686_18_gram109
private theorem box27686_18_gram107_checked : box27686_18_gram107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram105_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram107_run box27686_18_gram107_left_eq box27686_18_gram107_right_eq box27686_18_gram108_checked box27686_18_gram109_checked

def box27686_18_gram105 : Tree 12 := .split 4 0x4351a04154a1a471 3 7 (-54697365799326) box27686_18_gram106 box27686_18_gram107
private theorem box27686_18_gram105_checked : box27686_18_gram105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram104_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram105_run box27686_18_gram105_left_eq box27686_18_gram105_right_eq box27686_18_gram106_checked box27686_18_gram107_checked

private def box27686_18_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram104_right.bind (run row27686Orientation.signs 7 0x437598a375a3a97354a1a451a351))).map Grid.toRows)
private def box27686_18_gram110_run0 : Option (Grid 12) := box27686_18_gram110_run0Rows.map Grid.ofRows
private theorem box27686_18_gram110_run0_eq : (box27686_18_gram104_right.bind (run row27686Orientation.signs 7 0x437598a375a3a97354a1a451a351)) = box27686_18_gram110_run0 := by decide +kernel

private theorem box27686_18_gram110_run : box27686_18_gram104_right.bind (run row27686Orientation.signs 7 0x437598a375a3a97354a1a451a351) = box27686_18_gram110_run0 :=
  box27686_18_gram110_run0_eq

private def box27686_18_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram110_run0 0 0 3 7 (-54697365799326) false).map Grid.toRows)
private def box27686_18_gram110_left : Option (Grid 12) := box27686_18_gram110_leftRows.map Grid.ofRows
private theorem box27686_18_gram110_left_eq : splitChild? row27686Orientation.signs box27686_18_gram110_run0 0 0 3 7 (-54697365799326) false = box27686_18_gram110_left := by decide +kernel

private def box27686_18_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram110_run0 0 0 3 7 (-54697365799326) true).map Grid.toRows)
private def box27686_18_gram110_right : Option (Grid 12) := box27686_18_gram110_rightRows.map Grid.ofRows
private theorem box27686_18_gram110_right_eq : splitChild? row27686Orientation.signs box27686_18_gram110_run0 0 0 3 7 (-54697365799326) true = box27686_18_gram110_right := by decide +kernel

private def box27686_18_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram110_left.bind (run row27686Orientation.signs 32 0x807487a380a38793849380734073437170314031a3709740713073a884a787937341a04170319870a4709740713087a3a0738073437173417031403143707130))).map Grid.toRows)
private def box27686_18_gram111_run0 : Option (Grid 12) := box27686_18_gram111_run0Rows.map Grid.ofRows
private theorem box27686_18_gram111_run0_eq : (box27686_18_gram110_left.bind (run row27686Orientation.signs 32 0x807487a380a38793849380734073437170314031a3709740713073a884a787937341a04170319870a4709740713087a3a0738073437173417031403143707130)) = box27686_18_gram111_run0 := by decide +kernel

private theorem box27686_18_gram111_run : box27686_18_gram110_left.bind (run row27686Orientation.signs 32 0x807487a380a38793849380734073437170314031a3709740713073a884a787937341a04170319870a4709740713087a3a0738073437173417031403143707130) = box27686_18_gram111_run0 :=
  box27686_18_gram111_run0_eq

def box27686_18_gram111 : Tree 12 := .close 32 0x807487a380a38793849380734073437170314031a3709740713073a884a787937341a04170319870a4709740713087a3a0738073437173417031403143707130
private theorem box27686_18_gram111_checked : box27686_18_gram111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram110_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram111_run (by decide +kernel)

private def box27686_18_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram110_right.bind (run row27686Orientation.signs 19 0x73a9a9b8ba81b198b193b3989873917398709740713087a380a38793a0739073807370317130))).map Grid.toRows)
private def box27686_18_gram112_run0 : Option (Grid 12) := box27686_18_gram112_run0Rows.map Grid.ofRows
private theorem box27686_18_gram112_run0_eq : (box27686_18_gram110_right.bind (run row27686Orientation.signs 19 0x73a9a9b8ba81b198b193b3989873917398709740713087a380a38793a0739073807370317130)) = box27686_18_gram112_run0 := by decide +kernel

private theorem box27686_18_gram112_run : box27686_18_gram110_right.bind (run row27686Orientation.signs 19 0x73a9a9b8ba81b198b193b3989873917398709740713087a380a38793a0739073807370317130) = box27686_18_gram112_run0 :=
  box27686_18_gram112_run0_eq

def box27686_18_gram112 : Tree 12 := .close 19 0x73a9a9b8ba81b198b193b3989873917398709740713087a380a38793a0739073807370317130
private theorem box27686_18_gram112_checked : box27686_18_gram112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram110_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram112_run (by decide +kernel)

def box27686_18_gram110 : Tree 12 := .split 7 0x437598a375a3a97354a1a451a351 3 7 (-54697365799326) box27686_18_gram111 box27686_18_gram112
private theorem box27686_18_gram110_checked : box27686_18_gram110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram104_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram110_run box27686_18_gram110_left_eq box27686_18_gram110_right_eq box27686_18_gram111_checked box27686_18_gram112_checked

def box27686_18_gram104 : Tree 12 := .split 6 0xa970a974a0419740a4717041 1 10 (161302494906259) box27686_18_gram105 box27686_18_gram110
private theorem box27686_18_gram104_checked : box27686_18_gram104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram103_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram104_run box27686_18_gram104_left_eq box27686_18_gram104_right_eq box27686_18_gram105_checked box27686_18_gram110_checked

private theorem box27686_18_gram113_run : box27686_18_gram103_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram103_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram103_right

private def box27686_18_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram103_right 0 0 1 10 (161302494906259) false).map Grid.toRows)
private def box27686_18_gram113_left : Option (Grid 12) := box27686_18_gram113_leftRows.map Grid.ofRows
private theorem box27686_18_gram113_left_eq : splitChild? row27686Orientation.signs box27686_18_gram103_right 0 0 1 10 (161302494906259) false = box27686_18_gram113_left := by decide +kernel

private def box27686_18_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram103_right 0 0 1 10 (161302494906259) true).map Grid.toRows)
private def box27686_18_gram113_right : Option (Grid 12) := box27686_18_gram113_rightRows.map Grid.ofRows
private theorem box27686_18_gram113_right_eq : splitChild? row27686Orientation.signs box27686_18_gram103_right 0 0 1 10 (161302494906259) true = box27686_18_gram113_right := by decide +kernel

private def box27686_18_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram113_left.bind (run row27686Orientation.signs 11 0x97419143437143755471a9417341437575a154a1a471))).map Grid.toRows)
private def box27686_18_gram114_run0 : Option (Grid 12) := box27686_18_gram114_run0Rows.map Grid.ofRows
private theorem box27686_18_gram114_run0_eq : (box27686_18_gram113_left.bind (run row27686Orientation.signs 11 0x97419143437143755471a9417341437575a154a1a471)) = box27686_18_gram114_run0 := by decide +kernel

private theorem box27686_18_gram114_run : box27686_18_gram113_left.bind (run row27686Orientation.signs 11 0x97419143437143755471a9417341437575a154a1a471) = box27686_18_gram114_run0 :=
  box27686_18_gram114_run0_eq

private def box27686_18_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram114_run0 0 0 1 7 (-138304980232202) false).map Grid.toRows)
private def box27686_18_gram114_left : Option (Grid 12) := box27686_18_gram114_leftRows.map Grid.ofRows
private theorem box27686_18_gram114_left_eq : splitChild? row27686Orientation.signs box27686_18_gram114_run0 0 0 1 7 (-138304980232202) false = box27686_18_gram114_left := by decide +kernel

private def box27686_18_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram114_run0 0 0 1 7 (-138304980232202) true).map Grid.toRows)
private def box27686_18_gram114_right : Option (Grid 12) := box27686_18_gram114_rightRows.map Grid.ofRows
private theorem box27686_18_gram114_right_eq : splitChild? row27686Orientation.signs box27686_18_gram114_run0 0 0 1 7 (-138304980232202) true = box27686_18_gram114_right := by decide +kernel

private def box27686_18_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram114_left.bind (run row27686Orientation.signs 7 0x9831917397407031403143717341))).map Grid.toRows)
private def box27686_18_gram115_run0 : Option (Grid 12) := box27686_18_gram115_run0Rows.map Grid.ofRows
private theorem box27686_18_gram115_run0_eq : (box27686_18_gram114_left.bind (run row27686Orientation.signs 7 0x9831917397407031403143717341)) = box27686_18_gram115_run0 := by decide +kernel

private theorem box27686_18_gram115_run : box27686_18_gram114_left.bind (run row27686Orientation.signs 7 0x9831917397407031403143717341) = box27686_18_gram115_run0 :=
  box27686_18_gram115_run0_eq

private def box27686_18_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram115_run0 0 0 1 10 (138304980232201) false).map Grid.toRows)
private def box27686_18_gram115_left : Option (Grid 12) := box27686_18_gram115_leftRows.map Grid.ofRows
private theorem box27686_18_gram115_left_eq : splitChild? row27686Orientation.signs box27686_18_gram115_run0 0 0 1 10 (138304980232201) false = box27686_18_gram115_left := by decide +kernel

private def box27686_18_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram115_run0 0 0 1 10 (138304980232201) true).map Grid.toRows)
private def box27686_18_gram115_right : Option (Grid 12) := box27686_18_gram115_rightRows.map Grid.ofRows
private theorem box27686_18_gram115_right_eq : splitChild? row27686Orientation.signs box27686_18_gram115_run0 0 0 1 10 (138304980232201) true = box27686_18_gram115_right := by decide +kernel

private def box27686_18_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram115_left.bind (run row27686Orientation.signs 3 0xa940a041a471))).map Grid.toRows)
private def box27686_18_gram116_run0 : Option (Grid 12) := box27686_18_gram116_run0Rows.map Grid.ofRows
private theorem box27686_18_gram116_run0_eq : (box27686_18_gram115_left.bind (run row27686Orientation.signs 3 0xa940a041a471)) = box27686_18_gram116_run0 := by decide +kernel

private theorem box27686_18_gram116_run : box27686_18_gram115_left.bind (run row27686Orientation.signs 3 0xa940a041a471) = box27686_18_gram116_run0 :=
  box27686_18_gram116_run0_eq

private def box27686_18_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram116_run0 0 0 1 7 (-149803737569231) false).map Grid.toRows)
private def box27686_18_gram116_left : Option (Grid 12) := box27686_18_gram116_leftRows.map Grid.ofRows
private theorem box27686_18_gram116_left_eq : splitChild? row27686Orientation.signs box27686_18_gram116_run0 0 0 1 7 (-149803737569231) false = box27686_18_gram116_left := by decide +kernel

private def box27686_18_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram116_run0 0 0 1 7 (-149803737569231) true).map Grid.toRows)
private def box27686_18_gram116_right : Option (Grid 12) := box27686_18_gram116_rightRows.map Grid.ofRows
private theorem box27686_18_gram116_right_eq : splitChild? row27686Orientation.signs box27686_18_gram116_run0 0 0 1 7 (-149803737569231) true = box27686_18_gram116_right := by decide +kernel

private def box27686_18_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram116_left.bind (run row27686Orientation.signs 8 0xa097a094a9839073a471a37173417031))).map Grid.toRows)
private def box27686_18_gram117_run0 : Option (Grid 12) := box27686_18_gram117_run0Rows.map Grid.ofRows
private theorem box27686_18_gram117_run0_eq : (box27686_18_gram116_left.bind (run row27686Orientation.signs 8 0xa097a094a9839073a471a37173417031)) = box27686_18_gram117_run0 := by decide +kernel

private theorem box27686_18_gram117_run : box27686_18_gram116_left.bind (run row27686Orientation.signs 8 0xa097a094a9839073a471a37173417031) = box27686_18_gram117_run0 :=
  box27686_18_gram117_run0_eq

def box27686_18_gram117 : Tree 12 := .close 8 0xa097a094a9839073a471a37173417031
private theorem box27686_18_gram117_checked : box27686_18_gram117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram116_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram117_run (by decide +kernel)

private def box27686_18_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram116_right.bind (run row27686Orientation.signs 7 0xa097a094a983a073a471a3717341))).map Grid.toRows)
private def box27686_18_gram118_run0 : Option (Grid 12) := box27686_18_gram118_run0Rows.map Grid.ofRows
private theorem box27686_18_gram118_run0_eq : (box27686_18_gram116_right.bind (run row27686Orientation.signs 7 0xa097a094a983a073a471a3717341)) = box27686_18_gram118_run0 := by decide +kernel

private theorem box27686_18_gram118_run : box27686_18_gram116_right.bind (run row27686Orientation.signs 7 0xa097a094a983a073a471a3717341) = box27686_18_gram118_run0 :=
  box27686_18_gram118_run0_eq

def box27686_18_gram118 : Tree 12 := .close 7 0xa097a094a983a073a471a3717341
private theorem box27686_18_gram118_checked : box27686_18_gram118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram116_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram118_run (by decide +kernel)

def box27686_18_gram116 : Tree 12 := .split 3 0xa940a041a471 1 7 (-149803737569231) box27686_18_gram117 box27686_18_gram118
private theorem box27686_18_gram116_checked : box27686_18_gram116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram115_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram116_run box27686_18_gram116_left_eq box27686_18_gram116_right_eq box27686_18_gram117_checked box27686_18_gram118_checked

private def box27686_18_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram115_right.bind (run row27686Orientation.signs 3 0x80915073a471))).map Grid.toRows)
private def box27686_18_gram119_run0 : Option (Grid 12) := box27686_18_gram119_run0Rows.map Grid.ofRows
private theorem box27686_18_gram119_run0_eq : (box27686_18_gram115_right.bind (run row27686Orientation.signs 3 0x80915073a471)) = box27686_18_gram119_run0 := by decide +kernel

private theorem box27686_18_gram119_run : box27686_18_gram115_right.bind (run row27686Orientation.signs 3 0x80915073a471) = box27686_18_gram119_run0 :=
  box27686_18_gram119_run0_eq

private def box27686_18_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram119_run0 0 0 1 10 (149803737569230) false).map Grid.toRows)
private def box27686_18_gram119_left : Option (Grid 12) := box27686_18_gram119_leftRows.map Grid.ofRows
private theorem box27686_18_gram119_left_eq : splitChild? row27686Orientation.signs box27686_18_gram119_run0 0 0 1 10 (149803737569230) false = box27686_18_gram119_left := by decide +kernel

private def box27686_18_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram119_run0 0 0 1 10 (149803737569230) true).map Grid.toRows)
private def box27686_18_gram119_right : Option (Grid 12) := box27686_18_gram119_rightRows.map Grid.ofRows
private theorem box27686_18_gram119_right_eq : splitChild? row27686Orientation.signs box27686_18_gram119_run0 0 0 1 10 (149803737569230) true = box27686_18_gram119_right := by decide +kernel

private def box27686_18_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram119_left.bind (run row27686Orientation.signs 5 0x981080a3a041a471a051))).map Grid.toRows)
private def box27686_18_gram120_run0 : Option (Grid 12) := box27686_18_gram120_run0Rows.map Grid.ofRows
private theorem box27686_18_gram120_run0_eq : (box27686_18_gram119_left.bind (run row27686Orientation.signs 5 0x981080a3a041a471a051)) = box27686_18_gram120_run0 := by decide +kernel

private theorem box27686_18_gram120_run : box27686_18_gram119_left.bind (run row27686Orientation.signs 5 0x981080a3a041a471a051) = box27686_18_gram120_run0 :=
  box27686_18_gram120_run0_eq

private def box27686_18_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram120_run0 0 0 1 7 (-149803737569231) false).map Grid.toRows)
private def box27686_18_gram120_left : Option (Grid 12) := box27686_18_gram120_leftRows.map Grid.ofRows
private theorem box27686_18_gram120_left_eq : splitChild? row27686Orientation.signs box27686_18_gram120_run0 0 0 1 7 (-149803737569231) false = box27686_18_gram120_left := by decide +kernel

private def box27686_18_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram120_run0 0 0 1 7 (-149803737569231) true).map Grid.toRows)
private def box27686_18_gram120_right : Option (Grid 12) := box27686_18_gram120_rightRows.map Grid.ofRows
private theorem box27686_18_gram120_right_eq : splitChild? row27686Orientation.signs box27686_18_gram120_run0 0 0 1 7 (-149803737569231) true = box27686_18_gram120_right := by decide +kernel

private def box27686_18_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram120_left.bind (run row27686Orientation.signs 9 0xa983a371a94073a887939073a471a3717341))).map Grid.toRows)
private def box27686_18_gram121_run0 : Option (Grid 12) := box27686_18_gram121_run0Rows.map Grid.ofRows
private theorem box27686_18_gram121_run0_eq : (box27686_18_gram120_left.bind (run row27686Orientation.signs 9 0xa983a371a94073a887939073a471a3717341)) = box27686_18_gram121_run0 := by decide +kernel

private theorem box27686_18_gram121_run : box27686_18_gram120_left.bind (run row27686Orientation.signs 9 0xa983a371a94073a887939073a471a3717341) = box27686_18_gram121_run0 :=
  box27686_18_gram121_run0_eq

def box27686_18_gram121 : Tree 12 := .close 9 0xa983a371a94073a887939073a471a3717341
private theorem box27686_18_gram121_checked : box27686_18_gram121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram120_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram121_run (by decide +kernel)

private def box27686_18_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram120_right.bind (run row27686Orientation.signs 4 0x73a88793a3717341))).map Grid.toRows)
private def box27686_18_gram122_run0 : Option (Grid 12) := box27686_18_gram122_run0Rows.map Grid.ofRows
private theorem box27686_18_gram122_run0_eq : (box27686_18_gram120_right.bind (run row27686Orientation.signs 4 0x73a88793a3717341)) = box27686_18_gram122_run0 := by decide +kernel

private theorem box27686_18_gram122_run : box27686_18_gram120_right.bind (run row27686Orientation.signs 4 0x73a88793a3717341) = box27686_18_gram122_run0 :=
  box27686_18_gram122_run0_eq

def box27686_18_gram122 : Tree 12 := .close 4 0x73a88793a3717341
private theorem box27686_18_gram122_checked : box27686_18_gram122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram120_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram122_run (by decide +kernel)

def box27686_18_gram120 : Tree 12 := .split 5 0x981080a3a041a471a051 1 7 (-149803737569231) box27686_18_gram121 box27686_18_gram122
private theorem box27686_18_gram120_checked : box27686_18_gram120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram119_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram120_run box27686_18_gram120_left_eq box27686_18_gram120_right_eq box27686_18_gram121_checked box27686_18_gram122_checked

private def box27686_18_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram119_right.bind (run row27686Orientation.signs 20 0x73a9a9b8ba81a940b198b19390839873b39887a39873a341981087a380a3a471a451a051a341a041))).map Grid.toRows)
private def box27686_18_gram123_run0 : Option (Grid 12) := box27686_18_gram123_run0Rows.map Grid.ofRows
private theorem box27686_18_gram123_run0_eq : (box27686_18_gram119_right.bind (run row27686Orientation.signs 20 0x73a9a9b8ba81a940b198b19390839873b39887a39873a341981087a380a3a471a451a051a341a041)) = box27686_18_gram123_run0 := by decide +kernel

private theorem box27686_18_gram123_run : box27686_18_gram119_right.bind (run row27686Orientation.signs 20 0x73a9a9b8ba81a940b198b19390839873b39887a39873a341981087a380a3a471a451a051a341a041) = box27686_18_gram123_run0 :=
  box27686_18_gram123_run0_eq

def box27686_18_gram123 : Tree 12 := .close 20 0x73a9a9b8ba81a940b198b19390839873b39887a39873a341981087a380a3a471a451a051a341a041
private theorem box27686_18_gram123_checked : box27686_18_gram123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram119_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram123_run (by decide +kernel)

def box27686_18_gram119 : Tree 12 := .split 3 0x80915073a471 1 10 (149803737569230) box27686_18_gram120 box27686_18_gram123
private theorem box27686_18_gram119_checked : box27686_18_gram119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram115_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram119_run box27686_18_gram119_left_eq box27686_18_gram119_right_eq box27686_18_gram120_checked box27686_18_gram123_checked

def box27686_18_gram115 : Tree 12 := .split 7 0x9831917397407031403143717341 1 10 (138304980232201) box27686_18_gram116 box27686_18_gram119
private theorem box27686_18_gram115_checked : box27686_18_gram115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram114_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram115_run box27686_18_gram115_left_eq box27686_18_gram115_right_eq box27686_18_gram116_checked box27686_18_gram119_checked

private def box27686_18_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram114_right.bind (run row27686Orientation.signs 14 0x879384938091983191739743a971403197409143a471437173417031))).map Grid.toRows)
private def box27686_18_gram124_run0 : Option (Grid 12) := box27686_18_gram124_run0Rows.map Grid.ofRows
private theorem box27686_18_gram124_run0_eq : (box27686_18_gram114_right.bind (run row27686Orientation.signs 14 0x879384938091983191739743a971403197409143a471437173417031)) = box27686_18_gram124_run0 := by decide +kernel

private theorem box27686_18_gram124_run : box27686_18_gram114_right.bind (run row27686Orientation.signs 14 0x879384938091983191739743a971403197409143a471437173417031) = box27686_18_gram124_run0 :=
  box27686_18_gram124_run0_eq

private def box27686_18_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram124_run0 0 0 1 10 (138304980232201) false).map Grid.toRows)
private def box27686_18_gram124_left : Option (Grid 12) := box27686_18_gram124_leftRows.map Grid.ofRows
private theorem box27686_18_gram124_left_eq : splitChild? row27686Orientation.signs box27686_18_gram124_run0 0 0 1 10 (138304980232201) false = box27686_18_gram124_left := by decide +kernel

private def box27686_18_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram124_run0 0 0 1 10 (138304980232201) true).map Grid.toRows)
private def box27686_18_gram124_right : Option (Grid 12) := box27686_18_gram124_rightRows.map Grid.ofRows
private theorem box27686_18_gram124_right_eq : splitChild? row27686Orientation.signs box27686_18_gram124_run0 0 0 1 10 (138304980232201) true = box27686_18_gram124_right := by decide +kernel

private def box27686_18_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram124_left.bind (run row27686Orientation.signs 7 0x9840847187a380a3a341a041a471))).map Grid.toRows)
private def box27686_18_gram125_run0 : Option (Grid 12) := box27686_18_gram125_run0Rows.map Grid.ofRows
private theorem box27686_18_gram125_run0_eq : (box27686_18_gram124_left.bind (run row27686Orientation.signs 7 0x9840847187a380a3a341a041a471)) = box27686_18_gram125_run0 := by decide +kernel

private theorem box27686_18_gram125_run : box27686_18_gram124_left.bind (run row27686Orientation.signs 7 0x9840847187a380a3a341a041a471) = box27686_18_gram125_run0 :=
  box27686_18_gram125_run0_eq

private def box27686_18_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram125_run0 0 0 1 7 (-126806222895173) false).map Grid.toRows)
private def box27686_18_gram125_left : Option (Grid 12) := box27686_18_gram125_leftRows.map Grid.ofRows
private theorem box27686_18_gram125_left_eq : splitChild? row27686Orientation.signs box27686_18_gram125_run0 0 0 1 7 (-126806222895173) false = box27686_18_gram125_left := by decide +kernel

private def box27686_18_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram125_run0 0 0 1 7 (-126806222895173) true).map Grid.toRows)
private def box27686_18_gram125_right : Option (Grid 12) := box27686_18_gram125_rightRows.map Grid.ofRows
private theorem box27686_18_gram125_right_eq : splitChild? row27686Orientation.signs box27686_18_gram125_run0 0 0 1 7 (-126806222895173) true = box27686_18_gram125_right := by decide +kernel

private def box27686_18_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram125_left.bind (run row27686Orientation.signs 15 0xa08780a4a094709497a387a380a38793a9839743a471a371437173417031))).map Grid.toRows)
private def box27686_18_gram126_run0 : Option (Grid 12) := box27686_18_gram126_run0Rows.map Grid.ofRows
private theorem box27686_18_gram126_run0_eq : (box27686_18_gram125_left.bind (run row27686Orientation.signs 15 0xa08780a4a094709497a387a380a38793a9839743a471a371437173417031)) = box27686_18_gram126_run0 := by decide +kernel

private theorem box27686_18_gram126_run : box27686_18_gram125_left.bind (run row27686Orientation.signs 15 0xa08780a4a094709497a387a380a38793a9839743a471a371437173417031) = box27686_18_gram126_run0 :=
  box27686_18_gram126_run0_eq

def box27686_18_gram126 : Tree 12 := .close 15 0xa08780a4a094709497a387a380a38793a9839743a471a371437173417031
private theorem box27686_18_gram126_checked : box27686_18_gram126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram125_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram126_run (by decide +kernel)

private def box27686_18_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram125_right.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_18_gram127_run0 : Option (Grid 12) := box27686_18_gram127_run0Rows.map Grid.ofRows
private theorem box27686_18_gram127_run0_eq : (box27686_18_gram125_right.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_18_gram127_run0 := by decide +kernel

private theorem box27686_18_gram127_run : box27686_18_gram125_right.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_18_gram127_run0 :=
  box27686_18_gram127_run0_eq

def box27686_18_gram127 : Tree 12 := .close 3 0x714343717341
private theorem box27686_18_gram127_checked : box27686_18_gram127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram125_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram127_run (by decide +kernel)

def box27686_18_gram125 : Tree 12 := .split 7 0x9840847187a380a3a341a041a471 1 7 (-126806222895173) box27686_18_gram126 box27686_18_gram127
private theorem box27686_18_gram125_checked : box27686_18_gram125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram124_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram125_run box27686_18_gram125_left_eq box27686_18_gram125_right_eq box27686_18_gram126_checked box27686_18_gram127_checked

private def box27686_18_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram124_right.bind (run row27686Orientation.signs 32 0xb753b791b7319140b397b197b1a597a3b793b783b573a341a490b397b38797a3a091a9b8b7a8ba81b198b193b7839083b3989873984080a387938471a041984084a787a380a375a1a471a371a041))).map Grid.toRows)
private def box27686_18_gram128_run0 : Option (Grid 12) := box27686_18_gram128_run0Rows.map Grid.ofRows
private theorem box27686_18_gram128_run0_eq : (box27686_18_gram124_right.bind (run row27686Orientation.signs 32 0xb753b791b7319140b397b197b1a597a3b793b783b573a341a490b397b38797a3a091a9b8b7a8ba81b198b193b7839083b3989873984080a387938471a041984084a787a380a375a1a471a371a041)) = box27686_18_gram128_run0 := by decide +kernel

private def box27686_18_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram128_run0.bind (run row27686Orientation.signs 7 0xb753b791b7319140b397b197b1a5))).map Grid.toRows)
private def box27686_18_gram128_run32 : Option (Grid 12) := box27686_18_gram128_run32Rows.map Grid.ofRows
private theorem box27686_18_gram128_run32_eq : (box27686_18_gram128_run0.bind (run row27686Orientation.signs 7 0xb753b791b7319140b397b197b1a5)) = box27686_18_gram128_run32 := by decide +kernel

private theorem box27686_18_gram128_run : box27686_18_gram124_right.bind (run row27686Orientation.signs 39 0xb753b791b7319140b397b197b1a597a3b793b783b573a341a490b397b38797a3a091a9b8b7a8ba81b198b193b7839083b3989873984080a387938471a041984084a787a380a375a1a471a371a041) = box27686_18_gram128_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xb753b791b7319140b397b197b1a597a3b793b783b573a341a490b397b38797a3a091a9b8b7a8ba81b198b193b7839083b3989873984080a387938471a041984084a787a380a375a1a471a371a041 box27686_18_gram128_run0_eq (box27686_18_gram128_run32_eq)

def box27686_18_gram128 : Tree 12 := .close 39 0xb753b791b7319140b397b197b1a597a3b793b783b573a341a490b397b38797a3a091a9b8b7a8ba81b198b193b7839083b3989873984080a387938471a041984084a787a380a375a1a471a371a041
private theorem box27686_18_gram128_checked : box27686_18_gram128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram124_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram128_run (by decide +kernel)

def box27686_18_gram124 : Tree 12 := .split 14 0x879384938091983191739743a971403197409143a471437173417031 1 10 (138304980232201) box27686_18_gram125 box27686_18_gram128
private theorem box27686_18_gram124_checked : box27686_18_gram124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram114_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram124_run box27686_18_gram124_left_eq box27686_18_gram124_right_eq box27686_18_gram125_checked box27686_18_gram128_checked

def box27686_18_gram114 : Tree 12 := .split 11 0x97419143437143755471a9417341437575a154a1a471 1 7 (-138304980232202) box27686_18_gram115 box27686_18_gram124
private theorem box27686_18_gram114_checked : box27686_18_gram114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram113_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram114_run box27686_18_gram114_left_eq box27686_18_gram114_right_eq box27686_18_gram115_checked box27686_18_gram124_checked

private def box27686_18_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram113_right.bind (run row27686Orientation.signs 19 0x8091a931981091739740974191407031403180a3914343717341a031437575a154a1a451a351))).map Grid.toRows)
private def box27686_18_gram129_run0 : Option (Grid 12) := box27686_18_gram129_run0Rows.map Grid.ofRows
private theorem box27686_18_gram129_run0_eq : (box27686_18_gram113_right.bind (run row27686Orientation.signs 19 0x8091a931981091739740974191407031403180a3914343717341a031437575a154a1a451a351)) = box27686_18_gram129_run0 := by decide +kernel

private theorem box27686_18_gram129_run : box27686_18_gram113_right.bind (run row27686Orientation.signs 19 0x8091a931981091739740974191407031403180a3914343717341a031437575a154a1a451a351) = box27686_18_gram129_run0 :=
  box27686_18_gram129_run0_eq

private def box27686_18_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram129_run0 0 0 1 7 (-138304980232202) false).map Grid.toRows)
private def box27686_18_gram129_left : Option (Grid 12) := box27686_18_gram129_leftRows.map Grid.ofRows
private theorem box27686_18_gram129_left_eq : splitChild? row27686Orientation.signs box27686_18_gram129_run0 0 0 1 7 (-138304980232202) false = box27686_18_gram129_left := by decide +kernel

private def box27686_18_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram129_run0 0 0 1 7 (-138304980232202) true).map Grid.toRows)
private def box27686_18_gram129_right : Option (Grid 12) := box27686_18_gram129_rightRows.map Grid.ofRows
private theorem box27686_18_gram129_right_eq : splitChild? row27686Orientation.signs box27686_18_gram129_run0 0 0 1 7 (-138304980232202) true = box27686_18_gram129_right := by decide +kernel

private def box27686_18_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram129_left.bind (run row27686Orientation.signs 21 0x73a9a9b8ba81b198b193b3989873917398408493a9738471874198709740843087a38493437173417031))).map Grid.toRows)
private def box27686_18_gram130_run0 : Option (Grid 12) := box27686_18_gram130_run0Rows.map Grid.ofRows
private theorem box27686_18_gram130_run0_eq : (box27686_18_gram129_left.bind (run row27686Orientation.signs 21 0x73a9a9b8ba81b198b193b3989873917398408493a9738471874198709740843087a38493437173417031)) = box27686_18_gram130_run0 := by decide +kernel

private theorem box27686_18_gram130_run : box27686_18_gram129_left.bind (run row27686Orientation.signs 21 0x73a9a9b8ba81b198b193b3989873917398408493a9738471874198709740843087a38493437173417031) = box27686_18_gram130_run0 :=
  box27686_18_gram130_run0_eq

def box27686_18_gram130 : Tree 12 := .close 21 0x73a9a9b8ba81b198b193b3989873917398408493a9738471874198709740843087a38493437173417031
private theorem box27686_18_gram130_checked : box27686_18_gram130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram129_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram130_run (by decide +kernel)

private def box27686_18_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram129_right.bind (run row27686Orientation.signs 32 0x73b9b7a8b375b7a3b793b573ba81b7a8b198b375b193ba83b783b573b781b398b7948793b19397839873974375a19871974087a3a1739173a371437173417031))).map Grid.toRows)
private def box27686_18_gram131_run0 : Option (Grid 12) := box27686_18_gram131_run0Rows.map Grid.ofRows
private theorem box27686_18_gram131_run0_eq : (box27686_18_gram129_right.bind (run row27686Orientation.signs 32 0x73b9b7a8b375b7a3b793b573ba81b7a8b198b375b193ba83b783b573b781b398b7948793b19397839873974375a19871974087a3a1739173a371437173417031)) = box27686_18_gram131_run0 := by decide +kernel

private theorem box27686_18_gram131_run : box27686_18_gram129_right.bind (run row27686Orientation.signs 32 0x73b9b7a8b375b7a3b793b573ba81b7a8b198b375b193ba83b783b573b781b398b7948793b19397839873974375a19871974087a3a1739173a371437173417031) = box27686_18_gram131_run0 :=
  box27686_18_gram131_run0_eq

def box27686_18_gram131 : Tree 12 := .close 32 0x73b9b7a8b375b7a3b793b573ba81b7a8b198b375b193ba83b783b573b781b398b7948793b19397839873974375a19871974087a3a1739173a371437173417031
private theorem box27686_18_gram131_checked : box27686_18_gram131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram129_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram131_run (by decide +kernel)

def box27686_18_gram129 : Tree 12 := .split 19 0x8091a931981091739740974191407031403180a3914343717341a031437575a154a1a451a351 1 7 (-138304980232202) box27686_18_gram130 box27686_18_gram131
private theorem box27686_18_gram129_checked : box27686_18_gram129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram113_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram129_run box27686_18_gram129_left_eq box27686_18_gram129_right_eq box27686_18_gram130_checked box27686_18_gram131_checked

def box27686_18_gram113 : Tree 12 := .split 0 0x0 1 10 (161302494906259) box27686_18_gram114 box27686_18_gram129
private theorem box27686_18_gram113_checked : box27686_18_gram113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram103_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram113_run box27686_18_gram113_left_eq box27686_18_gram113_right_eq box27686_18_gram114_checked box27686_18_gram129_checked

def box27686_18_gram103 : Tree 12 := .split 2 0x75a3a073 1 7 (-161302494906259) box27686_18_gram104 box27686_18_gram113
theorem box27686_18_gram103_checked : box27686_18_gram103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram102_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram103_run box27686_18_gram103_left_eq box27686_18_gram103_right_eq box27686_18_gram104_checked box27686_18_gram113_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
