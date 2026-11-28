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
private def box27686_17_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram126_left.bind (run row27686Orientation.signs 25 0x907370317321321097407130213032107031732121303210713021303210a974703197407130213032102173327170417531))).map Grid.toRows)
private def box27686_17_gram127_run0 : Option (Grid 12) := box27686_17_gram127_run0Rows.map Grid.ofRows
private theorem box27686_17_gram127_run0_eq : (box27686_17_gram126_left.bind (run row27686Orientation.signs 25 0x907370317321321097407130213032107031732121303210713021303210a974703197407130213032102173327170417531)) = box27686_17_gram127_run0 := by decide +kernel

private theorem box27686_17_gram127_run : box27686_17_gram126_left.bind (run row27686Orientation.signs 25 0x907370317321321097407130213032107031732121303210713021303210a974703197407130213032102173327170417531) = box27686_17_gram127_run0 :=
  box27686_17_gram127_run0_eq

private def box27686_17_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram127_run0 0 0 1 10 (161028099272603) false).map Grid.toRows)
private def box27686_17_gram127_left : Option (Grid 12) := box27686_17_gram127_leftRows.map Grid.ofRows
private theorem box27686_17_gram127_left_eq : splitChild? row27686Orientation.signs box27686_17_gram127_run0 0 0 1 10 (161028099272603) false = box27686_17_gram127_left := by decide +kernel

private def box27686_17_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram127_run0 0 0 1 10 (161028099272603) true).map Grid.toRows)
private def box27686_17_gram127_right : Option (Grid 12) := box27686_17_gram127_rightRows.map Grid.ofRows
private theorem box27686_17_gram127_right_eq : splitChild? row27686Orientation.signs box27686_17_gram127_run0 0 0 1 10 (161028099272603) true = box27686_17_gram127_right := by decide +kernel

private def box27686_17_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram127_left.bind (run row27686Orientation.signs 2 0xa4719740))).map Grid.toRows)
private def box27686_17_gram128_run0 : Option (Grid 12) := box27686_17_gram128_run0Rows.map Grid.ofRows
private theorem box27686_17_gram128_run0_eq : (box27686_17_gram127_left.bind (run row27686Orientation.signs 2 0xa4719740)) = box27686_17_gram128_run0 := by decide +kernel

private theorem box27686_17_gram128_run : box27686_17_gram127_left.bind (run row27686Orientation.signs 2 0xa4719740) = box27686_17_gram128_run0 :=
  box27686_17_gram128_run0_eq

private def box27686_17_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram128_run0 0 0 1 10 (137985745758451) false).map Grid.toRows)
private def box27686_17_gram128_left : Option (Grid 12) := box27686_17_gram128_leftRows.map Grid.ofRows
private theorem box27686_17_gram128_left_eq : splitChild? row27686Orientation.signs box27686_17_gram128_run0 0 0 1 10 (137985745758451) false = box27686_17_gram128_left := by decide +kernel

private def box27686_17_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram128_run0 0 0 1 10 (137985745758451) true).map Grid.toRows)
private def box27686_17_gram128_right : Option (Grid 12) := box27686_17_gram128_rightRows.map Grid.ofRows
private theorem box27686_17_gram128_right_eq : splitChild? row27686Orientation.signs box27686_17_gram128_run0 0 0 1 10 (137985745758451) true = box27686_17_gram128_right := by decide +kernel

private def box27686_17_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram128_left.bind (run row27686Orientation.signs 14 0x87939870879398708793987080a3a051a041504187a354a1a471a341))).map Grid.toRows)
private def box27686_17_gram129_run0 : Option (Grid 12) := box27686_17_gram129_run0Rows.map Grid.ofRows
private theorem box27686_17_gram129_run0_eq : (box27686_17_gram128_left.bind (run row27686Orientation.signs 14 0x87939870879398708793987080a3a051a041504187a354a1a471a341)) = box27686_17_gram129_run0 := by decide +kernel

private theorem box27686_17_gram129_run : box27686_17_gram128_left.bind (run row27686Orientation.signs 14 0x87939870879398708793987080a3a051a041504187a354a1a471a341) = box27686_17_gram129_run0 :=
  box27686_17_gram129_run0_eq

private def box27686_17_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram129_run0 0 0 3 7 (-13838737566356) false).map Grid.toRows)
private def box27686_17_gram129_left : Option (Grid 12) := box27686_17_gram129_leftRows.map Grid.ofRows
private theorem box27686_17_gram129_left_eq : splitChild? row27686Orientation.signs box27686_17_gram129_run0 0 0 3 7 (-13838737566356) false = box27686_17_gram129_left := by decide +kernel

private def box27686_17_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram129_run0 0 0 3 7 (-13838737566356) true).map Grid.toRows)
private def box27686_17_gram129_right : Option (Grid 12) := box27686_17_gram129_rightRows.map Grid.ofRows
private theorem box27686_17_gram129_right_eq : splitChild? row27686Orientation.signs box27686_17_gram129_run0 0 0 3 7 (-13838737566356) true = box27686_17_gram129_right := by decide +kernel

private def box27686_17_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram129_left.bind (run row27686Orientation.signs 32 0xa087a09487a38793a9838073a471a37170319870a3709740713073a887a38793a3417031403198709740713073a880a787a380a387939073a4714371a341a0417031403198709740713080a780a387939073a4714371a341a04170314031987043709740713087a380a3879390738073a471a0417031403143707130))).map Grid.toRows)
private def box27686_17_gram130_run0 : Option (Grid 12) := box27686_17_gram130_run0Rows.map Grid.ofRows
private theorem box27686_17_gram130_run0_eq : (box27686_17_gram129_left.bind (run row27686Orientation.signs 32 0xa087a09487a38793a9838073a471a37170319870a3709740713073a887a38793a3417031403198709740713073a880a787a380a387939073a4714371a341a0417031403198709740713080a780a387939073a4714371a341a04170314031987043709740713087a380a3879390738073a471a0417031403143707130)) = box27686_17_gram130_run0 := by decide +kernel

private def box27686_17_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram130_run0.bind (run row27686Orientation.signs 30 0xa087a09487a38793a9838073a471a37170319870a3709740713073a887a38793a3417031403198709740713073a880a787a380a387939073a4714371))).map Grid.toRows)
private def box27686_17_gram130_run32 : Option (Grid 12) := box27686_17_gram130_run32Rows.map Grid.ofRows
private theorem box27686_17_gram130_run32_eq : (box27686_17_gram130_run0.bind (run row27686Orientation.signs 30 0xa087a09487a38793a9838073a471a37170319870a3709740713073a887a38793a3417031403198709740713073a880a787a380a387939073a4714371)) = box27686_17_gram130_run32 := by decide +kernel

private theorem box27686_17_gram130_run : box27686_17_gram129_left.bind (run row27686Orientation.signs 62 0xa087a09487a38793a9838073a471a37170319870a3709740713073a887a38793a3417031403198709740713073a880a787a380a387939073a4714371a341a0417031403198709740713080a780a387939073a4714371a341a04170314031987043709740713087a380a3879390738073a471a0417031403143707130) = box27686_17_gram130_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0xa087a09487a38793a9838073a471a37170319870a3709740713073a887a38793a3417031403198709740713073a880a787a380a387939073a4714371a341a0417031403198709740713080a780a387939073a4714371a341a04170314031987043709740713087a380a3879390738073a471a0417031403143707130 box27686_17_gram130_run0_eq (box27686_17_gram130_run32_eq)

def box27686_17_gram130 : Tree 12 := .close 62 0xa087a09487a38793a9838073a471a37170319870a3709740713073a887a38793a3417031403198709740713073a880a787a380a387939073a4714371a341a0417031403198709740713080a780a387939073a4714371a341a04170314031987043709740713087a380a3879390738073a471a0417031403143707130
private theorem box27686_17_gram130_checked : box27686_17_gram130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram129_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram130_run (by decide +kernel)

private def box27686_17_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram129_right.bind (run row27686Orientation.signs 14 0xa983a321a9709870a3709740213087a3a273327170317321a3707130))).map Grid.toRows)
private def box27686_17_gram131_run0 : Option (Grid 12) := box27686_17_gram131_run0Rows.map Grid.ofRows
private theorem box27686_17_gram131_run0_eq : (box27686_17_gram129_right.bind (run row27686Orientation.signs 14 0xa983a321a9709870a3709740213087a3a273327170317321a3707130)) = box27686_17_gram131_run0 := by decide +kernel

private theorem box27686_17_gram131_run : box27686_17_gram129_right.bind (run row27686Orientation.signs 14 0xa983a321a9709870a3709740213087a3a273327170317321a3707130) = box27686_17_gram131_run0 :=
  box27686_17_gram131_run0_eq

def box27686_17_gram131 : Tree 12 := .close 14 0xa983a321a9709870a3709740213087a3a273327170317321a3707130
private theorem box27686_17_gram131_checked : box27686_17_gram131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram129_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram131_run (by decide +kernel)

def box27686_17_gram129 : Tree 12 := .split 14 0x87939870879398708793987080a3a051a041504187a354a1a471a341 3 7 (-13838737566356) box27686_17_gram130 box27686_17_gram131
private theorem box27686_17_gram129_checked : box27686_17_gram129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram128_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram129_run box27686_17_gram129_left_eq box27686_17_gram129_right_eq box27686_17_gram130_checked box27686_17_gram131_checked

private def box27686_17_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram128_right.bind (run row27686Orientation.signs 9 0xa051987087a380a3507375a1a451a351a041))).map Grid.toRows)
private def box27686_17_gram132_run0 : Option (Grid 12) := box27686_17_gram132_run0Rows.map Grid.ofRows
private theorem box27686_17_gram132_run0_eq : (box27686_17_gram128_right.bind (run row27686Orientation.signs 9 0xa051987087a380a3507375a1a451a351a041)) = box27686_17_gram132_run0 := by decide +kernel

private theorem box27686_17_gram132_run : box27686_17_gram128_right.bind (run row27686Orientation.signs 9 0xa051987087a380a3507375a1a451a351a041) = box27686_17_gram132_run0 :=
  box27686_17_gram132_run0_eq

private def box27686_17_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram132_run0 0 0 3 7 (-13838737566356) false).map Grid.toRows)
private def box27686_17_gram132_left : Option (Grid 12) := box27686_17_gram132_leftRows.map Grid.ofRows
private theorem box27686_17_gram132_left_eq : splitChild? row27686Orientation.signs box27686_17_gram132_run0 0 0 3 7 (-13838737566356) false = box27686_17_gram132_left := by decide +kernel

private def box27686_17_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram132_run0 0 0 3 7 (-13838737566356) true).map Grid.toRows)
private def box27686_17_gram132_right : Option (Grid 12) := box27686_17_gram132_rightRows.map Grid.ofRows
private theorem box27686_17_gram132_right_eq : splitChild? row27686Orientation.signs box27686_17_gram132_run0 0 0 3 7 (-13838737566356) true = box27686_17_gram132_right := by decide +kernel

private def box27686_17_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram132_left.bind (run row27686Orientation.signs 32 0x73a8a37575a38793537175319740713073a8a38787a3879375a170319740713073a8a38787a38793703140319740713073a8a38787a38793437170319740713073a8a38787a38793a34170314031a4709740713073a887934371703140319740713073a887934371703140319740713073a88793437170319740713073a88793703140319740713043717031403171304371703198704370713087a370317130))).map Grid.toRows)
private def box27686_17_gram133_run0 : Option (Grid 12) := box27686_17_gram133_run0Rows.map Grid.ofRows
private theorem box27686_17_gram133_run0_eq : (box27686_17_gram132_left.bind (run row27686Orientation.signs 32 0x73a8a37575a38793537175319740713073a8a38787a3879375a170319740713073a8a38787a38793703140319740713073a8a38787a38793437170319740713073a8a38787a38793a34170314031a4709740713073a887934371703140319740713073a887934371703140319740713073a88793437170319740713073a88793703140319740713043717031403171304371703198704370713087a370317130)) = box27686_17_gram133_run0 := by decide +kernel

private def box27686_17_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram133_run0.bind (run row27686Orientation.signs 32 0x73a8a37575a38793537175319740713073a8a38787a3879375a170319740713073a8a38787a38793703140319740713073a8a38787a38793437170319740713073a8a38787a38793a34170314031a4709740713073a887934371703140319740))).map Grid.toRows)
private def box27686_17_gram133_run32 : Option (Grid 12) := box27686_17_gram133_run32Rows.map Grid.ofRows
private theorem box27686_17_gram133_run32_eq : (box27686_17_gram133_run0.bind (run row27686Orientation.signs 32 0x73a8a37575a38793537175319740713073a8a38787a3879375a170319740713073a8a38787a38793703140319740713073a8a38787a38793437170319740713073a8a38787a38793a34170314031a4709740713073a887934371703140319740)) = box27686_17_gram133_run32 := by decide +kernel

private def box27686_17_gram133_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram133_run32.bind (run row27686Orientation.signs 16 0x73a8a37575a38793537175319740713073a8a38787a3879375a1703197407130))).map Grid.toRows)
private def box27686_17_gram133_run64 : Option (Grid 12) := box27686_17_gram133_run64Rows.map Grid.ofRows
private theorem box27686_17_gram133_run64_eq : (box27686_17_gram133_run32.bind (run row27686Orientation.signs 16 0x73a8a37575a38793537175319740713073a8a38787a3879375a1703197407130)) = box27686_17_gram133_run64 := by decide +kernel

private theorem box27686_17_gram133_run : box27686_17_gram132_left.bind (run row27686Orientation.signs 80 0x73a8a37575a38793537175319740713073a8a38787a3879375a170319740713073a8a38787a38793703140319740713073a8a38787a38793437170319740713073a8a38787a38793a34170314031a4709740713073a887934371703140319740713073a887934371703140319740713073a88793437170319740713073a88793703140319740713043717031403171304371703198704370713087a370317130) = box27686_17_gram133_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0x73a8a37575a38793537175319740713073a8a38787a3879375a170319740713073a8a38787a38793703140319740713073a8a38787a38793437170319740713073a8a38787a38793a34170314031a4709740713073a887934371703140319740713073a887934371703140319740713073a88793437170319740713073a88793703140319740713043717031403171304371703198704370713087a370317130 box27686_17_gram133_run0_eq (run_from_eq row27686Orientation.signs 32 16 0x73a8a37575a38793537175319740713073a8a38787a3879375a170319740713073a8a38787a38793703140319740713073a8a38787a38793437170319740713073a8a38787a38793a34170314031a4709740713073a887934371703140319740 box27686_17_gram133_run32_eq (box27686_17_gram133_run64_eq))

def box27686_17_gram133 : Tree 12 := .close 80 0x73a8a37575a38793537175319740713073a8a38787a3879375a170319740713073a8a38787a38793703140319740713073a8a38787a38793437170319740713073a8a38787a38793a34170314031a4709740713073a887934371703140319740713073a887934371703140319740713073a88793437170319740713073a88793703140319740713043717031403171304371703198704370713087a370317130
private theorem box27686_17_gram133_checked : box27686_17_gram133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram132_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram133_run (by decide +kernel)

private def box27686_17_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram132_right.bind (run row27686Orientation.signs 4 0x73a8a37587937531))).map Grid.toRows)
private def box27686_17_gram134_run0 : Option (Grid 12) := box27686_17_gram134_run0Rows.map Grid.ofRows
private theorem box27686_17_gram134_run0_eq : (box27686_17_gram132_right.bind (run row27686Orientation.signs 4 0x73a8a37587937531)) = box27686_17_gram134_run0 := by decide +kernel

private theorem box27686_17_gram134_run : box27686_17_gram132_right.bind (run row27686Orientation.signs 4 0x73a8a37587937531) = box27686_17_gram134_run0 :=
  box27686_17_gram134_run0_eq

def box27686_17_gram134 : Tree 12 := .close 4 0x73a8a37587937531
private theorem box27686_17_gram134_checked : box27686_17_gram134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram132_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram134_run (by decide +kernel)

def box27686_17_gram132 : Tree 12 := .split 9 0xa051987087a380a3507375a1a451a351a041 3 7 (-13838737566356) box27686_17_gram133 box27686_17_gram134
private theorem box27686_17_gram132_checked : box27686_17_gram132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram128_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram132_run box27686_17_gram132_left_eq box27686_17_gram132_right_eq box27686_17_gram133_checked box27686_17_gram134_checked

def box27686_17_gram128 : Tree 12 := .split 2 0xa4719740 1 10 (137985745758451) box27686_17_gram129 box27686_17_gram132
private theorem box27686_17_gram128_checked : box27686_17_gram128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram127_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram128_run box27686_17_gram128_left_eq box27686_17_gram128_right_eq box27686_17_gram129_checked box27686_17_gram132_checked

private def box27686_17_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram127_right.bind (run row27686Orientation.signs 32 0xa175719497a375a3a98398739173a3517351753173a8a37587a375a387935371a3519740713075a35371a35173515321987087a375a352a380a3a273a073a351))).map Grid.toRows)
private def box27686_17_gram135_run0 : Option (Grid 12) := box27686_17_gram135_run0Rows.map Grid.ofRows
private theorem box27686_17_gram135_run0_eq : (box27686_17_gram127_right.bind (run row27686Orientation.signs 32 0xa175719497a375a3a98398739173a3517351753173a8a37587a375a387935371a3519740713075a35371a35173515321987087a375a352a380a3a273a073a351)) = box27686_17_gram135_run0 := by decide +kernel

private theorem box27686_17_gram135_run : box27686_17_gram127_right.bind (run row27686Orientation.signs 32 0xa175719497a375a3a98398739173a3517351753173a8a37587a375a387935371a3519740713075a35371a35173515321987087a375a352a380a3a273a073a351) = box27686_17_gram135_run0 :=
  box27686_17_gram135_run0_eq

def box27686_17_gram135 : Tree 12 := .close 32 0xa175719497a375a3a98398739173a3517351753173a8a37587a375a387935371a3519740713075a35371a35173515321987087a375a352a380a3a273a073a351
private theorem box27686_17_gram135_checked : box27686_17_gram135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram127_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram135_run (by decide +kernel)

def box27686_17_gram127 : Tree 12 := .split 25 0x907370317321321097407130213032107031732121303210713021303210a974703197407130213032102173327170417531 1 10 (161028099272603) box27686_17_gram128 box27686_17_gram135
theorem box27686_17_gram127_checked : box27686_17_gram127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram126_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram127_run box27686_17_gram127_left_eq box27686_17_gram127_right_eq box27686_17_gram128_checked box27686_17_gram135_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
