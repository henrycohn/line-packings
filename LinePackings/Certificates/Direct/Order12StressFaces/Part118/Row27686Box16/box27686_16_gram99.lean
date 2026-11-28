module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram98_left.bind (run row27686Orientation.signs 2 0x75a3a073))).map Grid.toRows)
private def box27686_16_gram99_run0 : Option (Grid 12) := box27686_16_gram99_run0Rows.map Grid.ofRows
private theorem box27686_16_gram99_run0_eq : (box27686_16_gram98_left.bind (run row27686Orientation.signs 2 0x75a3a073)) = box27686_16_gram99_run0 := by decide +kernel

private theorem box27686_16_gram99_run : box27686_16_gram98_left.bind (run row27686Orientation.signs 2 0x75a3a073) = box27686_16_gram99_run0 :=
  box27686_16_gram99_run0_eq

private def box27686_16_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram99_run0 0 0 1 7 (-160753824860105) false).map Grid.toRows)
private def box27686_16_gram99_left : Option (Grid 12) := box27686_16_gram99_leftRows.map Grid.ofRows
private theorem box27686_16_gram99_left_eq : splitChild? row27686Orientation.signs box27686_16_gram99_run0 0 0 1 7 (-160753824860105) false = box27686_16_gram99_left := by decide +kernel

private def box27686_16_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram99_run0 0 0 1 7 (-160753824860105) true).map Grid.toRows)
private def box27686_16_gram99_right : Option (Grid 12) := box27686_16_gram99_rightRows.map Grid.ofRows
private theorem box27686_16_gram99_right_eq : splitChild? row27686Orientation.signs box27686_16_gram99_run0 0 0 1 7 (-160753824860105) true = box27686_16_gram99_right := by decide +kernel

private def box27686_16_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram99_left.bind (run row27686Orientation.signs 8 0x4391a970a9749174a0419740a4717041))).map Grid.toRows)
private def box27686_16_gram100_run0 : Option (Grid 12) := box27686_16_gram100_run0Rows.map Grid.ofRows
private theorem box27686_16_gram100_run0_eq : (box27686_16_gram99_left.bind (run row27686Orientation.signs 8 0x4391a970a9749174a0419740a4717041)) = box27686_16_gram100_run0 := by decide +kernel

private theorem box27686_16_gram100_run : box27686_16_gram99_left.bind (run row27686Orientation.signs 8 0x4391a970a9749174a0419740a4717041) = box27686_16_gram100_run0 :=
  box27686_16_gram100_run0_eq

private def box27686_16_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram100_run0 0 0 1 10 (160753824860104) false).map Grid.toRows)
private def box27686_16_gram100_left : Option (Grid 12) := box27686_16_gram100_leftRows.map Grid.ofRows
private theorem box27686_16_gram100_left_eq : splitChild? row27686Orientation.signs box27686_16_gram100_run0 0 0 1 10 (160753824860104) false = box27686_16_gram100_left := by decide +kernel

private def box27686_16_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram100_run0 0 0 1 10 (160753824860104) true).map Grid.toRows)
private def box27686_16_gram100_right : Option (Grid 12) := box27686_16_gram100_rightRows.map Grid.ofRows
private theorem box27686_16_gram100_right_eq : splitChild? row27686Orientation.signs box27686_16_gram100_run0 0 0 1 10 (160753824860104) true = box27686_16_gram100_right := by decide +kernel

private theorem box27686_16_gram101_run : box27686_16_gram100_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram100_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram100_left

private def box27686_16_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram100_left 0 0 3 7 (-55696100988785) false).map Grid.toRows)
private def box27686_16_gram101_left : Option (Grid 12) := box27686_16_gram101_leftRows.map Grid.ofRows
private theorem box27686_16_gram101_left_eq : splitChild? row27686Orientation.signs box27686_16_gram100_left 0 0 3 7 (-55696100988785) false = box27686_16_gram101_left := by decide +kernel

private def box27686_16_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram100_left 0 0 3 7 (-55696100988785) true).map Grid.toRows)
private def box27686_16_gram101_right : Option (Grid 12) := box27686_16_gram101_rightRows.map Grid.ofRows
private theorem box27686_16_gram101_right_eq : splitChild? row27686Orientation.signs box27686_16_gram100_left 0 0 3 7 (-55696100988785) true = box27686_16_gram101_right := by decide +kernel

private def box27686_16_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram101_left.bind (run row27686Orientation.signs 32 0x73a88793734198709740713087a380a3907340737341a04170314031a470a37097407130809143717341a0417031a47071307341a0414370713043759173a07375a154a1a471754170317130))).map Grid.toRows)
private def box27686_16_gram102_run0 : Option (Grid 12) := box27686_16_gram102_run0Rows.map Grid.ofRows
private theorem box27686_16_gram102_run0_eq : (box27686_16_gram101_left.bind (run row27686Orientation.signs 32 0x73a88793734198709740713087a380a3907340737341a04170314031a470a37097407130809143717341a0417031a47071307341a0414370713043759173a07375a154a1a471754170317130)) = box27686_16_gram102_run0 := by decide +kernel

private def box27686_16_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram102_run0.bind (run row27686Orientation.signs 6 0x73a887937341987097407130))).map Grid.toRows)
private def box27686_16_gram102_run32 : Option (Grid 12) := box27686_16_gram102_run32Rows.map Grid.ofRows
private theorem box27686_16_gram102_run32_eq : (box27686_16_gram102_run0.bind (run row27686Orientation.signs 6 0x73a887937341987097407130)) = box27686_16_gram102_run32 := by decide +kernel

private theorem box27686_16_gram102_run : box27686_16_gram101_left.bind (run row27686Orientation.signs 38 0x73a88793734198709740713087a380a3907340737341a04170314031a470a37097407130809143717341a0417031a47071307341a0414370713043759173a07375a154a1a471754170317130) = box27686_16_gram102_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x73a88793734198709740713087a380a3907340737341a04170314031a470a37097407130809143717341a0417031a47071307341a0414370713043759173a07375a154a1a471754170317130 box27686_16_gram102_run0_eq (box27686_16_gram102_run32_eq)

def box27686_16_gram102 : Tree 12 := .close 38 0x73a88793734198709740713087a380a3907340737341a04170314031a470a37097407130809143717341a0417031a47071307341a0414370713043759173a07375a154a1a471754170317130
private theorem box27686_16_gram102_checked : box27686_16_gram102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram101_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram102_run (by decide +kernel)

private def box27686_16_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram101_right.bind (run row27686Orientation.signs 14 0x974090738091a4714371403171309173437170317130703143707130))).map Grid.toRows)
private def box27686_16_gram103_run0 : Option (Grid 12) := box27686_16_gram103_run0Rows.map Grid.ofRows
private theorem box27686_16_gram103_run0_eq : (box27686_16_gram101_right.bind (run row27686Orientation.signs 14 0x974090738091a4714371403171309173437170317130703143707130)) = box27686_16_gram103_run0 := by decide +kernel

private theorem box27686_16_gram103_run : box27686_16_gram101_right.bind (run row27686Orientation.signs 14 0x974090738091a4714371403171309173437170317130703143707130) = box27686_16_gram103_run0 :=
  box27686_16_gram103_run0_eq

private def box27686_16_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram103_run0 0 0 1 10 (137666693116435) false).map Grid.toRows)
private def box27686_16_gram103_left : Option (Grid 12) := box27686_16_gram103_leftRows.map Grid.ofRows
private theorem box27686_16_gram103_left_eq : splitChild? row27686Orientation.signs box27686_16_gram103_run0 0 0 1 10 (137666693116435) false = box27686_16_gram103_left := by decide +kernel

private def box27686_16_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram103_run0 0 0 1 10 (137666693116435) true).map Grid.toRows)
private def box27686_16_gram103_right : Option (Grid 12) := box27686_16_gram103_rightRows.map Grid.ofRows
private theorem box27686_16_gram103_right_eq : splitChild? row27686Orientation.signs box27686_16_gram103_run0 0 0 1 10 (137666693116435) true = box27686_16_gram103_right := by decide +kernel

private def box27686_16_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram103_left.bind (run row27686Orientation.signs 15 0x73a88793987073a880a78793987087a380a3a051a341a041504154a1a471))).map Grid.toRows)
private def box27686_16_gram104_run0 : Option (Grid 12) := box27686_16_gram104_run0Rows.map Grid.ofRows
private theorem box27686_16_gram104_run0_eq : (box27686_16_gram103_left.bind (run row27686Orientation.signs 15 0x73a88793987073a880a78793987087a380a3a051a341a041504154a1a471)) = box27686_16_gram104_run0 := by decide +kernel

private theorem box27686_16_gram104_run : box27686_16_gram103_left.bind (run row27686Orientation.signs 15 0x73a88793987073a880a78793987087a380a3a051a341a041504154a1a471) = box27686_16_gram104_run0 :=
  box27686_16_gram104_run0_eq

def box27686_16_gram104 : Tree 12 := .close 15 0x73a88793987073a880a78793987087a380a3a051a341a041504154a1a471
private theorem box27686_16_gram104_checked : box27686_16_gram104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram103_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram104_run (by decide +kernel)

private def box27686_16_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram103_right.bind (run row27686Orientation.signs 27 0x73a88793974073a8879390737031713073a88793974073a88793907370319740713073a88793907373a88793987087a380a3a341a041))).map Grid.toRows)
private def box27686_16_gram105_run0 : Option (Grid 12) := box27686_16_gram105_run0Rows.map Grid.ofRows
private theorem box27686_16_gram105_run0_eq : (box27686_16_gram103_right.bind (run row27686Orientation.signs 27 0x73a88793974073a8879390737031713073a88793974073a88793907370319740713073a88793907373a88793987087a380a3a341a041)) = box27686_16_gram105_run0 := by decide +kernel

private theorem box27686_16_gram105_run : box27686_16_gram103_right.bind (run row27686Orientation.signs 27 0x73a88793974073a8879390737031713073a88793974073a88793907370319740713073a88793907373a88793987087a380a3a341a041) = box27686_16_gram105_run0 :=
  box27686_16_gram105_run0_eq

def box27686_16_gram105 : Tree 12 := .close 27 0x73a88793974073a8879390737031713073a88793974073a88793907370319740713073a88793907373a88793987087a380a3a341a041
private theorem box27686_16_gram105_checked : box27686_16_gram105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram103_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram105_run (by decide +kernel)

def box27686_16_gram103 : Tree 12 := .split 14 0x974090738091a4714371403171309173437170317130703143707130 1 10 (137666693116435) box27686_16_gram104 box27686_16_gram105
private theorem box27686_16_gram103_checked : box27686_16_gram103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram101_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram103_run box27686_16_gram103_left_eq box27686_16_gram103_right_eq box27686_16_gram104_checked box27686_16_gram105_checked

def box27686_16_gram101 : Tree 12 := .split 0 0x0 3 7 (-55696100988785) box27686_16_gram102 box27686_16_gram103
private theorem box27686_16_gram101_checked : box27686_16_gram101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram100_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram101_run box27686_16_gram101_left_eq box27686_16_gram101_right_eq box27686_16_gram102_checked box27686_16_gram103_checked

private def box27686_16_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram100_right.bind (run row27686Orientation.signs 7 0xa470437575a354a1a451a351a041))).map Grid.toRows)
private def box27686_16_gram106_run0 : Option (Grid 12) := box27686_16_gram106_run0Rows.map Grid.ofRows
private theorem box27686_16_gram106_run0_eq : (box27686_16_gram100_right.bind (run row27686Orientation.signs 7 0xa470437575a354a1a451a351a041)) = box27686_16_gram106_run0 := by decide +kernel

private theorem box27686_16_gram106_run : box27686_16_gram100_right.bind (run row27686Orientation.signs 7 0xa470437575a354a1a451a351a041) = box27686_16_gram106_run0 :=
  box27686_16_gram106_run0_eq

private def box27686_16_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram106_run0 0 0 3 7 (-55696100988785) false).map Grid.toRows)
private def box27686_16_gram106_left : Option (Grid 12) := box27686_16_gram106_leftRows.map Grid.ofRows
private theorem box27686_16_gram106_left_eq : splitChild? row27686Orientation.signs box27686_16_gram106_run0 0 0 3 7 (-55696100988785) false = box27686_16_gram106_left := by decide +kernel

private def box27686_16_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram106_run0 0 0 3 7 (-55696100988785) true).map Grid.toRows)
private def box27686_16_gram106_right : Option (Grid 12) := box27686_16_gram106_rightRows.map Grid.ofRows
private theorem box27686_16_gram106_right_eq : splitChild? row27686Orientation.signs box27686_16_gram106_run0 0 0 3 7 (-55696100988785) true = box27686_16_gram106_right := by decide +kernel

private def box27686_16_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram106_left.bind (run row27686Orientation.signs 32 0x807487a380a3879384938473807340734371a041a3709740713073a884a78793a4737341a041703140319870a4709740713087a3a07380734371734170317130))).map Grid.toRows)
private def box27686_16_gram107_run0 : Option (Grid 12) := box27686_16_gram107_run0Rows.map Grid.ofRows
private theorem box27686_16_gram107_run0_eq : (box27686_16_gram106_left.bind (run row27686Orientation.signs 32 0x807487a380a3879384938473807340734371a041a3709740713073a884a78793a4737341a041703140319870a4709740713087a3a07380734371734170317130)) = box27686_16_gram107_run0 := by decide +kernel

private theorem box27686_16_gram107_run : box27686_16_gram106_left.bind (run row27686Orientation.signs 32 0x807487a380a3879384938473807340734371a041a3709740713073a884a78793a4737341a041703140319870a4709740713087a3a07380734371734170317130) = box27686_16_gram107_run0 :=
  box27686_16_gram107_run0_eq

def box27686_16_gram107 : Tree 12 := .close 32 0x807487a380a3879384938473807340734371a041a3709740713073a884a78793a4737341a041703140319870a4709740713087a3a07380734371734170317130
private theorem box27686_16_gram107_checked : box27686_16_gram107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram106_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram107_run (by decide +kernel)

private def box27686_16_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram106_right.bind (run row27686Orientation.signs 27 0x73a9a9b8a973ba81b198b1939140b3989873917390734031987097407130437587a375a380a3907354717541a0417031403143707130))).map Grid.toRows)
private def box27686_16_gram108_run0 : Option (Grid 12) := box27686_16_gram108_run0Rows.map Grid.ofRows
private theorem box27686_16_gram108_run0_eq : (box27686_16_gram106_right.bind (run row27686Orientation.signs 27 0x73a9a9b8a973ba81b198b1939140b3989873917390734031987097407130437587a375a380a3907354717541a0417031403143707130)) = box27686_16_gram108_run0 := by decide +kernel

private theorem box27686_16_gram108_run : box27686_16_gram106_right.bind (run row27686Orientation.signs 27 0x73a9a9b8a973ba81b198b1939140b3989873917390734031987097407130437587a375a380a3907354717541a0417031403143707130) = box27686_16_gram108_run0 :=
  box27686_16_gram108_run0_eq

def box27686_16_gram108 : Tree 12 := .close 27 0x73a9a9b8a973ba81b198b1939140b3989873917390734031987097407130437587a375a380a3907354717541a0417031403143707130
private theorem box27686_16_gram108_checked : box27686_16_gram108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram106_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram108_run (by decide +kernel)

def box27686_16_gram106 : Tree 12 := .split 7 0xa470437575a354a1a451a351a041 3 7 (-55696100988785) box27686_16_gram107 box27686_16_gram108
private theorem box27686_16_gram106_checked : box27686_16_gram106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram100_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram106_run box27686_16_gram106_left_eq box27686_16_gram106_right_eq box27686_16_gram107_checked box27686_16_gram108_checked

def box27686_16_gram100 : Tree 12 := .split 8 0x4391a970a9749174a0419740a4717041 1 10 (160753824860104) box27686_16_gram101 box27686_16_gram106
private theorem box27686_16_gram100_checked : box27686_16_gram100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram99_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram100_run box27686_16_gram100_left_eq box27686_16_gram100_right_eq box27686_16_gram101_checked box27686_16_gram106_checked

private theorem box27686_16_gram109_run : box27686_16_gram99_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram99_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram99_right

private def box27686_16_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram99_right 0 0 1 10 (160753824860104) false).map Grid.toRows)
private def box27686_16_gram109_left : Option (Grid 12) := box27686_16_gram109_leftRows.map Grid.ofRows
private theorem box27686_16_gram109_left_eq : splitChild? row27686Orientation.signs box27686_16_gram99_right 0 0 1 10 (160753824860104) false = box27686_16_gram109_left := by decide +kernel

private def box27686_16_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram99_right 0 0 1 10 (160753824860104) true).map Grid.toRows)
private def box27686_16_gram109_right : Option (Grid 12) := box27686_16_gram109_rightRows.map Grid.ofRows
private theorem box27686_16_gram109_right_eq : splitChild? row27686Orientation.signs box27686_16_gram99_right 0 0 1 10 (160753824860104) true = box27686_16_gram109_right := by decide +kernel

private def box27686_16_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram109_left.bind (run row27686Orientation.signs 8 0x4371a94195417341437575a154a1a471))).map Grid.toRows)
private def box27686_16_gram110_run0 : Option (Grid 12) := box27686_16_gram110_run0Rows.map Grid.ofRows
private theorem box27686_16_gram110_run0_eq : (box27686_16_gram109_left.bind (run row27686Orientation.signs 8 0x4371a94195417341437575a154a1a471)) = box27686_16_gram110_run0 := by decide +kernel

private theorem box27686_16_gram110_run : box27686_16_gram109_left.bind (run row27686Orientation.signs 8 0x4371a94195417341437575a154a1a471) = box27686_16_gram110_run0 :=
  box27686_16_gram110_run0_eq

private def box27686_16_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram110_run0 0 0 1 7 (-137666693116436) false).map Grid.toRows)
private def box27686_16_gram110_left : Option (Grid 12) := box27686_16_gram110_leftRows.map Grid.ofRows
private theorem box27686_16_gram110_left_eq : splitChild? row27686Orientation.signs box27686_16_gram110_run0 0 0 1 7 (-137666693116436) false = box27686_16_gram110_left := by decide +kernel

private def box27686_16_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram110_run0 0 0 1 7 (-137666693116436) true).map Grid.toRows)
private def box27686_16_gram110_right : Option (Grid 12) := box27686_16_gram110_rightRows.map Grid.ofRows
private theorem box27686_16_gram110_right_eq : splitChild? row27686Orientation.signs box27686_16_gram110_run0 0 0 1 7 (-137666693116436) true = box27686_16_gram110_right := by decide +kernel

private def box27686_16_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram110_left.bind (run row27686Orientation.signs 7 0x9831917397407031403143717341))).map Grid.toRows)
private def box27686_16_gram111_run0 : Option (Grid 12) := box27686_16_gram111_run0Rows.map Grid.ofRows
private theorem box27686_16_gram111_run0_eq : (box27686_16_gram110_left.bind (run row27686Orientation.signs 7 0x9831917397407031403143717341)) = box27686_16_gram111_run0 := by decide +kernel

private theorem box27686_16_gram111_run : box27686_16_gram110_left.bind (run row27686Orientation.signs 7 0x9831917397407031403143717341) = box27686_16_gram111_run0 :=
  box27686_16_gram111_run0_eq

private def box27686_16_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram111_run0 0 0 1 10 (137666693116435) false).map Grid.toRows)
private def box27686_16_gram111_left : Option (Grid 12) := box27686_16_gram111_leftRows.map Grid.ofRows
private theorem box27686_16_gram111_left_eq : splitChild? row27686Orientation.signs box27686_16_gram111_run0 0 0 1 10 (137666693116435) false = box27686_16_gram111_left := by decide +kernel

private def box27686_16_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram111_run0 0 0 1 10 (137666693116435) true).map Grid.toRows)
private def box27686_16_gram111_right : Option (Grid 12) := box27686_16_gram111_rightRows.map Grid.ofRows
private theorem box27686_16_gram111_right_eq : splitChild? row27686Orientation.signs box27686_16_gram111_run0 0 0 1 10 (137666693116435) true = box27686_16_gram111_right := by decide +kernel

private def box27686_16_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram111_left.bind (run row27686Orientation.signs 2 0xa041a471))).map Grid.toRows)
private def box27686_16_gram112_run0 : Option (Grid 12) := box27686_16_gram112_run0Rows.map Grid.ofRows
private theorem box27686_16_gram112_run0_eq : (box27686_16_gram111_left.bind (run row27686Orientation.signs 2 0xa041a471)) = box27686_16_gram112_run0 := by decide +kernel

private theorem box27686_16_gram112_run : box27686_16_gram111_left.bind (run row27686Orientation.signs 2 0xa041a471) = box27686_16_gram112_run0 :=
  box27686_16_gram112_run0_eq

private def box27686_16_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram112_run0 0 0 1 7 (-149210258988271) false).map Grid.toRows)
private def box27686_16_gram112_left : Option (Grid 12) := box27686_16_gram112_leftRows.map Grid.ofRows
private theorem box27686_16_gram112_left_eq : splitChild? row27686Orientation.signs box27686_16_gram112_run0 0 0 1 7 (-149210258988271) false = box27686_16_gram112_left := by decide +kernel

private def box27686_16_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram112_run0 0 0 1 7 (-149210258988271) true).map Grid.toRows)
private def box27686_16_gram112_right : Option (Grid 12) := box27686_16_gram112_rightRows.map Grid.ofRows
private theorem box27686_16_gram112_right_eq : splitChild? row27686Orientation.signs box27686_16_gram112_run0 0 0 1 7 (-149210258988271) true = box27686_16_gram112_right := by decide +kernel

private def box27686_16_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram112_left.bind (run row27686Orientation.signs 5 0xa094a983a471a3717341))).map Grid.toRows)
private def box27686_16_gram113_run0 : Option (Grid 12) := box27686_16_gram113_run0Rows.map Grid.ofRows
private theorem box27686_16_gram113_run0_eq : (box27686_16_gram112_left.bind (run row27686Orientation.signs 5 0xa094a983a471a3717341)) = box27686_16_gram113_run0 := by decide +kernel

private theorem box27686_16_gram113_run : box27686_16_gram112_left.bind (run row27686Orientation.signs 5 0xa094a983a471a3717341) = box27686_16_gram113_run0 :=
  box27686_16_gram113_run0_eq

def box27686_16_gram113 : Tree 12 := .close 5 0xa094a983a471a3717341
private theorem box27686_16_gram113_checked : box27686_16_gram113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram112_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram113_run (by decide +kernel)

private def box27686_16_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram112_right.bind (run row27686Orientation.signs 5 0xa094a983a471a3717341))).map Grid.toRows)
private def box27686_16_gram114_run0 : Option (Grid 12) := box27686_16_gram114_run0Rows.map Grid.ofRows
private theorem box27686_16_gram114_run0_eq : (box27686_16_gram112_right.bind (run row27686Orientation.signs 5 0xa094a983a471a3717341)) = box27686_16_gram114_run0 := by decide +kernel

private theorem box27686_16_gram114_run : box27686_16_gram112_right.bind (run row27686Orientation.signs 5 0xa094a983a471a3717341) = box27686_16_gram114_run0 :=
  box27686_16_gram114_run0_eq

def box27686_16_gram114 : Tree 12 := .close 5 0xa094a983a471a3717341
private theorem box27686_16_gram114_checked : box27686_16_gram114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram112_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram114_run (by decide +kernel)

def box27686_16_gram112 : Tree 12 := .split 2 0xa041a471 1 7 (-149210258988271) box27686_16_gram113 box27686_16_gram114
private theorem box27686_16_gram112_checked : box27686_16_gram112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram111_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram112_run box27686_16_gram112_left_eq box27686_16_gram112_right_eq box27686_16_gram113_checked box27686_16_gram114_checked

private def box27686_16_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram111_right.bind (run row27686Orientation.signs 6 0x981080a38091a341a041a471))).map Grid.toRows)
private def box27686_16_gram115_run0 : Option (Grid 12) := box27686_16_gram115_run0Rows.map Grid.ofRows
private theorem box27686_16_gram115_run0_eq : (box27686_16_gram111_right.bind (run row27686Orientation.signs 6 0x981080a38091a341a041a471)) = box27686_16_gram115_run0 := by decide +kernel

private theorem box27686_16_gram115_run : box27686_16_gram111_right.bind (run row27686Orientation.signs 6 0x981080a38091a341a041a471) = box27686_16_gram115_run0 :=
  box27686_16_gram115_run0_eq

private def box27686_16_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram115_run0 0 0 1 7 (-149210258988271) false).map Grid.toRows)
private def box27686_16_gram115_left : Option (Grid 12) := box27686_16_gram115_leftRows.map Grid.ofRows
private theorem box27686_16_gram115_left_eq : splitChild? row27686Orientation.signs box27686_16_gram115_run0 0 0 1 7 (-149210258988271) false = box27686_16_gram115_left := by decide +kernel

private def box27686_16_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram115_run0 0 0 1 7 (-149210258988271) true).map Grid.toRows)
private def box27686_16_gram115_right : Option (Grid 12) := box27686_16_gram115_rightRows.map Grid.ofRows
private theorem box27686_16_gram115_right_eq : splitChild? row27686Orientation.signs box27686_16_gram115_run0 0 0 1 7 (-149210258988271) true = box27686_16_gram115_right := by decide +kernel

private def box27686_16_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram115_left.bind (run row27686Orientation.signs 17 0x73a887939783974073a887a38793703140319740a38787a38793a371437173417031))).map Grid.toRows)
private def box27686_16_gram116_run0 : Option (Grid 12) := box27686_16_gram116_run0Rows.map Grid.ofRows
private theorem box27686_16_gram116_run0_eq : (box27686_16_gram115_left.bind (run row27686Orientation.signs 17 0x73a887939783974073a887a38793703140319740a38787a38793a371437173417031)) = box27686_16_gram116_run0 := by decide +kernel

private theorem box27686_16_gram116_run : box27686_16_gram115_left.bind (run row27686Orientation.signs 17 0x73a887939783974073a887a38793703140319740a38787a38793a371437173417031) = box27686_16_gram116_run0 :=
  box27686_16_gram116_run0_eq

def box27686_16_gram116 : Tree 12 := .close 17 0x73a887939783974073a887a38793703140319740a38787a38793a371437173417031
private theorem box27686_16_gram116_checked : box27686_16_gram116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram115_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram116_run (by decide +kernel)

private def box27686_16_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram115_right.bind (run row27686Orientation.signs 26 0x98739853974085b995b885a487a384939873957385735471537170319740a38787a387939073974375a1a471a371437173417031))).map Grid.toRows)
private def box27686_16_gram117_run0 : Option (Grid 12) := box27686_16_gram117_run0Rows.map Grid.ofRows
private theorem box27686_16_gram117_run0_eq : (box27686_16_gram115_right.bind (run row27686Orientation.signs 26 0x98739853974085b995b885a487a384939873957385735471537170319740a38787a387939073974375a1a471a371437173417031)) = box27686_16_gram117_run0 := by decide +kernel

private theorem box27686_16_gram117_run : box27686_16_gram115_right.bind (run row27686Orientation.signs 26 0x98739853974085b995b885a487a384939873957385735471537170319740a38787a387939073974375a1a471a371437173417031) = box27686_16_gram117_run0 :=
  box27686_16_gram117_run0_eq

def box27686_16_gram117 : Tree 12 := .close 26 0x98739853974085b995b885a487a384939873957385735471537170319740a38787a387939073974375a1a471a371437173417031
private theorem box27686_16_gram117_checked : box27686_16_gram117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram115_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram117_run (by decide +kernel)

def box27686_16_gram115 : Tree 12 := .split 6 0x981080a38091a341a041a471 1 7 (-149210258988271) box27686_16_gram116 box27686_16_gram117
private theorem box27686_16_gram115_checked : box27686_16_gram115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram111_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram115_run box27686_16_gram115_left_eq box27686_16_gram115_right_eq box27686_16_gram116_checked box27686_16_gram117_checked

def box27686_16_gram111 : Tree 12 := .split 7 0x9831917397407031403143717341 1 10 (137666693116435) box27686_16_gram112 box27686_16_gram115
private theorem box27686_16_gram111_checked : box27686_16_gram111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram110_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram111_run box27686_16_gram111_left_eq box27686_16_gram111_right_eq box27686_16_gram112_checked box27686_16_gram115_checked

private def box27686_16_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram110_right.bind (run row27686Orientation.signs 3 0x417343717341))).map Grid.toRows)
private def box27686_16_gram118_run0 : Option (Grid 12) := box27686_16_gram118_run0Rows.map Grid.ofRows
private theorem box27686_16_gram118_run0_eq : (box27686_16_gram110_right.bind (run row27686Orientation.signs 3 0x417343717341)) = box27686_16_gram118_run0 := by decide +kernel

private theorem box27686_16_gram118_run : box27686_16_gram110_right.bind (run row27686Orientation.signs 3 0x417343717341) = box27686_16_gram118_run0 :=
  box27686_16_gram118_run0_eq

def box27686_16_gram118 : Tree 12 := .close 3 0x417343717341
private theorem box27686_16_gram118_checked : box27686_16_gram118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram110_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram118_run (by decide +kernel)

def box27686_16_gram110 : Tree 12 := .split 8 0x4371a94195417341437575a154a1a471 1 7 (-137666693116436) box27686_16_gram111 box27686_16_gram118
private theorem box27686_16_gram110_checked : box27686_16_gram110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram109_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram110_run box27686_16_gram110_left_eq box27686_16_gram110_right_eq box27686_16_gram111_checked box27686_16_gram118_checked

private def box27686_16_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram109_right.bind (run row27686Orientation.signs 18 0x8091a93198109173974097417031403180a3914343717341a031437575a154a1a451a351))).map Grid.toRows)
private def box27686_16_gram119_run0 : Option (Grid 12) := box27686_16_gram119_run0Rows.map Grid.ofRows
private theorem box27686_16_gram119_run0_eq : (box27686_16_gram109_right.bind (run row27686Orientation.signs 18 0x8091a93198109173974097417031403180a3914343717341a031437575a154a1a451a351)) = box27686_16_gram119_run0 := by decide +kernel

private theorem box27686_16_gram119_run : box27686_16_gram109_right.bind (run row27686Orientation.signs 18 0x8091a93198109173974097417031403180a3914343717341a031437575a154a1a451a351) = box27686_16_gram119_run0 :=
  box27686_16_gram119_run0_eq

private def box27686_16_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram119_run0 0 0 1 7 (-137666693116436) false).map Grid.toRows)
private def box27686_16_gram119_left : Option (Grid 12) := box27686_16_gram119_leftRows.map Grid.ofRows
private theorem box27686_16_gram119_left_eq : splitChild? row27686Orientation.signs box27686_16_gram119_run0 0 0 1 7 (-137666693116436) false = box27686_16_gram119_left := by decide +kernel

private def box27686_16_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram119_run0 0 0 1 7 (-137666693116436) true).map Grid.toRows)
private def box27686_16_gram119_right : Option (Grid 12) := box27686_16_gram119_rightRows.map Grid.ofRows
private theorem box27686_16_gram119_right_eq : splitChild? row27686Orientation.signs box27686_16_gram119_run0 0 0 1 7 (-137666693116436) true = box27686_16_gram119_right := by decide +kernel

private def box27686_16_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram119_left.bind (run row27686Orientation.signs 21 0x73a9a9b8ba81b198b193b398a97398739840978384718741403198709740843087a38493437173417031))).map Grid.toRows)
private def box27686_16_gram120_run0 : Option (Grid 12) := box27686_16_gram120_run0Rows.map Grid.ofRows
private theorem box27686_16_gram120_run0_eq : (box27686_16_gram119_left.bind (run row27686Orientation.signs 21 0x73a9a9b8ba81b198b193b398a97398739840978384718741403198709740843087a38493437173417031)) = box27686_16_gram120_run0 := by decide +kernel

private theorem box27686_16_gram120_run : box27686_16_gram119_left.bind (run row27686Orientation.signs 21 0x73a9a9b8ba81b198b193b398a97398739840978384718741403198709740843087a38493437173417031) = box27686_16_gram120_run0 :=
  box27686_16_gram120_run0_eq

def box27686_16_gram120 : Tree 12 := .close 21 0x73a9a9b8ba81b198b193b398a97398739840978384718741403198709740843087a38493437173417031
private theorem box27686_16_gram120_checked : box27686_16_gram120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram119_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram120_run (by decide +kernel)

private def box27686_16_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram119_right.bind (run row27686Orientation.signs 3 0x417343717341))).map Grid.toRows)
private def box27686_16_gram121_run0 : Option (Grid 12) := box27686_16_gram121_run0Rows.map Grid.ofRows
private theorem box27686_16_gram121_run0_eq : (box27686_16_gram119_right.bind (run row27686Orientation.signs 3 0x417343717341)) = box27686_16_gram121_run0 := by decide +kernel

private theorem box27686_16_gram121_run : box27686_16_gram119_right.bind (run row27686Orientation.signs 3 0x417343717341) = box27686_16_gram121_run0 :=
  box27686_16_gram121_run0_eq

def box27686_16_gram121 : Tree 12 := .close 3 0x417343717341
private theorem box27686_16_gram121_checked : box27686_16_gram121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram119_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram121_run (by decide +kernel)

def box27686_16_gram119 : Tree 12 := .split 18 0x8091a93198109173974097417031403180a3914343717341a031437575a154a1a451a351 1 7 (-137666693116436) box27686_16_gram120 box27686_16_gram121
private theorem box27686_16_gram119_checked : box27686_16_gram119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram109_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram119_run box27686_16_gram119_left_eq box27686_16_gram119_right_eq box27686_16_gram120_checked box27686_16_gram121_checked

def box27686_16_gram109 : Tree 12 := .split 0 0x0 1 10 (160753824860104) box27686_16_gram110 box27686_16_gram119
private theorem box27686_16_gram109_checked : box27686_16_gram109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram99_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram109_run box27686_16_gram109_left_eq box27686_16_gram109_right_eq box27686_16_gram110_checked box27686_16_gram119_checked

def box27686_16_gram99 : Tree 12 := .split 2 0x75a3a073 1 7 (-160753824860105) box27686_16_gram100 box27686_16_gram109
theorem box27686_16_gram99_checked : box27686_16_gram99.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram98_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram99_run box27686_16_gram99_left_eq box27686_16_gram99_right_eq box27686_16_gram100_checked box27686_16_gram109_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
