module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram90_left.bind (run row27686Orientation.signs 2 0x75a3a073))).map Grid.toRows)
private def box27686_15_gram91_run0 : Option (Grid 12) := box27686_15_gram91_run0Rows.map Grid.ofRows
private theorem box27686_15_gram91_run0_eq : (box27686_15_gram90_left.bind (run row27686Orientation.signs 2 0x75a3a073)) = box27686_15_gram91_run0 := by decide +kernel

private theorem box27686_15_gram91_run : box27686_15_gram90_left.bind (run row27686Orientation.signs 2 0x75a3a073) = box27686_15_gram91_run0 :=
  box27686_15_gram91_run0_eq

private def box27686_15_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram91_run0 0 0 1 7 (-160479671668762) false).map Grid.toRows)
private def box27686_15_gram91_left : Option (Grid 12) := box27686_15_gram91_leftRows.map Grid.ofRows
private theorem box27686_15_gram91_left_eq : splitChild? row27686Orientation.signs box27686_15_gram91_run0 0 0 1 7 (-160479671668762) false = box27686_15_gram91_left := by decide +kernel

private def box27686_15_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram91_run0 0 0 1 7 (-160479671668762) true).map Grid.toRows)
private def box27686_15_gram91_right : Option (Grid 12) := box27686_15_gram91_rightRows.map Grid.ofRows
private theorem box27686_15_gram91_right_eq : splitChild? row27686Orientation.signs box27686_15_gram91_run0 0 0 1 7 (-160479671668762) true = box27686_15_gram91_right := by decide +kernel

private def box27686_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram91_left.bind (run row27686Orientation.signs 8 0x4391a970a9749174a0419740a4717041))).map Grid.toRows)
private def box27686_15_gram92_run0 : Option (Grid 12) := box27686_15_gram92_run0Rows.map Grid.ofRows
private theorem box27686_15_gram92_run0_eq : (box27686_15_gram91_left.bind (run row27686Orientation.signs 8 0x4391a970a9749174a0419740a4717041)) = box27686_15_gram92_run0 := by decide +kernel

private theorem box27686_15_gram92_run : box27686_15_gram91_left.bind (run row27686Orientation.signs 8 0x4391a970a9749174a0419740a4717041) = box27686_15_gram92_run0 :=
  box27686_15_gram92_run0_eq

private def box27686_15_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram92_run0 0 0 1 10 (160479671668762) false).map Grid.toRows)
private def box27686_15_gram92_left : Option (Grid 12) := box27686_15_gram92_leftRows.map Grid.ofRows
private theorem box27686_15_gram92_left_eq : splitChild? row27686Orientation.signs box27686_15_gram92_run0 0 0 1 10 (160479671668762) false = box27686_15_gram92_left := by decide +kernel

private def box27686_15_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram92_run0 0 0 1 10 (160479671668762) true).map Grid.toRows)
private def box27686_15_gram92_right : Option (Grid 12) := box27686_15_gram92_rightRows.map Grid.ofRows
private theorem box27686_15_gram92_right_eq : splitChild? row27686Orientation.signs box27686_15_gram92_run0 0 0 1 10 (160479671668762) true = box27686_15_gram92_right := by decide +kernel

private theorem box27686_15_gram93_run : box27686_15_gram92_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram92_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram92_left

private def box27686_15_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram92_left 0 0 3 7 (-56193265633395) false).map Grid.toRows)
private def box27686_15_gram93_left : Option (Grid 12) := box27686_15_gram93_leftRows.map Grid.ofRows
private theorem box27686_15_gram93_left_eq : splitChild? row27686Orientation.signs box27686_15_gram92_left 0 0 3 7 (-56193265633395) false = box27686_15_gram93_left := by decide +kernel

private def box27686_15_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram92_left 0 0 3 7 (-56193265633395) true).map Grid.toRows)
private def box27686_15_gram93_right : Option (Grid 12) := box27686_15_gram93_rightRows.map Grid.ofRows
private theorem box27686_15_gram93_right_eq : splitChild? row27686Orientation.signs box27686_15_gram92_left 0 0 3 7 (-56193265633395) true = box27686_15_gram93_right := by decide +kernel

private def box27686_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram93_left.bind (run row27686Orientation.signs 32 0x73a88793734198709740713087a380a39073407380917341a0417031a470a37071309173a0737341a04170314031a470713043717341a0414391974071309173a073a47170317130))).map Grid.toRows)
private def box27686_15_gram94_run0 : Option (Grid 12) := box27686_15_gram94_run0Rows.map Grid.ofRows
private theorem box27686_15_gram94_run0_eq : (box27686_15_gram93_left.bind (run row27686Orientation.signs 32 0x73a88793734198709740713087a380a39073407380917341a0417031a470a37071309173a0737341a04170314031a470713043717341a0414391974071309173a073a47170317130)) = box27686_15_gram94_run0 := by decide +kernel

private def box27686_15_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram94_run0.bind (run row27686Orientation.signs 4 0x73a8879373419870))).map Grid.toRows)
private def box27686_15_gram94_run32 : Option (Grid 12) := box27686_15_gram94_run32Rows.map Grid.ofRows
private theorem box27686_15_gram94_run32_eq : (box27686_15_gram94_run0.bind (run row27686Orientation.signs 4 0x73a8879373419870)) = box27686_15_gram94_run32 := by decide +kernel

private theorem box27686_15_gram94_run : box27686_15_gram93_left.bind (run row27686Orientation.signs 36 0x73a88793734198709740713087a380a39073407380917341a0417031a470a37071309173a0737341a04170314031a470713043717341a0414391974071309173a073a47170317130) = box27686_15_gram94_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x73a88793734198709740713087a380a39073407380917341a0417031a470a37071309173a0737341a04170314031a470713043717341a0414391974071309173a073a47170317130 box27686_15_gram94_run0_eq (box27686_15_gram94_run32_eq)

def box27686_15_gram94 : Tree 12 := .close 36 0x73a88793734198709740713087a380a39073407380917341a0417031a470a37071309173a0737341a04170314031a470713043717341a0414391974071309173a073a47170317130
private theorem box27686_15_gram94_checked : box27686_15_gram94.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram93_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram94_run (by decide +kernel)

private def box27686_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram93_right.bind (run row27686Orientation.signs 14 0x974071308091a4717031403191739073437197407130703143707130))).map Grid.toRows)
private def box27686_15_gram95_run0 : Option (Grid 12) := box27686_15_gram95_run0Rows.map Grid.ofRows
private theorem box27686_15_gram95_run0_eq : (box27686_15_gram93_right.bind (run row27686Orientation.signs 14 0x974071308091a4717031403191739073437197407130703143707130)) = box27686_15_gram95_run0 := by decide +kernel

private theorem box27686_15_gram95_run : box27686_15_gram93_right.bind (run row27686Orientation.signs 14 0x974071308091a4717031403191739073437197407130703143707130) = box27686_15_gram95_run0 :=
  box27686_15_gram95_run0_eq

private def box27686_15_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram95_run0 0 0 1 10 (137347822306155) false).map Grid.toRows)
private def box27686_15_gram95_left : Option (Grid 12) := box27686_15_gram95_leftRows.map Grid.ofRows
private theorem box27686_15_gram95_left_eq : splitChild? row27686Orientation.signs box27686_15_gram95_run0 0 0 1 10 (137347822306155) false = box27686_15_gram95_left := by decide +kernel

private def box27686_15_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram95_run0 0 0 1 10 (137347822306155) true).map Grid.toRows)
private def box27686_15_gram95_right : Option (Grid 12) := box27686_15_gram95_rightRows.map Grid.ofRows
private theorem box27686_15_gram95_right_eq : splitChild? row27686Orientation.signs box27686_15_gram95_run0 0 0 1 10 (137347822306155) true = box27686_15_gram95_right := by decide +kernel

private def box27686_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram95_left.bind (run row27686Orientation.signs 20 0x73a88793a341987073a887a387939073807343719870713073a88793987087a380a3a341a041a471))).map Grid.toRows)
private def box27686_15_gram96_run0 : Option (Grid 12) := box27686_15_gram96_run0Rows.map Grid.ofRows
private theorem box27686_15_gram96_run0_eq : (box27686_15_gram95_left.bind (run row27686Orientation.signs 20 0x73a88793a341987073a887a387939073807343719870713073a88793987087a380a3a341a041a471)) = box27686_15_gram96_run0 := by decide +kernel

private theorem box27686_15_gram96_run : box27686_15_gram95_left.bind (run row27686Orientation.signs 20 0x73a88793a341987073a887a387939073807343719870713073a88793987087a380a3a341a041a471) = box27686_15_gram96_run0 :=
  box27686_15_gram96_run0_eq

def box27686_15_gram96 : Tree 12 := .close 20 0x73a88793a341987073a887a387939073807343719870713073a88793987087a380a3a341a041a471
private theorem box27686_15_gram96_checked : box27686_15_gram96.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram95_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram96_run (by decide +kernel)

private def box27686_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram95_right.bind (run row27686Orientation.signs 25 0x73a88793974073a8879370319740713073a8879370319740713073a8879390737031713073a88793987087a380a3a341a041))).map Grid.toRows)
private def box27686_15_gram97_run0 : Option (Grid 12) := box27686_15_gram97_run0Rows.map Grid.ofRows
private theorem box27686_15_gram97_run0_eq : (box27686_15_gram95_right.bind (run row27686Orientation.signs 25 0x73a88793974073a8879370319740713073a8879370319740713073a8879390737031713073a88793987087a380a3a341a041)) = box27686_15_gram97_run0 := by decide +kernel

private theorem box27686_15_gram97_run : box27686_15_gram95_right.bind (run row27686Orientation.signs 25 0x73a88793974073a8879370319740713073a8879370319740713073a8879390737031713073a88793987087a380a3a341a041) = box27686_15_gram97_run0 :=
  box27686_15_gram97_run0_eq

def box27686_15_gram97 : Tree 12 := .close 25 0x73a88793974073a8879370319740713073a8879370319740713073a8879390737031713073a88793987087a380a3a341a041
private theorem box27686_15_gram97_checked : box27686_15_gram97.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram95_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram97_run (by decide +kernel)

def box27686_15_gram95 : Tree 12 := .split 14 0x974071308091a4717031403191739073437197407130703143707130 1 10 (137347822306155) box27686_15_gram96 box27686_15_gram97
private theorem box27686_15_gram95_checked : box27686_15_gram95.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram93_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram95_run box27686_15_gram95_left_eq box27686_15_gram95_right_eq box27686_15_gram96_checked box27686_15_gram97_checked

def box27686_15_gram93 : Tree 12 := .split 0 0x0 3 7 (-56193265633395) box27686_15_gram94 box27686_15_gram95
private theorem box27686_15_gram93_checked : box27686_15_gram93.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram92_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram93_run box27686_15_gram93_left_eq box27686_15_gram93_right_eq box27686_15_gram94_checked box27686_15_gram95_checked

private def box27686_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram92_right.bind (run row27686Orientation.signs 7 0xa470437575a354a1a451a351a041))).map Grid.toRows)
private def box27686_15_gram98_run0 : Option (Grid 12) := box27686_15_gram98_run0Rows.map Grid.ofRows
private theorem box27686_15_gram98_run0_eq : (box27686_15_gram92_right.bind (run row27686Orientation.signs 7 0xa470437575a354a1a451a351a041)) = box27686_15_gram98_run0 := by decide +kernel

private theorem box27686_15_gram98_run : box27686_15_gram92_right.bind (run row27686Orientation.signs 7 0xa470437575a354a1a451a351a041) = box27686_15_gram98_run0 :=
  box27686_15_gram98_run0_eq

private def box27686_15_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram98_run0 0 0 3 7 (-56193265633395) false).map Grid.toRows)
private def box27686_15_gram98_left : Option (Grid 12) := box27686_15_gram98_leftRows.map Grid.ofRows
private theorem box27686_15_gram98_left_eq : splitChild? row27686Orientation.signs box27686_15_gram98_run0 0 0 3 7 (-56193265633395) false = box27686_15_gram98_left := by decide +kernel

private def box27686_15_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram98_run0 0 0 3 7 (-56193265633395) true).map Grid.toRows)
private def box27686_15_gram98_right : Option (Grid 12) := box27686_15_gram98_rightRows.map Grid.ofRows
private theorem box27686_15_gram98_right_eq : splitChild? row27686Orientation.signs box27686_15_gram98_run0 0 0 3 7 (-56193265633395) true = box27686_15_gram98_right := by decide +kernel

private def box27686_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram98_left.bind (run row27686Orientation.signs 30 0x807487a380a387938493807340734371a04170314031a370713073a884a78793a47343717341a0419870a4709740713087a380a3a073734170317130))).map Grid.toRows)
private def box27686_15_gram99_run0 : Option (Grid 12) := box27686_15_gram99_run0Rows.map Grid.ofRows
private theorem box27686_15_gram99_run0_eq : (box27686_15_gram98_left.bind (run row27686Orientation.signs 30 0x807487a380a387938493807340734371a04170314031a370713073a884a78793a47343717341a0419870a4709740713087a380a3a073734170317130)) = box27686_15_gram99_run0 := by decide +kernel

private theorem box27686_15_gram99_run : box27686_15_gram98_left.bind (run row27686Orientation.signs 30 0x807487a380a387938493807340734371a04170314031a370713073a884a78793a47343717341a0419870a4709740713087a380a3a073734170317130) = box27686_15_gram99_run0 :=
  box27686_15_gram99_run0_eq

def box27686_15_gram99 : Tree 12 := .close 30 0x807487a380a387938493807340734371a04170314031a370713073a884a78793a47343717341a0419870a4709740713087a380a3a073734170317130
private theorem box27686_15_gram99_checked : box27686_15_gram99.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram98_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram99_run (by decide +kernel)

private def box27686_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram98_right.bind (run row27686Orientation.signs 26 0x73a9a9b8ba81b198b193a97398739173974091407130b3989873403198709740437587a375a380a3907354717541a04170317130))).map Grid.toRows)
private def box27686_15_gram100_run0 : Option (Grid 12) := box27686_15_gram100_run0Rows.map Grid.ofRows
private theorem box27686_15_gram100_run0_eq : (box27686_15_gram98_right.bind (run row27686Orientation.signs 26 0x73a9a9b8ba81b198b193a97398739173974091407130b3989873403198709740437587a375a380a3907354717541a04170317130)) = box27686_15_gram100_run0 := by decide +kernel

private theorem box27686_15_gram100_run : box27686_15_gram98_right.bind (run row27686Orientation.signs 26 0x73a9a9b8ba81b198b193a97398739173974091407130b3989873403198709740437587a375a380a3907354717541a04170317130) = box27686_15_gram100_run0 :=
  box27686_15_gram100_run0_eq

def box27686_15_gram100 : Tree 12 := .close 26 0x73a9a9b8ba81b198b193a97398739173974091407130b3989873403198709740437587a375a380a3907354717541a04170317130
private theorem box27686_15_gram100_checked : box27686_15_gram100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram98_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram100_run (by decide +kernel)

def box27686_15_gram98 : Tree 12 := .split 7 0xa470437575a354a1a451a351a041 3 7 (-56193265633395) box27686_15_gram99 box27686_15_gram100
private theorem box27686_15_gram98_checked : box27686_15_gram98.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram92_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram98_run box27686_15_gram98_left_eq box27686_15_gram98_right_eq box27686_15_gram99_checked box27686_15_gram100_checked

def box27686_15_gram92 : Tree 12 := .split 8 0x4391a970a9749174a0419740a4717041 1 10 (160479671668762) box27686_15_gram93 box27686_15_gram98
private theorem box27686_15_gram92_checked : box27686_15_gram92.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram91_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram92_run box27686_15_gram92_left_eq box27686_15_gram92_right_eq box27686_15_gram93_checked box27686_15_gram98_checked

private theorem box27686_15_gram101_run : box27686_15_gram91_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram91_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram91_right

private def box27686_15_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram91_right 0 0 1 10 (160479671668762) false).map Grid.toRows)
private def box27686_15_gram101_left : Option (Grid 12) := box27686_15_gram101_leftRows.map Grid.ofRows
private theorem box27686_15_gram101_left_eq : splitChild? row27686Orientation.signs box27686_15_gram91_right 0 0 1 10 (160479671668762) false = box27686_15_gram101_left := by decide +kernel

private def box27686_15_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram91_right 0 0 1 10 (160479671668762) true).map Grid.toRows)
private def box27686_15_gram101_right : Option (Grid 12) := box27686_15_gram101_rightRows.map Grid.ofRows
private theorem box27686_15_gram101_right_eq : splitChild? row27686Orientation.signs box27686_15_gram91_right 0 0 1 10 (160479671668762) true = box27686_15_gram101_right := by decide +kernel

private def box27686_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram101_left.bind (run row27686Orientation.signs 7 0x9741a9419541437575a154a1a471))).map Grid.toRows)
private def box27686_15_gram102_run0 : Option (Grid 12) := box27686_15_gram102_run0Rows.map Grid.ofRows
private theorem box27686_15_gram102_run0_eq : (box27686_15_gram101_left.bind (run row27686Orientation.signs 7 0x9741a9419541437575a154a1a471)) = box27686_15_gram102_run0 := by decide +kernel

private theorem box27686_15_gram102_run : box27686_15_gram101_left.bind (run row27686Orientation.signs 7 0x9741a9419541437575a154a1a471) = box27686_15_gram102_run0 :=
  box27686_15_gram102_run0_eq

private def box27686_15_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram102_run0 0 0 1 7 (-137347822306155) false).map Grid.toRows)
private def box27686_15_gram102_left : Option (Grid 12) := box27686_15_gram102_leftRows.map Grid.ofRows
private theorem box27686_15_gram102_left_eq : splitChild? row27686Orientation.signs box27686_15_gram102_run0 0 0 1 7 (-137347822306155) false = box27686_15_gram102_left := by decide +kernel

private def box27686_15_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram102_run0 0 0 1 7 (-137347822306155) true).map Grid.toRows)
private def box27686_15_gram102_right : Option (Grid 12) := box27686_15_gram102_rightRows.map Grid.ofRows
private theorem box27686_15_gram102_right_eq : splitChild? row27686Orientation.signs box27686_15_gram102_run0 0 0 1 7 (-137347822306155) true = box27686_15_gram102_right := by decide +kernel

private def box27686_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram102_left.bind (run row27686Orientation.signs 12 0x879398319140917397409073703140319740437173417031))).map Grid.toRows)
private def box27686_15_gram103_run0 : Option (Grid 12) := box27686_15_gram103_run0Rows.map Grid.ofRows
private theorem box27686_15_gram103_run0_eq : (box27686_15_gram102_left.bind (run row27686Orientation.signs 12 0x879398319140917397409073703140319740437173417031)) = box27686_15_gram103_run0 := by decide +kernel

private theorem box27686_15_gram103_run : box27686_15_gram102_left.bind (run row27686Orientation.signs 12 0x879398319140917397409073703140319740437173417031) = box27686_15_gram103_run0 :=
  box27686_15_gram103_run0_eq

private def box27686_15_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram103_run0 0 0 1 10 (137347822306155) false).map Grid.toRows)
private def box27686_15_gram103_left : Option (Grid 12) := box27686_15_gram103_leftRows.map Grid.ofRows
private theorem box27686_15_gram103_left_eq : splitChild? row27686Orientation.signs box27686_15_gram103_run0 0 0 1 10 (137347822306155) false = box27686_15_gram103_left := by decide +kernel

private def box27686_15_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram103_run0 0 0 1 10 (137347822306155) true).map Grid.toRows)
private def box27686_15_gram103_right : Option (Grid 12) := box27686_15_gram103_rightRows.map Grid.ofRows
private theorem box27686_15_gram103_right_eq : splitChild? row27686Orientation.signs box27686_15_gram103_run0 0 0 1 10 (137347822306155) true = box27686_15_gram103_right := by decide +kernel

private def box27686_15_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram103_left.bind (run row27686Orientation.signs 13 0x73a88793a341a490a94073a8a983a051a341a041504154a1a471))).map Grid.toRows)
private def box27686_15_gram104_run0 : Option (Grid 12) := box27686_15_gram104_run0Rows.map Grid.ofRows
private theorem box27686_15_gram104_run0_eq : (box27686_15_gram103_left.bind (run row27686Orientation.signs 13 0x73a88793a341a490a94073a8a983a051a341a041504154a1a471)) = box27686_15_gram104_run0 := by decide +kernel

private theorem box27686_15_gram104_run : box27686_15_gram103_left.bind (run row27686Orientation.signs 13 0x73a88793a341a490a94073a8a983a051a341a041504154a1a471) = box27686_15_gram104_run0 :=
  box27686_15_gram104_run0_eq

def box27686_15_gram104 : Tree 12 := .close 13 0x73a88793a341a490a94073a8a983a051a341a041504154a1a471
private theorem box27686_15_gram104_checked : box27686_15_gram104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram103_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram104_run (by decide +kernel)

private def box27686_15_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram103_right.bind (run row27686Orientation.signs 8 0x9840847187a380a38493a341a041a471))).map Grid.toRows)
private def box27686_15_gram105_run0 : Option (Grid 12) := box27686_15_gram105_run0Rows.map Grid.ofRows
private theorem box27686_15_gram105_run0_eq : (box27686_15_gram103_right.bind (run row27686Orientation.signs 8 0x9840847187a380a38493a341a041a471)) = box27686_15_gram105_run0 := by decide +kernel

private theorem box27686_15_gram105_run : box27686_15_gram103_right.bind (run row27686Orientation.signs 8 0x9840847187a380a38493a341a041a471) = box27686_15_gram105_run0 :=
  box27686_15_gram105_run0_eq

private def box27686_15_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram105_run0 0 0 1 7 (-148913746987459) false).map Grid.toRows)
private def box27686_15_gram105_left : Option (Grid 12) := box27686_15_gram105_leftRows.map Grid.ofRows
private theorem box27686_15_gram105_left_eq : splitChild? row27686Orientation.signs box27686_15_gram105_run0 0 0 1 7 (-148913746987459) false = box27686_15_gram105_left := by decide +kernel

private def box27686_15_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram105_run0 0 0 1 7 (-148913746987459) true).map Grid.toRows)
private def box27686_15_gram105_right : Option (Grid 12) := box27686_15_gram105_rightRows.map Grid.ofRows
private theorem box27686_15_gram105_right_eq : splitChild? row27686Orientation.signs box27686_15_gram105_run0 0 0 1 7 (-148913746987459) true = box27686_15_gram105_right := by decide +kernel

private def box27686_15_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram105_left.bind (run row27686Orientation.signs 32 0x95b696a5a695a685a675a9837583a973b573857385b995b8b7a873a8b398a38785a487a387938493a983b78398739573857354719840974084a7a38787a3879375a1a471a3714371754173417031))).map Grid.toRows)
private def box27686_15_gram106_run0 : Option (Grid 12) := box27686_15_gram106_run0Rows.map Grid.ofRows
private theorem box27686_15_gram106_run0_eq : (box27686_15_gram105_left.bind (run row27686Orientation.signs 32 0x95b696a5a695a685a675a9837583a973b573857385b995b8b7a873a8b398a38785a487a387938493a983b78398739573857354719840974084a7a38787a3879375a1a471a3714371754173417031)) = box27686_15_gram106_run0 := by decide +kernel

private def box27686_15_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram106_run0.bind (run row27686Orientation.signs 7 0x95b696a5a695a685a675a9837583))).map Grid.toRows)
private def box27686_15_gram106_run32 : Option (Grid 12) := box27686_15_gram106_run32Rows.map Grid.ofRows
private theorem box27686_15_gram106_run32_eq : (box27686_15_gram106_run0.bind (run row27686Orientation.signs 7 0x95b696a5a695a685a675a9837583)) = box27686_15_gram106_run32 := by decide +kernel

private theorem box27686_15_gram106_run : box27686_15_gram105_left.bind (run row27686Orientation.signs 39 0x95b696a5a695a685a675a9837583a973b573857385b995b8b7a873a8b398a38785a487a387938493a983b78398739573857354719840974084a7a38787a3879375a1a471a3714371754173417031) = box27686_15_gram106_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x95b696a5a695a685a675a9837583a973b573857385b995b8b7a873a8b398a38785a487a387938493a983b78398739573857354719840974084a7a38787a3879375a1a471a3714371754173417031 box27686_15_gram106_run0_eq (box27686_15_gram106_run32_eq)

def box27686_15_gram106 : Tree 12 := .close 39 0x95b696a5a695a685a675a9837583a973b573857385b995b8b7a873a8b398a38785a487a387938493a983b78398739573857354719840974084a7a38787a3879375a1a471a3714371754173417031
private theorem box27686_15_gram106_checked : box27686_15_gram106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram105_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram106_run (by decide +kernel)

private def box27686_15_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram105_right.bind (run row27686Orientation.signs 12 0x71a8817487a384939873a38787a387939743a37143717341))).map Grid.toRows)
private def box27686_15_gram107_run0 : Option (Grid 12) := box27686_15_gram107_run0Rows.map Grid.ofRows
private theorem box27686_15_gram107_run0_eq : (box27686_15_gram105_right.bind (run row27686Orientation.signs 12 0x71a8817487a384939873a38787a387939743a37143717341)) = box27686_15_gram107_run0 := by decide +kernel

private theorem box27686_15_gram107_run : box27686_15_gram105_right.bind (run row27686Orientation.signs 12 0x71a8817487a384939873a38787a387939743a37143717341) = box27686_15_gram107_run0 :=
  box27686_15_gram107_run0_eq

def box27686_15_gram107 : Tree 12 := .close 12 0x71a8817487a384939873a38787a387939743a37143717341
private theorem box27686_15_gram107_checked : box27686_15_gram107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram105_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram107_run (by decide +kernel)

def box27686_15_gram105 : Tree 12 := .split 8 0x9840847187a380a38493a341a041a471 1 7 (-148913746987459) box27686_15_gram106 box27686_15_gram107
private theorem box27686_15_gram105_checked : box27686_15_gram105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram103_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram105_run box27686_15_gram105_left_eq box27686_15_gram105_right_eq box27686_15_gram106_checked box27686_15_gram107_checked

def box27686_15_gram103 : Tree 12 := .split 12 0x879398319140917397409073703140319740437173417031 1 10 (137347822306155) box27686_15_gram104 box27686_15_gram105
private theorem box27686_15_gram103_checked : box27686_15_gram103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram102_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram103_run box27686_15_gram103_left_eq box27686_15_gram103_right_eq box27686_15_gram104_checked box27686_15_gram105_checked

private def box27686_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram102_right.bind (run row27686Orientation.signs 3 0x417343717341))).map Grid.toRows)
private def box27686_15_gram108_run0 : Option (Grid 12) := box27686_15_gram108_run0Rows.map Grid.ofRows
private theorem box27686_15_gram108_run0_eq : (box27686_15_gram102_right.bind (run row27686Orientation.signs 3 0x417343717341)) = box27686_15_gram108_run0 := by decide +kernel

private theorem box27686_15_gram108_run : box27686_15_gram102_right.bind (run row27686Orientation.signs 3 0x417343717341) = box27686_15_gram108_run0 :=
  box27686_15_gram108_run0_eq

def box27686_15_gram108 : Tree 12 := .close 3 0x417343717341
private theorem box27686_15_gram108_checked : box27686_15_gram108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram102_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram108_run (by decide +kernel)

def box27686_15_gram102 : Tree 12 := .split 7 0x9741a9419541437575a154a1a471 1 7 (-137347822306155) box27686_15_gram103 box27686_15_gram108
private theorem box27686_15_gram102_checked : box27686_15_gram102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram101_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram102_run box27686_15_gram102_left_eq box27686_15_gram102_right_eq box27686_15_gram103_checked box27686_15_gram108_checked

private def box27686_15_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram101_right.bind (run row27686Orientation.signs 19 0x80919173987097409741a9317031403187a380a3914343717341a031437575a154a1a451a351))).map Grid.toRows)
private def box27686_15_gram109_run0 : Option (Grid 12) := box27686_15_gram109_run0Rows.map Grid.ofRows
private theorem box27686_15_gram109_run0_eq : (box27686_15_gram101_right.bind (run row27686Orientation.signs 19 0x80919173987097409741a9317031403187a380a3914343717341a031437575a154a1a451a351)) = box27686_15_gram109_run0 := by decide +kernel

private theorem box27686_15_gram109_run : box27686_15_gram101_right.bind (run row27686Orientation.signs 19 0x80919173987097409741a9317031403187a380a3914343717341a031437575a154a1a451a351) = box27686_15_gram109_run0 :=
  box27686_15_gram109_run0_eq

private def box27686_15_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram109_run0 0 0 1 7 (-137347822306155) false).map Grid.toRows)
private def box27686_15_gram109_left : Option (Grid 12) := box27686_15_gram109_leftRows.map Grid.ofRows
private theorem box27686_15_gram109_left_eq : splitChild? row27686Orientation.signs box27686_15_gram109_run0 0 0 1 7 (-137347822306155) false = box27686_15_gram109_left := by decide +kernel

private def box27686_15_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram109_run0 0 0 1 7 (-137347822306155) true).map Grid.toRows)
private def box27686_15_gram109_right : Option (Grid 12) := box27686_15_gram109_rightRows.map Grid.ofRows
private theorem box27686_15_gram109_right_eq : splitChild? row27686Orientation.signs box27686_15_gram109_run0 0 0 1 7 (-137347822306155) true = box27686_15_gram109_right := by decide +kernel

private def box27686_15_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram109_left.bind (run row27686Orientation.signs 22 0x73a9a9b8ba81b198b193b398a973987398409783847187414031a97098709740843087a38493437173417031))).map Grid.toRows)
private def box27686_15_gram110_run0 : Option (Grid 12) := box27686_15_gram110_run0Rows.map Grid.ofRows
private theorem box27686_15_gram110_run0_eq : (box27686_15_gram109_left.bind (run row27686Orientation.signs 22 0x73a9a9b8ba81b198b193b398a973987398409783847187414031a97098709740843087a38493437173417031)) = box27686_15_gram110_run0 := by decide +kernel

private theorem box27686_15_gram110_run : box27686_15_gram109_left.bind (run row27686Orientation.signs 22 0x73a9a9b8ba81b198b193b398a973987398409783847187414031a97098709740843087a38493437173417031) = box27686_15_gram110_run0 :=
  box27686_15_gram110_run0_eq

def box27686_15_gram110 : Tree 12 := .close 22 0x73a9a9b8ba81b198b193b398a973987398409783847187414031a97098709740843087a38493437173417031
private theorem box27686_15_gram110_checked : box27686_15_gram110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram109_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram110_run (by decide +kernel)

private def box27686_15_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram109_right.bind (run row27686Orientation.signs 3 0x417343717341))).map Grid.toRows)
private def box27686_15_gram111_run0 : Option (Grid 12) := box27686_15_gram111_run0Rows.map Grid.ofRows
private theorem box27686_15_gram111_run0_eq : (box27686_15_gram109_right.bind (run row27686Orientation.signs 3 0x417343717341)) = box27686_15_gram111_run0 := by decide +kernel

private theorem box27686_15_gram111_run : box27686_15_gram109_right.bind (run row27686Orientation.signs 3 0x417343717341) = box27686_15_gram111_run0 :=
  box27686_15_gram111_run0_eq

def box27686_15_gram111 : Tree 12 := .close 3 0x417343717341
private theorem box27686_15_gram111_checked : box27686_15_gram111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram109_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram111_run (by decide +kernel)

def box27686_15_gram109 : Tree 12 := .split 19 0x80919173987097409741a9317031403187a380a3914343717341a031437575a154a1a451a351 1 7 (-137347822306155) box27686_15_gram110 box27686_15_gram111
private theorem box27686_15_gram109_checked : box27686_15_gram109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram101_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram109_run box27686_15_gram109_left_eq box27686_15_gram109_right_eq box27686_15_gram110_checked box27686_15_gram111_checked

def box27686_15_gram101 : Tree 12 := .split 0 0x0 1 10 (160479671668762) box27686_15_gram102 box27686_15_gram109
private theorem box27686_15_gram101_checked : box27686_15_gram101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram91_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram101_run box27686_15_gram101_left_eq box27686_15_gram101_right_eq box27686_15_gram102_checked box27686_15_gram109_checked

def box27686_15_gram91 : Tree 12 := .split 2 0x75a3a073 1 7 (-160479671668762) box27686_15_gram92 box27686_15_gram101
theorem box27686_15_gram91_checked : box27686_15_gram91.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram90_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram91_run box27686_15_gram91_left_eq box27686_15_gram91_right_eq box27686_15_gram92_checked box27686_15_gram101_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
