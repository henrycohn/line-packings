module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.Bounds

/-! # Gram checks for row 36647 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_3_gram257_run : box36647_3_gram1_right.bind (run row36647Orientation.signs 0 0x0) = box36647_3_gram1_right :=
  run_from_zero row36647Orientation.signs 0 box36647_3_gram1_right

private def box36647_3_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram1_right 0 0 5 6 (93026894887998) false).map Grid.toRows)
private def box36647_3_gram257_left : Option (Grid 11) := box36647_3_gram257_leftRows.map Grid.ofRows
private theorem box36647_3_gram257_left_eq : splitChild? row36647Orientation.signs box36647_3_gram1_right 0 0 5 6 (93026894887998) false = box36647_3_gram257_left := by decide +kernel

private def box36647_3_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram1_right 0 0 5 6 (93026894887998) true).map Grid.toRows)
private def box36647_3_gram257_right : Option (Grid 11) := box36647_3_gram257_rightRows.map Grid.ofRows
private theorem box36647_3_gram257_right_eq : splitChild? row36647Orientation.signs box36647_3_gram1_right 0 0 5 6 (93026894887998) true = box36647_3_gram257_right := by decide +kernel

private def box36647_3_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram257_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
private def box36647_3_gram258_run0 : Option (Grid 11) := box36647_3_gram258_run0Rows.map Grid.ofRows
private theorem box36647_3_gram258_run0_eq : (box36647_3_gram257_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_3_gram258_run0 := by decide +kernel

private theorem box36647_3_gram258_run : box36647_3_gram257_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_3_gram258_run0 :=
  box36647_3_gram258_run0_eq

private def box36647_3_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram258_run0 0 0 4 6 (-41571745234832) false).map Grid.toRows)
private def box36647_3_gram258_left : Option (Grid 11) := box36647_3_gram258_leftRows.map Grid.ofRows
private theorem box36647_3_gram258_left_eq : splitChild? row36647Orientation.signs box36647_3_gram258_run0 0 0 4 6 (-41571745234832) false = box36647_3_gram258_left := by decide +kernel

private def box36647_3_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram258_run0 0 0 4 6 (-41571745234832) true).map Grid.toRows)
private def box36647_3_gram258_right : Option (Grid 11) := box36647_3_gram258_rightRows.map Grid.ofRows
private theorem box36647_3_gram258_right_eq : splitChild? row36647Orientation.signs box36647_3_gram258_run0 0 0 4 6 (-41571745234832) true = box36647_3_gram258_right := by decide +kernel

private def box36647_3_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram258_left.bind (run row36647Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box36647_3_gram259_run0 : Option (Grid 11) := box36647_3_gram259_run0Rows.map Grid.ofRows
private theorem box36647_3_gram259_run0_eq : (box36647_3_gram258_left.bind (run row36647Orientation.signs 1 0x42a6)) = box36647_3_gram259_run0 := by decide +kernel

private theorem box36647_3_gram259_run : box36647_3_gram258_left.bind (run row36647Orientation.signs 1 0x42a6) = box36647_3_gram259_run0 :=
  box36647_3_gram259_run0_eq

private def box36647_3_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram259_run0 0 0 4 5 (41571745234831) false).map Grid.toRows)
private def box36647_3_gram259_left : Option (Grid 11) := box36647_3_gram259_leftRows.map Grid.ofRows
private theorem box36647_3_gram259_left_eq : splitChild? row36647Orientation.signs box36647_3_gram259_run0 0 0 4 5 (41571745234831) false = box36647_3_gram259_left := by decide +kernel

private def box36647_3_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram259_run0 0 0 4 5 (41571745234831) true).map Grid.toRows)
private def box36647_3_gram259_right : Option (Grid 11) := box36647_3_gram259_rightRows.map Grid.ofRows
private theorem box36647_3_gram259_right_eq : splitChild? row36647Orientation.signs box36647_3_gram259_run0 0 0 4 5 (41571745234831) true = box36647_3_gram259_right := by decide +kernel

private def box36647_3_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram259_left.bind (run row36647Orientation.signs 4 0x21a6619491549564))).map Grid.toRows)
private def box36647_3_gram260_run0 : Option (Grid 11) := box36647_3_gram260_run0Rows.map Grid.ofRows
private theorem box36647_3_gram260_run0_eq : (box36647_3_gram259_left.bind (run row36647Orientation.signs 4 0x21a6619491549564)) = box36647_3_gram260_run0 := by decide +kernel

private theorem box36647_3_gram260_run : box36647_3_gram259_left.bind (run row36647Orientation.signs 4 0x21a6619491549564) = box36647_3_gram260_run0 :=
  box36647_3_gram260_run0_eq

private def box36647_3_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram260_run0 0 0 5 6 (41571745234831) false).map Grid.toRows)
private def box36647_3_gram260_left : Option (Grid 11) := box36647_3_gram260_leftRows.map Grid.ofRows
private theorem box36647_3_gram260_left_eq : splitChild? row36647Orientation.signs box36647_3_gram260_run0 0 0 5 6 (41571745234831) false = box36647_3_gram260_left := by decide +kernel

private def box36647_3_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram260_run0 0 0 5 6 (41571745234831) true).map Grid.toRows)
private def box36647_3_gram260_right : Option (Grid 11) := box36647_3_gram260_rightRows.map Grid.ofRows
private theorem box36647_3_gram260_right_eq : splitChild? row36647Orientation.signs box36647_3_gram260_run0 0 0 5 6 (41571745234831) true = box36647_3_gram260_right := by decide +kernel

private def box36647_3_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram260_left.bind (run row36647Orientation.signs 8 0x80738792709280626052984286a1506190416041421092a682a54065a9648564916481649154a962a4615461502192a686a5a965a465a265a16521656194a9648564915465a2a461546161a5a2659564))).map Grid.toRows)
private def box36647_3_gram261_run0 : Option (Grid 11) := box36647_3_gram261_run0Rows.map Grid.ofRows
private theorem box36647_3_gram261_run0_eq : (box36647_3_gram260_left.bind (run row36647Orientation.signs 8 0x80738792709280626052984286a1506190416041421092a682a54065a9648564916481649154a962a4615461502192a686a5a965a465a265a16521656194a9648564915465a2a461546161a5a2659564)) = box36647_3_gram261_run0 := by decide +kernel

private def box36647_3_gram261_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram261_run0.bind (run row36647Orientation.signs 8 0x80738792709280626052984286a1506190416041421092a682a54065a9648564916481649154a962a4615461502192a686a5a965a465a265a16521656194a964))).map Grid.toRows)
private def box36647_3_gram261_run8 : Option (Grid 11) := box36647_3_gram261_run8Rows.map Grid.ofRows
private theorem box36647_3_gram261_run8_eq : (box36647_3_gram261_run0.bind (run row36647Orientation.signs 8 0x80738792709280626052984286a1506190416041421092a682a54065a9648564916481649154a962a4615461502192a686a5a965a465a265a16521656194a964)) = box36647_3_gram261_run8 := by decide +kernel

private def box36647_3_gram261_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram261_run8.bind (run row36647Orientation.signs 8 0x80738792709280626052984286a1506190416041421092a682a54065a9648564916481649154a962a4615461502192a6))).map Grid.toRows)
private def box36647_3_gram261_run16 : Option (Grid 11) := box36647_3_gram261_run16Rows.map Grid.ofRows
private theorem box36647_3_gram261_run16_eq : (box36647_3_gram261_run8.bind (run row36647Orientation.signs 8 0x80738792709280626052984286a1506190416041421092a682a54065a9648564916481649154a962a4615461502192a6)) = box36647_3_gram261_run16 := by decide +kernel

private def box36647_3_gram261_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram261_run16.bind (run row36647Orientation.signs 8 0x80738792709280626052984286a1506190416041421092a682a54065a9648564))).map Grid.toRows)
private def box36647_3_gram261_run24 : Option (Grid 11) := box36647_3_gram261_run24Rows.map Grid.ofRows
private theorem box36647_3_gram261_run24_eq : (box36647_3_gram261_run16.bind (run row36647Orientation.signs 8 0x80738792709280626052984286a1506190416041421092a682a54065a9648564)) = box36647_3_gram261_run24 := by decide +kernel

private def box36647_3_gram261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram261_run24.bind (run row36647Orientation.signs 8 0x80738792709280626052984286a15061))).map Grid.toRows)
private def box36647_3_gram261_run32 : Option (Grid 11) := box36647_3_gram261_run32Rows.map Grid.ofRows
private theorem box36647_3_gram261_run32_eq : (box36647_3_gram261_run24.bind (run row36647Orientation.signs 8 0x80738792709280626052984286a15061)) = box36647_3_gram261_run32 := by decide +kernel

private theorem box36647_3_gram261_run : box36647_3_gram260_left.bind (run row36647Orientation.signs 40 0x80738792709280626052984286a1506190416041421092a682a54065a9648564916481649154a962a4615461502192a686a5a965a465a265a16521656194a9648564915465a2a461546161a5a2659564) = box36647_3_gram261_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x80738792709280626052984286a1506190416041421092a682a54065a9648564916481649154a962a4615461502192a686a5a965a465a265a16521656194a9648564915465a2a461546161a5a2659564 box36647_3_gram261_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x80738792709280626052984286a1506190416041421092a682a54065a9648564916481649154a962a4615461502192a686a5a965a465a265a16521656194a964 box36647_3_gram261_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x80738792709280626052984286a1506190416041421092a682a54065a9648564916481649154a962a4615461502192a6 box36647_3_gram261_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x80738792709280626052984286a1506190416041421092a682a54065a9648564 box36647_3_gram261_run24_eq (box36647_3_gram261_run32_eq))))

def box36647_3_gram261 : Tree 11 := .close 40 0x80738792709280626052984286a1506190416041421092a682a54065a9648564916481649154a962a4615461502192a686a5a965a465a265a16521656194a9648564915465a2a461546161a5a2659564
private theorem box36647_3_gram261_checked : box36647_3_gram261.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram260_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram261_run (by decide +kernel)

private def box36647_3_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram260_right.bind (run row36647Orientation.signs 1 0x6152))).map Grid.toRows)
private def box36647_3_gram262_run0 : Option (Grid 11) := box36647_3_gram262_run0Rows.map Grid.ofRows
private theorem box36647_3_gram262_run0_eq : (box36647_3_gram260_right.bind (run row36647Orientation.signs 1 0x6152)) = box36647_3_gram262_run0 := by decide +kernel

private theorem box36647_3_gram262_run : box36647_3_gram260_right.bind (run row36647Orientation.signs 1 0x6152) = box36647_3_gram262_run0 :=
  box36647_3_gram262_run0_eq

private def box36647_3_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram262_run0 0 0 4 5 (15844170408247) false).map Grid.toRows)
private def box36647_3_gram262_left : Option (Grid 11) := box36647_3_gram262_leftRows.map Grid.ofRows
private theorem box36647_3_gram262_left_eq : splitChild? row36647Orientation.signs box36647_3_gram262_run0 0 0 4 5 (15844170408247) false = box36647_3_gram262_left := by decide +kernel

private def box36647_3_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram262_run0 0 0 4 5 (15844170408247) true).map Grid.toRows)
private def box36647_3_gram262_right : Option (Grid 11) := box36647_3_gram262_rightRows.map Grid.ofRows
private theorem box36647_3_gram262_right_eq : splitChild? row36647Orientation.signs box36647_3_gram262_run0 0 0 4 5 (15844170408247) true = box36647_3_gram262_right := by decide +kernel

private def box36647_3_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram262_left.bind (run row36647Orientation.signs 8 0x70547083807387927492709280625062984286a1904142109286918682a5406598648564816460545062605286a150616041816481544051502121a686a5619485649154))).map Grid.toRows)
private def box36647_3_gram263_run0 : Option (Grid 11) := box36647_3_gram263_run0Rows.map Grid.ofRows
private theorem box36647_3_gram263_run0_eq : (box36647_3_gram262_left.bind (run row36647Orientation.signs 8 0x70547083807387927492709280625062984286a1904142109286918682a5406598648564816460545062605286a150616041816481544051502121a686a5619485649154)) = box36647_3_gram263_run0 := by decide +kernel

private def box36647_3_gram263_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram263_run0.bind (run row36647Orientation.signs 8 0x70547083807387927492709280625062984286a1904142109286918682a5406598648564816460545062605286a1506160418164))).map Grid.toRows)
private def box36647_3_gram263_run8 : Option (Grid 11) := box36647_3_gram263_run8Rows.map Grid.ofRows
private theorem box36647_3_gram263_run8_eq : (box36647_3_gram263_run0.bind (run row36647Orientation.signs 8 0x70547083807387927492709280625062984286a1904142109286918682a5406598648564816460545062605286a1506160418164)) = box36647_3_gram263_run8 := by decide +kernel

private def box36647_3_gram263_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram263_run8.bind (run row36647Orientation.signs 8 0x70547083807387927492709280625062984286a1904142109286918682a5406598648564))).map Grid.toRows)
private def box36647_3_gram263_run16 : Option (Grid 11) := box36647_3_gram263_run16Rows.map Grid.ofRows
private theorem box36647_3_gram263_run16_eq : (box36647_3_gram263_run8.bind (run row36647Orientation.signs 8 0x70547083807387927492709280625062984286a1904142109286918682a5406598648564)) = box36647_3_gram263_run16 := by decide +kernel

private def box36647_3_gram263_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram263_run16.bind (run row36647Orientation.signs 8 0x70547083807387927492709280625062984286a1))).map Grid.toRows)
private def box36647_3_gram263_run24 : Option (Grid 11) := box36647_3_gram263_run24Rows.map Grid.ofRows
private theorem box36647_3_gram263_run24_eq : (box36647_3_gram263_run16.bind (run row36647Orientation.signs 8 0x70547083807387927492709280625062984286a1)) = box36647_3_gram263_run24 := by decide +kernel

private def box36647_3_gram263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram263_run24.bind (run row36647Orientation.signs 2 0x70547083))).map Grid.toRows)
private def box36647_3_gram263_run32 : Option (Grid 11) := box36647_3_gram263_run32Rows.map Grid.ofRows
private theorem box36647_3_gram263_run32_eq : (box36647_3_gram263_run24.bind (run row36647Orientation.signs 2 0x70547083)) = box36647_3_gram263_run32 := by decide +kernel

private theorem box36647_3_gram263_run : box36647_3_gram262_left.bind (run row36647Orientation.signs 34 0x70547083807387927492709280625062984286a1904142109286918682a5406598648564816460545062605286a150616041816481544051502121a686a5619485649154) = box36647_3_gram263_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x70547083807387927492709280625062984286a1904142109286918682a5406598648564816460545062605286a150616041816481544051502121a686a5619485649154 box36647_3_gram263_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x70547083807387927492709280625062984286a1904142109286918682a5406598648564816460545062605286a1506160418164 box36647_3_gram263_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x70547083807387927492709280625062984286a1904142109286918682a5406598648564 box36647_3_gram263_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x70547083807387927492709280625062984286a1 box36647_3_gram263_run24_eq (box36647_3_gram263_run32_eq))))

def box36647_3_gram263 : Tree 11 := .close 34 0x70547083807387927492709280625062984286a1904142109286918682a5406598648564816460545062605286a150616041816481544051502121a686a5619485649154
private theorem box36647_3_gram263_checked : box36647_3_gram263.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram262_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram263_run (by decide +kernel)

private def box36647_3_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram262_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_3_gram264_run0 : Option (Grid 11) := box36647_3_gram264_run0Rows.map Grid.ofRows
private theorem box36647_3_gram264_run0_eq : (box36647_3_gram262_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_3_gram264_run0 := by decide +kernel

private theorem box36647_3_gram264_run : box36647_3_gram262_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_3_gram264_run0 :=
  box36647_3_gram264_run0_eq

def box36647_3_gram264 : Tree 11 := .close 2 0x65424251
private theorem box36647_3_gram264_checked : box36647_3_gram264.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram262_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram264_run (by decide +kernel)

def box36647_3_gram262 : Tree 11 := .split 1 0x6152 4 5 (15844170408247) box36647_3_gram263 box36647_3_gram264
private theorem box36647_3_gram262_checked : box36647_3_gram262.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram260_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram262_run box36647_3_gram262_left_eq box36647_3_gram262_right_eq box36647_3_gram263_checked box36647_3_gram264_checked

def box36647_3_gram260 : Tree 11 := .split 4 0x21a6619491549564 5 6 (41571745234831) box36647_3_gram261 box36647_3_gram262
private theorem box36647_3_gram260_checked : box36647_3_gram260.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram259_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram260_run box36647_3_gram260_left_eq box36647_3_gram260_right_eq box36647_3_gram261_checked box36647_3_gram262_checked

private def box36647_3_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram259_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_3_gram265_run0 : Option (Grid 11) := box36647_3_gram265_run0Rows.map Grid.ofRows
private theorem box36647_3_gram265_run0_eq : (box36647_3_gram259_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_3_gram265_run0 := by decide +kernel

private theorem box36647_3_gram265_run : box36647_3_gram259_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_3_gram265_run0 :=
  box36647_3_gram265_run0_eq

private def box36647_3_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram265_run0 0 0 5 6 (39031817239189) false).map Grid.toRows)
private def box36647_3_gram265_left : Option (Grid 11) := box36647_3_gram265_leftRows.map Grid.ofRows
private theorem box36647_3_gram265_left_eq : splitChild? row36647Orientation.signs box36647_3_gram265_run0 0 0 5 6 (39031817239189) false = box36647_3_gram265_left := by decide +kernel

private def box36647_3_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram265_run0 0 0 5 6 (39031817239189) true).map Grid.toRows)
private def box36647_3_gram265_right : Option (Grid 11) := box36647_3_gram265_rightRows.map Grid.ofRows
private theorem box36647_3_gram265_right_eq : splitChild? row36647Orientation.signs box36647_3_gram265_run0 0 0 5 6 (39031817239189) true = box36647_3_gram265_right := by decide +kernel

private def box36647_3_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram265_left.bind (run row36647Orientation.signs 8 0x542121a64265a165216561949154615465a261a5a2659564))).map Grid.toRows)
private def box36647_3_gram266_run0 : Option (Grid 11) := box36647_3_gram266_run0Rows.map Grid.ofRows
private theorem box36647_3_gram266_run0_eq : (box36647_3_gram265_left.bind (run row36647Orientation.signs 8 0x542121a64265a165216561949154615465a261a5a2659564)) = box36647_3_gram266_run0 := by decide +kernel

private def box36647_3_gram266_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram266_run0.bind (run row36647Orientation.signs 4 0x542121a64265a165))).map Grid.toRows)
private def box36647_3_gram266_run8 : Option (Grid 11) := box36647_3_gram266_run8Rows.map Grid.ofRows
private theorem box36647_3_gram266_run8_eq : (box36647_3_gram266_run0.bind (run row36647Orientation.signs 4 0x542121a64265a165)) = box36647_3_gram266_run8 := by decide +kernel

private theorem box36647_3_gram266_run : box36647_3_gram265_left.bind (run row36647Orientation.signs 12 0x542121a64265a165216561949154615465a261a5a2659564) = box36647_3_gram266_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x542121a64265a165216561949154615465a261a5a2659564 box36647_3_gram266_run0_eq (box36647_3_gram266_run8_eq)

def box36647_3_gram266 : Tree 11 := .close 12 0x542121a64265a165216561949154615465a261a5a2659564
private theorem box36647_3_gram266_checked : box36647_3_gram266.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram265_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram266_run (by decide +kernel)

private def box36647_3_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram265_right.bind (run row36647Orientation.signs 8 0x6542425121a661a54265619491546452654242a6a46595646452))).map Grid.toRows)
private def box36647_3_gram267_run0 : Option (Grid 11) := box36647_3_gram267_run0Rows.map Grid.ofRows
private theorem box36647_3_gram267_run0_eq : (box36647_3_gram265_right.bind (run row36647Orientation.signs 8 0x6542425121a661a54265619491546452654242a6a46595646452)) = box36647_3_gram267_run0 := by decide +kernel

private def box36647_3_gram267_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram267_run0.bind (run row36647Orientation.signs 5 0x6542425121a661a54265))).map Grid.toRows)
private def box36647_3_gram267_run8 : Option (Grid 11) := box36647_3_gram267_run8Rows.map Grid.ofRows
private theorem box36647_3_gram267_run8_eq : (box36647_3_gram267_run0.bind (run row36647Orientation.signs 5 0x6542425121a661a54265)) = box36647_3_gram267_run8 := by decide +kernel

private theorem box36647_3_gram267_run : box36647_3_gram265_right.bind (run row36647Orientation.signs 13 0x6542425121a661a54265619491546452654242a6a46595646452) = box36647_3_gram267_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x6542425121a661a54265619491546452654242a6a46595646452 box36647_3_gram267_run0_eq (box36647_3_gram267_run8_eq)

def box36647_3_gram267 : Tree 11 := .close 13 0x6542425121a661a54265619491546452654242a6a46595646452
private theorem box36647_3_gram267_checked : box36647_3_gram267.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram265_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram267_run (by decide +kernel)

def box36647_3_gram265 : Tree 11 := .split 2 0x65424251 5 6 (39031817239189) box36647_3_gram266 box36647_3_gram267
private theorem box36647_3_gram265_checked : box36647_3_gram265.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram259_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram265_run box36647_3_gram265_left_eq box36647_3_gram265_right_eq box36647_3_gram266_checked box36647_3_gram267_checked

def box36647_3_gram259 : Tree 11 := .split 1 0x42a6 4 5 (41571745234831) box36647_3_gram260 box36647_3_gram265
private theorem box36647_3_gram259_checked : box36647_3_gram259.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram258_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram259_run box36647_3_gram259_left_eq box36647_3_gram259_right_eq box36647_3_gram260_checked box36647_3_gram265_checked

private def box36647_3_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram258_right.bind (run row36647Orientation.signs 8 0x4296769292a6a964a462429692a6a964a462429692a6a964a462429692a621a66184a964))).map Grid.toRows)
private def box36647_3_gram268_run0 : Option (Grid 11) := box36647_3_gram268_run0Rows.map Grid.ofRows
private theorem box36647_3_gram268_run0_eq : (box36647_3_gram258_right.bind (run row36647Orientation.signs 8 0x4296769292a6a964a462429692a6a964a462429692a6a964a462429692a621a66184a964)) = box36647_3_gram268_run0 := by decide +kernel

private def box36647_3_gram268_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram268_run0.bind (run row36647Orientation.signs 8 0x4296769292a6a964a462429692a6a964a4624296))).map Grid.toRows)
private def box36647_3_gram268_run8 : Option (Grid 11) := box36647_3_gram268_run8Rows.map Grid.ofRows
private theorem box36647_3_gram268_run8_eq : (box36647_3_gram268_run0.bind (run row36647Orientation.signs 8 0x4296769292a6a964a462429692a6a964a4624296)) = box36647_3_gram268_run8 := by decide +kernel

private def box36647_3_gram268_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram268_run8.bind (run row36647Orientation.signs 2 0x42967692))).map Grid.toRows)
private def box36647_3_gram268_run16 : Option (Grid 11) := box36647_3_gram268_run16Rows.map Grid.ofRows
private theorem box36647_3_gram268_run16_eq : (box36647_3_gram268_run8.bind (run row36647Orientation.signs 2 0x42967692)) = box36647_3_gram268_run16 := by decide +kernel

private theorem box36647_3_gram268_run : box36647_3_gram258_right.bind (run row36647Orientation.signs 18 0x4296769292a6a964a462429692a6a964a462429692a6a964a462429692a621a66184a964) = box36647_3_gram268_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x4296769292a6a964a462429692a6a964a462429692a6a964a462429692a621a66184a964 box36647_3_gram268_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x4296769292a6a964a462429692a6a964a4624296 box36647_3_gram268_run8_eq (box36647_3_gram268_run16_eq))

private def box36647_3_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram268_run16 0 0 4 5 (41571745234831) false).map Grid.toRows)
private def box36647_3_gram268_left : Option (Grid 11) := box36647_3_gram268_leftRows.map Grid.ofRows
private theorem box36647_3_gram268_left_eq : splitChild? row36647Orientation.signs box36647_3_gram268_run16 0 0 4 5 (41571745234831) false = box36647_3_gram268_left := by decide +kernel

private def box36647_3_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram268_run16 0 0 4 5 (41571745234831) true).map Grid.toRows)
private def box36647_3_gram268_right : Option (Grid 11) := box36647_3_gram268_rightRows.map Grid.ofRows
private theorem box36647_3_gram268_right_eq : splitChild? row36647Orientation.signs box36647_3_gram268_run16 0 0 4 5 (41571745234831) true = box36647_3_gram268_right := by decide +kernel

private def box36647_3_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram268_left.bind (run row36647Orientation.signs 8 0x765476927492647274625462654292a6a296729642966574a9647264765476927492a962a45292a6a2967296a265a964726476547492a45265424251))).map Grid.toRows)
private def box36647_3_gram269_run0 : Option (Grid 11) := box36647_3_gram269_run0Rows.map Grid.ofRows
private theorem box36647_3_gram269_run0_eq : (box36647_3_gram268_left.bind (run row36647Orientation.signs 8 0x765476927492647274625462654292a6a296729642966574a9647264765476927492a962a45292a6a2967296a265a964726476547492a45265424251)) = box36647_3_gram269_run0 := by decide +kernel

private def box36647_3_gram269_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram269_run0.bind (run row36647Orientation.signs 8 0x765476927492647274625462654292a6a296729642966574a9647264765476927492a962a45292a6a2967296))).map Grid.toRows)
private def box36647_3_gram269_run8 : Option (Grid 11) := box36647_3_gram269_run8Rows.map Grid.ofRows
private theorem box36647_3_gram269_run8_eq : (box36647_3_gram269_run0.bind (run row36647Orientation.signs 8 0x765476927492647274625462654292a6a296729642966574a9647264765476927492a962a45292a6a2967296)) = box36647_3_gram269_run8 := by decide +kernel

private def box36647_3_gram269_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram269_run8.bind (run row36647Orientation.signs 8 0x765476927492647274625462654292a6a296729642966574a9647264))).map Grid.toRows)
private def box36647_3_gram269_run16 : Option (Grid 11) := box36647_3_gram269_run16Rows.map Grid.ofRows
private theorem box36647_3_gram269_run16_eq : (box36647_3_gram269_run8.bind (run row36647Orientation.signs 8 0x765476927492647274625462654292a6a296729642966574a9647264)) = box36647_3_gram269_run16 := by decide +kernel

private def box36647_3_gram269_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram269_run16.bind (run row36647Orientation.signs 6 0x765476927492647274625462))).map Grid.toRows)
private def box36647_3_gram269_run24 : Option (Grid 11) := box36647_3_gram269_run24Rows.map Grid.ofRows
private theorem box36647_3_gram269_run24_eq : (box36647_3_gram269_run16.bind (run row36647Orientation.signs 6 0x765476927492647274625462)) = box36647_3_gram269_run24 := by decide +kernel

private theorem box36647_3_gram269_run : box36647_3_gram268_left.bind (run row36647Orientation.signs 30 0x765476927492647274625462654292a6a296729642966574a9647264765476927492a962a45292a6a2967296a265a964726476547492a45265424251) = box36647_3_gram269_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x765476927492647274625462654292a6a296729642966574a9647264765476927492a962a45292a6a2967296a265a964726476547492a45265424251 box36647_3_gram269_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x765476927492647274625462654292a6a296729642966574a9647264765476927492a962a45292a6a2967296 box36647_3_gram269_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x765476927492647274625462654292a6a296729642966574a9647264 box36647_3_gram269_run16_eq (box36647_3_gram269_run24_eq)))

def box36647_3_gram269 : Tree 11 := .close 30 0x765476927492647274625462654292a6a296729642966574a9647264765476927492a962a45292a6a2967296a265a964726476547492a45265424251
private theorem box36647_3_gram269_checked : box36647_3_gram269.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram268_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram269_run (by decide +kernel)

private def box36647_3_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram268_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_3_gram270_run0 : Option (Grid 11) := box36647_3_gram270_run0Rows.map Grid.ofRows
private theorem box36647_3_gram270_run0_eq : (box36647_3_gram268_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_3_gram270_run0 := by decide +kernel

private theorem box36647_3_gram270_run : box36647_3_gram268_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_3_gram270_run0 :=
  box36647_3_gram270_run0_eq

def box36647_3_gram270 : Tree 11 := .close 1 0x4251
private theorem box36647_3_gram270_checked : box36647_3_gram270.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram268_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram270_run (by decide +kernel)

def box36647_3_gram268 : Tree 11 := .split 18 0x4296769292a6a964a462429692a6a964a462429692a6a964a462429692a621a66184a964 4 5 (41571745234831) box36647_3_gram269 box36647_3_gram270
private theorem box36647_3_gram268_checked : box36647_3_gram268.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram258_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram268_run box36647_3_gram268_left_eq box36647_3_gram268_right_eq box36647_3_gram269_checked box36647_3_gram270_checked

def box36647_3_gram258 : Tree 11 := .split 2 0x61a5a265 4 6 (-41571745234832) box36647_3_gram259 box36647_3_gram268
private theorem box36647_3_gram258_checked : box36647_3_gram258.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram257_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram258_run box36647_3_gram258_left_eq box36647_3_gram258_right_eq box36647_3_gram259_checked box36647_3_gram268_checked

private def box36647_3_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram257_right.bind (run row36647Orientation.signs 1 0x9276))).map Grid.toRows)
private def box36647_3_gram271_run0 : Option (Grid 11) := box36647_3_gram271_run0Rows.map Grid.ofRows
private theorem box36647_3_gram271_run0_eq : (box36647_3_gram257_right.bind (run row36647Orientation.signs 1 0x9276)) = box36647_3_gram271_run0 := by decide +kernel

private theorem box36647_3_gram271_run : box36647_3_gram257_right.bind (run row36647Orientation.signs 1 0x9276) = box36647_3_gram271_run0 :=
  box36647_3_gram271_run0_eq

private def box36647_3_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram271_run0 0 0 4 6 (-41571745234832) false).map Grid.toRows)
private def box36647_3_gram271_left : Option (Grid 11) := box36647_3_gram271_leftRows.map Grid.ofRows
private theorem box36647_3_gram271_left_eq : splitChild? row36647Orientation.signs box36647_3_gram271_run0 0 0 4 6 (-41571745234832) false = box36647_3_gram271_left := by decide +kernel

private def box36647_3_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram271_run0 0 0 4 6 (-41571745234832) true).map Grid.toRows)
private def box36647_3_gram271_right : Option (Grid 11) := box36647_3_gram271_rightRows.map Grid.ofRows
private theorem box36647_3_gram271_right_eq : splitChild? row36647Orientation.signs box36647_3_gram271_run0 0 0 4 6 (-41571745234832) true = box36647_3_gram271_right := by decide +kernel

private theorem box36647_3_gram272_run : box36647_3_gram271_left.bind (run row36647Orientation.signs 0 0x0) = box36647_3_gram271_left :=
  run_from_zero row36647Orientation.signs 0 box36647_3_gram271_left

private def box36647_3_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram271_left 0 0 5 6 (144482044541165) false).map Grid.toRows)
private def box36647_3_gram272_left : Option (Grid 11) := box36647_3_gram272_leftRows.map Grid.ofRows
private theorem box36647_3_gram272_left_eq : splitChild? row36647Orientation.signs box36647_3_gram271_left 0 0 5 6 (144482044541165) false = box36647_3_gram272_left := by decide +kernel

private def box36647_3_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram271_left 0 0 5 6 (144482044541165) true).map Grid.toRows)
private def box36647_3_gram272_right : Option (Grid 11) := box36647_3_gram272_rightRows.map Grid.ofRows
private theorem box36647_3_gram272_right_eq : splitChild? row36647Orientation.signs box36647_3_gram271_left 0 0 5 6 (144482044541165) true = box36647_3_gram272_right := by decide +kernel

private def box36647_3_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram272_left.bind (run row36647Orientation.signs 3 0x426542a6a265))).map Grid.toRows)
private def box36647_3_gram273_run0 : Option (Grid 11) := box36647_3_gram273_run0Rows.map Grid.ofRows
private theorem box36647_3_gram273_run0_eq : (box36647_3_gram272_left.bind (run row36647Orientation.signs 3 0x426542a6a265)) = box36647_3_gram273_run0 := by decide +kernel

private theorem box36647_3_gram273_run : box36647_3_gram272_left.bind (run row36647Orientation.signs 3 0x426542a6a265) = box36647_3_gram273_run0 :=
  box36647_3_gram273_run0_eq

private def box36647_3_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram273_run0 0 0 4 5 (41571745234831) false).map Grid.toRows)
private def box36647_3_gram273_left : Option (Grid 11) := box36647_3_gram273_leftRows.map Grid.ofRows
private theorem box36647_3_gram273_left_eq : splitChild? row36647Orientation.signs box36647_3_gram273_run0 0 0 4 5 (41571745234831) false = box36647_3_gram273_left := by decide +kernel

private def box36647_3_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram273_run0 0 0 4 5 (41571745234831) true).map Grid.toRows)
private def box36647_3_gram273_right : Option (Grid 11) := box36647_3_gram273_rightRows.map Grid.ofRows
private theorem box36647_3_gram273_right_eq : splitChild? row36647Orientation.signs box36647_3_gram273_run0 0 0 4 5 (41571745234831) true = box36647_3_gram273_right := by decide +kernel

private def box36647_3_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram273_left.bind (run row36647Orientation.signs 8 0x61949164645261526542425121a66194915421545462645261524251))).map Grid.toRows)
private def box36647_3_gram274_run0 : Option (Grid 11) := box36647_3_gram274_run0Rows.map Grid.ofRows
private theorem box36647_3_gram274_run0_eq : (box36647_3_gram273_left.bind (run row36647Orientation.signs 8 0x61949164645261526542425121a66194915421545462645261524251)) = box36647_3_gram274_run0 := by decide +kernel

private def box36647_3_gram274_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram274_run0.bind (run row36647Orientation.signs 6 0x619491646452615265424251))).map Grid.toRows)
private def box36647_3_gram274_run8 : Option (Grid 11) := box36647_3_gram274_run8Rows.map Grid.ofRows
private theorem box36647_3_gram274_run8_eq : (box36647_3_gram274_run0.bind (run row36647Orientation.signs 6 0x619491646452615265424251)) = box36647_3_gram274_run8 := by decide +kernel

private theorem box36647_3_gram274_run : box36647_3_gram273_left.bind (run row36647Orientation.signs 14 0x61949164645261526542425121a66194915421545462645261524251) = box36647_3_gram274_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x61949164645261526542425121a66194915421545462645261524251 box36647_3_gram274_run0_eq (box36647_3_gram274_run8_eq)

def box36647_3_gram274 : Tree 11 := .close 14 0x61949164645261526542425121a66194915421545462645261524251
private theorem box36647_3_gram274_checked : box36647_3_gram274.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram273_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram274_run (by decide +kernel)

private def box36647_3_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram273_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_3_gram275_run0 : Option (Grid 11) := box36647_3_gram275_run0Rows.map Grid.ofRows
private theorem box36647_3_gram275_run0_eq : (box36647_3_gram273_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_3_gram275_run0 := by decide +kernel

private theorem box36647_3_gram275_run : box36647_3_gram273_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_3_gram275_run0 :=
  box36647_3_gram275_run0_eq

def box36647_3_gram275 : Tree 11 := .close 2 0x65424251
private theorem box36647_3_gram275_checked : box36647_3_gram275.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram273_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram275_run (by decide +kernel)

def box36647_3_gram273 : Tree 11 := .split 3 0x426542a6a265 4 5 (41571745234831) box36647_3_gram274 box36647_3_gram275
private theorem box36647_3_gram273_checked : box36647_3_gram273.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram272_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram273_run box36647_3_gram273_left_eq box36647_3_gram273_right_eq box36647_3_gram274_checked box36647_3_gram275_checked

private def box36647_3_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram272_right.bind (run row36647Orientation.signs 8 0x2150506260525062605242969276a26550627652))).map Grid.toRows)
private def box36647_3_gram276_run0 : Option (Grid 11) := box36647_3_gram276_run0Rows.map Grid.ofRows
private theorem box36647_3_gram276_run0_eq : (box36647_3_gram272_right.bind (run row36647Orientation.signs 8 0x2150506260525062605242969276a26550627652)) = box36647_3_gram276_run0 := by decide +kernel

private def box36647_3_gram276_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram276_run0.bind (run row36647Orientation.signs 2 0x21505062))).map Grid.toRows)
private def box36647_3_gram276_run8 : Option (Grid 11) := box36647_3_gram276_run8Rows.map Grid.ofRows
private theorem box36647_3_gram276_run8_eq : (box36647_3_gram276_run0.bind (run row36647Orientation.signs 2 0x21505062)) = box36647_3_gram276_run8 := by decide +kernel

private theorem box36647_3_gram276_run : box36647_3_gram272_right.bind (run row36647Orientation.signs 10 0x2150506260525062605242969276a26550627652) = box36647_3_gram276_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x2150506260525062605242969276a26550627652 box36647_3_gram276_run0_eq (box36647_3_gram276_run8_eq)

private def box36647_3_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram276_run8 0 0 4 5 (41571745234831) false).map Grid.toRows)
private def box36647_3_gram276_left : Option (Grid 11) := box36647_3_gram276_leftRows.map Grid.ofRows
private theorem box36647_3_gram276_left_eq : splitChild? row36647Orientation.signs box36647_3_gram276_run8 0 0 4 5 (41571745234831) false = box36647_3_gram276_left := by decide +kernel

private def box36647_3_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram276_run8 0 0 4 5 (41571745234831) true).map Grid.toRows)
private def box36647_3_gram276_right : Option (Grid 11) := box36647_3_gram276_rightRows.map Grid.ofRows
private theorem box36647_3_gram276_right_eq : splitChild? row36647Orientation.signs box36647_3_gram276_run8 0 0 4 5 (41571745234831) true = box36647_3_gram276_right := by decide +kernel

private def box36647_3_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram276_left.bind (run row36647Orientation.signs 7 0x654242514265546242a6a4654251))).map Grid.toRows)
private def box36647_3_gram277_run0 : Option (Grid 11) := box36647_3_gram277_run0Rows.map Grid.ofRows
private theorem box36647_3_gram277_run0_eq : (box36647_3_gram276_left.bind (run row36647Orientation.signs 7 0x654242514265546242a6a4654251)) = box36647_3_gram277_run0 := by decide +kernel

private theorem box36647_3_gram277_run : box36647_3_gram276_left.bind (run row36647Orientation.signs 7 0x654242514265546242a6a4654251) = box36647_3_gram277_run0 :=
  box36647_3_gram277_run0_eq

def box36647_3_gram277 : Tree 11 := .close 7 0x654242514265546242a6a4654251
private theorem box36647_3_gram277_checked : box36647_3_gram277.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram276_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram277_run (by decide +kernel)

private def box36647_3_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram276_right.bind (run row36647Orientation.signs 8 0x76527642654242979276769474624251))).map Grid.toRows)
private def box36647_3_gram278_run0 : Option (Grid 11) := box36647_3_gram278_run0Rows.map Grid.ofRows
private theorem box36647_3_gram278_run0_eq : (box36647_3_gram276_right.bind (run row36647Orientation.signs 8 0x76527642654242979276769474624251)) = box36647_3_gram278_run0 := by decide +kernel

private theorem box36647_3_gram278_run : box36647_3_gram276_right.bind (run row36647Orientation.signs 8 0x76527642654242979276769474624251) = box36647_3_gram278_run0 :=
  box36647_3_gram278_run0_eq

def box36647_3_gram278 : Tree 11 := .close 8 0x76527642654242979276769474624251
private theorem box36647_3_gram278_checked : box36647_3_gram278.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram276_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram278_run (by decide +kernel)

def box36647_3_gram276 : Tree 11 := .split 10 0x2150506260525062605242969276a26550627652 4 5 (41571745234831) box36647_3_gram277 box36647_3_gram278
private theorem box36647_3_gram276_checked : box36647_3_gram276.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram272_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram276_run box36647_3_gram276_left_eq box36647_3_gram276_right_eq box36647_3_gram277_checked box36647_3_gram278_checked

def box36647_3_gram272 : Tree 11 := .split 0 0x0 5 6 (144482044541165) box36647_3_gram273 box36647_3_gram276
private theorem box36647_3_gram272_checked : box36647_3_gram272.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram271_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram272_run box36647_3_gram272_left_eq box36647_3_gram272_right_eq box36647_3_gram273_checked box36647_3_gram276_checked

private def box36647_3_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram271_right.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_3_gram279_run0 : Option (Grid 11) := box36647_3_gram279_run0Rows.map Grid.ofRows
private theorem box36647_3_gram279_run0_eq : (box36647_3_gram271_right.bind (run row36647Orientation.signs 1 0x4296)) = box36647_3_gram279_run0 := by decide +kernel

private theorem box36647_3_gram279_run : box36647_3_gram271_right.bind (run row36647Orientation.signs 1 0x4296) = box36647_3_gram279_run0 :=
  box36647_3_gram279_run0_eq

private def box36647_3_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram279_run0 0 0 5 6 (144482044541165) false).map Grid.toRows)
private def box36647_3_gram279_left : Option (Grid 11) := box36647_3_gram279_leftRows.map Grid.ofRows
private theorem box36647_3_gram279_left_eq : splitChild? row36647Orientation.signs box36647_3_gram279_run0 0 0 5 6 (144482044541165) false = box36647_3_gram279_left := by decide +kernel

private def box36647_3_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram279_run0 0 0 5 6 (144482044541165) true).map Grid.toRows)
private def box36647_3_gram279_right : Option (Grid 11) := box36647_3_gram279_rightRows.map Grid.ofRows
private theorem box36647_3_gram279_right_eq : splitChild? row36647Orientation.signs box36647_3_gram279_run0 0 0 5 6 (144482044541165) true = box36647_3_gram279_right := by decide +kernel

private def box36647_3_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram279_left.bind (run row36647Orientation.signs 8 0x2165615421545462654242a6a2656452))).map Grid.toRows)
private def box36647_3_gram280_run0 : Option (Grid 11) := box36647_3_gram280_run0Rows.map Grid.ofRows
private theorem box36647_3_gram280_run0_eq : (box36647_3_gram279_left.bind (run row36647Orientation.signs 8 0x2165615421545462654242a6a2656452)) = box36647_3_gram280_run0 := by decide +kernel

private theorem box36647_3_gram280_run : box36647_3_gram279_left.bind (run row36647Orientation.signs 8 0x2165615421545462654242a6a2656452) = box36647_3_gram280_run0 :=
  box36647_3_gram280_run0_eq

def box36647_3_gram280 : Tree 11 := .close 8 0x2165615421545462654242a6a2656452
private theorem box36647_3_gram280_checked : box36647_3_gram280.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram279_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram280_run (by decide +kernel)

private def box36647_3_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram279_right.bind (run row36647Orientation.signs 7 0x6542425142a621a5a465a2655462))).map Grid.toRows)
private def box36647_3_gram281_run0 : Option (Grid 11) := box36647_3_gram281_run0Rows.map Grid.ofRows
private theorem box36647_3_gram281_run0_eq : (box36647_3_gram279_right.bind (run row36647Orientation.signs 7 0x6542425142a621a5a465a2655462)) = box36647_3_gram281_run0 := by decide +kernel

private theorem box36647_3_gram281_run : box36647_3_gram279_right.bind (run row36647Orientation.signs 7 0x6542425142a621a5a465a2655462) = box36647_3_gram281_run0 :=
  box36647_3_gram281_run0_eq

def box36647_3_gram281 : Tree 11 := .close 7 0x6542425142a621a5a465a2655462
private theorem box36647_3_gram281_checked : box36647_3_gram281.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram279_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram281_run (by decide +kernel)

def box36647_3_gram279 : Tree 11 := .split 1 0x4296 5 6 (144482044541165) box36647_3_gram280 box36647_3_gram281
private theorem box36647_3_gram279_checked : box36647_3_gram279.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram271_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram279_run box36647_3_gram279_left_eq box36647_3_gram279_right_eq box36647_3_gram280_checked box36647_3_gram281_checked

def box36647_3_gram271 : Tree 11 := .split 1 0x9276 4 6 (-41571745234832) box36647_3_gram272 box36647_3_gram279
private theorem box36647_3_gram271_checked : box36647_3_gram271.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram257_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram271_run box36647_3_gram271_left_eq box36647_3_gram271_right_eq box36647_3_gram272_checked box36647_3_gram279_checked

def box36647_3_gram257 : Tree 11 := .split 0 0x0 5 6 (93026894887998) box36647_3_gram258 box36647_3_gram271
theorem box36647_3_gram257_checked : box36647_3_gram257.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram257_run box36647_3_gram257_left_eq box36647_3_gram257_right_eq box36647_3_gram258_checked box36647_3_gram271_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
