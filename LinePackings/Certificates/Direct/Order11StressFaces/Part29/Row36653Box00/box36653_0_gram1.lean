module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box00.Bounds

/-! # Gram checks for row 36653 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram0_left.bind (run row36653Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box36653_0_gram1_run0 : Option (Grid 11) := box36653_0_gram1_run0Rows.map Grid.ofRows
private theorem box36653_0_gram1_run0_eq : (box36653_0_gram0_left.bind (run row36653Orientation.signs 2 0x31202150)) = box36653_0_gram1_run0 := by decide +kernel

private theorem box36653_0_gram1_run : box36653_0_gram0_left.bind (run row36653Orientation.signs 2 0x31202150) = box36653_0_gram1_run0 :=
  box36653_0_gram1_run0_eq

private def box36653_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram1_run0 0 0 0 8 (90596547554787) false).map Grid.toRows)
private def box36653_0_gram1_left : Option (Grid 11) := box36653_0_gram1_leftRows.map Grid.ofRows
private theorem box36653_0_gram1_left_eq : splitChild? row36653Orientation.signs box36653_0_gram1_run0 0 0 0 8 (90596547554787) false = box36653_0_gram1_left := by decide +kernel

private def box36653_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram1_run0 0 0 0 8 (90596547554787) true).map Grid.toRows)
private def box36653_0_gram1_right : Option (Grid 11) := box36653_0_gram1_rightRows.map Grid.ofRows
private theorem box36653_0_gram1_right_eq : splitChild? row36653Orientation.signs box36653_0_gram1_run0 0 0 0 8 (90596547554787) true = box36653_0_gram1_right := by decide +kernel

private theorem box36653_0_gram2_run : box36653_0_gram1_left.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram1_left :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram1_left

private def box36653_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram1_left 0 0 5 8 (-90596547554788) false).map Grid.toRows)
private def box36653_0_gram2_left : Option (Grid 11) := box36653_0_gram2_leftRows.map Grid.ofRows
private theorem box36653_0_gram2_left_eq : splitChild? row36653Orientation.signs box36653_0_gram1_left 0 0 5 8 (-90596547554788) false = box36653_0_gram2_left := by decide +kernel

private def box36653_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram1_left 0 0 5 8 (-90596547554788) true).map Grid.toRows)
private def box36653_0_gram2_right : Option (Grid 11) := box36653_0_gram2_rightRows.map Grid.ofRows
private theorem box36653_0_gram2_right_eq : splitChild? row36653Orientation.signs box36653_0_gram1_left 0 0 5 8 (-90596547554788) true = box36653_0_gram2_right := by decide +kernel

private theorem box36653_0_gram3_run : box36653_0_gram2_left.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram2_left :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram2_left

private def box36653_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram2_left 0 0 0 5 (38571021834007) false).map Grid.toRows)
private def box36653_0_gram3_left : Option (Grid 11) := box36653_0_gram3_leftRows.map Grid.ofRows
private theorem box36653_0_gram3_left_eq : splitChild? row36653Orientation.signs box36653_0_gram2_left 0 0 0 5 (38571021834007) false = box36653_0_gram3_left := by decide +kernel

private def box36653_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram2_left 0 0 0 5 (38571021834007) true).map Grid.toRows)
private def box36653_0_gram3_right : Option (Grid 11) := box36653_0_gram3_rightRows.map Grid.ofRows
private theorem box36653_0_gram3_right_eq : splitChild? row36653Orientation.signs box36653_0_gram2_left 0 0 0 5 (38571021834007) true = box36653_0_gram3_right := by decide +kernel

private def box36653_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram3_left.bind (run row36653Orientation.signs 8 0x4051502121505021215050212150a05150212150))).map Grid.toRows)
private def box36653_0_gram4_run0 : Option (Grid 11) := box36653_0_gram4_run0Rows.map Grid.ofRows
private theorem box36653_0_gram4_run0_eq : (box36653_0_gram3_left.bind (run row36653Orientation.signs 8 0x4051502121505021215050212150a05150212150)) = box36653_0_gram4_run0 := by decide +kernel

private def box36653_0_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram4_run0.bind (run row36653Orientation.signs 2 0x40515021))).map Grid.toRows)
private def box36653_0_gram4_run8 : Option (Grid 11) := box36653_0_gram4_run8Rows.map Grid.ofRows
private theorem box36653_0_gram4_run8_eq : (box36653_0_gram4_run0.bind (run row36653Orientation.signs 2 0x40515021)) = box36653_0_gram4_run8 := by decide +kernel

private theorem box36653_0_gram4_run : box36653_0_gram3_left.bind (run row36653Orientation.signs 10 0x4051502121505021215050212150a05150212150) = box36653_0_gram4_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x4051502121505021215050212150a05150212150 box36653_0_gram4_run0_eq (box36653_0_gram4_run8_eq)

private def box36653_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram4_run8 0 0 0 8 (38571021834007) false).map Grid.toRows)
private def box36653_0_gram4_left : Option (Grid 11) := box36653_0_gram4_leftRows.map Grid.ofRows
private theorem box36653_0_gram4_left_eq : splitChild? row36653Orientation.signs box36653_0_gram4_run8 0 0 0 8 (38571021834007) false = box36653_0_gram4_left := by decide +kernel

private def box36653_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram4_run8 0 0 0 8 (38571021834007) true).map Grid.toRows)
private def box36653_0_gram4_right : Option (Grid 11) := box36653_0_gram4_rightRows.map Grid.ofRows
private theorem box36653_0_gram4_right_eq : splitChild? row36653Orientation.signs box36653_0_gram4_run8 0 0 0 8 (38571021834007) true = box36653_0_gram4_right := by decide +kernel

private def box36653_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram4_left.bind (run row36653Orientation.signs 2 0x80a5a083))).map Grid.toRows)
private def box36653_0_gram5_run0 : Option (Grid 11) := box36653_0_gram5_run0Rows.map Grid.ofRows
private theorem box36653_0_gram5_run0_eq : (box36653_0_gram4_left.bind (run row36653Orientation.signs 2 0x80a5a083)) = box36653_0_gram5_run0 := by decide +kernel

private theorem box36653_0_gram5_run : box36653_0_gram4_left.bind (run row36653Orientation.signs 2 0x80a5a083) = box36653_0_gram5_run0 :=
  box36653_0_gram5_run0_eq

def box36653_0_gram5 : Tree 11 := .close 2 0x80a5a083
private theorem box36653_0_gram5_checked : box36653_0_gram5.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram5_run (by decide +kernel)

private def box36653_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram4_right.bind (run row36653Orientation.signs 8 0xa054a083a342a0424251a051405154a054808530531053a880a5a154a083a3424251405154a04380321080a5a083405154a03180815080a5a08380a5a083))).map Grid.toRows)
private def box36653_0_gram6_run0 : Option (Grid 11) := box36653_0_gram6_run0Rows.map Grid.ofRows
private theorem box36653_0_gram6_run0_eq : (box36653_0_gram4_right.bind (run row36653Orientation.signs 8 0xa054a083a342a0424251a051405154a054808530531053a880a5a154a083a3424251405154a04380321080a5a083405154a03180815080a5a08380a5a083)) = box36653_0_gram6_run0 := by decide +kernel

private def box36653_0_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram6_run0.bind (run row36653Orientation.signs 8 0xa054a083a342a0424251a051405154a054808530531053a880a5a154a083a3424251405154a04380321080a5a083))).map Grid.toRows)
private def box36653_0_gram6_run8 : Option (Grid 11) := box36653_0_gram6_run8Rows.map Grid.ofRows
private theorem box36653_0_gram6_run8_eq : (box36653_0_gram6_run0.bind (run row36653Orientation.signs 8 0xa054a083a342a0424251a051405154a054808530531053a880a5a154a083a3424251405154a04380321080a5a083)) = box36653_0_gram6_run8 := by decide +kernel

private def box36653_0_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram6_run8.bind (run row36653Orientation.signs 8 0xa054a083a342a0424251a051405154a054808530531053a880a5a154a083))).map Grid.toRows)
private def box36653_0_gram6_run16 : Option (Grid 11) := box36653_0_gram6_run16Rows.map Grid.ofRows
private theorem box36653_0_gram6_run16_eq : (box36653_0_gram6_run8.bind (run row36653Orientation.signs 8 0xa054a083a342a0424251a051405154a054808530531053a880a5a154a083)) = box36653_0_gram6_run16 := by decide +kernel

private def box36653_0_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram6_run16.bind (run row36653Orientation.signs 7 0xa054a083a342a0424251a0514051))).map Grid.toRows)
private def box36653_0_gram6_run24 : Option (Grid 11) := box36653_0_gram6_run24Rows.map Grid.ofRows
private theorem box36653_0_gram6_run24_eq : (box36653_0_gram6_run16.bind (run row36653Orientation.signs 7 0xa054a083a342a0424251a0514051)) = box36653_0_gram6_run24 := by decide +kernel

private theorem box36653_0_gram6_run : box36653_0_gram4_right.bind (run row36653Orientation.signs 31 0xa054a083a342a0424251a051405154a054808530531053a880a5a154a083a3424251405154a04380321080a5a083405154a03180815080a5a08380a5a083) = box36653_0_gram6_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0xa054a083a342a0424251a051405154a054808530531053a880a5a154a083a3424251405154a04380321080a5a083405154a03180815080a5a08380a5a083 box36653_0_gram6_run0_eq (run_from_eq row36653Orientation.signs 8 15 0xa054a083a342a0424251a051405154a054808530531053a880a5a154a083a3424251405154a04380321080a5a083 box36653_0_gram6_run8_eq (run_from_eq row36653Orientation.signs 8 7 0xa054a083a342a0424251a051405154a054808530531053a880a5a154a083 box36653_0_gram6_run16_eq (box36653_0_gram6_run24_eq)))

def box36653_0_gram6 : Tree 11 := .close 31 0xa054a083a342a0424251a051405154a054808530531053a880a5a154a083a3424251405154a04380321080a5a083405154a03180815080a5a08380a5a083
private theorem box36653_0_gram6_checked : box36653_0_gram6.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram6_run (by decide +kernel)

def box36653_0_gram4 : Tree 11 := .split 10 0x4051502121505021215050212150a05150212150 0 8 (38571021834007) box36653_0_gram5 box36653_0_gram6
private theorem box36653_0_gram4_checked : box36653_0_gram4.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram4_run box36653_0_gram4_left_eq box36653_0_gram4_right_eq box36653_0_gram5_checked box36653_0_gram6_checked

private theorem box36653_0_gram7_run : box36653_0_gram3_right.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram3_right :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram3_right

private def box36653_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram3_right 0 0 0 8 (38571021834007) false).map Grid.toRows)
private def box36653_0_gram7_left : Option (Grid 11) := box36653_0_gram7_leftRows.map Grid.ofRows
private theorem box36653_0_gram7_left_eq : splitChild? row36653Orientation.signs box36653_0_gram3_right 0 0 0 8 (38571021834007) false = box36653_0_gram7_left := by decide +kernel

private def box36653_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram3_right 0 0 0 8 (38571021834007) true).map Grid.toRows)
private def box36653_0_gram7_right : Option (Grid 11) := box36653_0_gram7_rightRows.map Grid.ofRows
private theorem box36653_0_gram7_right_eq : splitChild? row36653Orientation.signs box36653_0_gram3_right 0 0 0 8 (38571021834007) true = box36653_0_gram7_right := by decide +kernel

private def box36653_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram7_left.bind (run row36653Orientation.signs 6 0x6032823053203210a0833180))).map Grid.toRows)
private def box36653_0_gram8_run0 : Option (Grid 11) := box36653_0_gram8_run0Rows.map Grid.ofRows
private theorem box36653_0_gram8_run0_eq : (box36653_0_gram7_left.bind (run row36653Orientation.signs 6 0x6032823053203210a0833180)) = box36653_0_gram8_run0 := by decide +kernel

private theorem box36653_0_gram8_run : box36653_0_gram7_left.bind (run row36653Orientation.signs 6 0x6032823053203210a0833180) = box36653_0_gram8_run0 :=
  box36653_0_gram8_run0_eq

private def box36653_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram8_run0 0 0 5 8 (-142622073275568) false).map Grid.toRows)
private def box36653_0_gram8_left : Option (Grid 11) := box36653_0_gram8_leftRows.map Grid.ofRows
private theorem box36653_0_gram8_left_eq : splitChild? row36653Orientation.signs box36653_0_gram8_run0 0 0 5 8 (-142622073275568) false = box36653_0_gram8_left := by decide +kernel

private def box36653_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram8_run0 0 0 5 8 (-142622073275568) true).map Grid.toRows)
private def box36653_0_gram8_right : Option (Grid 11) := box36653_0_gram8_rightRows.map Grid.ofRows
private theorem box36653_0_gram8_right_eq : splitChild? row36653Orientation.signs box36653_0_gram8_run0 0 0 5 8 (-142622073275568) true = box36653_0_gram8_right := by decide +kernel

private def box36653_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram8_left.bind (run row36653Orientation.signs 4 0x80a5a085a052a285))).map Grid.toRows)
private def box36653_0_gram9_run0 : Option (Grid 11) := box36653_0_gram9_run0Rows.map Grid.ofRows
private theorem box36653_0_gram9_run0_eq : (box36653_0_gram8_left.bind (run row36653Orientation.signs 4 0x80a5a085a052a285)) = box36653_0_gram9_run0 := by decide +kernel

private theorem box36653_0_gram9_run : box36653_0_gram8_left.bind (run row36653Orientation.signs 4 0x80a5a085a052a285) = box36653_0_gram9_run0 :=
  box36653_0_gram9_run0_eq

def box36653_0_gram9 : Tree 11 := .close 4 0x80a5a085a052a285
private theorem box36653_0_gram9_checked : box36653_0_gram9.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram9_run (by decide +kernel)

private def box36653_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram8_right.bind (run row36653Orientation.signs 8 0x31808150315053a850a880a5a085a36585a0658053a8a386a685a0526532652053a8a2856085))).map Grid.toRows)
private def box36653_0_gram10_run0 : Option (Grid 11) := box36653_0_gram10_run0Rows.map Grid.ofRows
private theorem box36653_0_gram10_run0_eq : (box36653_0_gram8_right.bind (run row36653Orientation.signs 8 0x31808150315053a850a880a5a085a36585a0658053a8a386a685a0526532652053a8a2856085)) = box36653_0_gram10_run0 := by decide +kernel

private def box36653_0_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram10_run0.bind (run row36653Orientation.signs 8 0x31808150315053a850a880a5a085a36585a0658053a8))).map Grid.toRows)
private def box36653_0_gram10_run8 : Option (Grid 11) := box36653_0_gram10_run8Rows.map Grid.ofRows
private theorem box36653_0_gram10_run8_eq : (box36653_0_gram10_run0.bind (run row36653Orientation.signs 8 0x31808150315053a850a880a5a085a36585a0658053a8)) = box36653_0_gram10_run8 := by decide +kernel

private def box36653_0_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram10_run8.bind (run row36653Orientation.signs 3 0x318081503150))).map Grid.toRows)
private def box36653_0_gram10_run16 : Option (Grid 11) := box36653_0_gram10_run16Rows.map Grid.ofRows
private theorem box36653_0_gram10_run16_eq : (box36653_0_gram10_run8.bind (run row36653Orientation.signs 3 0x318081503150)) = box36653_0_gram10_run16 := by decide +kernel

private theorem box36653_0_gram10_run : box36653_0_gram8_right.bind (run row36653Orientation.signs 19 0x31808150315053a850a880a5a085a36585a0658053a8a386a685a0526532652053a8a2856085) = box36653_0_gram10_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x31808150315053a850a880a5a085a36585a0658053a8a386a685a0526532652053a8a2856085 box36653_0_gram10_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x31808150315053a850a880a5a085a36585a0658053a8 box36653_0_gram10_run8_eq (box36653_0_gram10_run16_eq))

def box36653_0_gram10 : Tree 11 := .close 19 0x31808150315053a850a880a5a085a36585a0658053a8a386a685a0526532652053a8a2856085
private theorem box36653_0_gram10_checked : box36653_0_gram10.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram10_run (by decide +kernel)

def box36653_0_gram8 : Tree 11 := .split 6 0x6032823053203210a0833180 5 8 (-142622073275568) box36653_0_gram9 box36653_0_gram10
private theorem box36653_0_gram8_checked : box36653_0_gram8.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram7_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram8_run box36653_0_gram8_left_eq box36653_0_gram8_right_eq box36653_0_gram9_checked box36653_0_gram10_checked

private def box36653_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram7_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_0_gram11_run0 : Option (Grid 11) := box36653_0_gram11_run0Rows.map Grid.ofRows
private theorem box36653_0_gram11_run0_eq : (box36653_0_gram7_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_0_gram11_run0 := by decide +kernel

private theorem box36653_0_gram11_run : box36653_0_gram7_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_0_gram11_run0 :=
  box36653_0_gram11_run0_eq

private def box36653_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram11_run0 0 0 5 8 (-142622073275568) false).map Grid.toRows)
private def box36653_0_gram11_left : Option (Grid 11) := box36653_0_gram11_leftRows.map Grid.ofRows
private theorem box36653_0_gram11_left_eq : splitChild? row36653Orientation.signs box36653_0_gram11_run0 0 0 5 8 (-142622073275568) false = box36653_0_gram11_left := by decide +kernel

private def box36653_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram11_run0 0 0 5 8 (-142622073275568) true).map Grid.toRows)
private def box36653_0_gram11_right : Option (Grid 11) := box36653_0_gram11_rightRows.map Grid.ofRows
private theorem box36653_0_gram11_right_eq : splitChild? row36653Orientation.signs box36653_0_gram11_run0 0 0 5 8 (-142622073275568) true = box36653_0_gram11_right := by decide +kernel

private def box36653_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram11_left.bind (run row36653Orientation.signs 4 0xa052a28582108150))).map Grid.toRows)
private def box36653_0_gram12_run0 : Option (Grid 11) := box36653_0_gram12_run0Rows.map Grid.ofRows
private theorem box36653_0_gram12_run0_eq : (box36653_0_gram11_left.bind (run row36653Orientation.signs 4 0xa052a28582108150)) = box36653_0_gram12_run0 := by decide +kernel

private theorem box36653_0_gram12_run : box36653_0_gram11_left.bind (run row36653Orientation.signs 4 0xa052a28582108150) = box36653_0_gram12_run0 :=
  box36653_0_gram12_run0_eq

private def box36653_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram12_run0 0 0 0 8 (64583784694397) false).map Grid.toRows)
private def box36653_0_gram12_left : Option (Grid 11) := box36653_0_gram12_leftRows.map Grid.ofRows
private theorem box36653_0_gram12_left_eq : splitChild? row36653Orientation.signs box36653_0_gram12_run0 0 0 0 8 (64583784694397) false = box36653_0_gram12_left := by decide +kernel

private def box36653_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram12_run0 0 0 0 8 (64583784694397) true).map Grid.toRows)
private def box36653_0_gram12_right : Option (Grid 11) := box36653_0_gram12_rightRows.map Grid.ofRows
private theorem box36653_0_gram12_right_eq : splitChild? row36653Orientation.signs box36653_0_gram12_run0 0 0 0 8 (64583784694397) true = box36653_0_gram12_right := by decide +kernel

private def box36653_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram12_left.bind (run row36653Orientation.signs 3 0x80a5a08585a0))).map Grid.toRows)
private def box36653_0_gram13_run0 : Option (Grid 11) := box36653_0_gram13_run0Rows.map Grid.ofRows
private theorem box36653_0_gram13_run0_eq : (box36653_0_gram12_left.bind (run row36653Orientation.signs 3 0x80a5a08585a0)) = box36653_0_gram13_run0 := by decide +kernel

private theorem box36653_0_gram13_run : box36653_0_gram12_left.bind (run row36653Orientation.signs 3 0x80a5a08585a0) = box36653_0_gram13_run0 :=
  box36653_0_gram13_run0_eq

def box36653_0_gram13 : Tree 11 := .close 3 0x80a5a08585a0
private theorem box36653_0_gram13_checked : box36653_0_gram13.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram13_run (by decide +kernel)

private def box36653_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram12_right.bind (run row36653Orientation.signs 8 0x50a880a5a085a054a05254a850a8a28585a08210a083))).map Grid.toRows)
private def box36653_0_gram14_run0 : Option (Grid 11) := box36653_0_gram14_run0Rows.map Grid.ofRows
private theorem box36653_0_gram14_run0_eq : (box36653_0_gram12_right.bind (run row36653Orientation.signs 8 0x50a880a5a085a054a05254a850a8a28585a08210a083)) = box36653_0_gram14_run0 := by decide +kernel

private def box36653_0_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram14_run0.bind (run row36653Orientation.signs 3 0x50a880a5a085))).map Grid.toRows)
private def box36653_0_gram14_run8 : Option (Grid 11) := box36653_0_gram14_run8Rows.map Grid.ofRows
private theorem box36653_0_gram14_run8_eq : (box36653_0_gram14_run0.bind (run row36653Orientation.signs 3 0x50a880a5a085)) = box36653_0_gram14_run8 := by decide +kernel

private theorem box36653_0_gram14_run : box36653_0_gram12_right.bind (run row36653Orientation.signs 11 0x50a880a5a085a054a05254a850a8a28585a08210a083) = box36653_0_gram14_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x50a880a5a085a054a05254a850a8a28585a08210a083 box36653_0_gram14_run0_eq (box36653_0_gram14_run8_eq)

def box36653_0_gram14 : Tree 11 := .close 11 0x50a880a5a085a054a05254a850a8a28585a08210a083
private theorem box36653_0_gram14_checked : box36653_0_gram14.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram12_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram14_run (by decide +kernel)

def box36653_0_gram12 : Tree 11 := .split 4 0xa052a28582108150 0 8 (64583784694397) box36653_0_gram13 box36653_0_gram14
private theorem box36653_0_gram12_checked : box36653_0_gram12.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram11_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram12_run box36653_0_gram12_left_eq box36653_0_gram12_right_eq box36653_0_gram13_checked box36653_0_gram14_checked

private def box36653_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram11_right.bind (run row36653Orientation.signs 2 0xa052a285))).map Grid.toRows)
private def box36653_0_gram15_run0 : Option (Grid 11) := box36653_0_gram15_run0Rows.map Grid.ofRows
private theorem box36653_0_gram15_run0_eq : (box36653_0_gram11_right.bind (run row36653Orientation.signs 2 0xa052a285)) = box36653_0_gram15_run0 := by decide +kernel

private theorem box36653_0_gram15_run : box36653_0_gram11_right.bind (run row36653Orientation.signs 2 0xa052a285) = box36653_0_gram15_run0 :=
  box36653_0_gram15_run0_eq

private def box36653_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram15_run0 0 0 0 5 (64583784694397) false).map Grid.toRows)
private def box36653_0_gram15_left : Option (Grid 11) := box36653_0_gram15_leftRows.map Grid.ofRows
private theorem box36653_0_gram15_left_eq : splitChild? row36653Orientation.signs box36653_0_gram15_run0 0 0 0 5 (64583784694397) false = box36653_0_gram15_left := by decide +kernel

private def box36653_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram15_run0 0 0 0 5 (64583784694397) true).map Grid.toRows)
private def box36653_0_gram15_right : Option (Grid 11) := box36653_0_gram15_rightRows.map Grid.ofRows
private theorem box36653_0_gram15_right_eq : splitChild? row36653Orientation.signs box36653_0_gram15_run0 0 0 0 5 (64583784694397) true = box36653_0_gram15_right := by decide +kernel

private def box36653_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram15_left.bind (run row36653Orientation.signs 2 0xa08585a0))).map Grid.toRows)
private def box36653_0_gram16_run0 : Option (Grid 11) := box36653_0_gram16_run0Rows.map Grid.ofRows
private theorem box36653_0_gram16_run0_eq : (box36653_0_gram15_left.bind (run row36653Orientation.signs 2 0xa08585a0)) = box36653_0_gram16_run0 := by decide +kernel

private theorem box36653_0_gram16_run : box36653_0_gram15_left.bind (run row36653Orientation.signs 2 0xa08585a0) = box36653_0_gram16_run0 :=
  box36653_0_gram16_run0_eq

def box36653_0_gram16 : Tree 11 := .close 2 0xa08585a0
private theorem box36653_0_gram16_checked : box36653_0_gram16.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram15_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram16_run (by decide +kernel)

private def box36653_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram15_right.bind (run row36653Orientation.signs 2 0x81502150))).map Grid.toRows)
private def box36653_0_gram17_run0 : Option (Grid 11) := box36653_0_gram17_run0Rows.map Grid.ofRows
private theorem box36653_0_gram17_run0_eq : (box36653_0_gram15_right.bind (run row36653Orientation.signs 2 0x81502150)) = box36653_0_gram17_run0 := by decide +kernel

private theorem box36653_0_gram17_run : box36653_0_gram15_right.bind (run row36653Orientation.signs 2 0x81502150) = box36653_0_gram17_run0 :=
  box36653_0_gram17_run0_eq

private def box36653_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram17_run0 0 0 0 8 (64583784694397) false).map Grid.toRows)
private def box36653_0_gram17_left : Option (Grid 11) := box36653_0_gram17_leftRows.map Grid.ofRows
private theorem box36653_0_gram17_left_eq : splitChild? row36653Orientation.signs box36653_0_gram17_run0 0 0 0 8 (64583784694397) false = box36653_0_gram17_left := by decide +kernel

private def box36653_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram17_run0 0 0 0 8 (64583784694397) true).map Grid.toRows)
private def box36653_0_gram17_right : Option (Grid 11) := box36653_0_gram17_rightRows.map Grid.ofRows
private theorem box36653_0_gram17_right_eq : splitChild? row36653Orientation.signs box36653_0_gram17_run0 0 0 0 8 (64583784694397) true = box36653_0_gram17_right := by decide +kernel

private def box36653_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram17_left.bind (run row36653Orientation.signs 2 0xa08585a0))).map Grid.toRows)
private def box36653_0_gram18_run0 : Option (Grid 11) := box36653_0_gram18_run0Rows.map Grid.ofRows
private theorem box36653_0_gram18_run0_eq : (box36653_0_gram17_left.bind (run row36653Orientation.signs 2 0xa08585a0)) = box36653_0_gram18_run0 := by decide +kernel

private theorem box36653_0_gram18_run : box36653_0_gram17_left.bind (run row36653Orientation.signs 2 0xa08585a0) = box36653_0_gram18_run0 :=
  box36653_0_gram18_run0_eq

def box36653_0_gram18 : Tree 11 := .close 2 0xa08585a0
private theorem box36653_0_gram18_checked : box36653_0_gram18.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram17_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram18_run (by decide +kernel)

private def box36653_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram17_right.bind (run row36653Orientation.signs 5 0x80a5a085a052a2858210))).map Grid.toRows)
private def box36653_0_gram19_run0 : Option (Grid 11) := box36653_0_gram19_run0Rows.map Grid.ofRows
private theorem box36653_0_gram19_run0_eq : (box36653_0_gram17_right.bind (run row36653Orientation.signs 5 0x80a5a085a052a2858210)) = box36653_0_gram19_run0 := by decide +kernel

private theorem box36653_0_gram19_run : box36653_0_gram17_right.bind (run row36653Orientation.signs 5 0x80a5a085a052a2858210) = box36653_0_gram19_run0 :=
  box36653_0_gram19_run0_eq

def box36653_0_gram19 : Tree 11 := .close 5 0x80a5a085a052a2858210
private theorem box36653_0_gram19_checked : box36653_0_gram19.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram17_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram19_run (by decide +kernel)

def box36653_0_gram17 : Tree 11 := .split 2 0x81502150 0 8 (64583784694397) box36653_0_gram18 box36653_0_gram19
private theorem box36653_0_gram17_checked : box36653_0_gram17.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram15_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram17_run box36653_0_gram17_left_eq box36653_0_gram17_right_eq box36653_0_gram18_checked box36653_0_gram19_checked

def box36653_0_gram15 : Tree 11 := .split 2 0xa052a285 0 5 (64583784694397) box36653_0_gram16 box36653_0_gram17
private theorem box36653_0_gram15_checked : box36653_0_gram15.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram11_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram15_run box36653_0_gram15_left_eq box36653_0_gram15_right_eq box36653_0_gram16_checked box36653_0_gram17_checked

def box36653_0_gram11 : Tree 11 := .split 1 0xa083 5 8 (-142622073275568) box36653_0_gram12 box36653_0_gram15
private theorem box36653_0_gram11_checked : box36653_0_gram11.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram7_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram11_run box36653_0_gram11_left_eq box36653_0_gram11_right_eq box36653_0_gram12_checked box36653_0_gram15_checked

def box36653_0_gram7 : Tree 11 := .split 0 0x0 0 8 (38571021834007) box36653_0_gram8 box36653_0_gram11
private theorem box36653_0_gram7_checked : box36653_0_gram7.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram7_run box36653_0_gram7_left_eq box36653_0_gram7_right_eq box36653_0_gram8_checked box36653_0_gram11_checked

def box36653_0_gram3 : Tree 11 := .split 0 0x0 0 5 (38571021834007) box36653_0_gram4 box36653_0_gram7
private theorem box36653_0_gram3_checked : box36653_0_gram3.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram3_run box36653_0_gram3_left_eq box36653_0_gram3_right_eq box36653_0_gram4_checked box36653_0_gram7_checked

private theorem box36653_0_gram20_run : box36653_0_gram2_right.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram2_right :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram2_right

private def box36653_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram2_right 0 0 5 8 (-38571021834008) false).map Grid.toRows)
private def box36653_0_gram20_left : Option (Grid 11) := box36653_0_gram20_leftRows.map Grid.ofRows
private theorem box36653_0_gram20_left_eq : splitChild? row36653Orientation.signs box36653_0_gram2_right 0 0 5 8 (-38571021834008) false = box36653_0_gram20_left := by decide +kernel

private def box36653_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram2_right 0 0 5 8 (-38571021834008) true).map Grid.toRows)
private def box36653_0_gram20_right : Option (Grid 11) := box36653_0_gram20_rightRows.map Grid.ofRows
private theorem box36653_0_gram20_right_eq : splitChild? row36653Orientation.signs box36653_0_gram2_right 0 0 5 8 (-38571021834008) true = box36653_0_gram20_right := by decide +kernel

private def box36653_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram20_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_0_gram21_run0 : Option (Grid 11) := box36653_0_gram21_run0Rows.map Grid.ofRows
private theorem box36653_0_gram21_run0_eq : (box36653_0_gram20_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_0_gram21_run0 := by decide +kernel

private theorem box36653_0_gram21_run : box36653_0_gram20_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_0_gram21_run0 :=
  box36653_0_gram21_run0_eq

private def box36653_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram21_run0 0 0 0 5 (38571021834007) false).map Grid.toRows)
private def box36653_0_gram21_left : Option (Grid 11) := box36653_0_gram21_leftRows.map Grid.ofRows
private theorem box36653_0_gram21_left_eq : splitChild? row36653Orientation.signs box36653_0_gram21_run0 0 0 0 5 (38571021834007) false = box36653_0_gram21_left := by decide +kernel

private def box36653_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram21_run0 0 0 0 5 (38571021834007) true).map Grid.toRows)
private def box36653_0_gram21_right : Option (Grid 11) := box36653_0_gram21_rightRows.map Grid.ofRows
private theorem box36653_0_gram21_right_eq : splitChild? row36653Orientation.signs box36653_0_gram21_run0 0 0 0 5 (38571021834007) true = box36653_0_gram21_right := by decide +kernel

private def box36653_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram21_left.bind (run row36653Orientation.signs 8 0x5320321053a8a386a685315265323250532032105021318081502150312032108053502121505320))).map Grid.toRows)
private def box36653_0_gram22_run0 : Option (Grid 11) := box36653_0_gram22_run0Rows.map Grid.ofRows
private theorem box36653_0_gram22_run0_eq : (box36653_0_gram21_left.bind (run row36653Orientation.signs 8 0x5320321053a8a386a685315265323250532032105021318081502150312032108053502121505320)) = box36653_0_gram22_run0 := by decide +kernel

private def box36653_0_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram22_run0.bind (run row36653Orientation.signs 8 0x5320321053a8a386a6853152653232505320321050213180))).map Grid.toRows)
private def box36653_0_gram22_run8 : Option (Grid 11) := box36653_0_gram22_run8Rows.map Grid.ofRows
private theorem box36653_0_gram22_run8_eq : (box36653_0_gram22_run0.bind (run row36653Orientation.signs 8 0x5320321053a8a386a6853152653232505320321050213180)) = box36653_0_gram22_run8 := by decide +kernel

private def box36653_0_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram22_run8.bind (run row36653Orientation.signs 4 0x5320321053a8a386))).map Grid.toRows)
private def box36653_0_gram22_run16 : Option (Grid 11) := box36653_0_gram22_run16Rows.map Grid.ofRows
private theorem box36653_0_gram22_run16_eq : (box36653_0_gram22_run8.bind (run row36653Orientation.signs 4 0x5320321053a8a386)) = box36653_0_gram22_run16 := by decide +kernel

private theorem box36653_0_gram22_run : box36653_0_gram21_left.bind (run row36653Orientation.signs 20 0x5320321053a8a386a685315265323250532032105021318081502150312032108053502121505320) = box36653_0_gram22_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x5320321053a8a386a685315265323250532032105021318081502150312032108053502121505320 box36653_0_gram22_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x5320321053a8a386a6853152653232505320321050213180 box36653_0_gram22_run8_eq (box36653_0_gram22_run16_eq))

def box36653_0_gram22 : Tree 11 := .close 20 0x5320321053a8a386a685315265323250532032105021318081502150312032108053502121505320
private theorem box36653_0_gram22_checked : box36653_0_gram22.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram21_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram22_run (by decide +kernel)

private theorem box36653_0_gram23_run : box36653_0_gram21_right.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram21_right :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram21_right

private def box36653_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram21_right 0 0 0 8 (38571021834007) false).map Grid.toRows)
private def box36653_0_gram23_left : Option (Grid 11) := box36653_0_gram23_leftRows.map Grid.ofRows
private theorem box36653_0_gram23_left_eq : splitChild? row36653Orientation.signs box36653_0_gram21_right 0 0 0 8 (38571021834007) false = box36653_0_gram23_left := by decide +kernel

private def box36653_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram21_right 0 0 0 8 (38571021834007) true).map Grid.toRows)
private def box36653_0_gram23_right : Option (Grid 11) := box36653_0_gram23_rightRows.map Grid.ofRows
private theorem box36653_0_gram23_right_eq : splitChild? row36653Orientation.signs box36653_0_gram21_right 0 0 0 8 (38571021834007) true = box36653_0_gram23_right := by decide +kernel

private def box36653_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram23_left.bind (run row36653Orientation.signs 8 0x5320321053a8a36531656580612053a8a386a6856085653260325310321031808150))).map Grid.toRows)
private def box36653_0_gram24_run0 : Option (Grid 11) := box36653_0_gram24_run0Rows.map Grid.ofRows
private theorem box36653_0_gram24_run0_eq : (box36653_0_gram23_left.bind (run row36653Orientation.signs 8 0x5320321053a8a36531656580612053a8a386a6856085653260325310321031808150)) = box36653_0_gram24_run0 := by decide +kernel

private def box36653_0_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram24_run0.bind (run row36653Orientation.signs 8 0x5320321053a8a36531656580612053a8a386))).map Grid.toRows)
private def box36653_0_gram24_run8 : Option (Grid 11) := box36653_0_gram24_run8Rows.map Grid.ofRows
private theorem box36653_0_gram24_run8_eq : (box36653_0_gram24_run0.bind (run row36653Orientation.signs 8 0x5320321053a8a36531656580612053a8a386)) = box36653_0_gram24_run8 := by decide +kernel

private def box36653_0_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram24_run8.bind (run row36653Orientation.signs 1 0x5320))).map Grid.toRows)
private def box36653_0_gram24_run16 : Option (Grid 11) := box36653_0_gram24_run16Rows.map Grid.ofRows
private theorem box36653_0_gram24_run16_eq : (box36653_0_gram24_run8.bind (run row36653Orientation.signs 1 0x5320)) = box36653_0_gram24_run16 := by decide +kernel

private theorem box36653_0_gram24_run : box36653_0_gram23_left.bind (run row36653Orientation.signs 17 0x5320321053a8a36531656580612053a8a386a6856085653260325310321031808150) = box36653_0_gram24_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x5320321053a8a36531656580612053a8a386a6856085653260325310321031808150 box36653_0_gram24_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x5320321053a8a36531656580612053a8a386 box36653_0_gram24_run8_eq (box36653_0_gram24_run16_eq))

def box36653_0_gram24 : Tree 11 := .close 17 0x5320321053a8a36531656580612053a8a386a6856085653260325310321031808150
private theorem box36653_0_gram24_checked : box36653_0_gram24.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram23_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram24_run (by decide +kernel)

private theorem box36653_0_gram25_run : box36653_0_gram23_right.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram23_right :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram23_right

private def box36653_0_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram23_right 0 0 0 5 (64583784694397) false).map Grid.toRows)
private def box36653_0_gram25_left : Option (Grid 11) := box36653_0_gram25_leftRows.map Grid.ofRows
private theorem box36653_0_gram25_left_eq : splitChild? row36653Orientation.signs box36653_0_gram23_right 0 0 0 5 (64583784694397) false = box36653_0_gram25_left := by decide +kernel

private def box36653_0_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram23_right 0 0 0 5 (64583784694397) true).map Grid.toRows)
private def box36653_0_gram25_right : Option (Grid 11) := box36653_0_gram25_rightRows.map Grid.ofRows
private theorem box36653_0_gram25_right_eq : splitChild? row36653Orientation.signs box36653_0_gram23_right 0 0 0 5 (64583784694397) true = box36653_0_gram25_right := by decide +kernel

private def box36653_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram25_left.bind (run row36653Orientation.signs 8 0xa085a0838053a052853053203210a285318082508150))).map Grid.toRows)
private def box36653_0_gram26_run0 : Option (Grid 11) := box36653_0_gram26_run0Rows.map Grid.ofRows
private theorem box36653_0_gram26_run0_eq : (box36653_0_gram25_left.bind (run row36653Orientation.signs 8 0xa085a0838053a052853053203210a285318082508150)) = box36653_0_gram26_run0 := by decide +kernel

private def box36653_0_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram26_run0.bind (run row36653Orientation.signs 3 0xa085a0838053))).map Grid.toRows)
private def box36653_0_gram26_run8 : Option (Grid 11) := box36653_0_gram26_run8Rows.map Grid.ofRows
private theorem box36653_0_gram26_run8_eq : (box36653_0_gram26_run0.bind (run row36653Orientation.signs 3 0xa085a0838053)) = box36653_0_gram26_run8 := by decide +kernel

private theorem box36653_0_gram26_run : box36653_0_gram25_left.bind (run row36653Orientation.signs 11 0xa085a0838053a052853053203210a285318082508150) = box36653_0_gram26_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa085a0838053a052853053203210a285318082508150 box36653_0_gram26_run0_eq (box36653_0_gram26_run8_eq)

def box36653_0_gram26 : Tree 11 := .close 11 0xa085a0838053a052853053203210a285318082508150
private theorem box36653_0_gram26_checked : box36653_0_gram26.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram25_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram26_run (by decide +kernel)

private def box36653_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram25_right.bind (run row36653Orientation.signs 8 0xa085a08385a0a38080a5a085a0838053a05253805310a285318082508150))).map Grid.toRows)
private def box36653_0_gram27_run0 : Option (Grid 11) := box36653_0_gram27_run0Rows.map Grid.ofRows
private theorem box36653_0_gram27_run0_eq : (box36653_0_gram25_right.bind (run row36653Orientation.signs 8 0xa085a08385a0a38080a5a085a0838053a05253805310a285318082508150)) = box36653_0_gram27_run0 := by decide +kernel

private def box36653_0_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram27_run0.bind (run row36653Orientation.signs 7 0xa085a08385a0a38080a5a085a083))).map Grid.toRows)
private def box36653_0_gram27_run8 : Option (Grid 11) := box36653_0_gram27_run8Rows.map Grid.ofRows
private theorem box36653_0_gram27_run8_eq : (box36653_0_gram27_run0.bind (run row36653Orientation.signs 7 0xa085a08385a0a38080a5a085a083)) = box36653_0_gram27_run8 := by decide +kernel

private theorem box36653_0_gram27_run : box36653_0_gram25_right.bind (run row36653Orientation.signs 15 0xa085a08385a0a38080a5a085a0838053a05253805310a285318082508150) = box36653_0_gram27_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa085a08385a0a38080a5a085a0838053a05253805310a285318082508150 box36653_0_gram27_run0_eq (box36653_0_gram27_run8_eq)

def box36653_0_gram27 : Tree 11 := .close 15 0xa085a08385a0a38080a5a085a0838053a05253805310a285318082508150
private theorem box36653_0_gram27_checked : box36653_0_gram27.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram25_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram27_run (by decide +kernel)

def box36653_0_gram25 : Tree 11 := .split 0 0x0 0 5 (64583784694397) box36653_0_gram26 box36653_0_gram27
private theorem box36653_0_gram25_checked : box36653_0_gram25.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram23_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram25_run box36653_0_gram25_left_eq box36653_0_gram25_right_eq box36653_0_gram26_checked box36653_0_gram27_checked

def box36653_0_gram23 : Tree 11 := .split 0 0x0 0 8 (38571021834007) box36653_0_gram24 box36653_0_gram25
private theorem box36653_0_gram23_checked : box36653_0_gram23.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram21_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram23_run box36653_0_gram23_left_eq box36653_0_gram23_right_eq box36653_0_gram24_checked box36653_0_gram25_checked

def box36653_0_gram21 : Tree 11 := .split 1 0x53a8 0 5 (38571021834007) box36653_0_gram22 box36653_0_gram23
private theorem box36653_0_gram21_checked : box36653_0_gram21.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram20_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram21_run box36653_0_gram21_left_eq box36653_0_gram21_right_eq box36653_0_gram22_checked box36653_0_gram23_checked

private def box36653_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram20_right.bind (run row36653Orientation.signs 2 0x54a853a8))).map Grid.toRows)
private def box36653_0_gram28_run0 : Option (Grid 11) := box36653_0_gram28_run0Rows.map Grid.ofRows
private theorem box36653_0_gram28_run0_eq : (box36653_0_gram20_right.bind (run row36653Orientation.signs 2 0x54a853a8)) = box36653_0_gram28_run0 := by decide +kernel

private theorem box36653_0_gram28_run : box36653_0_gram20_right.bind (run row36653Orientation.signs 2 0x54a853a8) = box36653_0_gram28_run0 :=
  box36653_0_gram28_run0_eq

private def box36653_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram28_run0 0 0 0 5 (38571021834007) false).map Grid.toRows)
private def box36653_0_gram28_left : Option (Grid 11) := box36653_0_gram28_leftRows.map Grid.ofRows
private theorem box36653_0_gram28_left_eq : splitChild? row36653Orientation.signs box36653_0_gram28_run0 0 0 0 5 (38571021834007) false = box36653_0_gram28_left := by decide +kernel

private def box36653_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram28_run0 0 0 0 5 (38571021834007) true).map Grid.toRows)
private def box36653_0_gram28_right : Option (Grid 11) := box36653_0_gram28_rightRows.map Grid.ofRows
private theorem box36653_0_gram28_right_eq : splitChild? row36653Orientation.signs box36653_0_gram28_run0 0 0 0 5 (38571021834007) true = box36653_0_gram28_right := by decide +kernel

private def box36653_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram28_left.bind (run row36653Orientation.signs 8 0x315053203120321031525021325021505320312032103180815031208053502121505320))).map Grid.toRows)
private def box36653_0_gram29_run0 : Option (Grid 11) := box36653_0_gram29_run0Rows.map Grid.ofRows
private theorem box36653_0_gram29_run0_eq : (box36653_0_gram28_left.bind (run row36653Orientation.signs 8 0x315053203120321031525021325021505320312032103180815031208053502121505320)) = box36653_0_gram29_run0 := by decide +kernel

private def box36653_0_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram29_run0.bind (run row36653Orientation.signs 8 0x3150532031203210315250213250215053203120))).map Grid.toRows)
private def box36653_0_gram29_run8 : Option (Grid 11) := box36653_0_gram29_run8Rows.map Grid.ofRows
private theorem box36653_0_gram29_run8_eq : (box36653_0_gram29_run0.bind (run row36653Orientation.signs 8 0x3150532031203210315250213250215053203120)) = box36653_0_gram29_run8 := by decide +kernel

private def box36653_0_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram29_run8.bind (run row36653Orientation.signs 2 0x31505320))).map Grid.toRows)
private def box36653_0_gram29_run16 : Option (Grid 11) := box36653_0_gram29_run16Rows.map Grid.ofRows
private theorem box36653_0_gram29_run16_eq : (box36653_0_gram29_run8.bind (run row36653Orientation.signs 2 0x31505320)) = box36653_0_gram29_run16 := by decide +kernel

private theorem box36653_0_gram29_run : box36653_0_gram28_left.bind (run row36653Orientation.signs 18 0x315053203120321031525021325021505320312032103180815031208053502121505320) = box36653_0_gram29_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x315053203120321031525021325021505320312032103180815031208053502121505320 box36653_0_gram29_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x3150532031203210315250213250215053203120 box36653_0_gram29_run8_eq (box36653_0_gram29_run16_eq))

def box36653_0_gram29 : Tree 11 := .close 18 0x315053203120321031525021325021505320312032103180815031208053502121505320
private theorem box36653_0_gram29_checked : box36653_0_gram29.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram28_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram29_run (by decide +kernel)

private def box36653_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram28_right.bind (run row36653Orientation.signs 3 0xa052a2854051))).map Grid.toRows)
private def box36653_0_gram30_run0 : Option (Grid 11) := box36653_0_gram30_run0Rows.map Grid.ofRows
private theorem box36653_0_gram30_run0_eq : (box36653_0_gram28_right.bind (run row36653Orientation.signs 3 0xa052a2854051)) = box36653_0_gram30_run0 := by decide +kernel

private theorem box36653_0_gram30_run : box36653_0_gram28_right.bind (run row36653Orientation.signs 3 0xa052a2854051) = box36653_0_gram30_run0 :=
  box36653_0_gram30_run0_eq

private def box36653_0_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram30_run0 0 0 0 8 (38571021834007) false).map Grid.toRows)
private def box36653_0_gram30_left : Option (Grid 11) := box36653_0_gram30_leftRows.map Grid.ofRows
private theorem box36653_0_gram30_left_eq : splitChild? row36653Orientation.signs box36653_0_gram30_run0 0 0 0 8 (38571021834007) false = box36653_0_gram30_left := by decide +kernel

private def box36653_0_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram30_run0 0 0 0 8 (38571021834007) true).map Grid.toRows)
private def box36653_0_gram30_right : Option (Grid 11) := box36653_0_gram30_rightRows.map Grid.ofRows
private theorem box36653_0_gram30_right_eq : splitChild? row36653Orientation.signs box36653_0_gram30_run0 0 0 0 8 (38571021834007) true = box36653_0_gram30_right := by decide +kernel

private def box36653_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram30_left.bind (run row36653Orientation.signs 8 0x846064506540652050866085408580656532603254a140515480a18053103210408131808150))).map Grid.toRows)
private def box36653_0_gram31_run0 : Option (Grid 11) := box36653_0_gram31_run0Rows.map Grid.ofRows
private theorem box36653_0_gram31_run0_eq : (box36653_0_gram30_left.bind (run row36653Orientation.signs 8 0x846064506540652050866085408580656532603254a140515480a18053103210408131808150)) = box36653_0_gram31_run0 := by decide +kernel

private def box36653_0_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram31_run0.bind (run row36653Orientation.signs 8 0x846064506540652050866085408580656532603254a1))).map Grid.toRows)
private def box36653_0_gram31_run8 : Option (Grid 11) := box36653_0_gram31_run8Rows.map Grid.ofRows
private theorem box36653_0_gram31_run8_eq : (box36653_0_gram31_run0.bind (run row36653Orientation.signs 8 0x846064506540652050866085408580656532603254a1)) = box36653_0_gram31_run8 := by decide +kernel

private def box36653_0_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram31_run8.bind (run row36653Orientation.signs 3 0x846064506540))).map Grid.toRows)
private def box36653_0_gram31_run16 : Option (Grid 11) := box36653_0_gram31_run16Rows.map Grid.ofRows
private theorem box36653_0_gram31_run16_eq : (box36653_0_gram31_run8.bind (run row36653Orientation.signs 3 0x846064506540)) = box36653_0_gram31_run16 := by decide +kernel

private theorem box36653_0_gram31_run : box36653_0_gram30_left.bind (run row36653Orientation.signs 19 0x846064506540652050866085408580656532603254a140515480a18053103210408131808150) = box36653_0_gram31_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x846064506540652050866085408580656532603254a140515480a18053103210408131808150 box36653_0_gram31_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x846064506540652050866085408580656532603254a1 box36653_0_gram31_run8_eq (box36653_0_gram31_run16_eq))

def box36653_0_gram31 : Tree 11 := .close 19 0x846064506540652050866085408580656532603254a140515480a18053103210408131808150
private theorem box36653_0_gram31_checked : box36653_0_gram31.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram30_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram31_run (by decide +kernel)

private def box36653_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram30_right.bind (run row36653Orientation.signs 8 0xa051a15050a4a054a08354a1a340a154405154804380a08340515480))).map Grid.toRows)
private def box36653_0_gram32_run0 : Option (Grid 11) := box36653_0_gram32_run0Rows.map Grid.ofRows
private theorem box36653_0_gram32_run0_eq : (box36653_0_gram30_right.bind (run row36653Orientation.signs 8 0xa051a15050a4a054a08354a1a340a154405154804380a08340515480)) = box36653_0_gram32_run0 := by decide +kernel

private def box36653_0_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram32_run0.bind (run row36653Orientation.signs 6 0xa051a15050a4a054a08354a1))).map Grid.toRows)
private def box36653_0_gram32_run8 : Option (Grid 11) := box36653_0_gram32_run8Rows.map Grid.ofRows
private theorem box36653_0_gram32_run8_eq : (box36653_0_gram32_run0.bind (run row36653Orientation.signs 6 0xa051a15050a4a054a08354a1)) = box36653_0_gram32_run8 := by decide +kernel

private theorem box36653_0_gram32_run : box36653_0_gram30_right.bind (run row36653Orientation.signs 14 0xa051a15050a4a054a08354a1a340a154405154804380a08340515480) = box36653_0_gram32_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa051a15050a4a054a08354a1a340a154405154804380a08340515480 box36653_0_gram32_run0_eq (box36653_0_gram32_run8_eq)

def box36653_0_gram32 : Tree 11 := .close 14 0xa051a15050a4a054a08354a1a340a154405154804380a08340515480
private theorem box36653_0_gram32_checked : box36653_0_gram32.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram30_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram32_run (by decide +kernel)

def box36653_0_gram30 : Tree 11 := .split 3 0xa052a2854051 0 8 (38571021834007) box36653_0_gram31 box36653_0_gram32
private theorem box36653_0_gram30_checked : box36653_0_gram30.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram28_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram30_run box36653_0_gram30_left_eq box36653_0_gram30_right_eq box36653_0_gram31_checked box36653_0_gram32_checked

def box36653_0_gram28 : Tree 11 := .split 2 0x54a853a8 0 5 (38571021834007) box36653_0_gram29 box36653_0_gram30
private theorem box36653_0_gram28_checked : box36653_0_gram28.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram20_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram28_run box36653_0_gram28_left_eq box36653_0_gram28_right_eq box36653_0_gram29_checked box36653_0_gram30_checked

def box36653_0_gram20 : Tree 11 := .split 0 0x0 5 8 (-38571021834008) box36653_0_gram21 box36653_0_gram28
private theorem box36653_0_gram20_checked : box36653_0_gram20.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram20_run box36653_0_gram20_left_eq box36653_0_gram20_right_eq box36653_0_gram21_checked box36653_0_gram28_checked

def box36653_0_gram2 : Tree 11 := .split 0 0x0 5 8 (-90596547554788) box36653_0_gram3 box36653_0_gram20
private theorem box36653_0_gram2_checked : box36653_0_gram2.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram2_run box36653_0_gram2_left_eq box36653_0_gram2_right_eq box36653_0_gram3_checked box36653_0_gram20_checked

private theorem box36653_0_gram33_run : box36653_0_gram1_right.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram1_right :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram1_right

private def box36653_0_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram1_right 0 0 5 8 (-90596547554788) false).map Grid.toRows)
private def box36653_0_gram33_left : Option (Grid 11) := box36653_0_gram33_leftRows.map Grid.ofRows
private theorem box36653_0_gram33_left_eq : splitChild? row36653Orientation.signs box36653_0_gram1_right 0 0 5 8 (-90596547554788) false = box36653_0_gram33_left := by decide +kernel

private def box36653_0_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram1_right 0 0 5 8 (-90596547554788) true).map Grid.toRows)
private def box36653_0_gram33_right : Option (Grid 11) := box36653_0_gram33_rightRows.map Grid.ofRows
private theorem box36653_0_gram33_right_eq : splitChild? row36653Orientation.signs box36653_0_gram1_right 0 0 5 8 (-90596547554788) true = box36653_0_gram33_right := by decide +kernel

private def box36653_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram33_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_0_gram34_run0 : Option (Grid 11) := box36653_0_gram34_run0Rows.map Grid.ofRows
private theorem box36653_0_gram34_run0_eq : (box36653_0_gram33_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_0_gram34_run0 := by decide +kernel

private theorem box36653_0_gram34_run : box36653_0_gram33_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_0_gram34_run0 :=
  box36653_0_gram34_run0_eq

private def box36653_0_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram34_run0 0 0 0 8 (142622073275567) false).map Grid.toRows)
private def box36653_0_gram34_left : Option (Grid 11) := box36653_0_gram34_leftRows.map Grid.ofRows
private theorem box36653_0_gram34_left_eq : splitChild? row36653Orientation.signs box36653_0_gram34_run0 0 0 0 8 (142622073275567) false = box36653_0_gram34_left := by decide +kernel

private def box36653_0_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram34_run0 0 0 0 8 (142622073275567) true).map Grid.toRows)
private def box36653_0_gram34_right : Option (Grid 11) := box36653_0_gram34_rightRows.map Grid.ofRows
private theorem box36653_0_gram34_right_eq : splitChild? row36653Orientation.signs box36653_0_gram34_run0 0 0 0 8 (142622073275567) true = box36653_0_gram34_right := by decide +kernel

private def box36653_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram34_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_0_gram35_run0 : Option (Grid 11) := box36653_0_gram35_run0Rows.map Grid.ofRows
private theorem box36653_0_gram35_run0_eq : (box36653_0_gram34_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_0_gram35_run0 := by decide +kernel

private theorem box36653_0_gram35_run : box36653_0_gram34_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_0_gram35_run0 :=
  box36653_0_gram35_run0_eq

private def box36653_0_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram35_run0 0 0 0 5 (38571021834007) false).map Grid.toRows)
private def box36653_0_gram35_left : Option (Grid 11) := box36653_0_gram35_leftRows.map Grid.ofRows
private theorem box36653_0_gram35_left_eq : splitChild? row36653Orientation.signs box36653_0_gram35_run0 0 0 0 5 (38571021834007) false = box36653_0_gram35_left := by decide +kernel

private def box36653_0_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram35_run0 0 0 0 5 (38571021834007) true).map Grid.toRows)
private def box36653_0_gram35_right : Option (Grid 11) := box36653_0_gram35_rightRows.map Grid.ofRows
private theorem box36653_0_gram35_right_eq : splitChild? row36653Orientation.signs box36653_0_gram35_run0 0 0 0 5 (38571021834007) true = box36653_0_gram35_right := by decide +kernel

private def box36653_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram35_left.bind (run row36653Orientation.signs 5 0x53103180815050212150))).map Grid.toRows)
private def box36653_0_gram36_run0 : Option (Grid 11) := box36653_0_gram36_run0Rows.map Grid.ofRows
private theorem box36653_0_gram36_run0_eq : (box36653_0_gram35_left.bind (run row36653Orientation.signs 5 0x53103180815050212150)) = box36653_0_gram36_run0 := by decide +kernel

private theorem box36653_0_gram36_run : box36653_0_gram35_left.bind (run row36653Orientation.signs 5 0x53103180815050212150) = box36653_0_gram36_run0 :=
  box36653_0_gram36_run0_eq

private def box36653_0_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram36_run0 0 0 5 8 (-142622073275568) false).map Grid.toRows)
private def box36653_0_gram36_left : Option (Grid 11) := box36653_0_gram36_leftRows.map Grid.ofRows
private theorem box36653_0_gram36_left_eq : splitChild? row36653Orientation.signs box36653_0_gram36_run0 0 0 5 8 (-142622073275568) false = box36653_0_gram36_left := by decide +kernel

private def box36653_0_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram36_run0 0 0 5 8 (-142622073275568) true).map Grid.toRows)
private def box36653_0_gram36_right : Option (Grid 11) := box36653_0_gram36_rightRows.map Grid.ofRows
private theorem box36653_0_gram36_right_eq : splitChild? row36653Orientation.signs box36653_0_gram36_run0 0 0 5 8 (-142622073275568) true = box36653_0_gram36_right := by decide +kernel

private def box36653_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram36_left.bind (run row36653Orientation.signs 8 0xa054a083a052a34243805410421040a5a285a0528210321054a882a5))).map Grid.toRows)
private def box36653_0_gram37_run0 : Option (Grid 11) := box36653_0_gram37_run0Rows.map Grid.ofRows
private theorem box36653_0_gram37_run0_eq : (box36653_0_gram36_left.bind (run row36653Orientation.signs 8 0xa054a083a052a34243805410421040a5a285a0528210321054a882a5)) = box36653_0_gram37_run0 := by decide +kernel

private def box36653_0_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram37_run0.bind (run row36653Orientation.signs 6 0xa054a083a052a34243805410))).map Grid.toRows)
private def box36653_0_gram37_run8 : Option (Grid 11) := box36653_0_gram37_run8Rows.map Grid.ofRows
private theorem box36653_0_gram37_run8_eq : (box36653_0_gram37_run0.bind (run row36653Orientation.signs 6 0xa054a083a052a34243805410)) = box36653_0_gram37_run8 := by decide +kernel

private theorem box36653_0_gram37_run : box36653_0_gram36_left.bind (run row36653Orientation.signs 14 0xa054a083a052a34243805410421040a5a285a0528210321054a882a5) = box36653_0_gram37_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa054a083a052a34243805410421040a5a285a0528210321054a882a5 box36653_0_gram37_run0_eq (box36653_0_gram37_run8_eq)

def box36653_0_gram37 : Tree 11 := .close 14 0xa054a083a052a34243805410421040a5a285a0528210321054a882a5
private theorem box36653_0_gram37_checked : box36653_0_gram37.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram36_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram37_run (by decide +kernel)

private def box36653_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram36_right.bind (run row36653Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box36653_0_gram38_run0 : Option (Grid 11) := box36653_0_gram38_run0Rows.map Grid.ofRows
private theorem box36653_0_gram38_run0_eq : (box36653_0_gram36_right.bind (run row36653Orientation.signs 2 0x80535380)) = box36653_0_gram38_run0 := by decide +kernel

private theorem box36653_0_gram38_run : box36653_0_gram36_right.bind (run row36653Orientation.signs 2 0x80535380) = box36653_0_gram38_run0 :=
  box36653_0_gram38_run0_eq

def box36653_0_gram38 : Tree 11 := .close 2 0x80535380
private theorem box36653_0_gram38_checked : box36653_0_gram38.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram36_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram38_run (by decide +kernel)

def box36653_0_gram36 : Tree 11 := .split 5 0x53103180815050212150 5 8 (-142622073275568) box36653_0_gram37 box36653_0_gram38
private theorem box36653_0_gram36_checked : box36653_0_gram36.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram35_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram36_run box36653_0_gram36_left_eq box36653_0_gram36_right_eq box36653_0_gram37_checked box36653_0_gram38_checked

private theorem box36653_0_gram39_run : box36653_0_gram35_right.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram35_right :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram35_right

private def box36653_0_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram35_right 0 0 5 8 (-142622073275568) false).map Grid.toRows)
private def box36653_0_gram39_left : Option (Grid 11) := box36653_0_gram39_leftRows.map Grid.ofRows
private theorem box36653_0_gram39_left_eq : splitChild? row36653Orientation.signs box36653_0_gram35_right 0 0 5 8 (-142622073275568) false = box36653_0_gram39_left := by decide +kernel

private def box36653_0_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram35_right 0 0 5 8 (-142622073275568) true).map Grid.toRows)
private def box36653_0_gram39_right : Option (Grid 11) := box36653_0_gram39_rightRows.map Grid.ofRows
private theorem box36653_0_gram39_right_eq : splitChild? row36653Orientation.signs box36653_0_gram35_right 0 0 5 8 (-142622073275568) true = box36653_0_gram39_right := by decide +kernel

private def box36653_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram39_left.bind (run row36653Orientation.signs 7 0x5310a285318065a854a882a581a5))).map Grid.toRows)
private def box36653_0_gram40_run0 : Option (Grid 11) := box36653_0_gram40_run0Rows.map Grid.ofRows
private theorem box36653_0_gram40_run0_eq : (box36653_0_gram39_left.bind (run row36653Orientation.signs 7 0x5310a285318065a854a882a581a5)) = box36653_0_gram40_run0 := by decide +kernel

private theorem box36653_0_gram40_run : box36653_0_gram39_left.bind (run row36653Orientation.signs 7 0x5310a285318065a854a882a581a5) = box36653_0_gram40_run0 :=
  box36653_0_gram40_run0_eq

private def box36653_0_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram40_run0 0 0 0 5 (64583784694397) false).map Grid.toRows)
private def box36653_0_gram40_left : Option (Grid 11) := box36653_0_gram40_leftRows.map Grid.ofRows
private theorem box36653_0_gram40_left_eq : splitChild? row36653Orientation.signs box36653_0_gram40_run0 0 0 0 5 (64583784694397) false = box36653_0_gram40_left := by decide +kernel

private def box36653_0_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram40_run0 0 0 0 5 (64583784694397) true).map Grid.toRows)
private def box36653_0_gram40_right : Option (Grid 11) := box36653_0_gram40_rightRows.map Grid.ofRows
private theorem box36653_0_gram40_right_eq : splitChild? row36653Orientation.signs box36653_0_gram40_run0 0 0 0 5 (64583784694397) true = box36653_0_gram40_right := by decide +kernel

private def box36653_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram40_left.bind (run row36653Orientation.signs 8 0xa083a342438080a5a254a05454104210321040a5a05240512150))).map Grid.toRows)
private def box36653_0_gram41_run0 : Option (Grid 11) := box36653_0_gram41_run0Rows.map Grid.ofRows
private theorem box36653_0_gram41_run0_eq : (box36653_0_gram40_left.bind (run row36653Orientation.signs 8 0xa083a342438080a5a254a05454104210321040a5a05240512150)) = box36653_0_gram41_run0 := by decide +kernel

private def box36653_0_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram41_run0.bind (run row36653Orientation.signs 5 0xa083a342438080a5a254))).map Grid.toRows)
private def box36653_0_gram41_run8 : Option (Grid 11) := box36653_0_gram41_run8Rows.map Grid.ofRows
private theorem box36653_0_gram41_run8_eq : (box36653_0_gram41_run0.bind (run row36653Orientation.signs 5 0xa083a342438080a5a254)) = box36653_0_gram41_run8 := by decide +kernel

private theorem box36653_0_gram41_run : box36653_0_gram40_left.bind (run row36653Orientation.signs 13 0xa083a342438080a5a254a05454104210321040a5a05240512150) = box36653_0_gram41_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa083a342438080a5a254a05454104210321040a5a05240512150 box36653_0_gram41_run0_eq (box36653_0_gram41_run8_eq)

def box36653_0_gram41 : Tree 11 := .close 13 0xa083a342438080a5a254a05454104210321040a5a05240512150
private theorem box36653_0_gram41_checked : box36653_0_gram41.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram40_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram41_run (by decide +kernel)

private def box36653_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram40_right.bind (run row36653Orientation.signs 8 0xa054a052a28553603260821060522150))).map Grid.toRows)
private def box36653_0_gram42_run0 : Option (Grid 11) := box36653_0_gram42_run0Rows.map Grid.ofRows
private theorem box36653_0_gram42_run0_eq : (box36653_0_gram40_right.bind (run row36653Orientation.signs 8 0xa054a052a28553603260821060522150)) = box36653_0_gram42_run0 := by decide +kernel

private theorem box36653_0_gram42_run : box36653_0_gram40_right.bind (run row36653Orientation.signs 8 0xa054a052a28553603260821060522150) = box36653_0_gram42_run0 :=
  box36653_0_gram42_run0_eq

private def box36653_0_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram42_run0 0 0 0 8 (116609310415177) false).map Grid.toRows)
private def box36653_0_gram42_left : Option (Grid 11) := box36653_0_gram42_leftRows.map Grid.ofRows
private theorem box36653_0_gram42_left_eq : splitChild? row36653Orientation.signs box36653_0_gram42_run0 0 0 0 8 (116609310415177) false = box36653_0_gram42_left := by decide +kernel

private def box36653_0_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram42_run0 0 0 0 8 (116609310415177) true).map Grid.toRows)
private def box36653_0_gram42_right : Option (Grid 11) := box36653_0_gram42_rightRows.map Grid.ofRows
private theorem box36653_0_gram42_right_eq : splitChild? row36653Orientation.signs box36653_0_gram42_run0 0 0 0 8 (116609310415177) true = box36653_0_gram42_right := by decide +kernel

private def box36653_0_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram42_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_0_gram43_run0 : Option (Grid 11) := box36653_0_gram43_run0Rows.map Grid.ofRows
private theorem box36653_0_gram43_run0_eq : (box36653_0_gram42_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_0_gram43_run0 := by decide +kernel

private theorem box36653_0_gram43_run : box36653_0_gram42_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_0_gram43_run0 :=
  box36653_0_gram43_run0_eq

private def box36653_0_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram43_run0 0 0 5 8 (-168634836135958) false).map Grid.toRows)
private def box36653_0_gram43_left : Option (Grid 11) := box36653_0_gram43_leftRows.map Grid.ofRows
private theorem box36653_0_gram43_left_eq : splitChild? row36653Orientation.signs box36653_0_gram43_run0 0 0 5 8 (-168634836135958) false = box36653_0_gram43_left := by decide +kernel

private def box36653_0_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram43_run0 0 0 5 8 (-168634836135958) true).map Grid.toRows)
private def box36653_0_gram43_right : Option (Grid 11) := box36653_0_gram43_rightRows.map Grid.ofRows
private theorem box36653_0_gram43_right_eq : splitChild? row36653Orientation.signs box36653_0_gram43_run0 0 0 5 8 (-168634836135958) true = box36653_0_gram43_right := by decide +kernel

private def box36653_0_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram43_left.bind (run row36653Orientation.signs 3 0xa083a360a685))).map Grid.toRows)
private def box36653_0_gram44_run0 : Option (Grid 11) := box36653_0_gram44_run0Rows.map Grid.ofRows
private theorem box36653_0_gram44_run0_eq : (box36653_0_gram43_left.bind (run row36653Orientation.signs 3 0xa083a360a685)) = box36653_0_gram44_run0 := by decide +kernel

private theorem box36653_0_gram44_run : box36653_0_gram43_left.bind (run row36653Orientation.signs 3 0xa083a360a685) = box36653_0_gram44_run0 :=
  box36653_0_gram44_run0_eq

def box36653_0_gram44 : Tree 11 := .close 3 0xa083a360a685
private theorem box36653_0_gram44_checked : box36653_0_gram44.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram43_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram44_run (by decide +kernel)

private def box36653_0_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram43_right.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_0_gram45_run0 : Option (Grid 11) := box36653_0_gram45_run0Rows.map Grid.ofRows
private theorem box36653_0_gram45_run0_eq : (box36653_0_gram43_right.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_0_gram45_run0 := by decide +kernel

private theorem box36653_0_gram45_run : box36653_0_gram43_right.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_0_gram45_run0 :=
  box36653_0_gram45_run0_eq

def box36653_0_gram45 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_0_gram45_checked : box36653_0_gram45.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram43_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram45_run (by decide +kernel)

def box36653_0_gram43 : Tree 11 := .split 1 0xa083 5 8 (-168634836135958) box36653_0_gram44 box36653_0_gram45
private theorem box36653_0_gram43_checked : box36653_0_gram43.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram42_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram43_run box36653_0_gram43_left_eq box36653_0_gram43_right_eq box36653_0_gram44_checked box36653_0_gram45_checked

private def box36653_0_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram42_right.bind (run row36653Orientation.signs 1 0x8210))).map Grid.toRows)
private def box36653_0_gram46_run0 : Option (Grid 11) := box36653_0_gram46_run0Rows.map Grid.ofRows
private theorem box36653_0_gram46_run0_eq : (box36653_0_gram42_right.bind (run row36653Orientation.signs 1 0x8210)) = box36653_0_gram46_run0 := by decide +kernel

private theorem box36653_0_gram46_run : box36653_0_gram42_right.bind (run row36653Orientation.signs 1 0x8210) = box36653_0_gram46_run0 :=
  box36653_0_gram46_run0_eq

private def box36653_0_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram46_run0 0 0 5 8 (-168634836135958) false).map Grid.toRows)
private def box36653_0_gram46_left : Option (Grid 11) := box36653_0_gram46_leftRows.map Grid.ofRows
private theorem box36653_0_gram46_left_eq : splitChild? row36653Orientation.signs box36653_0_gram46_run0 0 0 5 8 (-168634836135958) false = box36653_0_gram46_left := by decide +kernel

private def box36653_0_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram46_run0 0 0 5 8 (-168634836135958) true).map Grid.toRows)
private def box36653_0_gram46_right : Option (Grid 11) := box36653_0_gram46_rightRows.map Grid.ofRows
private theorem box36653_0_gram46_right_eq : splitChild? row36653Orientation.signs box36653_0_gram46_run0 0 0 5 8 (-168634836135958) true = box36653_0_gram46_right := by decide +kernel

private def box36653_0_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram46_left.bind (run row36653Orientation.signs 8 0xa650a630653053a8a054a0836052a3424380421065a854a8428682a5a685a2854085))).map Grid.toRows)
private def box36653_0_gram47_run0 : Option (Grid 11) := box36653_0_gram47_run0Rows.map Grid.ofRows
private theorem box36653_0_gram47_run0_eq : (box36653_0_gram46_left.bind (run row36653Orientation.signs 8 0xa650a630653053a8a054a0836052a3424380421065a854a8428682a5a685a2854085)) = box36653_0_gram47_run0 := by decide +kernel

private def box36653_0_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram47_run0.bind (run row36653Orientation.signs 8 0xa650a630653053a8a054a0836052a3424380))).map Grid.toRows)
private def box36653_0_gram47_run8 : Option (Grid 11) := box36653_0_gram47_run8Rows.map Grid.ofRows
private theorem box36653_0_gram47_run8_eq : (box36653_0_gram47_run0.bind (run row36653Orientation.signs 8 0xa650a630653053a8a054a0836052a3424380)) = box36653_0_gram47_run8 := by decide +kernel

private def box36653_0_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram47_run8.bind (run row36653Orientation.signs 1 0xa650))).map Grid.toRows)
private def box36653_0_gram47_run16 : Option (Grid 11) := box36653_0_gram47_run16Rows.map Grid.ofRows
private theorem box36653_0_gram47_run16_eq : (box36653_0_gram47_run8.bind (run row36653Orientation.signs 1 0xa650)) = box36653_0_gram47_run16 := by decide +kernel

private theorem box36653_0_gram47_run : box36653_0_gram46_left.bind (run row36653Orientation.signs 17 0xa650a630653053a8a054a0836052a3424380421065a854a8428682a5a685a2854085) = box36653_0_gram47_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0xa650a630653053a8a054a0836052a3424380421065a854a8428682a5a685a2854085 box36653_0_gram47_run0_eq (run_from_eq row36653Orientation.signs 8 1 0xa650a630653053a8a054a0836052a3424380 box36653_0_gram47_run8_eq (box36653_0_gram47_run16_eq))

def box36653_0_gram47 : Tree 11 := .close 17 0xa650a630653053a8a054a0836052a3424380421065a854a8428682a5a685a2854085
private theorem box36653_0_gram47_checked : box36653_0_gram47.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram46_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram47_run (by decide +kernel)

private def box36653_0_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram46_right.bind (run row36653Orientation.signs 8 0xa830a320a085a0835083a3623251315053a8a386a685a2855380318082508150))).map Grid.toRows)
private def box36653_0_gram48_run0 : Option (Grid 11) := box36653_0_gram48_run0Rows.map Grid.ofRows
private theorem box36653_0_gram48_run0_eq : (box36653_0_gram46_right.bind (run row36653Orientation.signs 8 0xa830a320a085a0835083a3623251315053a8a386a685a2855380318082508150)) = box36653_0_gram48_run0 := by decide +kernel

private def box36653_0_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram48_run0.bind (run row36653Orientation.signs 8 0xa830a320a085a0835083a36232513150))).map Grid.toRows)
private def box36653_0_gram48_run8 : Option (Grid 11) := box36653_0_gram48_run8Rows.map Grid.ofRows
private theorem box36653_0_gram48_run8_eq : (box36653_0_gram48_run0.bind (run row36653Orientation.signs 8 0xa830a320a085a0835083a36232513150)) = box36653_0_gram48_run8 := by decide +kernel

private theorem box36653_0_gram48_run : box36653_0_gram46_right.bind (run row36653Orientation.signs 16 0xa830a320a085a0835083a3623251315053a8a386a685a2855380318082508150) = box36653_0_gram48_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0xa830a320a085a0835083a3623251315053a8a386a685a2855380318082508150 box36653_0_gram48_run0_eq (box36653_0_gram48_run8_eq)

def box36653_0_gram48 : Tree 11 := .close 16 0xa830a320a085a0835083a3623251315053a8a386a685a2855380318082508150
private theorem box36653_0_gram48_checked : box36653_0_gram48.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram46_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram48_run (by decide +kernel)

def box36653_0_gram46 : Tree 11 := .split 1 0x8210 5 8 (-168634836135958) box36653_0_gram47 box36653_0_gram48
private theorem box36653_0_gram46_checked : box36653_0_gram46.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram42_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram46_run box36653_0_gram46_left_eq box36653_0_gram46_right_eq box36653_0_gram47_checked box36653_0_gram48_checked

def box36653_0_gram42 : Tree 11 := .split 8 0xa054a052a28553603260821060522150 0 8 (116609310415177) box36653_0_gram43 box36653_0_gram46
private theorem box36653_0_gram42_checked : box36653_0_gram42.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram40_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram42_run box36653_0_gram42_left_eq box36653_0_gram42_right_eq box36653_0_gram43_checked box36653_0_gram46_checked

def box36653_0_gram40 : Tree 11 := .split 7 0x5310a285318065a854a882a581a5 0 5 (64583784694397) box36653_0_gram41 box36653_0_gram42
private theorem box36653_0_gram40_checked : box36653_0_gram40.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram39_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram40_run box36653_0_gram40_left_eq box36653_0_gram40_right_eq box36653_0_gram41_checked box36653_0_gram42_checked

private def box36653_0_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram39_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_0_gram49_run0 : Option (Grid 11) := box36653_0_gram49_run0Rows.map Grid.ofRows
private theorem box36653_0_gram49_run0_eq : (box36653_0_gram39_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_0_gram49_run0 := by decide +kernel

private theorem box36653_0_gram49_run : box36653_0_gram39_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_0_gram49_run0 :=
  box36653_0_gram49_run0_eq

private def box36653_0_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram49_run0 0 0 0 5 (64583784694397) false).map Grid.toRows)
private def box36653_0_gram49_left : Option (Grid 11) := box36653_0_gram49_leftRows.map Grid.ofRows
private theorem box36653_0_gram49_left_eq : splitChild? row36653Orientation.signs box36653_0_gram49_run0 0 0 0 5 (64583784694397) false = box36653_0_gram49_left := by decide +kernel

private def box36653_0_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram49_run0 0 0 0 5 (64583784694397) true).map Grid.toRows)
private def box36653_0_gram49_right : Option (Grid 11) := box36653_0_gram49_rightRows.map Grid.ofRows
private theorem box36653_0_gram49_right_eq : splitChild? row36653Orientation.signs box36653_0_gram49_run0 0 0 0 5 (64583784694397) true = box36653_0_gram49_right := by decide +kernel

private def box36653_0_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram49_left.bind (run row36653Orientation.signs 4 0xa052a28582108150))).map Grid.toRows)
private def box36653_0_gram50_run0 : Option (Grid 11) := box36653_0_gram50_run0Rows.map Grid.ofRows
private theorem box36653_0_gram50_run0_eq : (box36653_0_gram49_left.bind (run row36653Orientation.signs 4 0xa052a28582108150)) = box36653_0_gram50_run0 := by decide +kernel

private theorem box36653_0_gram50_run : box36653_0_gram49_left.bind (run row36653Orientation.signs 4 0xa052a28582108150) = box36653_0_gram50_run0 :=
  box36653_0_gram50_run0_eq

private def box36653_0_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram50_run0 0 0 0 8 (116609310415177) false).map Grid.toRows)
private def box36653_0_gram50_left : Option (Grid 11) := box36653_0_gram50_leftRows.map Grid.ofRows
private theorem box36653_0_gram50_left_eq : splitChild? row36653Orientation.signs box36653_0_gram50_run0 0 0 0 8 (116609310415177) false = box36653_0_gram50_left := by decide +kernel

private def box36653_0_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram50_run0 0 0 0 8 (116609310415177) true).map Grid.toRows)
private def box36653_0_gram50_right : Option (Grid 11) := box36653_0_gram50_rightRows.map Grid.ofRows
private theorem box36653_0_gram50_right_eq : splitChild? row36653Orientation.signs box36653_0_gram50_run0 0 0 0 8 (116609310415177) true = box36653_0_gram50_right := by decide +kernel

private def box36653_0_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram50_left.bind (run row36653Orientation.signs 8 0x53808530531050a880a5a08331808150))).map Grid.toRows)
private def box36653_0_gram51_run0 : Option (Grid 11) := box36653_0_gram51_run0Rows.map Grid.ofRows
private theorem box36653_0_gram51_run0_eq : (box36653_0_gram50_left.bind (run row36653Orientation.signs 8 0x53808530531050a880a5a08331808150)) = box36653_0_gram51_run0 := by decide +kernel

private theorem box36653_0_gram51_run : box36653_0_gram50_left.bind (run row36653Orientation.signs 8 0x53808530531050a880a5a08331808150) = box36653_0_gram51_run0 :=
  box36653_0_gram51_run0_eq

def box36653_0_gram51 : Tree 11 := .close 8 0x53808530531050a880a5a08331808150
private theorem box36653_0_gram51_checked : box36653_0_gram51.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram50_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram51_run (by decide +kernel)

private def box36653_0_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram50_right.bind (run row36653Orientation.signs 4 0x8053538053103180))).map Grid.toRows)
private def box36653_0_gram52_run0 : Option (Grid 11) := box36653_0_gram52_run0Rows.map Grid.ofRows
private theorem box36653_0_gram52_run0_eq : (box36653_0_gram50_right.bind (run row36653Orientation.signs 4 0x8053538053103180)) = box36653_0_gram52_run0 := by decide +kernel

private theorem box36653_0_gram52_run : box36653_0_gram50_right.bind (run row36653Orientation.signs 4 0x8053538053103180) = box36653_0_gram52_run0 :=
  box36653_0_gram52_run0_eq

def box36653_0_gram52 : Tree 11 := .close 4 0x8053538053103180
private theorem box36653_0_gram52_checked : box36653_0_gram52.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram50_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram52_run (by decide +kernel)

def box36653_0_gram50 : Tree 11 := .split 4 0xa052a28582108150 0 8 (116609310415177) box36653_0_gram51 box36653_0_gram52
private theorem box36653_0_gram50_checked : box36653_0_gram50.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram49_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram50_run box36653_0_gram50_left_eq box36653_0_gram50_right_eq box36653_0_gram51_checked box36653_0_gram52_checked

private theorem box36653_0_gram53_run : box36653_0_gram49_right.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram49_right :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram49_right

private def box36653_0_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram49_right 0 0 0 8 (116609310415177) false).map Grid.toRows)
private def box36653_0_gram53_left : Option (Grid 11) := box36653_0_gram53_leftRows.map Grid.ofRows
private theorem box36653_0_gram53_left_eq : splitChild? row36653Orientation.signs box36653_0_gram49_right 0 0 0 8 (116609310415177) false = box36653_0_gram53_left := by decide +kernel

private def box36653_0_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram49_right 0 0 0 8 (116609310415177) true).map Grid.toRows)
private def box36653_0_gram53_right : Option (Grid 11) := box36653_0_gram53_rightRows.map Grid.ofRows
private theorem box36653_0_gram53_right_eq : splitChild? row36653Orientation.signs box36653_0_gram49_right 0 0 0 8 (116609310415177) true = box36653_0_gram53_right := by decide +kernel

private def box36653_0_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram53_left.bind (run row36653Orientation.signs 6 0xa052a2855310821031808150))).map Grid.toRows)
private def box36653_0_gram54_run0 : Option (Grid 11) := box36653_0_gram54_run0Rows.map Grid.ofRows
private theorem box36653_0_gram54_run0_eq : (box36653_0_gram53_left.bind (run row36653Orientation.signs 6 0xa052a2855310821031808150)) = box36653_0_gram54_run0 := by decide +kernel

private theorem box36653_0_gram54_run : box36653_0_gram53_left.bind (run row36653Orientation.signs 6 0xa052a2855310821031808150) = box36653_0_gram54_run0 :=
  box36653_0_gram54_run0_eq

private def box36653_0_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram54_run0 0 0 5 8 (-116609310415178) false).map Grid.toRows)
private def box36653_0_gram54_left : Option (Grid 11) := box36653_0_gram54_leftRows.map Grid.ofRows
private theorem box36653_0_gram54_left_eq : splitChild? row36653Orientation.signs box36653_0_gram54_run0 0 0 5 8 (-116609310415178) false = box36653_0_gram54_left := by decide +kernel

private def box36653_0_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram54_run0 0 0 5 8 (-116609310415178) true).map Grid.toRows)
private def box36653_0_gram54_right : Option (Grid 11) := box36653_0_gram54_rightRows.map Grid.ofRows
private theorem box36653_0_gram54_right_eq : splitChild? row36653Orientation.signs box36653_0_gram54_run0 0 0 5 8 (-116609310415178) true = box36653_0_gram54_right := by decide +kernel

private def box36653_0_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram54_left.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_0_gram55_run0 : Option (Grid 11) := box36653_0_gram55_run0Rows.map Grid.ofRows
private theorem box36653_0_gram55_run0_eq : (box36653_0_gram54_left.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_0_gram55_run0 := by decide +kernel

private theorem box36653_0_gram55_run : box36653_0_gram54_left.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_0_gram55_run0 :=
  box36653_0_gram55_run0_eq

def box36653_0_gram55 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_0_gram55_checked : box36653_0_gram55.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram54_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram55_run (by decide +kernel)

private def box36653_0_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram54_right.bind (run row36653Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box36653_0_gram56_run0 : Option (Grid 11) := box36653_0_gram56_run0Rows.map Grid.ofRows
private theorem box36653_0_gram56_run0_eq : (box36653_0_gram54_right.bind (run row36653Orientation.signs 2 0x80535380)) = box36653_0_gram56_run0 := by decide +kernel

private theorem box36653_0_gram56_run : box36653_0_gram54_right.bind (run row36653Orientation.signs 2 0x80535380) = box36653_0_gram56_run0 :=
  box36653_0_gram56_run0_eq

def box36653_0_gram56 : Tree 11 := .close 2 0x80535380
private theorem box36653_0_gram56_checked : box36653_0_gram56.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram54_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram56_run (by decide +kernel)

def box36653_0_gram54 : Tree 11 := .split 6 0xa052a2855310821031808150 5 8 (-116609310415178) box36653_0_gram55 box36653_0_gram56
private theorem box36653_0_gram54_checked : box36653_0_gram54.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram53_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram54_run box36653_0_gram54_left_eq box36653_0_gram54_right_eq box36653_0_gram55_checked box36653_0_gram56_checked

private def box36653_0_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram53_right.bind (run row36653Orientation.signs 8 0x8350853053a85380853050835380531031808150))).map Grid.toRows)
private def box36653_0_gram57_run0 : Option (Grid 11) := box36653_0_gram57_run0Rows.map Grid.ofRows
private theorem box36653_0_gram57_run0_eq : (box36653_0_gram53_right.bind (run row36653Orientation.signs 8 0x8350853053a85380853050835380531031808150)) = box36653_0_gram57_run0 := by decide +kernel

private def box36653_0_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram57_run0.bind (run row36653Orientation.signs 2 0x83508530))).map Grid.toRows)
private def box36653_0_gram57_run8 : Option (Grid 11) := box36653_0_gram57_run8Rows.map Grid.ofRows
private theorem box36653_0_gram57_run8_eq : (box36653_0_gram57_run0.bind (run row36653Orientation.signs 2 0x83508530)) = box36653_0_gram57_run8 := by decide +kernel

private theorem box36653_0_gram57_run : box36653_0_gram53_right.bind (run row36653Orientation.signs 10 0x8350853053a85380853050835380531031808150) = box36653_0_gram57_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x8350853053a85380853050835380531031808150 box36653_0_gram57_run0_eq (box36653_0_gram57_run8_eq)

def box36653_0_gram57 : Tree 11 := .close 10 0x8350853053a85380853050835380531031808150
private theorem box36653_0_gram57_checked : box36653_0_gram57.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram53_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram57_run (by decide +kernel)

def box36653_0_gram53 : Tree 11 := .split 0 0x0 0 8 (116609310415177) box36653_0_gram54 box36653_0_gram57
private theorem box36653_0_gram53_checked : box36653_0_gram53.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram49_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram53_run box36653_0_gram53_left_eq box36653_0_gram53_right_eq box36653_0_gram54_checked box36653_0_gram57_checked

def box36653_0_gram49 : Tree 11 := .split 1 0x53a8 0 5 (64583784694397) box36653_0_gram50 box36653_0_gram53
private theorem box36653_0_gram49_checked : box36653_0_gram49.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram39_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram49_run box36653_0_gram49_left_eq box36653_0_gram49_right_eq box36653_0_gram50_checked box36653_0_gram53_checked

def box36653_0_gram39 : Tree 11 := .split 0 0x0 5 8 (-142622073275568) box36653_0_gram40 box36653_0_gram49
private theorem box36653_0_gram39_checked : box36653_0_gram39.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram35_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram39_run box36653_0_gram39_left_eq box36653_0_gram39_right_eq box36653_0_gram40_checked box36653_0_gram49_checked

def box36653_0_gram35 : Tree 11 := .split 1 0xa083 0 5 (38571021834007) box36653_0_gram36 box36653_0_gram39
private theorem box36653_0_gram35_checked : box36653_0_gram35.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram34_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram35_run box36653_0_gram35_left_eq box36653_0_gram35_right_eq box36653_0_gram36_checked box36653_0_gram39_checked

private def box36653_0_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram34_right.bind (run row36653Orientation.signs 8 0x40834380408343808210608340838130))).map Grid.toRows)
private def box36653_0_gram58_run0 : Option (Grid 11) := box36653_0_gram58_run0Rows.map Grid.ofRows
private theorem box36653_0_gram58_run0_eq : (box36653_0_gram34_right.bind (run row36653Orientation.signs 8 0x40834380408343808210608340838130)) = box36653_0_gram58_run0 := by decide +kernel

private theorem box36653_0_gram58_run : box36653_0_gram34_right.bind (run row36653Orientation.signs 8 0x40834380408343808210608340838130) = box36653_0_gram58_run0 :=
  box36653_0_gram58_run0_eq

private def box36653_0_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram58_run0 0 0 0 5 (38571021834007) false).map Grid.toRows)
private def box36653_0_gram58_left : Option (Grid 11) := box36653_0_gram58_leftRows.map Grid.ofRows
private theorem box36653_0_gram58_left_eq : splitChild? row36653Orientation.signs box36653_0_gram58_run0 0 0 0 5 (38571021834007) false = box36653_0_gram58_left := by decide +kernel

private def box36653_0_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram58_run0 0 0 0 5 (38571021834007) true).map Grid.toRows)
private def box36653_0_gram58_right : Option (Grid 11) := box36653_0_gram58_rightRows.map Grid.ofRows
private theorem box36653_0_gram58_right_eq : splitChild? row36653Orientation.signs box36653_0_gram58_run0 0 0 0 5 (38571021834007) true = box36653_0_gram58_right := by decide +kernel

private def box36653_0_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram58_left.bind (run row36653Orientation.signs 8 0x536050212150532032105021318081502150))).map Grid.toRows)
private def box36653_0_gram59_run0 : Option (Grid 11) := box36653_0_gram59_run0Rows.map Grid.ofRows
private theorem box36653_0_gram59_run0_eq : (box36653_0_gram58_left.bind (run row36653Orientation.signs 8 0x536050212150532032105021318081502150)) = box36653_0_gram59_run0 := by decide +kernel

private def box36653_0_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram59_run0.bind (run row36653Orientation.signs 1 0x5360))).map Grid.toRows)
private def box36653_0_gram59_run8 : Option (Grid 11) := box36653_0_gram59_run8Rows.map Grid.ofRows
private theorem box36653_0_gram59_run8_eq : (box36653_0_gram59_run0.bind (run row36653Orientation.signs 1 0x5360)) = box36653_0_gram59_run8 := by decide +kernel

private theorem box36653_0_gram59_run : box36653_0_gram58_left.bind (run row36653Orientation.signs 9 0x536050212150532032105021318081502150) = box36653_0_gram59_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x536050212150532032105021318081502150 box36653_0_gram59_run0_eq (box36653_0_gram59_run8_eq)

private def box36653_0_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram59_run8 0 0 5 8 (-142622073275568) false).map Grid.toRows)
private def box36653_0_gram59_left : Option (Grid 11) := box36653_0_gram59_leftRows.map Grid.ofRows
private theorem box36653_0_gram59_left_eq : splitChild? row36653Orientation.signs box36653_0_gram59_run8 0 0 5 8 (-142622073275568) false = box36653_0_gram59_left := by decide +kernel

private def box36653_0_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram59_run8 0 0 5 8 (-142622073275568) true).map Grid.toRows)
private def box36653_0_gram59_right : Option (Grid 11) := box36653_0_gram59_rightRows.map Grid.ofRows
private theorem box36653_0_gram59_right_eq : splitChild? row36653Orientation.signs box36653_0_gram59_run8 0 0 5 8 (-142622073275568) true = box36653_0_gram59_right := by decide +kernel

private def box36653_0_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram59_left.bind (run row36653Orientation.signs 8 0x53a8a36153603160a68561526052653065a853a8))).map Grid.toRows)
private def box36653_0_gram60_run0 : Option (Grid 11) := box36653_0_gram60_run0Rows.map Grid.ofRows
private theorem box36653_0_gram60_run0_eq : (box36653_0_gram59_left.bind (run row36653Orientation.signs 8 0x53a8a36153603160a68561526052653065a853a8)) = box36653_0_gram60_run0 := by decide +kernel

private def box36653_0_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram60_run0.bind (run row36653Orientation.signs 2 0x53a8a361))).map Grid.toRows)
private def box36653_0_gram60_run8 : Option (Grid 11) := box36653_0_gram60_run8Rows.map Grid.ofRows
private theorem box36653_0_gram60_run8_eq : (box36653_0_gram60_run0.bind (run row36653Orientation.signs 2 0x53a8a361)) = box36653_0_gram60_run8 := by decide +kernel

private theorem box36653_0_gram60_run : box36653_0_gram59_left.bind (run row36653Orientation.signs 10 0x53a8a36153603160a68561526052653065a853a8) = box36653_0_gram60_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x53a8a36153603160a68561526052653065a853a8 box36653_0_gram60_run0_eq (box36653_0_gram60_run8_eq)

def box36653_0_gram60 : Tree 11 := .close 10 0x53a8a36153603160a68561526052653065a853a8
private theorem box36653_0_gram60_checked : box36653_0_gram60.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram59_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram60_run (by decide +kernel)

private def box36653_0_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram59_right.bind (run row36653Orientation.signs 4 0x8350853053a85380))).map Grid.toRows)
private def box36653_0_gram61_run0 : Option (Grid 11) := box36653_0_gram61_run0Rows.map Grid.ofRows
private theorem box36653_0_gram61_run0_eq : (box36653_0_gram59_right.bind (run row36653Orientation.signs 4 0x8350853053a85380)) = box36653_0_gram61_run0 := by decide +kernel

private theorem box36653_0_gram61_run : box36653_0_gram59_right.bind (run row36653Orientation.signs 4 0x8350853053a85380) = box36653_0_gram61_run0 :=
  box36653_0_gram61_run0_eq

def box36653_0_gram61 : Tree 11 := .close 4 0x8350853053a85380
private theorem box36653_0_gram61_checked : box36653_0_gram61.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram59_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram61_run (by decide +kernel)

def box36653_0_gram59 : Tree 11 := .split 9 0x536050212150532032105021318081502150 5 8 (-142622073275568) box36653_0_gram60 box36653_0_gram61
private theorem box36653_0_gram59_checked : box36653_0_gram59.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram58_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram59_run box36653_0_gram59_left_eq box36653_0_gram59_right_eq box36653_0_gram60_checked box36653_0_gram61_checked

private theorem box36653_0_gram62_run : box36653_0_gram58_right.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram58_right :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram58_right

private def box36653_0_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram58_right 0 0 5 8 (-142622073275568) false).map Grid.toRows)
private def box36653_0_gram62_left : Option (Grid 11) := box36653_0_gram62_leftRows.map Grid.ofRows
private theorem box36653_0_gram62_left_eq : splitChild? row36653Orientation.signs box36653_0_gram58_right 0 0 5 8 (-142622073275568) false = box36653_0_gram62_left := by decide +kernel

private def box36653_0_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram58_right 0 0 5 8 (-142622073275568) true).map Grid.toRows)
private def box36653_0_gram62_right : Option (Grid 11) := box36653_0_gram62_rightRows.map Grid.ofRows
private theorem box36653_0_gram62_right_eq : splitChild? row36653Orientation.signs box36653_0_gram58_right 0 0 5 8 (-142622073275568) true = box36653_0_gram62_right := by decide +kernel

private def box36653_0_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram62_left.bind (run row36653Orientation.signs 7 0xa052a685a285318065a854a882a5))).map Grid.toRows)
private def box36653_0_gram63_run0 : Option (Grid 11) := box36653_0_gram63_run0Rows.map Grid.ofRows
private theorem box36653_0_gram63_run0_eq : (box36653_0_gram62_left.bind (run row36653Orientation.signs 7 0xa052a685a285318065a854a882a5)) = box36653_0_gram63_run0 := by decide +kernel

private theorem box36653_0_gram63_run : box36653_0_gram62_left.bind (run row36653Orientation.signs 7 0xa052a685a285318065a854a882a5) = box36653_0_gram63_run0 :=
  box36653_0_gram63_run0_eq

private def box36653_0_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram63_run0 0 0 0 5 (64583784694397) false).map Grid.toRows)
private def box36653_0_gram63_left : Option (Grid 11) := box36653_0_gram63_leftRows.map Grid.ofRows
private theorem box36653_0_gram63_left_eq : splitChild? row36653Orientation.signs box36653_0_gram63_run0 0 0 0 5 (64583784694397) false = box36653_0_gram63_left := by decide +kernel

private def box36653_0_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram63_run0 0 0 0 5 (64583784694397) true).map Grid.toRows)
private def box36653_0_gram63_right : Option (Grid 11) := box36653_0_gram63_rightRows.map Grid.ofRows
private theorem box36653_0_gram63_right_eq : splitChild? row36653Orientation.signs box36653_0_gram63_run0 0 0 0 5 (64583784694397) true = box36653_0_gram63_right := by decide +kernel

private def box36653_0_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram63_left.bind (run row36653Orientation.signs 8 0x42103210a0546152a0523180815021505310))).map Grid.toRows)
private def box36653_0_gram64_run0 : Option (Grid 11) := box36653_0_gram64_run0Rows.map Grid.ofRows
private theorem box36653_0_gram64_run0_eq : (box36653_0_gram63_left.bind (run row36653Orientation.signs 8 0x42103210a0546152a0523180815021505310)) = box36653_0_gram64_run0 := by decide +kernel

private def box36653_0_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram64_run0.bind (run row36653Orientation.signs 1 0x4210))).map Grid.toRows)
private def box36653_0_gram64_run8 : Option (Grid 11) := box36653_0_gram64_run8Rows.map Grid.ofRows
private theorem box36653_0_gram64_run8_eq : (box36653_0_gram64_run0.bind (run row36653Orientation.signs 1 0x4210)) = box36653_0_gram64_run8 := by decide +kernel

private theorem box36653_0_gram64_run : box36653_0_gram63_left.bind (run row36653Orientation.signs 9 0x42103210a0546152a0523180815021505310) = box36653_0_gram64_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x42103210a0546152a0523180815021505310 box36653_0_gram64_run0_eq (box36653_0_gram64_run8_eq)

private def box36653_0_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram64_run8 0 0 0 8 (168634836135957) false).map Grid.toRows)
private def box36653_0_gram64_left : Option (Grid 11) := box36653_0_gram64_leftRows.map Grid.ofRows
private theorem box36653_0_gram64_left_eq : splitChild? row36653Orientation.signs box36653_0_gram64_run8 0 0 0 8 (168634836135957) false = box36653_0_gram64_left := by decide +kernel

private def box36653_0_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram64_run8 0 0 0 8 (168634836135957) true).map Grid.toRows)
private def box36653_0_gram64_right : Option (Grid 11) := box36653_0_gram64_rightRows.map Grid.ofRows
private theorem box36653_0_gram64_right_eq : splitChild? row36653Orientation.signs box36653_0_gram64_run8 0 0 0 8 (168634836135957) true = box36653_0_gram64_right := by decide +kernel

private def box36653_0_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram64_left.bind (run row36653Orientation.signs 8 0x635053a86052a34265304210321053a860a84286a0834083a342643143803180))).map Grid.toRows)
private def box36653_0_gram65_run0 : Option (Grid 11) := box36653_0_gram65_run0Rows.map Grid.ofRows
private theorem box36653_0_gram65_run0_eq : (box36653_0_gram64_left.bind (run row36653Orientation.signs 8 0x635053a86052a34265304210321053a860a84286a0834083a342643143803180)) = box36653_0_gram65_run0 := by decide +kernel

private def box36653_0_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram65_run0.bind (run row36653Orientation.signs 8 0x635053a86052a34265304210321053a8))).map Grid.toRows)
private def box36653_0_gram65_run8 : Option (Grid 11) := box36653_0_gram65_run8Rows.map Grid.ofRows
private theorem box36653_0_gram65_run8_eq : (box36653_0_gram65_run0.bind (run row36653Orientation.signs 8 0x635053a86052a34265304210321053a8)) = box36653_0_gram65_run8 := by decide +kernel

private theorem box36653_0_gram65_run : box36653_0_gram64_left.bind (run row36653Orientation.signs 16 0x635053a86052a34265304210321053a860a84286a0834083a342643143803180) = box36653_0_gram65_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x635053a86052a34265304210321053a860a84286a0834083a342643143803180 box36653_0_gram65_run0_eq (box36653_0_gram65_run8_eq)

def box36653_0_gram65 : Tree 11 := .close 16 0x635053a86052a34265304210321053a860a84286a0834083a342643143803180
private theorem box36653_0_gram65_checked : box36653_0_gram65.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram64_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram65_run (by decide +kernel)

private def box36653_0_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram64_right.bind (run row36653Orientation.signs 8 0x53a4a354543143805360316053a860a86184a0834083a342643142314380318081508130))).map Grid.toRows)
private def box36653_0_gram66_run0 : Option (Grid 11) := box36653_0_gram66_run0Rows.map Grid.ofRows
private theorem box36653_0_gram66_run0_eq : (box36653_0_gram64_right.bind (run row36653Orientation.signs 8 0x53a4a354543143805360316053a860a86184a0834083a342643142314380318081508130)) = box36653_0_gram66_run0 := by decide +kernel

private def box36653_0_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram66_run0.bind (run row36653Orientation.signs 8 0x53a4a354543143805360316053a860a86184a083))).map Grid.toRows)
private def box36653_0_gram66_run8 : Option (Grid 11) := box36653_0_gram66_run8Rows.map Grid.ofRows
private theorem box36653_0_gram66_run8_eq : (box36653_0_gram66_run0.bind (run row36653Orientation.signs 8 0x53a4a354543143805360316053a860a86184a083)) = box36653_0_gram66_run8 := by decide +kernel

private def box36653_0_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram66_run8.bind (run row36653Orientation.signs 2 0x53a4a354))).map Grid.toRows)
private def box36653_0_gram66_run16 : Option (Grid 11) := box36653_0_gram66_run16Rows.map Grid.ofRows
private theorem box36653_0_gram66_run16_eq : (box36653_0_gram66_run8.bind (run row36653Orientation.signs 2 0x53a4a354)) = box36653_0_gram66_run16 := by decide +kernel

private theorem box36653_0_gram66_run : box36653_0_gram64_right.bind (run row36653Orientation.signs 18 0x53a4a354543143805360316053a860a86184a0834083a342643142314380318081508130) = box36653_0_gram66_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x53a4a354543143805360316053a860a86184a0834083a342643142314380318081508130 box36653_0_gram66_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x53a4a354543143805360316053a860a86184a083 box36653_0_gram66_run8_eq (box36653_0_gram66_run16_eq))

def box36653_0_gram66 : Tree 11 := .close 18 0x53a4a354543143805360316053a860a86184a0834083a342643142314380318081508130
private theorem box36653_0_gram66_checked : box36653_0_gram66.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram64_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram66_run (by decide +kernel)

def box36653_0_gram64 : Tree 11 := .split 9 0x42103210a0546152a0523180815021505310 0 8 (168634836135957) box36653_0_gram65 box36653_0_gram66
private theorem box36653_0_gram64_checked : box36653_0_gram64.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram63_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram64_run box36653_0_gram64_left_eq box36653_0_gram64_right_eq box36653_0_gram65_checked box36653_0_gram66_checked

private def box36653_0_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram63_right.bind (run row36653Orientation.signs 8 0x326053106184a0546152605281502150))).map Grid.toRows)
private def box36653_0_gram67_run0 : Option (Grid 11) := box36653_0_gram67_run0Rows.map Grid.ofRows
private theorem box36653_0_gram67_run0_eq : (box36653_0_gram63_right.bind (run row36653Orientation.signs 8 0x326053106184a0546152605281502150)) = box36653_0_gram67_run0 := by decide +kernel

private theorem box36653_0_gram67_run : box36653_0_gram63_right.bind (run row36653Orientation.signs 8 0x326053106184a0546152605281502150) = box36653_0_gram67_run0 :=
  box36653_0_gram67_run0_eq

private def box36653_0_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram67_run0 0 0 0 8 (168634836135957) false).map Grid.toRows)
private def box36653_0_gram67_left : Option (Grid 11) := box36653_0_gram67_leftRows.map Grid.ofRows
private theorem box36653_0_gram67_left_eq : splitChild? row36653Orientation.signs box36653_0_gram67_run0 0 0 0 8 (168634836135957) false = box36653_0_gram67_left := by decide +kernel

private def box36653_0_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram67_run0 0 0 0 8 (168634836135957) true).map Grid.toRows)
private def box36653_0_gram67_right : Option (Grid 11) := box36653_0_gram67_rightRows.map Grid.ofRows
private theorem box36653_0_gram67_right_eq : splitChild? row36653Orientation.signs box36653_0_gram67_run0 0 0 0 8 (168634836135957) true = box36653_0_gram67_right := by decide +kernel

private def box36653_0_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram67_left.bind (run row36653Orientation.signs 8 0xa643a6504350653053a840a5a083a34242104286a28564314380318081508210))).map Grid.toRows)
private def box36653_0_gram68_run0 : Option (Grid 11) := box36653_0_gram68_run0Rows.map Grid.ofRows
private theorem box36653_0_gram68_run0_eq : (box36653_0_gram67_left.bind (run row36653Orientation.signs 8 0xa643a6504350653053a840a5a083a34242104286a28564314380318081508210)) = box36653_0_gram68_run0 := by decide +kernel

private def box36653_0_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram68_run0.bind (run row36653Orientation.signs 8 0xa643a6504350653053a840a5a083a342))).map Grid.toRows)
private def box36653_0_gram68_run8 : Option (Grid 11) := box36653_0_gram68_run8Rows.map Grid.ofRows
private theorem box36653_0_gram68_run8_eq : (box36653_0_gram68_run0.bind (run row36653Orientation.signs 8 0xa643a6504350653053a840a5a083a342)) = box36653_0_gram68_run8 := by decide +kernel

private theorem box36653_0_gram68_run : box36653_0_gram67_left.bind (run row36653Orientation.signs 16 0xa643a6504350653053a840a5a083a34242104286a28564314380318081508210) = box36653_0_gram68_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0xa643a6504350653053a840a5a083a34242104286a28564314380318081508210 box36653_0_gram68_run0_eq (box36653_0_gram68_run8_eq)

def box36653_0_gram68 : Tree 11 := .close 16 0xa643a6504350653053a840a5a083a34242104286a28564314380318081508210
private theorem box36653_0_gram68_checked : box36653_0_gram68.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram67_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram68_run (by decide +kernel)

private def box36653_0_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram67_right.bind (run row36653Orientation.signs 8 0x53a4a354438154315360316053a8a384618461526052643165804380318081508130))).map Grid.toRows)
private def box36653_0_gram69_run0 : Option (Grid 11) := box36653_0_gram69_run0Rows.map Grid.ofRows
private theorem box36653_0_gram69_run0_eq : (box36653_0_gram67_right.bind (run row36653Orientation.signs 8 0x53a4a354438154315360316053a8a384618461526052643165804380318081508130)) = box36653_0_gram69_run0 := by decide +kernel

private def box36653_0_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram69_run0.bind (run row36653Orientation.signs 8 0x53a4a354438154315360316053a8a3846184))).map Grid.toRows)
private def box36653_0_gram69_run8 : Option (Grid 11) := box36653_0_gram69_run8Rows.map Grid.ofRows
private theorem box36653_0_gram69_run8_eq : (box36653_0_gram69_run0.bind (run row36653Orientation.signs 8 0x53a4a354438154315360316053a8a3846184)) = box36653_0_gram69_run8 := by decide +kernel

private def box36653_0_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram69_run8.bind (run row36653Orientation.signs 1 0x53a4))).map Grid.toRows)
private def box36653_0_gram69_run16 : Option (Grid 11) := box36653_0_gram69_run16Rows.map Grid.ofRows
private theorem box36653_0_gram69_run16_eq : (box36653_0_gram69_run8.bind (run row36653Orientation.signs 1 0x53a4)) = box36653_0_gram69_run16 := by decide +kernel

private theorem box36653_0_gram69_run : box36653_0_gram67_right.bind (run row36653Orientation.signs 17 0x53a4a354438154315360316053a8a384618461526052643165804380318081508130) = box36653_0_gram69_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x53a4a354438154315360316053a8a384618461526052643165804380318081508130 box36653_0_gram69_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x53a4a354438154315360316053a8a3846184 box36653_0_gram69_run8_eq (box36653_0_gram69_run16_eq))

def box36653_0_gram69 : Tree 11 := .close 17 0x53a4a354438154315360316053a8a384618461526052643165804380318081508130
private theorem box36653_0_gram69_checked : box36653_0_gram69.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram67_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram69_run (by decide +kernel)

def box36653_0_gram67 : Tree 11 := .split 8 0x326053106184a0546152605281502150 0 8 (168634836135957) box36653_0_gram68 box36653_0_gram69
private theorem box36653_0_gram67_checked : box36653_0_gram67.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram63_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram67_run box36653_0_gram67_left_eq box36653_0_gram67_right_eq box36653_0_gram68_checked box36653_0_gram69_checked

def box36653_0_gram63 : Tree 11 := .split 7 0xa052a685a285318065a854a882a5 0 5 (64583784694397) box36653_0_gram64 box36653_0_gram67
private theorem box36653_0_gram63_checked : box36653_0_gram63.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram62_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram63_run box36653_0_gram63_left_eq box36653_0_gram63_right_eq box36653_0_gram64_checked box36653_0_gram67_checked

private theorem box36653_0_gram70_run : box36653_0_gram62_right.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram62_right :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram62_right

private def box36653_0_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram62_right 0 0 0 5 (64583784694397) false).map Grid.toRows)
private def box36653_0_gram70_left : Option (Grid 11) := box36653_0_gram70_leftRows.map Grid.ofRows
private theorem box36653_0_gram70_left_eq : splitChild? row36653Orientation.signs box36653_0_gram62_right 0 0 0 5 (64583784694397) false = box36653_0_gram70_left := by decide +kernel

private def box36653_0_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram62_right 0 0 0 5 (64583784694397) true).map Grid.toRows)
private def box36653_0_gram70_right : Option (Grid 11) := box36653_0_gram70_rightRows.map Grid.ofRows
private theorem box36653_0_gram70_right_eq : splitChild? row36653Orientation.signs box36653_0_gram62_right 0 0 0 5 (64583784694397) true = box36653_0_gram70_right := by decide +kernel

private def box36653_0_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram70_left.bind (run row36653Orientation.signs 8 0x3210312032103120321031203210312032104210a28582502150))).map Grid.toRows)
private def box36653_0_gram71_run0 : Option (Grid 11) := box36653_0_gram71_run0Rows.map Grid.ofRows
private theorem box36653_0_gram71_run0_eq : (box36653_0_gram70_left.bind (run row36653Orientation.signs 8 0x3210312032103120321031203210312032104210a28582502150)) = box36653_0_gram71_run0 := by decide +kernel

private def box36653_0_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram71_run0.bind (run row36653Orientation.signs 5 0x32103120321031203210))).map Grid.toRows)
private def box36653_0_gram71_run8 : Option (Grid 11) := box36653_0_gram71_run8Rows.map Grid.ofRows
private theorem box36653_0_gram71_run8_eq : (box36653_0_gram71_run0.bind (run row36653Orientation.signs 5 0x32103120321031203210)) = box36653_0_gram71_run8 := by decide +kernel

private theorem box36653_0_gram71_run : box36653_0_gram70_left.bind (run row36653Orientation.signs 13 0x3210312032103120321031203210312032104210a28582502150) = box36653_0_gram71_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x3210312032103120321031203210312032104210a28582502150 box36653_0_gram71_run0_eq (box36653_0_gram71_run8_eq)

private def box36653_0_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram71_run8 0 0 0 8 (168634836135957) false).map Grid.toRows)
private def box36653_0_gram71_left : Option (Grid 11) := box36653_0_gram71_leftRows.map Grid.ofRows
private theorem box36653_0_gram71_left_eq : splitChild? row36653Orientation.signs box36653_0_gram71_run8 0 0 0 8 (168634836135957) false = box36653_0_gram71_left := by decide +kernel

private def box36653_0_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram71_run8 0 0 0 8 (168634836135957) true).map Grid.toRows)
private def box36653_0_gram71_right : Option (Grid 11) := box36653_0_gram71_rightRows.map Grid.ofRows
private theorem box36653_0_gram71_right_eq : splitChild? row36653Orientation.signs box36653_0_gram71_run8 0 0 0 8 (168634836135957) true = box36653_0_gram71_right := by decide +kernel

private def box36653_0_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram71_left.bind (run row36653Orientation.signs 8 0x53808530531053a8a342438031808150))).map Grid.toRows)
private def box36653_0_gram72_run0 : Option (Grid 11) := box36653_0_gram72_run0Rows.map Grid.ofRows
private theorem box36653_0_gram72_run0_eq : (box36653_0_gram71_left.bind (run row36653Orientation.signs 8 0x53808530531053a8a342438031808150)) = box36653_0_gram72_run0 := by decide +kernel

private theorem box36653_0_gram72_run : box36653_0_gram71_left.bind (run row36653Orientation.signs 8 0x53808530531053a8a342438031808150) = box36653_0_gram72_run0 :=
  box36653_0_gram72_run0_eq

def box36653_0_gram72 : Tree 11 := .close 8 0x53808530531053a8a342438031808150
private theorem box36653_0_gram72_checked : box36653_0_gram72.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram71_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram72_run (by decide +kernel)

private def box36653_0_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram71_right.bind (run row36653Orientation.signs 8 0x53a4a3545431438053606350315065305410531053a860834083a342438031808130))).map Grid.toRows)
private def box36653_0_gram73_run0 : Option (Grid 11) := box36653_0_gram73_run0Rows.map Grid.ofRows
private theorem box36653_0_gram73_run0_eq : (box36653_0_gram71_right.bind (run row36653Orientation.signs 8 0x53a4a3545431438053606350315065305410531053a860834083a342438031808130)) = box36653_0_gram73_run0 := by decide +kernel

private def box36653_0_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram73_run0.bind (run row36653Orientation.signs 8 0x53a4a3545431438053606350315065305410))).map Grid.toRows)
private def box36653_0_gram73_run8 : Option (Grid 11) := box36653_0_gram73_run8Rows.map Grid.ofRows
private theorem box36653_0_gram73_run8_eq : (box36653_0_gram73_run0.bind (run row36653Orientation.signs 8 0x53a4a3545431438053606350315065305410)) = box36653_0_gram73_run8 := by decide +kernel

private def box36653_0_gram73_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram73_run8.bind (run row36653Orientation.signs 1 0x53a4))).map Grid.toRows)
private def box36653_0_gram73_run16 : Option (Grid 11) := box36653_0_gram73_run16Rows.map Grid.ofRows
private theorem box36653_0_gram73_run16_eq : (box36653_0_gram73_run8.bind (run row36653Orientation.signs 1 0x53a4)) = box36653_0_gram73_run16 := by decide +kernel

private theorem box36653_0_gram73_run : box36653_0_gram71_right.bind (run row36653Orientation.signs 17 0x53a4a3545431438053606350315065305410531053a860834083a342438031808130) = box36653_0_gram73_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x53a4a3545431438053606350315065305410531053a860834083a342438031808130 box36653_0_gram73_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x53a4a3545431438053606350315065305410 box36653_0_gram73_run8_eq (box36653_0_gram73_run16_eq))

def box36653_0_gram73 : Tree 11 := .close 17 0x53a4a3545431438053606350315065305410531053a860834083a342438031808130
private theorem box36653_0_gram73_checked : box36653_0_gram73.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram71_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram73_run (by decide +kernel)

def box36653_0_gram71 : Tree 11 := .split 13 0x3210312032103120321031203210312032104210a28582502150 0 8 (168634836135957) box36653_0_gram72 box36653_0_gram73
private theorem box36653_0_gram71_checked : box36653_0_gram71.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram70_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram71_run box36653_0_gram71_left_eq box36653_0_gram71_right_eq box36653_0_gram72_checked box36653_0_gram73_checked

private def box36653_0_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram70_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_0_gram74_run0 : Option (Grid 11) := box36653_0_gram74_run0Rows.map Grid.ofRows
private theorem box36653_0_gram74_run0_eq : (box36653_0_gram70_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_0_gram74_run0 := by decide +kernel

private theorem box36653_0_gram74_run : box36653_0_gram70_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_0_gram74_run0 :=
  box36653_0_gram74_run0_eq

private def box36653_0_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram74_run0 0 0 0 8 (168634836135957) false).map Grid.toRows)
private def box36653_0_gram74_left : Option (Grid 11) := box36653_0_gram74_leftRows.map Grid.ofRows
private theorem box36653_0_gram74_left_eq : splitChild? row36653Orientation.signs box36653_0_gram74_run0 0 0 0 8 (168634836135957) false = box36653_0_gram74_left := by decide +kernel

private def box36653_0_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram74_run0 0 0 0 8 (168634836135957) true).map Grid.toRows)
private def box36653_0_gram74_right : Option (Grid 11) := box36653_0_gram74_rightRows.map Grid.ofRows
private theorem box36653_0_gram74_right_eq : splitChild? row36653Orientation.signs box36653_0_gram74_run0 0 0 0 8 (168634836135957) true = box36653_0_gram74_right := by decide +kernel

private def box36653_0_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram74_left.bind (run row36653Orientation.signs 8 0x83a5a38553a4a35454313150541053a8508331808150853053a85380853053a85380853053a8a384538043805360531040836582438031808210))).map Grid.toRows)
private def box36653_0_gram75_run0 : Option (Grid 11) := box36653_0_gram75_run0Rows.map Grid.ofRows
private theorem box36653_0_gram75_run0_eq : (box36653_0_gram74_left.bind (run row36653Orientation.signs 8 0x83a5a38553a4a35454313150541053a8508331808150853053a85380853053a85380853053a8a384538043805360531040836582438031808210)) = box36653_0_gram75_run0 := by decide +kernel

private def box36653_0_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram75_run0.bind (run row36653Orientation.signs 8 0x83a5a38553a4a35454313150541053a8508331808150853053a85380853053a85380853053a8a3845380))).map Grid.toRows)
private def box36653_0_gram75_run8 : Option (Grid 11) := box36653_0_gram75_run8Rows.map Grid.ofRows
private theorem box36653_0_gram75_run8_eq : (box36653_0_gram75_run0.bind (run row36653Orientation.signs 8 0x83a5a38553a4a35454313150541053a8508331808150853053a85380853053a85380853053a8a3845380)) = box36653_0_gram75_run8 := by decide +kernel

private def box36653_0_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram75_run8.bind (run row36653Orientation.signs 8 0x83a5a38553a4a35454313150541053a8508331808150853053a8))).map Grid.toRows)
private def box36653_0_gram75_run16 : Option (Grid 11) := box36653_0_gram75_run16Rows.map Grid.ofRows
private theorem box36653_0_gram75_run16_eq : (box36653_0_gram75_run8.bind (run row36653Orientation.signs 8 0x83a5a38553a4a35454313150541053a8508331808150853053a8)) = box36653_0_gram75_run16 := by decide +kernel

private def box36653_0_gram75_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram75_run16.bind (run row36653Orientation.signs 5 0x83a5a38553a4a3545431))).map Grid.toRows)
private def box36653_0_gram75_run24 : Option (Grid 11) := box36653_0_gram75_run24Rows.map Grid.ofRows
private theorem box36653_0_gram75_run24_eq : (box36653_0_gram75_run16.bind (run row36653Orientation.signs 5 0x83a5a38553a4a3545431)) = box36653_0_gram75_run24 := by decide +kernel

private theorem box36653_0_gram75_run : box36653_0_gram74_left.bind (run row36653Orientation.signs 29 0x83a5a38553a4a35454313150541053a8508331808150853053a85380853053a85380853053a8a384538043805360531040836582438031808210) = box36653_0_gram75_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x83a5a38553a4a35454313150541053a8508331808150853053a85380853053a85380853053a8a384538043805360531040836582438031808210 box36653_0_gram75_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x83a5a38553a4a35454313150541053a8508331808150853053a85380853053a85380853053a8a3845380 box36653_0_gram75_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x83a5a38553a4a35454313150541053a8508331808150853053a8 box36653_0_gram75_run16_eq (box36653_0_gram75_run24_eq)))

def box36653_0_gram75 : Tree 11 := .close 29 0x83a5a38553a4a35454313150541053a8508331808150853053a85380853053a85380853053a8a384538043805360531040836582438031808210
private theorem box36653_0_gram75_checked : box36653_0_gram75.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram74_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram75_run (by decide +kernel)

private def box36653_0_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram74_right.bind (run row36653Orientation.signs 8 0x532053a832a8a354a34254314380326054105310421053a84286a285a384408343803180815081308210))).map Grid.toRows)
private def box36653_0_gram76_run0 : Option (Grid 11) := box36653_0_gram76_run0Rows.map Grid.ofRows
private theorem box36653_0_gram76_run0_eq : (box36653_0_gram74_right.bind (run row36653Orientation.signs 8 0x532053a832a8a354a34254314380326054105310421053a84286a285a384408343803180815081308210)) = box36653_0_gram76_run0 := by decide +kernel

private def box36653_0_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram76_run0.bind (run row36653Orientation.signs 8 0x532053a832a8a354a34254314380326054105310421053a84286))).map Grid.toRows)
private def box36653_0_gram76_run8 : Option (Grid 11) := box36653_0_gram76_run8Rows.map Grid.ofRows
private theorem box36653_0_gram76_run8_eq : (box36653_0_gram76_run0.bind (run row36653Orientation.signs 8 0x532053a832a8a354a34254314380326054105310421053a84286)) = box36653_0_gram76_run8 := by decide +kernel

private def box36653_0_gram76_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram76_run8.bind (run row36653Orientation.signs 5 0x532053a832a8a354a342))).map Grid.toRows)
private def box36653_0_gram76_run16 : Option (Grid 11) := box36653_0_gram76_run16Rows.map Grid.ofRows
private theorem box36653_0_gram76_run16_eq : (box36653_0_gram76_run8.bind (run row36653Orientation.signs 5 0x532053a832a8a354a342)) = box36653_0_gram76_run16 := by decide +kernel

private theorem box36653_0_gram76_run : box36653_0_gram74_right.bind (run row36653Orientation.signs 21 0x532053a832a8a354a34254314380326054105310421053a84286a285a384408343803180815081308210) = box36653_0_gram76_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x532053a832a8a354a34254314380326054105310421053a84286a285a384408343803180815081308210 box36653_0_gram76_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x532053a832a8a354a34254314380326054105310421053a84286 box36653_0_gram76_run8_eq (box36653_0_gram76_run16_eq))

def box36653_0_gram76 : Tree 11 := .close 21 0x532053a832a8a354a34254314380326054105310421053a84286a285a384408343803180815081308210
private theorem box36653_0_gram76_checked : box36653_0_gram76.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram74_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram76_run (by decide +kernel)

def box36653_0_gram74 : Tree 11 := .split 1 0x2150 0 8 (168634836135957) box36653_0_gram75 box36653_0_gram76
private theorem box36653_0_gram74_checked : box36653_0_gram74.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram70_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram74_run box36653_0_gram74_left_eq box36653_0_gram74_right_eq box36653_0_gram75_checked box36653_0_gram76_checked

def box36653_0_gram70 : Tree 11 := .split 0 0x0 0 5 (64583784694397) box36653_0_gram71 box36653_0_gram74
private theorem box36653_0_gram70_checked : box36653_0_gram70.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram62_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram70_run box36653_0_gram70_left_eq box36653_0_gram70_right_eq box36653_0_gram71_checked box36653_0_gram74_checked

def box36653_0_gram62 : Tree 11 := .split 0 0x0 5 8 (-142622073275568) box36653_0_gram63 box36653_0_gram70
private theorem box36653_0_gram62_checked : box36653_0_gram62.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram58_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram62_run box36653_0_gram62_left_eq box36653_0_gram62_right_eq box36653_0_gram63_checked box36653_0_gram70_checked

def box36653_0_gram58 : Tree 11 := .split 8 0x40834380408343808210608340838130 0 5 (38571021834007) box36653_0_gram59 box36653_0_gram62
private theorem box36653_0_gram58_checked : box36653_0_gram58.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram34_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram58_run box36653_0_gram58_left_eq box36653_0_gram58_right_eq box36653_0_gram59_checked box36653_0_gram62_checked

def box36653_0_gram34 : Tree 11 := .split 1 0x53a8 0 8 (142622073275567) box36653_0_gram35 box36653_0_gram58
private theorem box36653_0_gram34_checked : box36653_0_gram34.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram33_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram34_run box36653_0_gram34_left_eq box36653_0_gram34_right_eq box36653_0_gram35_checked box36653_0_gram58_checked

private theorem box36653_0_gram77_run : box36653_0_gram33_right.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram33_right :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram33_right

private def box36653_0_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram33_right 0 0 0 8 (142622073275567) false).map Grid.toRows)
private def box36653_0_gram77_left : Option (Grid 11) := box36653_0_gram77_leftRows.map Grid.ofRows
private theorem box36653_0_gram77_left_eq : splitChild? row36653Orientation.signs box36653_0_gram33_right 0 0 0 8 (142622073275567) false = box36653_0_gram77_left := by decide +kernel

private def box36653_0_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram33_right 0 0 0 8 (142622073275567) true).map Grid.toRows)
private def box36653_0_gram77_right : Option (Grid 11) := box36653_0_gram77_rightRows.map Grid.ofRows
private theorem box36653_0_gram77_right_eq : splitChild? row36653Orientation.signs box36653_0_gram33_right 0 0 0 8 (142622073275567) true = box36653_0_gram77_right := by decide +kernel

private def box36653_0_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram77_left.bind (run row36653Orientation.signs 1 0x3180))).map Grid.toRows)
private def box36653_0_gram78_run0 : Option (Grid 11) := box36653_0_gram78_run0Rows.map Grid.ofRows
private theorem box36653_0_gram78_run0_eq : (box36653_0_gram77_left.bind (run row36653Orientation.signs 1 0x3180)) = box36653_0_gram78_run0 := by decide +kernel

private theorem box36653_0_gram78_run : box36653_0_gram77_left.bind (run row36653Orientation.signs 1 0x3180) = box36653_0_gram78_run0 :=
  box36653_0_gram78_run0_eq

private def box36653_0_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram78_run0 0 0 5 8 (-38571021834008) false).map Grid.toRows)
private def box36653_0_gram78_left : Option (Grid 11) := box36653_0_gram78_leftRows.map Grid.ofRows
private theorem box36653_0_gram78_left_eq : splitChild? row36653Orientation.signs box36653_0_gram78_run0 0 0 5 8 (-38571021834008) false = box36653_0_gram78_left := by decide +kernel

private def box36653_0_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram78_run0 0 0 5 8 (-38571021834008) true).map Grid.toRows)
private def box36653_0_gram78_right : Option (Grid 11) := box36653_0_gram78_rightRows.map Grid.ofRows
private theorem box36653_0_gram78_right_eq : splitChild? row36653Orientation.signs box36653_0_gram78_run0 0 0 5 8 (-38571021834008) true = box36653_0_gram78_right := by decide +kernel

private def box36653_0_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram78_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_0_gram79_run0 : Option (Grid 11) := box36653_0_gram79_run0Rows.map Grid.ofRows
private theorem box36653_0_gram79_run0_eq : (box36653_0_gram78_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_0_gram79_run0 := by decide +kernel

private theorem box36653_0_gram79_run : box36653_0_gram78_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_0_gram79_run0 :=
  box36653_0_gram79_run0_eq

private def box36653_0_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram79_run0 0 0 0 5 (38571021834007) false).map Grid.toRows)
private def box36653_0_gram79_left : Option (Grid 11) := box36653_0_gram79_leftRows.map Grid.ofRows
private theorem box36653_0_gram79_left_eq : splitChild? row36653Orientation.signs box36653_0_gram79_run0 0 0 0 5 (38571021834007) false = box36653_0_gram79_left := by decide +kernel

private def box36653_0_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram79_run0 0 0 0 5 (38571021834007) true).map Grid.toRows)
private def box36653_0_gram79_right : Option (Grid 11) := box36653_0_gram79_rightRows.map Grid.ofRows
private theorem box36653_0_gram79_right_eq : splitChild? row36653Orientation.signs box36653_0_gram79_run0 0 0 0 5 (38571021834007) true = box36653_0_gram79_right := by decide +kernel

private def box36653_0_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram79_left.bind (run row36653Orientation.signs 2 0x80535310))).map Grid.toRows)
private def box36653_0_gram80_run0 : Option (Grid 11) := box36653_0_gram80_run0Rows.map Grid.ofRows
private theorem box36653_0_gram80_run0_eq : (box36653_0_gram79_left.bind (run row36653Orientation.signs 2 0x80535310)) = box36653_0_gram80_run0 := by decide +kernel

private theorem box36653_0_gram80_run : box36653_0_gram79_left.bind (run row36653Orientation.signs 2 0x80535310) = box36653_0_gram80_run0 :=
  box36653_0_gram80_run0_eq

def box36653_0_gram80 : Tree 11 := .close 2 0x80535310
private theorem box36653_0_gram80_checked : box36653_0_gram80.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram79_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram80_run (by decide +kernel)

private theorem box36653_0_gram81_run : box36653_0_gram79_right.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram79_right :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram79_right

private def box36653_0_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram79_right 0 0 0 5 (64583784694397) false).map Grid.toRows)
private def box36653_0_gram81_left : Option (Grid 11) := box36653_0_gram81_leftRows.map Grid.ofRows
private theorem box36653_0_gram81_left_eq : splitChild? row36653Orientation.signs box36653_0_gram79_right 0 0 0 5 (64583784694397) false = box36653_0_gram81_left := by decide +kernel

private def box36653_0_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram79_right 0 0 0 5 (64583784694397) true).map Grid.toRows)
private def box36653_0_gram81_right : Option (Grid 11) := box36653_0_gram81_rightRows.map Grid.ofRows
private theorem box36653_0_gram81_right_eq : splitChild? row36653Orientation.signs box36653_0_gram79_right 0 0 0 5 (64583784694397) true = box36653_0_gram81_right := by decide +kernel

private def box36653_0_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram81_left.bind (run row36653Orientation.signs 7 0x8530532032105083805321505310))).map Grid.toRows)
private def box36653_0_gram82_run0 : Option (Grid 11) := box36653_0_gram82_run0Rows.map Grid.ofRows
private theorem box36653_0_gram82_run0_eq : (box36653_0_gram81_left.bind (run row36653Orientation.signs 7 0x8530532032105083805321505310)) = box36653_0_gram82_run0 := by decide +kernel

private theorem box36653_0_gram82_run : box36653_0_gram81_left.bind (run row36653Orientation.signs 7 0x8530532032105083805321505310) = box36653_0_gram82_run0 :=
  box36653_0_gram82_run0_eq

def box36653_0_gram82 : Tree 11 := .close 7 0x8530532032105083805321505310
private theorem box36653_0_gram82_checked : box36653_0_gram82.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram81_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram82_run (by decide +kernel)

private def box36653_0_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram81_right.bind (run row36653Orientation.signs 3 0x532032102150))).map Grid.toRows)
private def box36653_0_gram83_run0 : Option (Grid 11) := box36653_0_gram83_run0Rows.map Grid.ofRows
private theorem box36653_0_gram83_run0_eq : (box36653_0_gram81_right.bind (run row36653Orientation.signs 3 0x532032102150)) = box36653_0_gram83_run0 := by decide +kernel

private theorem box36653_0_gram83_run : box36653_0_gram81_right.bind (run row36653Orientation.signs 3 0x532032102150) = box36653_0_gram83_run0 :=
  box36653_0_gram83_run0_eq

private def box36653_0_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram83_run0 0 0 0 8 (116609310415177) false).map Grid.toRows)
private def box36653_0_gram83_left : Option (Grid 11) := box36653_0_gram83_leftRows.map Grid.ofRows
private theorem box36653_0_gram83_left_eq : splitChild? row36653Orientation.signs box36653_0_gram83_run0 0 0 0 8 (116609310415177) false = box36653_0_gram83_left := by decide +kernel

private def box36653_0_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram83_run0 0 0 0 8 (116609310415177) true).map Grid.toRows)
private def box36653_0_gram83_right : Option (Grid 11) := box36653_0_gram83_rightRows.map Grid.ofRows
private theorem box36653_0_gram83_right_eq : splitChild? row36653Orientation.signs box36653_0_gram83_run0 0 0 0 8 (116609310415177) true = box36653_0_gram83_right := by decide +kernel

private def box36653_0_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram83_left.bind (run row36653Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box36653_0_gram84_run0 : Option (Grid 11) := box36653_0_gram84_run0Rows.map Grid.ofRows
private theorem box36653_0_gram84_run0_eq : (box36653_0_gram83_left.bind (run row36653Orientation.signs 2 0x80535380)) = box36653_0_gram84_run0 := by decide +kernel

private theorem box36653_0_gram84_run : box36653_0_gram83_left.bind (run row36653Orientation.signs 2 0x80535380) = box36653_0_gram84_run0 :=
  box36653_0_gram84_run0_eq

def box36653_0_gram84 : Tree 11 := .close 2 0x80535380
private theorem box36653_0_gram84_checked : box36653_0_gram84.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram83_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram84_run (by decide +kernel)

private def box36653_0_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram83_right.bind (run row36653Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box36653_0_gram85_run0 : Option (Grid 11) := box36653_0_gram85_run0Rows.map Grid.ofRows
private theorem box36653_0_gram85_run0_eq : (box36653_0_gram83_right.bind (run row36653Orientation.signs 2 0x80535380)) = box36653_0_gram85_run0 := by decide +kernel

private theorem box36653_0_gram85_run : box36653_0_gram83_right.bind (run row36653Orientation.signs 2 0x80535380) = box36653_0_gram85_run0 :=
  box36653_0_gram85_run0_eq

def box36653_0_gram85 : Tree 11 := .close 2 0x80535380
private theorem box36653_0_gram85_checked : box36653_0_gram85.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram83_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram85_run (by decide +kernel)

def box36653_0_gram83 : Tree 11 := .split 3 0x532032102150 0 8 (116609310415177) box36653_0_gram84 box36653_0_gram85
private theorem box36653_0_gram83_checked : box36653_0_gram83.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram81_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram83_run box36653_0_gram83_left_eq box36653_0_gram83_right_eq box36653_0_gram84_checked box36653_0_gram85_checked

def box36653_0_gram81 : Tree 11 := .split 0 0x0 0 5 (64583784694397) box36653_0_gram82 box36653_0_gram83
private theorem box36653_0_gram81_checked : box36653_0_gram81.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram79_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram81_run box36653_0_gram81_left_eq box36653_0_gram81_right_eq box36653_0_gram82_checked box36653_0_gram83_checked

def box36653_0_gram79 : Tree 11 := .split 1 0x53a8 0 5 (38571021834007) box36653_0_gram80 box36653_0_gram81
private theorem box36653_0_gram79_checked : box36653_0_gram79.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram78_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram79_run box36653_0_gram79_left_eq box36653_0_gram79_right_eq box36653_0_gram80_checked box36653_0_gram81_checked

private def box36653_0_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram78_right.bind (run row36653Orientation.signs 8 0xa054a08354a1a45154a0a450a340a154405154a04380a083a05240515480a385538053105083531053a8a285))).map Grid.toRows)
private def box36653_0_gram86_run0 : Option (Grid 11) := box36653_0_gram86_run0Rows.map Grid.ofRows
private theorem box36653_0_gram86_run0_eq : (box36653_0_gram78_right.bind (run row36653Orientation.signs 8 0xa054a08354a1a45154a0a450a340a154405154a04380a083a05240515480a385538053105083531053a8a285)) = box36653_0_gram86_run0 := by decide +kernel

private def box36653_0_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram86_run0.bind (run row36653Orientation.signs 8 0xa054a08354a1a45154a0a450a340a154405154a04380a083a0524051))).map Grid.toRows)
private def box36653_0_gram86_run8 : Option (Grid 11) := box36653_0_gram86_run8Rows.map Grid.ofRows
private theorem box36653_0_gram86_run8_eq : (box36653_0_gram86_run0.bind (run row36653Orientation.signs 8 0xa054a08354a1a45154a0a450a340a154405154a04380a083a0524051)) = box36653_0_gram86_run8 := by decide +kernel

private def box36653_0_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram86_run8.bind (run row36653Orientation.signs 6 0xa054a08354a1a45154a0a450))).map Grid.toRows)
private def box36653_0_gram86_run16 : Option (Grid 11) := box36653_0_gram86_run16Rows.map Grid.ofRows
private theorem box36653_0_gram86_run16_eq : (box36653_0_gram86_run8.bind (run row36653Orientation.signs 6 0xa054a08354a1a45154a0a450)) = box36653_0_gram86_run16 := by decide +kernel

private theorem box36653_0_gram86_run : box36653_0_gram78_right.bind (run row36653Orientation.signs 22 0xa054a08354a1a45154a0a450a340a154405154a04380a083a05240515480a385538053105083531053a8a285) = box36653_0_gram86_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0xa054a08354a1a45154a0a450a340a154405154a04380a083a05240515480a385538053105083531053a8a285 box36653_0_gram86_run0_eq (run_from_eq row36653Orientation.signs 8 6 0xa054a08354a1a45154a0a450a340a154405154a04380a083a0524051 box36653_0_gram86_run8_eq (box36653_0_gram86_run16_eq))

def box36653_0_gram86 : Tree 11 := .close 22 0xa054a08354a1a45154a0a450a340a154405154a04380a083a05240515480a385538053105083531053a8a285
private theorem box36653_0_gram86_checked : box36653_0_gram86.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram78_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram86_run (by decide +kernel)

def box36653_0_gram78 : Tree 11 := .split 1 0x3180 5 8 (-38571021834008) box36653_0_gram79 box36653_0_gram86
private theorem box36653_0_gram78_checked : box36653_0_gram78.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram77_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram78_run box36653_0_gram78_left_eq box36653_0_gram78_right_eq box36653_0_gram79_checked box36653_0_gram86_checked

private def box36653_0_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram77_right.bind (run row36653Orientation.signs 3 0x531031808130))).map Grid.toRows)
private def box36653_0_gram87_run0 : Option (Grid 11) := box36653_0_gram87_run0Rows.map Grid.ofRows
private theorem box36653_0_gram87_run0_eq : (box36653_0_gram77_right.bind (run row36653Orientation.signs 3 0x531031808130)) = box36653_0_gram87_run0 := by decide +kernel

private theorem box36653_0_gram87_run : box36653_0_gram77_right.bind (run row36653Orientation.signs 3 0x531031808130) = box36653_0_gram87_run0 :=
  box36653_0_gram87_run0_eq

private def box36653_0_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram87_run0 0 0 5 8 (-38571021834008) false).map Grid.toRows)
private def box36653_0_gram87_left : Option (Grid 11) := box36653_0_gram87_leftRows.map Grid.ofRows
private theorem box36653_0_gram87_left_eq : splitChild? row36653Orientation.signs box36653_0_gram87_run0 0 0 5 8 (-38571021834008) false = box36653_0_gram87_left := by decide +kernel

private def box36653_0_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram87_run0 0 0 5 8 (-38571021834008) true).map Grid.toRows)
private def box36653_0_gram87_right : Option (Grid 11) := box36653_0_gram87_rightRows.map Grid.ofRows
private theorem box36653_0_gram87_right_eq : splitChild? row36653Orientation.signs box36653_0_gram87_run0 0 0 5 8 (-38571021834008) true = box36653_0_gram87_right := by decide +kernel

private def box36653_0_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram87_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_0_gram88_run0 : Option (Grid 11) := box36653_0_gram88_run0Rows.map Grid.ofRows
private theorem box36653_0_gram88_run0_eq : (box36653_0_gram87_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_0_gram88_run0 := by decide +kernel

private theorem box36653_0_gram88_run : box36653_0_gram87_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_0_gram88_run0 :=
  box36653_0_gram88_run0_eq

private def box36653_0_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram88_run0 0 0 0 5 (38571021834007) false).map Grid.toRows)
private def box36653_0_gram88_left : Option (Grid 11) := box36653_0_gram88_leftRows.map Grid.ofRows
private theorem box36653_0_gram88_left_eq : splitChild? row36653Orientation.signs box36653_0_gram88_run0 0 0 0 5 (38571021834007) false = box36653_0_gram88_left := by decide +kernel

private def box36653_0_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram88_run0 0 0 0 5 (38571021834007) true).map Grid.toRows)
private def box36653_0_gram88_right : Option (Grid 11) := box36653_0_gram88_rightRows.map Grid.ofRows
private theorem box36653_0_gram88_right_eq : splitChild? row36653Orientation.signs box36653_0_gram88_run0 0 0 0 5 (38571021834007) true = box36653_0_gram88_right := by decide +kernel

private def box36653_0_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram88_left.bind (run row36653Orientation.signs 5 0x853053a8805385305310))).map Grid.toRows)
private def box36653_0_gram89_run0 : Option (Grid 11) := box36653_0_gram89_run0Rows.map Grid.ofRows
private theorem box36653_0_gram89_run0_eq : (box36653_0_gram88_left.bind (run row36653Orientation.signs 5 0x853053a8805385305310)) = box36653_0_gram89_run0 := by decide +kernel

private theorem box36653_0_gram89_run : box36653_0_gram88_left.bind (run row36653Orientation.signs 5 0x853053a8805385305310) = box36653_0_gram89_run0 :=
  box36653_0_gram89_run0_eq

def box36653_0_gram89 : Tree 11 := .close 5 0x853053a8805385305310
private theorem box36653_0_gram89_checked : box36653_0_gram89.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram88_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram89_run (by decide +kernel)

private theorem box36653_0_gram90_run : box36653_0_gram88_right.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram88_right :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram88_right

private def box36653_0_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram88_right 0 0 0 5 (64583784694397) false).map Grid.toRows)
private def box36653_0_gram90_left : Option (Grid 11) := box36653_0_gram90_leftRows.map Grid.ofRows
private theorem box36653_0_gram90_left_eq : splitChild? row36653Orientation.signs box36653_0_gram88_right 0 0 0 5 (64583784694397) false = box36653_0_gram90_left := by decide +kernel

private def box36653_0_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram88_right 0 0 0 5 (64583784694397) true).map Grid.toRows)
private def box36653_0_gram90_right : Option (Grid 11) := box36653_0_gram90_rightRows.map Grid.ofRows
private theorem box36653_0_gram90_right_eq : splitChild? row36653Orientation.signs box36653_0_gram88_right 0 0 0 5 (64583784694397) true = box36653_0_gram90_right := by decide +kernel

private def box36653_0_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram90_left.bind (run row36653Orientation.signs 8 0x80535380853053103180815282502150))).map Grid.toRows)
private def box36653_0_gram91_run0 : Option (Grid 11) := box36653_0_gram91_run0Rows.map Grid.ofRows
private theorem box36653_0_gram91_run0_eq : (box36653_0_gram90_left.bind (run row36653Orientation.signs 8 0x80535380853053103180815282502150)) = box36653_0_gram91_run0 := by decide +kernel

private theorem box36653_0_gram91_run : box36653_0_gram90_left.bind (run row36653Orientation.signs 8 0x80535380853053103180815282502150) = box36653_0_gram91_run0 :=
  box36653_0_gram91_run0_eq

def box36653_0_gram91 : Tree 11 := .close 8 0x80535380853053103180815282502150
private theorem box36653_0_gram91_checked : box36653_0_gram91.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram90_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram91_run (by decide +kernel)

private def box36653_0_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram90_right.bind (run row36653Orientation.signs 5 0x53103180815282102150))).map Grid.toRows)
private def box36653_0_gram92_run0 : Option (Grid 11) := box36653_0_gram92_run0Rows.map Grid.ofRows
private theorem box36653_0_gram92_run0_eq : (box36653_0_gram90_right.bind (run row36653Orientation.signs 5 0x53103180815282102150)) = box36653_0_gram92_run0 := by decide +kernel

private theorem box36653_0_gram92_run : box36653_0_gram90_right.bind (run row36653Orientation.signs 5 0x53103180815282102150) = box36653_0_gram92_run0 :=
  box36653_0_gram92_run0_eq

private def box36653_0_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram92_run0 0 0 0 8 (168634836135957) false).map Grid.toRows)
private def box36653_0_gram92_left : Option (Grid 11) := box36653_0_gram92_leftRows.map Grid.ofRows
private theorem box36653_0_gram92_left_eq : splitChild? row36653Orientation.signs box36653_0_gram92_run0 0 0 0 8 (168634836135957) false = box36653_0_gram92_left := by decide +kernel

private def box36653_0_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram92_run0 0 0 0 8 (168634836135957) true).map Grid.toRows)
private def box36653_0_gram92_right : Option (Grid 11) := box36653_0_gram92_rightRows.map Grid.ofRows
private theorem box36653_0_gram92_right_eq : splitChild? row36653Orientation.signs box36653_0_gram92_run0 0 0 0 8 (168634836135957) true = box36653_0_gram92_right := by decide +kernel

private def box36653_0_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram92_left.bind (run row36653Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box36653_0_gram93_run0 : Option (Grid 11) := box36653_0_gram93_run0Rows.map Grid.ofRows
private theorem box36653_0_gram93_run0_eq : (box36653_0_gram92_left.bind (run row36653Orientation.signs 2 0x80535380)) = box36653_0_gram93_run0 := by decide +kernel

private theorem box36653_0_gram93_run : box36653_0_gram92_left.bind (run row36653Orientation.signs 2 0x80535380) = box36653_0_gram93_run0 :=
  box36653_0_gram93_run0_eq

def box36653_0_gram93 : Tree 11 := .close 2 0x80535380
private theorem box36653_0_gram93_checked : box36653_0_gram93.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram92_left = true :=
  Tree.checkToFrom_close_eq box36653_0_gram93_run (by decide +kernel)

private def box36653_0_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram92_right.bind (run row36653Orientation.signs 4 0x8350853050835380))).map Grid.toRows)
private def box36653_0_gram94_run0 : Option (Grid 11) := box36653_0_gram94_run0Rows.map Grid.ofRows
private theorem box36653_0_gram94_run0_eq : (box36653_0_gram92_right.bind (run row36653Orientation.signs 4 0x8350853050835380)) = box36653_0_gram94_run0 := by decide +kernel

private theorem box36653_0_gram94_run : box36653_0_gram92_right.bind (run row36653Orientation.signs 4 0x8350853050835380) = box36653_0_gram94_run0 :=
  box36653_0_gram94_run0_eq

def box36653_0_gram94 : Tree 11 := .close 4 0x8350853050835380
private theorem box36653_0_gram94_checked : box36653_0_gram94.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram92_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram94_run (by decide +kernel)

def box36653_0_gram92 : Tree 11 := .split 5 0x53103180815282102150 0 8 (168634836135957) box36653_0_gram93 box36653_0_gram94
private theorem box36653_0_gram92_checked : box36653_0_gram92.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram90_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram92_run box36653_0_gram92_left_eq box36653_0_gram92_right_eq box36653_0_gram93_checked box36653_0_gram94_checked

def box36653_0_gram90 : Tree 11 := .split 0 0x0 0 5 (64583784694397) box36653_0_gram91 box36653_0_gram92
private theorem box36653_0_gram90_checked : box36653_0_gram90.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram88_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram90_run box36653_0_gram90_left_eq box36653_0_gram90_right_eq box36653_0_gram91_checked box36653_0_gram92_checked

def box36653_0_gram88 : Tree 11 := .split 1 0x53a8 0 5 (38571021834007) box36653_0_gram89 box36653_0_gram90
private theorem box36653_0_gram88_checked : box36653_0_gram88.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram87_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram88_run box36653_0_gram88_left_eq box36653_0_gram88_right_eq box36653_0_gram89_checked box36653_0_gram90_checked

private def box36653_0_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram87_right.bind (run row36653Orientation.signs 8 0x85305083805353805310318081528250508353a8))).map Grid.toRows)
private def box36653_0_gram95_run0 : Option (Grid 11) := box36653_0_gram95_run0Rows.map Grid.ofRows
private theorem box36653_0_gram95_run0_eq : (box36653_0_gram87_right.bind (run row36653Orientation.signs 8 0x85305083805353805310318081528250508353a8)) = box36653_0_gram95_run0 := by decide +kernel

private def box36653_0_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram95_run0.bind (run row36653Orientation.signs 2 0x85305083))).map Grid.toRows)
private def box36653_0_gram95_run8 : Option (Grid 11) := box36653_0_gram95_run8Rows.map Grid.ofRows
private theorem box36653_0_gram95_run8_eq : (box36653_0_gram95_run0.bind (run row36653Orientation.signs 2 0x85305083)) = box36653_0_gram95_run8 := by decide +kernel

private theorem box36653_0_gram95_run : box36653_0_gram87_right.bind (run row36653Orientation.signs 10 0x85305083805353805310318081528250508353a8) = box36653_0_gram95_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x85305083805353805310318081528250508353a8 box36653_0_gram95_run0_eq (box36653_0_gram95_run8_eq)

def box36653_0_gram95 : Tree 11 := .close 10 0x85305083805353805310318081528250508353a8
private theorem box36653_0_gram95_checked : box36653_0_gram95.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram87_right = true :=
  Tree.checkToFrom_close_eq box36653_0_gram95_run (by decide +kernel)

def box36653_0_gram87 : Tree 11 := .split 3 0x531031808130 5 8 (-38571021834008) box36653_0_gram88 box36653_0_gram95
private theorem box36653_0_gram87_checked : box36653_0_gram87.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram77_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram87_run box36653_0_gram87_left_eq box36653_0_gram87_right_eq box36653_0_gram88_checked box36653_0_gram95_checked

def box36653_0_gram77 : Tree 11 := .split 0 0x0 0 8 (142622073275567) box36653_0_gram78 box36653_0_gram87
private theorem box36653_0_gram77_checked : box36653_0_gram77.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram33_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram77_run box36653_0_gram77_left_eq box36653_0_gram77_right_eq box36653_0_gram78_checked box36653_0_gram87_checked

def box36653_0_gram33 : Tree 11 := .split 0 0x0 5 8 (-90596547554788) box36653_0_gram34 box36653_0_gram77
private theorem box36653_0_gram33_checked : box36653_0_gram33.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box36653_0_gram33_run box36653_0_gram33_left_eq box36653_0_gram33_right_eq box36653_0_gram34_checked box36653_0_gram77_checked

def box36653_0_gram1 : Tree 11 := .split 2 0x31202150 0 8 (90596547554787) box36653_0_gram2 box36653_0_gram33
theorem box36653_0_gram1_checked : box36653_0_gram1.checkToFrom row36653Orientation.signs (fun _ => false) box36653_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box36653_0_gram1_run box36653_0_gram1_left_eq box36653_0_gram1_right_eq box36653_0_gram2_checked box36653_0_gram33_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
