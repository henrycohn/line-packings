module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box08.Bounds

/-! # Gram checks for row 29512 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_8_gram82_run : box29512_8_gram38_right.bind (run row29512Orientation.signs 0 0x0) = box29512_8_gram38_right :=
  run_from_zero row29512Orientation.signs 0 box29512_8_gram38_right

private def box29512_8_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram38_right 0 0 0 8 (161973164625161) false).map Grid.toRows)
private def box29512_8_gram82_left : Option (Grid 12) := box29512_8_gram82_leftRows.map Grid.ofRows
private theorem box29512_8_gram82_left_eq : splitChild? row29512Orientation.signs box29512_8_gram38_right 0 0 0 8 (161973164625161) false = box29512_8_gram82_left := by decide +kernel

private def box29512_8_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram38_right 0 0 0 8 (161973164625161) true).map Grid.toRows)
private def box29512_8_gram82_right : Option (Grid 12) := box29512_8_gram82_rightRows.map Grid.ofRows
private theorem box29512_8_gram82_right_eq : splitChild? row29512Orientation.signs box29512_8_gram38_right 0 0 0 8 (161973164625161) true = box29512_8_gram82_right := by decide +kernel

private def box29512_8_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram82_left.bind (run row29512Orientation.signs 7 0x8072874087a4a740a082a2844280))).map Grid.toRows)
private def box29512_8_gram83_run0 : Option (Grid 12) := box29512_8_gram83_run0Rows.map Grid.ofRows
private theorem box29512_8_gram83_run0_eq : (box29512_8_gram82_left.bind (run row29512Orientation.signs 7 0x8072874087a4a740a082a2844280)) = box29512_8_gram83_run0 := by decide +kernel

private theorem box29512_8_gram83_run : box29512_8_gram82_left.bind (run row29512Orientation.signs 7 0x8072874087a4a740a082a2844280) = box29512_8_gram83_run0 :=
  box29512_8_gram83_run0_eq

def box29512_8_gram83 : Tree 12 := .close 7 0x8072874087a4a740a082a2844280
private theorem box29512_8_gram83_checked : box29512_8_gram83.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram82_left = true :=
  Tree.checkToFrom_close_eq box29512_8_gram83_run (by decide +kernel)

private theorem box29512_8_gram84_run : box29512_8_gram82_right.bind (run row29512Orientation.signs 0 0x0) = box29512_8_gram82_right :=
  run_from_zero row29512Orientation.signs 0 box29512_8_gram82_right

private def box29512_8_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram82_right 0 0 4 8 (-45341255885944) false).map Grid.toRows)
private def box29512_8_gram84_left : Option (Grid 12) := box29512_8_gram84_leftRows.map Grid.ofRows
private theorem box29512_8_gram84_left_eq : splitChild? row29512Orientation.signs box29512_8_gram82_right 0 0 4 8 (-45341255885944) false = box29512_8_gram84_left := by decide +kernel

private def box29512_8_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram82_right 0 0 4 8 (-45341255885944) true).map Grid.toRows)
private def box29512_8_gram84_right : Option (Grid 12) := box29512_8_gram84_rightRows.map Grid.ofRows
private theorem box29512_8_gram84_right_eq : splitChild? row29512Orientation.signs box29512_8_gram82_right 0 0 4 8 (-45341255885944) true = box29512_8_gram84_right := by decide +kernel

private theorem box29512_8_gram85_run : box29512_8_gram84_left.bind (run row29512Orientation.signs 0 0x0) = box29512_8_gram84_left :=
  run_from_zero row29512Orientation.signs 0 box29512_8_gram84_left

private def box29512_8_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram84_left 0 0 0 8 (184542985463034) false).map Grid.toRows)
private def box29512_8_gram85_left : Option (Grid 12) := box29512_8_gram85_leftRows.map Grid.ofRows
private theorem box29512_8_gram85_left_eq : splitChild? row29512Orientation.signs box29512_8_gram84_left 0 0 0 8 (184542985463034) false = box29512_8_gram85_left := by decide +kernel

private def box29512_8_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram84_left 0 0 0 8 (184542985463034) true).map Grid.toRows)
private def box29512_8_gram85_right : Option (Grid 12) := box29512_8_gram85_rightRows.map Grid.ofRows
private theorem box29512_8_gram85_right_eq : splitChild? row29512Orientation.signs box29512_8_gram84_left 0 0 0 8 (184542985463034) true = box29512_8_gram85_right := by decide +kernel

private def box29512_8_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram85_left.bind (run row29512Orientation.signs 29 0x97b69681768196b781a761a5a165a65397816380a740a1406310a18761876087a7847184a084708483747682a0828740a2848742428081408130))).map Grid.toRows)
private def box29512_8_gram86_run0 : Option (Grid 12) := box29512_8_gram86_run0Rows.map Grid.ofRows
private theorem box29512_8_gram86_run0_eq : (box29512_8_gram85_left.bind (run row29512Orientation.signs 29 0x97b69681768196b781a761a5a165a65397816380a740a1406310a18761876087a7847184a084708483747682a0828740a2848742428081408130)) = box29512_8_gram86_run0 := by decide +kernel

private theorem box29512_8_gram86_run : box29512_8_gram85_left.bind (run row29512Orientation.signs 29 0x97b69681768196b781a761a5a165a65397816380a740a1406310a18761876087a7847184a084708483747682a0828740a2848742428081408130) = box29512_8_gram86_run0 :=
  box29512_8_gram86_run0_eq

def box29512_8_gram86 : Tree 12 := .close 29 0x97b69681768196b781a761a5a165a65397816380a740a1406310a18761876087a7847184a084708483747682a0828740a2848742428081408130
private theorem box29512_8_gram86_checked : box29512_8_gram86.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram85_left = true :=
  Tree.checkToFrom_close_eq box29512_8_gram86_run (by decide +kernel)

private def box29512_8_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram85_right.bind (run row29512Orientation.signs 4 0x8742428081308320))).map Grid.toRows)
private def box29512_8_gram87_run0 : Option (Grid 12) := box29512_8_gram87_run0Rows.map Grid.ofRows
private theorem box29512_8_gram87_run0_eq : (box29512_8_gram85_right.bind (run row29512Orientation.signs 4 0x8742428081308320)) = box29512_8_gram87_run0 := by decide +kernel

private theorem box29512_8_gram87_run : box29512_8_gram85_right.bind (run row29512Orientation.signs 4 0x8742428081308320) = box29512_8_gram87_run0 :=
  box29512_8_gram87_run0_eq

private def box29512_8_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram87_run0 0 0 4 8 (-56896366629870) false).map Grid.toRows)
private def box29512_8_gram87_left : Option (Grid 12) := box29512_8_gram87_leftRows.map Grid.ofRows
private theorem box29512_8_gram87_left_eq : splitChild? row29512Orientation.signs box29512_8_gram87_run0 0 0 4 8 (-56896366629870) false = box29512_8_gram87_left := by decide +kernel

private def box29512_8_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram87_run0 0 0 4 8 (-56896366629870) true).map Grid.toRows)
private def box29512_8_gram87_right : Option (Grid 12) := box29512_8_gram87_rightRows.map Grid.ofRows
private theorem box29512_8_gram87_right_eq : splitChild? row29512Orientation.signs box29512_8_gram87_run0 0 0 4 8 (-56896366629870) true = box29512_8_gram87_right := by decide +kernel

private def box29512_8_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram87_left.bind (run row29512Orientation.signs 21 0x876176b996b797b6768461849681648196b7648761a5a18497817681a187a685a7847184647287408140))).map Grid.toRows)
private def box29512_8_gram88_run0 : Option (Grid 12) := box29512_8_gram88_run0Rows.map Grid.ofRows
private theorem box29512_8_gram88_run0_eq : (box29512_8_gram87_left.bind (run row29512Orientation.signs 21 0x876176b996b797b6768461849681648196b7648761a5a18497817681a187a685a7847184647287408140)) = box29512_8_gram88_run0 := by decide +kernel

private theorem box29512_8_gram88_run : box29512_8_gram87_left.bind (run row29512Orientation.signs 21 0x876176b996b797b6768461849681648196b7648761a5a18497817681a187a685a7847184647287408140) = box29512_8_gram88_run0 :=
  box29512_8_gram88_run0_eq

def box29512_8_gram88 : Tree 12 := .close 21 0x876176b996b797b6768461849681648196b7648761a5a18497817681a187a685a7847184647287408140
private theorem box29512_8_gram88_checked : box29512_8_gram88.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram87_left = true :=
  Tree.checkToFrom_close_eq box29512_8_gram88_run (by decide +kernel)

private def box29512_8_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram87_right.bind (run row29512Orientation.signs 17 0x76b996b797b69681768161a5a165a1849781a1876187a78471848740873183408140))).map Grid.toRows)
private def box29512_8_gram89_run0 : Option (Grid 12) := box29512_8_gram89_run0Rows.map Grid.ofRows
private theorem box29512_8_gram89_run0_eq : (box29512_8_gram87_right.bind (run row29512Orientation.signs 17 0x76b996b797b69681768161a5a165a1849781a1876187a78471848740873183408140)) = box29512_8_gram89_run0 := by decide +kernel

private theorem box29512_8_gram89_run : box29512_8_gram87_right.bind (run row29512Orientation.signs 17 0x76b996b797b69681768161a5a165a1849781a1876187a78471848740873183408140) = box29512_8_gram89_run0 :=
  box29512_8_gram89_run0_eq

def box29512_8_gram89 : Tree 12 := .close 17 0x76b996b797b69681768161a5a165a1849781a1876187a78471848740873183408140
private theorem box29512_8_gram89_checked : box29512_8_gram89.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram87_right = true :=
  Tree.checkToFrom_close_eq box29512_8_gram89_run (by decide +kernel)

def box29512_8_gram87 : Tree 12 := .split 4 0x8742428081308320 4 8 (-56896366629870) box29512_8_gram88 box29512_8_gram89
private theorem box29512_8_gram87_checked : box29512_8_gram87.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram85_right = true :=
  Tree.checkToFrom_split_eq box29512_8_gram87_run box29512_8_gram87_left_eq box29512_8_gram87_right_eq box29512_8_gram88_checked box29512_8_gram89_checked

def box29512_8_gram85 : Tree 12 := .split 0 0x0 0 8 (184542985463034) box29512_8_gram86 box29512_8_gram87
private theorem box29512_8_gram85_checked : box29512_8_gram85.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram84_left = true :=
  Tree.checkToFrom_split_eq box29512_8_gram85_run box29512_8_gram85_left_eq box29512_8_gram85_right_eq box29512_8_gram86_checked box29512_8_gram87_checked

private def box29512_8_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram84_right.bind (run row29512Orientation.signs 11 0x87a4a740a074a08264a8a784a2848374648287424280))).map Grid.toRows)
private def box29512_8_gram90_run0 : Option (Grid 12) := box29512_8_gram90_run0Rows.map Grid.ofRows
private theorem box29512_8_gram90_run0_eq : (box29512_8_gram84_right.bind (run row29512Orientation.signs 11 0x87a4a740a074a08264a8a784a2848374648287424280)) = box29512_8_gram90_run0 := by decide +kernel

private theorem box29512_8_gram90_run : box29512_8_gram84_right.bind (run row29512Orientation.signs 11 0x87a4a740a074a08264a8a784a2848374648287424280) = box29512_8_gram90_run0 :=
  box29512_8_gram90_run0_eq

private def box29512_8_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram90_run0 0 0 0 8 (184542985463034) false).map Grid.toRows)
private def box29512_8_gram90_left : Option (Grid 12) := box29512_8_gram90_leftRows.map Grid.ofRows
private theorem box29512_8_gram90_left_eq : splitChild? row29512Orientation.signs box29512_8_gram90_run0 0 0 0 8 (184542985463034) false = box29512_8_gram90_left := by decide +kernel

private def box29512_8_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_8_gram90_run0 0 0 0 8 (184542985463034) true).map Grid.toRows)
private def box29512_8_gram90_right : Option (Grid 12) := box29512_8_gram90_rightRows.map Grid.ofRows
private theorem box29512_8_gram90_right_eq : splitChild? row29512Orientation.signs box29512_8_gram90_run0 0 0 0 8 (184542985463034) true = box29512_8_gram90_right := by decide +kernel

private def box29512_8_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram90_left.bind (run row29512Orientation.signs 1 0x8740))).map Grid.toRows)
private def box29512_8_gram91_run0 : Option (Grid 12) := box29512_8_gram91_run0Rows.map Grid.ofRows
private theorem box29512_8_gram91_run0_eq : (box29512_8_gram90_left.bind (run row29512Orientation.signs 1 0x8740)) = box29512_8_gram91_run0 := by decide +kernel

private theorem box29512_8_gram91_run : box29512_8_gram90_left.bind (run row29512Orientation.signs 1 0x8740) = box29512_8_gram91_run0 :=
  box29512_8_gram91_run0_eq

def box29512_8_gram91 : Tree 12 := .close 1 0x8740
private theorem box29512_8_gram91_checked : box29512_8_gram91.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram90_left = true :=
  Tree.checkToFrom_close_eq box29512_8_gram91_run (by decide +kernel)

private def box29512_8_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram90_right.bind (run row29512Orientation.signs 32 0x903191b790b7b165b06491329281b570b47061a5b094b064b07250717521b470a1406140a187b276b09475a35263a082a740634076206310b497a284a3743274b0649473a25375826482a0826072978142703270217073406487a28742872187b0877184618470846084a253904376829481874081408130))).map Grid.toRows)
private def box29512_8_gram92_run0 : Option (Grid 12) := box29512_8_gram92_run0Rows.map Grid.ofRows
private theorem box29512_8_gram92_run0_eq : (box29512_8_gram90_right.bind (run row29512Orientation.signs 32 0x903191b790b7b165b06491329281b570b47061a5b094b064b07250717521b470a1406140a187b276b09475a35263a082a740634076206310b497a284a3743274b0649473a25375826482a0826072978142703270217073406487a28742872187b0877184618470846084a253904376829481874081408130)) = box29512_8_gram92_run0 := by decide +kernel

private def box29512_8_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_8_gram92_run0.bind (run row29512Orientation.signs 28 0x903191b790b7b165b06491329281b570b47061a5b094b064b07250717521b470a1406140a187b276b09475a35263a082a740634076206310))).map Grid.toRows)
private def box29512_8_gram92_run32 : Option (Grid 12) := box29512_8_gram92_run32Rows.map Grid.ofRows
private theorem box29512_8_gram92_run32_eq : (box29512_8_gram92_run0.bind (run row29512Orientation.signs 28 0x903191b790b7b165b06491329281b570b47061a5b094b064b07250717521b470a1406140a187b276b09475a35263a082a740634076206310)) = box29512_8_gram92_run32 := by decide +kernel

private theorem box29512_8_gram92_run : box29512_8_gram90_right.bind (run row29512Orientation.signs 60 0x903191b790b7b165b06491329281b570b47061a5b094b064b07250717521b470a1406140a187b276b09475a35263a082a740634076206310b497a284a3743274b0649473a25375826482a0826072978142703270217073406487a28742872187b0877184618470846084a253904376829481874081408130) = box29512_8_gram92_run32 :=
  run_from_eq row29512Orientation.signs 32 28 0x903191b790b7b165b06491329281b570b47061a5b094b064b07250717521b470a1406140a187b276b09475a35263a082a740634076206310b497a284a3743274b0649473a25375826482a0826072978142703270217073406487a28742872187b0877184618470846084a253904376829481874081408130 box29512_8_gram92_run0_eq (box29512_8_gram92_run32_eq)

def box29512_8_gram92 : Tree 12 := .close 60 0x903191b790b7b165b06491329281b570b47061a5b094b064b07250717521b470a1406140a187b276b09475a35263a082a740634076206310b497a284a3743274b0649473a25375826482a0826072978142703270217073406487a28742872187b0877184618470846084a253904376829481874081408130
private theorem box29512_8_gram92_checked : box29512_8_gram92.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram90_right = true :=
  Tree.checkToFrom_close_eq box29512_8_gram92_run (by decide +kernel)

def box29512_8_gram90 : Tree 12 := .split 11 0x87a4a740a074a08264a8a784a2848374648287424280 0 8 (184542985463034) box29512_8_gram91 box29512_8_gram92
private theorem box29512_8_gram90_checked : box29512_8_gram90.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram84_right = true :=
  Tree.checkToFrom_split_eq box29512_8_gram90_run box29512_8_gram90_left_eq box29512_8_gram90_right_eq box29512_8_gram91_checked box29512_8_gram92_checked

def box29512_8_gram84 : Tree 12 := .split 0 0x0 4 8 (-45341255885944) box29512_8_gram85 box29512_8_gram90
private theorem box29512_8_gram84_checked : box29512_8_gram84.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram82_right = true :=
  Tree.checkToFrom_split_eq box29512_8_gram84_run box29512_8_gram84_left_eq box29512_8_gram84_right_eq box29512_8_gram85_checked box29512_8_gram90_checked

def box29512_8_gram82 : Tree 12 := .split 0 0x0 0 8 (161973164625161) box29512_8_gram83 box29512_8_gram84
theorem box29512_8_gram82_checked : box29512_8_gram82.checkToFrom row29512Orientation.signs (fun _ => false) box29512_8_gram38_right = true :=
  Tree.checkToFrom_split_eq box29512_8_gram82_run box29512_8_gram82_left_eq box29512_8_gram82_right_eq box29512_8_gram83_checked box29512_8_gram84_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
