module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box02.Bounds

/-! # Gram checks for row 30498 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram0_left.bind (run row30498Orientation.signs 16 0xa072a280a072a280a072a280a072a280a072a280a072703232a7b2a6a382a572))).map Grid.toRows)
private def box30498_2_gram1_run0 : Option (Grid 12) := box30498_2_gram1_run0Rows.map Grid.ofRows
private theorem box30498_2_gram1_run0_eq : (box30498_2_gram0_left.bind (run row30498Orientation.signs 16 0xa072a280a072a280a072a280a072a280a072a280a072703232a7b2a6a382a572)) = box30498_2_gram1_run0 := by decide +kernel

private theorem box30498_2_gram1_run : box30498_2_gram0_left.bind (run row30498Orientation.signs 16 0xa072a280a072a280a072a280a072a280a072a280a072703232a7b2a6a382a572) = box30498_2_gram1_run0 :=
  box30498_2_gram1_run0_eq

private def box30498_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram1_run0 0 0 5 10 (82005977891477) false).map Grid.toRows)
private def box30498_2_gram1_left : Option (Grid 12) := box30498_2_gram1_leftRows.map Grid.ofRows
private theorem box30498_2_gram1_left_eq : splitChild? row30498Orientation.signs box30498_2_gram1_run0 0 0 5 10 (82005977891477) false = box30498_2_gram1_left := by decide +kernel

private def box30498_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram1_run0 0 0 5 10 (82005977891477) true).map Grid.toRows)
private def box30498_2_gram1_right : Option (Grid 12) := box30498_2_gram1_rightRows.map Grid.ofRows
private theorem box30498_2_gram1_right_eq : splitChild? row30498Orientation.signs box30498_2_gram1_run0 0 0 5 10 (82005977891477) true = box30498_2_gram1_right := by decide +kernel

private theorem box30498_2_gram2_run : box30498_2_gram1_left.bind (run row30498Orientation.signs 0 0x0) = box30498_2_gram1_left :=
  run_from_zero row30498Orientation.signs 0 box30498_2_gram1_left

private def box30498_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram1_left 0 0 5 10 (48879753907681) false).map Grid.toRows)
private def box30498_2_gram2_left : Option (Grid 12) := box30498_2_gram2_leftRows.map Grid.ofRows
private theorem box30498_2_gram2_left_eq : splitChild? row30498Orientation.signs box30498_2_gram1_left 0 0 5 10 (48879753907681) false = box30498_2_gram2_left := by decide +kernel

private def box30498_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram1_left 0 0 5 10 (48879753907681) true).map Grid.toRows)
private def box30498_2_gram2_right : Option (Grid 12) := box30498_2_gram2_rightRows.map Grid.ofRows
private theorem box30498_2_gram2_right_eq : splitChild? row30498Orientation.signs box30498_2_gram1_left 0 0 5 10 (48879753907681) true = box30498_2_gram2_right := by decide +kernel

private def box30498_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram2_left.bind (run row30498Orientation.signs 12 0x65a0a28050a8a382a072703232a032a7b7a5b2a5a38232a0))).map Grid.toRows)
private def box30498_2_gram3_run0 : Option (Grid 12) := box30498_2_gram3_run0Rows.map Grid.ofRows
private theorem box30498_2_gram3_run0_eq : (box30498_2_gram2_left.bind (run row30498Orientation.signs 12 0x65a0a28050a8a382a072703232a032a7b7a5b2a5a38232a0)) = box30498_2_gram3_run0 := by decide +kernel

private theorem box30498_2_gram3_run : box30498_2_gram2_left.bind (run row30498Orientation.signs 12 0x65a0a28050a8a382a072703232a032a7b7a5b2a5a38232a0) = box30498_2_gram3_run0 :=
  box30498_2_gram3_run0_eq

private def box30498_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram3_run0 0 0 2 10 (-133960314887362) false).map Grid.toRows)
private def box30498_2_gram3_left : Option (Grid 12) := box30498_2_gram3_leftRows.map Grid.ofRows
private theorem box30498_2_gram3_left_eq : splitChild? row30498Orientation.signs box30498_2_gram3_run0 0 0 2 10 (-133960314887362) false = box30498_2_gram3_left := by decide +kernel

private def box30498_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram3_run0 0 0 2 10 (-133960314887362) true).map Grid.toRows)
private def box30498_2_gram3_right : Option (Grid 12) := box30498_2_gram3_rightRows.map Grid.ofRows
private theorem box30498_2_gram3_right_eq : splitChild? row30498Orientation.signs box30498_2_gram3_run0 0 0 2 10 (-133960314887362) true = box30498_2_gram3_right := by decide +kernel

private def box30498_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram3_left.bind (run row30498Orientation.signs 8 0x30a770a3a073a382a082a37282a032a0))).map Grid.toRows)
private def box30498_2_gram4_run0 : Option (Grid 12) := box30498_2_gram4_run0Rows.map Grid.ofRows
private theorem box30498_2_gram4_run0_eq : (box30498_2_gram3_left.bind (run row30498Orientation.signs 8 0x30a770a3a073a382a082a37282a032a0)) = box30498_2_gram4_run0 := by decide +kernel

private theorem box30498_2_gram4_run : box30498_2_gram3_left.bind (run row30498Orientation.signs 8 0x30a770a3a073a382a082a37282a032a0) = box30498_2_gram4_run0 :=
  box30498_2_gram4_run0_eq

def box30498_2_gram4 : Tree 12 := .close 8 0x30a770a3a073a382a082a37282a032a0
private theorem box30498_2_gram4_checked : box30498_2_gram4.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box30498_2_gram4_run (by decide +kernel)

private def box30498_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram3_right.bind (run row30498Orientation.signs 32 0x329792a6a986a9b598b597b596b5ba75b8759574b75454717120b49774a5b4757032547186a032a08760712032a7a382a0826072b762756232a0215050a876a265a250a2a072))).map Grid.toRows)
private def box30498_2_gram5_run0 : Option (Grid 12) := box30498_2_gram5_run0Rows.map Grid.ofRows
private theorem box30498_2_gram5_run0_eq : (box30498_2_gram3_right.bind (run row30498Orientation.signs 32 0x329792a6a986a9b598b597b596b5ba75b8759574b75454717120b49774a5b4757032547186a032a08760712032a7a382a0826072b762756232a0215050a876a265a250a2a072)) = box30498_2_gram5_run0 := by decide +kernel

private def box30498_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram5_run0.bind (run row30498Orientation.signs 3 0x329792a6a986))).map Grid.toRows)
private def box30498_2_gram5_run32 : Option (Grid 12) := box30498_2_gram5_run32Rows.map Grid.ofRows
private theorem box30498_2_gram5_run32_eq : (box30498_2_gram5_run0.bind (run row30498Orientation.signs 3 0x329792a6a986)) = box30498_2_gram5_run32 := by decide +kernel

private theorem box30498_2_gram5_run : box30498_2_gram3_right.bind (run row30498Orientation.signs 35 0x329792a6a986a9b598b597b596b5ba75b8759574b75454717120b49774a5b4757032547186a032a08760712032a7a382a0826072b762756232a0215050a876a265a250a2a072) = box30498_2_gram5_run32 :=
  run_from_eq row30498Orientation.signs 32 3 0x329792a6a986a9b598b597b596b5ba75b8759574b75454717120b49774a5b4757032547186a032a08760712032a7a382a0826072b762756232a0215050a876a265a250a2a072 box30498_2_gram5_run0_eq (box30498_2_gram5_run32_eq)

def box30498_2_gram5 : Tree 12 := .close 35 0x329792a6a986a9b598b597b596b5ba75b8759574b75454717120b49774a5b4757032547186a032a08760712032a7a382a0826072b762756232a0215050a876a265a250a2a072
private theorem box30498_2_gram5_checked : box30498_2_gram5.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box30498_2_gram5_run (by decide +kernel)

def box30498_2_gram3 : Tree 12 := .split 12 0x65a0a28050a8a382a072703232a032a7b7a5b2a5a38232a0 2 10 (-133960314887362) box30498_2_gram4 box30498_2_gram5
private theorem box30498_2_gram3_checked : box30498_2_gram3.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box30498_2_gram3_run box30498_2_gram3_left_eq box30498_2_gram3_right_eq box30498_2_gram4_checked box30498_2_gram5_checked

private def box30498_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram2_right.bind (run row30498Orientation.signs 7 0x32a7b7a5b2a5a382a07232a0a280))).map Grid.toRows)
private def box30498_2_gram6_run0 : Option (Grid 12) := box30498_2_gram6_run0Rows.map Grid.ofRows
private theorem box30498_2_gram6_run0_eq : (box30498_2_gram2_right.bind (run row30498Orientation.signs 7 0x32a7b7a5b2a5a382a07232a0a280)) = box30498_2_gram6_run0 := by decide +kernel

private theorem box30498_2_gram6_run : box30498_2_gram2_right.bind (run row30498Orientation.signs 7 0x32a7b7a5b2a5a382a07232a0a280) = box30498_2_gram6_run0 :=
  box30498_2_gram6_run0_eq

private def box30498_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram6_run0 0 0 2 10 (-133960314887362) false).map Grid.toRows)
private def box30498_2_gram6_left : Option (Grid 12) := box30498_2_gram6_leftRows.map Grid.ofRows
private theorem box30498_2_gram6_left_eq : splitChild? row30498Orientation.signs box30498_2_gram6_run0 0 0 2 10 (-133960314887362) false = box30498_2_gram6_left := by decide +kernel

private def box30498_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram6_run0 0 0 2 10 (-133960314887362) true).map Grid.toRows)
private def box30498_2_gram6_right : Option (Grid 12) := box30498_2_gram6_rightRows.map Grid.ofRows
private theorem box30498_2_gram6_right_eq : splitChild? row30498Orientation.signs box30498_2_gram6_run0 0 0 2 10 (-133960314887362) true = box30498_2_gram6_right := by decide +kernel

private def box30498_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram6_left.bind (run row30498Orientation.signs 8 0x30a770a3a073a382a082a37282a032a0))).map Grid.toRows)
private def box30498_2_gram7_run0 : Option (Grid 12) := box30498_2_gram7_run0Rows.map Grid.ofRows
private theorem box30498_2_gram7_run0_eq : (box30498_2_gram6_left.bind (run row30498Orientation.signs 8 0x30a770a3a073a382a082a37282a032a0)) = box30498_2_gram7_run0 := by decide +kernel

private theorem box30498_2_gram7_run : box30498_2_gram6_left.bind (run row30498Orientation.signs 8 0x30a770a3a073a382a082a37282a032a0) = box30498_2_gram7_run0 :=
  box30498_2_gram7_run0_eq

def box30498_2_gram7 : Tree 12 := .close 8 0x30a770a3a073a382a082a37282a032a0
private theorem box30498_2_gram7_checked : box30498_2_gram7.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box30498_2_gram7_run (by decide +kernel)

private def box30498_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram6_right.bind (run row30498Orientation.signs 32 0x71b5b7a571a5a1b4b1a4ba54b754a154b4715471ba607120b497219792b69675a175917595749174b754b093908298325471b04165a082a07120549792b69675217571b4927380738762b36270324051712040ba95b754b732a7b497a3826382a08263726072b762b052703265a082a032a0876050a876a265a250a2a072ba62))).map Grid.toRows)
private def box30498_2_gram8_run0 : Option (Grid 12) := box30498_2_gram8_run0Rows.map Grid.ofRows
private theorem box30498_2_gram8_run0_eq : (box30498_2_gram6_right.bind (run row30498Orientation.signs 32 0x71b5b7a571a5a1b4b1a4ba54b754a154b4715471ba607120b497219792b69675a175917595749174b754b093908298325471b04165a082a07120549792b69675217571b4927380738762b36270324051712040ba95b754b732a7b497a3826382a08263726072b762b052703265a082a032a0876050a876a265a250a2a072ba62)) = box30498_2_gram8_run0 := by decide +kernel

private def box30498_2_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram8_run0.bind (run row30498Orientation.signs 32 0x71b5b7a571a5a1b4b1a4ba54b754a154b4715471ba607120b497219792b69675a175917595749174b754b093908298325471b04165a082a07120549792b69675))).map Grid.toRows)
private def box30498_2_gram8_run32 : Option (Grid 12) := box30498_2_gram8_run32Rows.map Grid.ofRows
private theorem box30498_2_gram8_run32_eq : (box30498_2_gram8_run0.bind (run row30498Orientation.signs 32 0x71b5b7a571a5a1b4b1a4ba54b754a154b4715471ba607120b497219792b69675a175917595749174b754b093908298325471b04165a082a07120549792b69675)) = box30498_2_gram8_run32 := by decide +kernel

private theorem box30498_2_gram8_run : box30498_2_gram6_right.bind (run row30498Orientation.signs 64 0x71b5b7a571a5a1b4b1a4ba54b754a154b4715471ba607120b497219792b69675a175917595749174b754b093908298325471b04165a082a07120549792b69675217571b4927380738762b36270324051712040ba95b754b732a7b497a3826382a08263726072b762b052703265a082a032a0876050a876a265a250a2a072ba62) = box30498_2_gram8_run32 :=
  run_from_eq row30498Orientation.signs 32 32 0x71b5b7a571a5a1b4b1a4ba54b754a154b4715471ba607120b497219792b69675a175917595749174b754b093908298325471b04165a082a07120549792b69675217571b4927380738762b36270324051712040ba95b754b732a7b497a3826382a08263726072b762b052703265a082a032a0876050a876a265a250a2a072ba62 box30498_2_gram8_run0_eq (box30498_2_gram8_run32_eq)

def box30498_2_gram8 : Tree 12 := .close 64 0x71b5b7a571a5a1b4b1a4ba54b754a154b4715471ba607120b497219792b69675a175917595749174b754b093908298325471b04165a082a07120549792b69675217571b4927380738762b36270324051712040ba95b754b732a7b497a3826382a08263726072b762b052703265a082a032a0876050a876a265a250a2a072ba62
private theorem box30498_2_gram8_checked : box30498_2_gram8.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box30498_2_gram8_run (by decide +kernel)

def box30498_2_gram6 : Tree 12 := .split 7 0x32a7b7a5b2a5a382a07232a0a280 2 10 (-133960314887362) box30498_2_gram7 box30498_2_gram8
private theorem box30498_2_gram6_checked : box30498_2_gram6.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box30498_2_gram6_run box30498_2_gram6_left_eq box30498_2_gram6_right_eq box30498_2_gram7_checked box30498_2_gram8_checked

def box30498_2_gram2 : Tree 12 := .split 0 0x0 5 10 (48879753907681) box30498_2_gram3 box30498_2_gram6
private theorem box30498_2_gram2_checked : box30498_2_gram2.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box30498_2_gram2_run box30498_2_gram2_left_eq box30498_2_gram2_right_eq box30498_2_gram3_checked box30498_2_gram6_checked

private def box30498_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram1_right.bind (run row30498Orientation.signs 25 0xb0a4a072b0524051504140ba54b7b497a2b650a2a072ba62b762b052703250a832a7a2b6b7a5b2a576a250a2a072ba52a280))).map Grid.toRows)
private def box30498_2_gram9_run0 : Option (Grid 12) := box30498_2_gram9_run0Rows.map Grid.ofRows
private theorem box30498_2_gram9_run0_eq : (box30498_2_gram1_right.bind (run row30498Orientation.signs 25 0xb0a4a072b0524051504140ba54b7b497a2b650a2a072ba62b762b052703250a832a7a2b6b7a5b2a576a250a2a072ba52a280)) = box30498_2_gram9_run0 := by decide +kernel

private theorem box30498_2_gram9_run : box30498_2_gram1_right.bind (run row30498Orientation.signs 25 0xb0a4a072b0524051504140ba54b7b497a2b650a2a072ba62b762b052703250a832a7a2b6b7a5b2a576a250a2a072ba52a280) = box30498_2_gram9_run0 :=
  box30498_2_gram9_run0_eq

def box30498_2_gram9 : Tree 12 := .close 25 0xb0a4a072b0524051504140ba54b7b497a2b650a2a072ba62b762b052703250a832a7a2b6b7a5b2a576a250a2a072ba52a280
private theorem box30498_2_gram9_checked : box30498_2_gram9.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box30498_2_gram9_run (by decide +kernel)

def box30498_2_gram1 : Tree 12 := .split 16 0xa072a280a072a280a072a280a072a280a072a280a072703232a7b2a6a382a572 5 10 (82005977891477) box30498_2_gram2 box30498_2_gram9
theorem box30498_2_gram1_checked : box30498_2_gram1.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box30498_2_gram1_run box30498_2_gram1_left_eq box30498_2_gram1_right_eq box30498_2_gram2_checked box30498_2_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
