module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12446Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12446 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12446_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12446Pattern row12446Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box12446_0_start : Option (Grid 12) := box12446_0_startRows.map Grid.ofRows
private theorem box12446_0_start_eq : (some (angleStart row12446Pattern row12446Cuts (203787883138514, 204157319045446))) = box12446_0_start := by decide +kernel

private def box12446_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_0_start.bind (run row12446Orientation.signs 10 0x21306120a27663b4b1a461a4a372327021303210))).map Grid.toRows)
private def box12446_0_gram0_run0 : Option (Grid 12) := box12446_0_gram0_run0Rows.map Grid.ofRows
private theorem box12446_0_gram0_run0_eq : (box12446_0_start.bind (run row12446Orientation.signs 10 0x21306120a27663b4b1a461a4a372327021303210)) = box12446_0_gram0_run0 := by decide +kernel

private theorem box12446_0_gram0_run : box12446_0_start.bind (run row12446Orientation.signs 10 0x21306120a27663b4b1a461a4a372327021303210) = box12446_0_gram0_run0 :=
  box12446_0_gram0_run0_eq

private def box12446_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_0_gram0_run0 0 0 3 4 (103351711889691) false).map Grid.toRows)
private def box12446_0_gram0_left : Option (Grid 12) := box12446_0_gram0_leftRows.map Grid.ofRows
private theorem box12446_0_gram0_left_eq : splitChild? row12446Orientation.signs box12446_0_gram0_run0 0 0 3 4 (103351711889691) false = box12446_0_gram0_left := by decide +kernel

private def box12446_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_0_gram0_run0 0 0 3 4 (103351711889691) true).map Grid.toRows)
private def box12446_0_gram0_right : Option (Grid 12) := box12446_0_gram0_rightRows.map Grid.ofRows
private theorem box12446_0_gram0_right_eq : splitChild? row12446Orientation.signs box12446_0_gram0_run0 0 0 3 4 (103351711889691) true = box12446_0_gram0_right := by decide +kernel

private theorem box12446_0_gram1_run : box12446_0_gram0_left.bind (run row12446Orientation.signs 0 0x0) = box12446_0_gram0_left :=
  run_from_zero row12446Orientation.signs 0 box12446_0_gram0_left

private def box12446_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_0_gram0_left 0 0 3 10 (-104069541661861) false).map Grid.toRows)
private def box12446_0_gram1_left : Option (Grid 12) := box12446_0_gram1_leftRows.map Grid.ofRows
private theorem box12446_0_gram1_left_eq : splitChild? row12446Orientation.signs box12446_0_gram0_left 0 0 3 10 (-104069541661861) false = box12446_0_gram1_left := by decide +kernel

private def box12446_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_0_gram0_left 0 0 3 10 (-104069541661861) true).map Grid.toRows)
private def box12446_0_gram1_right : Option (Grid 12) := box12446_0_gram1_rightRows.map Grid.ofRows
private theorem box12446_0_gram1_right_eq : splitChild? row12446Orientation.signs box12446_0_gram0_left 0 0 3 10 (-104069541661861) true = box12446_0_gram1_right := by decide +kernel

private def box12446_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_0_gram1_left.bind (run row12446Orientation.signs 3 0x84a9a083a831))).map Grid.toRows)
private def box12446_0_gram2_run0 : Option (Grid 12) := box12446_0_gram2_run0Rows.map Grid.ofRows
private theorem box12446_0_gram2_run0_eq : (box12446_0_gram1_left.bind (run row12446Orientation.signs 3 0x84a9a083a831)) = box12446_0_gram2_run0 := by decide +kernel

private theorem box12446_0_gram2_run : box12446_0_gram1_left.bind (run row12446Orientation.signs 3 0x84a9a083a831) = box12446_0_gram2_run0 :=
  box12446_0_gram2_run0_eq

private def box12446_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_0_gram2_run0 0 0 3 4 (58480794981800) false).map Grid.toRows)
private def box12446_0_gram2_left : Option (Grid 12) := box12446_0_gram2_leftRows.map Grid.ofRows
private theorem box12446_0_gram2_left_eq : splitChild? row12446Orientation.signs box12446_0_gram2_run0 0 0 3 4 (58480794981800) false = box12446_0_gram2_left := by decide +kernel

private def box12446_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_0_gram2_run0 0 0 3 4 (58480794981800) true).map Grid.toRows)
private def box12446_0_gram2_right : Option (Grid 12) := box12446_0_gram2_rightRows.map Grid.ofRows
private theorem box12446_0_gram2_right_eq : splitChild? row12446Orientation.signs box12446_0_gram2_run0 0 0 3 4 (58480794981800) true = box12446_0_gram2_right := by decide +kernel

private def box12446_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_0_gram2_left.bind (run row12446Orientation.signs 4 0x63a4a39460844031))).map Grid.toRows)
private def box12446_0_gram3_run0 : Option (Grid 12) := box12446_0_gram3_run0Rows.map Grid.ofRows
private theorem box12446_0_gram3_run0_eq : (box12446_0_gram2_left.bind (run row12446Orientation.signs 4 0x63a4a39460844031)) = box12446_0_gram3_run0 := by decide +kernel

private theorem box12446_0_gram3_run : box12446_0_gram2_left.bind (run row12446Orientation.signs 4 0x63a4a39460844031) = box12446_0_gram3_run0 :=
  box12446_0_gram3_run0_eq

private def box12446_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_0_gram3_run0 0 0 3 10 (-141755364574306) false).map Grid.toRows)
private def box12446_0_gram3_left : Option (Grid 12) := box12446_0_gram3_leftRows.map Grid.ofRows
private theorem box12446_0_gram3_left_eq : splitChild? row12446Orientation.signs box12446_0_gram3_run0 0 0 3 10 (-141755364574306) false = box12446_0_gram3_left := by decide +kernel

private def box12446_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_0_gram3_run0 0 0 3 10 (-141755364574306) true).map Grid.toRows)
private def box12446_0_gram3_right : Option (Grid 12) := box12446_0_gram3_rightRows.map Grid.ofRows
private theorem box12446_0_gram3_right_eq : splitChild? row12446Orientation.signs box12446_0_gram3_run0 0 0 3 10 (-141755364574306) true = box12446_0_gram3_right := by decide +kernel

private def box12446_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_0_gram3_left.bind (run row12446Orientation.signs 27 0xb183b162b3526152b2a132412130321021ba65a9b1a842b6a27632b5a894b36476a3b2a184a9b1a853a763a4a89484a381a3ba43a543))).map Grid.toRows)
private def box12446_0_gram4_run0 : Option (Grid 12) := box12446_0_gram4_run0Rows.map Grid.ofRows
private theorem box12446_0_gram4_run0_eq : (box12446_0_gram3_left.bind (run row12446Orientation.signs 27 0xb183b162b3526152b2a132412130321021ba65a9b1a842b6a27632b5a894b36476a3b2a184a9b1a853a763a4a89484a381a3ba43a543)) = box12446_0_gram4_run0 := by decide +kernel

private theorem box12446_0_gram4_run : box12446_0_gram3_left.bind (run row12446Orientation.signs 27 0xb183b162b3526152b2a132412130321021ba65a9b1a842b6a27632b5a894b36476a3b2a184a9b1a853a763a4a89484a381a3ba43a543) = box12446_0_gram4_run0 :=
  box12446_0_gram4_run0_eq

def box12446_0_gram4 : Tree 12 := .close 27 0xb183b162b3526152b2a132412130321021ba65a9b1a842b6a27632b5a894b36476a3b2a184a9b1a853a763a4a89484a381a3ba43a543
private theorem box12446_0_gram4_checked : box12446_0_gram4.checkToFrom row12446Orientation.signs (fun _ => false) box12446_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box12446_0_gram4_run (by decide +kernel)

private def box12446_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_0_gram3_right.bind (run row12446Orientation.signs 3 0x2130327070a3))).map Grid.toRows)
private def box12446_0_gram5_run0 : Option (Grid 12) := box12446_0_gram5_run0Rows.map Grid.ofRows
private theorem box12446_0_gram5_run0_eq : (box12446_0_gram3_right.bind (run row12446Orientation.signs 3 0x2130327070a3)) = box12446_0_gram5_run0 := by decide +kernel

private theorem box12446_0_gram5_run : box12446_0_gram3_right.bind (run row12446Orientation.signs 3 0x2130327070a3) = box12446_0_gram5_run0 :=
  box12446_0_gram5_run0_eq

private def box12446_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_0_gram5_run0 0 0 3 4 (36045336527855) false).map Grid.toRows)
private def box12446_0_gram5_left : Option (Grid 12) := box12446_0_gram5_leftRows.map Grid.ofRows
private theorem box12446_0_gram5_left_eq : splitChild? row12446Orientation.signs box12446_0_gram5_run0 0 0 3 4 (36045336527855) false = box12446_0_gram5_left := by decide +kernel

private def box12446_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_0_gram5_run0 0 0 3 4 (36045336527855) true).map Grid.toRows)
private def box12446_0_gram5_right : Option (Grid 12) := box12446_0_gram5_rightRows.map Grid.ofRows
private theorem box12446_0_gram5_right_eq : splitChild? row12446Orientation.signs box12446_0_gram5_run0 0 0 3 4 (36045336527855) true = box12446_0_gram5_right := by decide +kernel

private def box12446_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_0_gram5_left.bind (run row12446Orientation.signs 8 0xb943b364b0646043421093a463a44031))).map Grid.toRows)
private def box12446_0_gram6_run0 : Option (Grid 12) := box12446_0_gram6_run0Rows.map Grid.ofRows
private theorem box12446_0_gram6_run0_eq : (box12446_0_gram5_left.bind (run row12446Orientation.signs 8 0xb943b364b0646043421093a463a44031)) = box12446_0_gram6_run0 := by decide +kernel

private theorem box12446_0_gram6_run : box12446_0_gram5_left.bind (run row12446Orientation.signs 8 0xb943b364b0646043421093a463a44031) = box12446_0_gram6_run0 :=
  box12446_0_gram6_run0_eq

private def box12446_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_0_gram6_run0 0 0 3 10 (-122912453118084) false).map Grid.toRows)
private def box12446_0_gram6_left : Option (Grid 12) := box12446_0_gram6_leftRows.map Grid.ofRows
private theorem box12446_0_gram6_left_eq : splitChild? row12446Orientation.signs box12446_0_gram6_run0 0 0 3 10 (-122912453118084) false = box12446_0_gram6_left := by decide +kernel

private def box12446_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_0_gram6_run0 0 0 3 10 (-122912453118084) true).map Grid.toRows)
private def box12446_0_gram6_right : Option (Grid 12) := box12446_0_gram6_rightRows.map Grid.ofRows
private theorem box12446_0_gram6_right_eq : splitChild? row12446Orientation.signs box12446_0_gram6_run0 0 0 3 10 (-122912453118084) true = box12446_0_gram6_right := by decide +kernel

private def box12446_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_0_gram6_left.bind (run row12446Orientation.signs 14 0x5062213084a9a276b36476a36043327053a793a463a470a3a543a831))).map Grid.toRows)
private def box12446_0_gram7_run0 : Option (Grid 12) := box12446_0_gram7_run0Rows.map Grid.ofRows
private theorem box12446_0_gram7_run0_eq : (box12446_0_gram6_left.bind (run row12446Orientation.signs 14 0x5062213084a9a276b36476a36043327053a793a463a470a3a543a831)) = box12446_0_gram7_run0 := by decide +kernel

private theorem box12446_0_gram7_run : box12446_0_gram6_left.bind (run row12446Orientation.signs 14 0x5062213084a9a276b36476a36043327053a793a463a470a3a543a831) = box12446_0_gram7_run0 :=
  box12446_0_gram7_run0_eq

private def box12446_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_0_gram7_run0 0 0 3 4 (24827607300882) false).map Grid.toRows)
private def box12446_0_gram7_left : Option (Grid 12) := box12446_0_gram7_leftRows.map Grid.ofRows
private theorem box12446_0_gram7_left_eq : splitChild? row12446Orientation.signs box12446_0_gram7_run0 0 0 3 4 (24827607300882) false = box12446_0_gram7_left := by decide +kernel

private def box12446_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_0_gram7_run0 0 0 3 4 (24827607300882) true).map Grid.toRows)
private def box12446_0_gram7_right : Option (Grid 12) := box12446_0_gram7_rightRows.map Grid.ofRows
private theorem box12446_0_gram7_right_eq : splitChild? row12446Orientation.signs box12446_0_gram7_run0 0 0 3 4 (24827607300882) true = box12446_0_gram7_right := by decide +kernel

private def box12446_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_0_gram7_left.bind (run row12446Orientation.signs 27 0x432040b842b632b584934253b243b043b052b2a1217032404210b1a8b39853a793a470a3ba43b943a843a543b1438143a04350434031))).map Grid.toRows)
private def box12446_0_gram8_run0 : Option (Grid 12) := box12446_0_gram8_run0Rows.map Grid.ofRows
private theorem box12446_0_gram8_run0_eq : (box12446_0_gram7_left.bind (run row12446Orientation.signs 27 0x432040b842b632b584934253b243b043b052b2a1217032404210b1a8b39853a793a470a3ba43b943a843a543b1438143a04350434031)) = box12446_0_gram8_run0 := by decide +kernel

private theorem box12446_0_gram8_run : box12446_0_gram7_left.bind (run row12446Orientation.signs 27 0x432040b842b632b584934253b243b043b052b2a1217032404210b1a8b39853a793a470a3ba43b943a843a543b1438143a04350434031) = box12446_0_gram8_run0 :=
  box12446_0_gram8_run0_eq

def box12446_0_gram8 : Tree 12 := .close 27 0x432040b842b632b584934253b243b043b052b2a1217032404210b1a8b39853a793a470a3ba43b943a843a543b1438143a04350434031
private theorem box12446_0_gram8_checked : box12446_0_gram8.checkToFrom row12446Orientation.signs (fun _ => false) box12446_0_gram7_left = true :=
  Tree.checkToFrom_close_eq box12446_0_gram8_run (by decide +kernel)

private def box12446_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_0_gram7_right.bind (run row12446Orientation.signs 4 0x643063a460434031))).map Grid.toRows)
private def box12446_0_gram9_run0 : Option (Grid 12) := box12446_0_gram9_run0Rows.map Grid.ofRows
private theorem box12446_0_gram9_run0_eq : (box12446_0_gram7_right.bind (run row12446Orientation.signs 4 0x643063a460434031)) = box12446_0_gram9_run0 := by decide +kernel

private theorem box12446_0_gram9_run : box12446_0_gram7_right.bind (run row12446Orientation.signs 4 0x643063a460434031) = box12446_0_gram9_run0 :=
  box12446_0_gram9_run0_eq

def box12446_0_gram9 : Tree 12 := .close 4 0x643063a460434031
private theorem box12446_0_gram9_checked : box12446_0_gram9.checkToFrom row12446Orientation.signs (fun _ => false) box12446_0_gram7_right = true :=
  Tree.checkToFrom_close_eq box12446_0_gram9_run (by decide +kernel)

def box12446_0_gram7 : Tree 12 := .split 14 0x5062213084a9a276b36476a36043327053a793a463a470a3a543a831 3 4 (24827607300882) box12446_0_gram8 box12446_0_gram9
private theorem box12446_0_gram7_checked : box12446_0_gram7.checkToFrom row12446Orientation.signs (fun _ => false) box12446_0_gram6_left = true :=
  Tree.checkToFrom_split_eq box12446_0_gram7_run box12446_0_gram7_left_eq box12446_0_gram7_right_eq box12446_0_gram8_checked box12446_0_gram9_checked

private def box12446_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_0_gram6_right.bind (run row12446Orientation.signs 32 0x72a6a27176216130213032b563b460b4b243b043b340b398b943b0624210b39853a760b4b943a543b243b043b0622130b398b943b2433270b39893a470a3a031))).map Grid.toRows)
private def box12446_0_gram10_run0 : Option (Grid 12) := box12446_0_gram10_run0Rows.map Grid.ofRows
private theorem box12446_0_gram10_run0_eq : (box12446_0_gram6_right.bind (run row12446Orientation.signs 32 0x72a6a27176216130213032b563b460b4b243b043b340b398b943b0624210b39853a760b4b943a543b243b043b0622130b398b943b2433270b39893a470a3a031)) = box12446_0_gram10_run0 := by decide +kernel

private theorem box12446_0_gram10_run : box12446_0_gram6_right.bind (run row12446Orientation.signs 32 0x72a6a27176216130213032b563b460b4b243b043b340b398b943b0624210b39853a760b4b943a543b243b043b0622130b398b943b2433270b39893a470a3a031) = box12446_0_gram10_run0 :=
  box12446_0_gram10_run0_eq

def box12446_0_gram10 : Tree 12 := .close 32 0x72a6a27176216130213032b563b460b4b243b043b340b398b943b0624210b39853a760b4b943a543b243b043b0622130b398b943b2433270b39893a470a3a031
private theorem box12446_0_gram10_checked : box12446_0_gram10.checkToFrom row12446Orientation.signs (fun _ => false) box12446_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box12446_0_gram10_run (by decide +kernel)

def box12446_0_gram6 : Tree 12 := .split 8 0xb943b364b0646043421093a463a44031 3 10 (-122912453118084) box12446_0_gram7 box12446_0_gram10
private theorem box12446_0_gram6_checked : box12446_0_gram6.checkToFrom row12446Orientation.signs (fun _ => false) box12446_0_gram5_left = true :=
  Tree.checkToFrom_split_eq box12446_0_gram6_run box12446_0_gram6_left_eq box12446_0_gram6_right_eq box12446_0_gram7_checked box12446_0_gram10_checked

private def box12446_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_0_gram5_right.bind (run row12446Orientation.signs 10 0x6042423140313240214043204210425360434031))).map Grid.toRows)
private def box12446_0_gram11_run0 : Option (Grid 12) := box12446_0_gram11_run0Rows.map Grid.ofRows
private theorem box12446_0_gram11_run0_eq : (box12446_0_gram5_right.bind (run row12446Orientation.signs 10 0x6042423140313240214043204210425360434031)) = box12446_0_gram11_run0 := by decide +kernel

private theorem box12446_0_gram11_run : box12446_0_gram5_right.bind (run row12446Orientation.signs 10 0x6042423140313240214043204210425360434031) = box12446_0_gram11_run0 :=
  box12446_0_gram11_run0_eq

def box12446_0_gram11 : Tree 12 := .close 10 0x6042423140313240214043204210425360434031
private theorem box12446_0_gram11_checked : box12446_0_gram11.checkToFrom row12446Orientation.signs (fun _ => false) box12446_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box12446_0_gram11_run (by decide +kernel)

def box12446_0_gram5 : Tree 12 := .split 3 0x2130327070a3 3 4 (36045336527855) box12446_0_gram6 box12446_0_gram11
private theorem box12446_0_gram5_checked : box12446_0_gram5.checkToFrom row12446Orientation.signs (fun _ => false) box12446_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box12446_0_gram5_run box12446_0_gram5_left_eq box12446_0_gram5_right_eq box12446_0_gram6_checked box12446_0_gram11_checked

def box12446_0_gram3 : Tree 12 := .split 4 0x63a4a39460844031 3 10 (-141755364574306) box12446_0_gram4 box12446_0_gram5
private theorem box12446_0_gram3_checked : box12446_0_gram3.checkToFrom row12446Orientation.signs (fun _ => false) box12446_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box12446_0_gram3_run box12446_0_gram3_left_eq box12446_0_gram3_right_eq box12446_0_gram4_checked box12446_0_gram5_checked

private def box12446_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_0_gram2_right.bind (run row12446Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12446_0_gram12_run0 : Option (Grid 12) := box12446_0_gram12_run0Rows.map Grid.ofRows
private theorem box12446_0_gram12_run0_eq : (box12446_0_gram2_right.bind (run row12446Orientation.signs 2 0x43204031)) = box12446_0_gram12_run0 := by decide +kernel

private theorem box12446_0_gram12_run : box12446_0_gram2_right.bind (run row12446Orientation.signs 2 0x43204031) = box12446_0_gram12_run0 :=
  box12446_0_gram12_run0_eq

def box12446_0_gram12 : Tree 12 := .close 2 0x43204031
private theorem box12446_0_gram12_checked : box12446_0_gram12.checkToFrom row12446Orientation.signs (fun _ => false) box12446_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box12446_0_gram12_run (by decide +kernel)

def box12446_0_gram2 : Tree 12 := .split 3 0x84a9a083a831 3 4 (58480794981800) box12446_0_gram3 box12446_0_gram12
private theorem box12446_0_gram2_checked : box12446_0_gram2.checkToFrom row12446Orientation.signs (fun _ => false) box12446_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box12446_0_gram2_run box12446_0_gram2_left_eq box12446_0_gram2_right_eq box12446_0_gram3_checked box12446_0_gram12_checked

private theorem box12446_0_gram13_run : box12446_0_gram1_right.bind (run row12446Orientation.signs 0 0x0) = box12446_0_gram1_right :=
  run_from_zero row12446Orientation.signs 0 box12446_0_gram1_right

private def box12446_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_0_gram1_right 0 0 3 4 (58480794981800) false).map Grid.toRows)
private def box12446_0_gram13_left : Option (Grid 12) := box12446_0_gram13_leftRows.map Grid.ofRows
private theorem box12446_0_gram13_left_eq : splitChild? row12446Orientation.signs box12446_0_gram1_right 0 0 3 4 (58480794981800) false = box12446_0_gram13_left := by decide +kernel

private def box12446_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_0_gram1_right 0 0 3 4 (58480794981800) true).map Grid.toRows)
private def box12446_0_gram13_right : Option (Grid 12) := box12446_0_gram13_rightRows.map Grid.ofRows
private theorem box12446_0_gram13_right_eq : splitChild? row12446Orientation.signs box12446_0_gram1_right 0 0 3 4 (58480794981800) true = box12446_0_gram13_right := by decide +kernel

private def box12446_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_0_gram13_left.bind (run row12446Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box12446_0_gram14_run0 : Option (Grid 12) := box12446_0_gram14_run0Rows.map Grid.ofRows
private theorem box12446_0_gram14_run0_eq : (box12446_0_gram13_left.bind (run row12446Orientation.signs 2 0xa0414031)) = box12446_0_gram14_run0 := by decide +kernel

private theorem box12446_0_gram14_run : box12446_0_gram13_left.bind (run row12446Orientation.signs 2 0xa0414031) = box12446_0_gram14_run0 :=
  box12446_0_gram14_run0_eq

private def box12446_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_0_gram14_run0 0 0 3 10 (-60887531900654) false).map Grid.toRows)
private def box12446_0_gram14_left : Option (Grid 12) := box12446_0_gram14_leftRows.map Grid.ofRows
private theorem box12446_0_gram14_left_eq : splitChild? row12446Orientation.signs box12446_0_gram14_run0 0 0 3 10 (-60887531900654) false = box12446_0_gram14_left := by decide +kernel

private def box12446_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_0_gram14_run0 0 0 3 10 (-60887531900654) true).map Grid.toRows)
private def box12446_0_gram14_right : Option (Grid 12) := box12446_0_gram14_rightRows.map Grid.ofRows
private theorem box12446_0_gram14_right_eq : splitChild? row12446Orientation.signs box12446_0_gram14_run0 0 0 3 10 (-60887531900654) true = box12446_0_gram14_right := by decide +kernel

private def box12446_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_0_gram14_left.bind (run row12446Orientation.signs 1 0xa083))).map Grid.toRows)
private def box12446_0_gram15_run0 : Option (Grid 12) := box12446_0_gram15_run0Rows.map Grid.ofRows
private theorem box12446_0_gram15_run0_eq : (box12446_0_gram14_left.bind (run row12446Orientation.signs 1 0xa083)) = box12446_0_gram15_run0 := by decide +kernel

private theorem box12446_0_gram15_run : box12446_0_gram14_left.bind (run row12446Orientation.signs 1 0xa083) = box12446_0_gram15_run0 :=
  box12446_0_gram15_run0_eq

private def box12446_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_0_gram15_run0 0 0 3 4 (36045336527855) false).map Grid.toRows)
private def box12446_0_gram15_left : Option (Grid 12) := box12446_0_gram15_leftRows.map Grid.ofRows
private theorem box12446_0_gram15_left_eq : splitChild? row12446Orientation.signs box12446_0_gram15_run0 0 0 3 4 (36045336527855) false = box12446_0_gram15_left := by decide +kernel

private def box12446_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_0_gram15_run0 0 0 3 4 (36045336527855) true).map Grid.toRows)
private def box12446_0_gram15_right : Option (Grid 12) := box12446_0_gram15_rightRows.map Grid.ofRows
private theorem box12446_0_gram15_right_eq : splitChild? row12446Orientation.signs box12446_0_gram15_run0 0 0 3 4 (36045336527855) true = box12446_0_gram15_right := by decide +kernel

private def box12446_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_0_gram15_left.bind (run row12446Orientation.signs 5 0xa194914393a463a44031))).map Grid.toRows)
private def box12446_0_gram16_run0 : Option (Grid 12) := box12446_0_gram16_run0Rows.map Grid.ofRows
private theorem box12446_0_gram16_run0_eq : (box12446_0_gram15_left.bind (run row12446Orientation.signs 5 0xa194914393a463a44031)) = box12446_0_gram16_run0 := by decide +kernel

private theorem box12446_0_gram16_run : box12446_0_gram15_left.bind (run row12446Orientation.signs 5 0xa194914393a463a44031) = box12446_0_gram16_run0 :=
  box12446_0_gram16_run0_eq

private def box12446_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_0_gram16_run0 0 0 3 10 (-82478536781258) false).map Grid.toRows)
private def box12446_0_gram16_left : Option (Grid 12) := box12446_0_gram16_leftRows.map Grid.ofRows
private theorem box12446_0_gram16_left_eq : splitChild? row12446Orientation.signs box12446_0_gram16_run0 0 0 3 10 (-82478536781258) false = box12446_0_gram16_left := by decide +kernel

private def box12446_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12446Orientation.signs box12446_0_gram16_run0 0 0 3 10 (-82478536781258) true).map Grid.toRows)
private def box12446_0_gram16_right : Option (Grid 12) := box12446_0_gram16_rightRows.map Grid.ofRows
private theorem box12446_0_gram16_right_eq : splitChild? row12446Orientation.signs box12446_0_gram16_run0 0 0 3 10 (-82478536781258) true = box12446_0_gram16_right := by decide +kernel

private def box12446_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_0_gram16_left.bind (run row12446Orientation.signs 23 0xa621a230613021306320321032a663b4b384608421a363a032a0a230b39886b460848493b943a03193a4a083a043))).map Grid.toRows)
private def box12446_0_gram17_run0 : Option (Grid 12) := box12446_0_gram17_run0Rows.map Grid.ofRows
private theorem box12446_0_gram17_run0_eq : (box12446_0_gram16_left.bind (run row12446Orientation.signs 23 0xa621a230613021306320321032a663b4b384608421a363a032a0a230b39886b460848493b943a03193a4a083a043)) = box12446_0_gram17_run0 := by decide +kernel

private theorem box12446_0_gram17_run : box12446_0_gram16_left.bind (run row12446Orientation.signs 23 0xa621a230613021306320321032a663b4b384608421a363a032a0a230b39886b460848493b943a03193a4a083a043) = box12446_0_gram17_run0 :=
  box12446_0_gram17_run0_eq

def box12446_0_gram17 : Tree 12 := .close 23 0xa621a230613021306320321032a663b4b384608421a363a032a0a230b39886b460848493b943a03193a4a083a043
private theorem box12446_0_gram17_checked : box12446_0_gram17.checkToFrom row12446Orientation.signs (fun _ => false) box12446_0_gram16_left = true :=
  Tree.checkToFrom_close_eq box12446_0_gram17_run (by decide +kernel)

private def box12446_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_0_gram16_right.bind (run row12446Orientation.signs 9 0x32a663b4b384849363a032a0a23093a4a031))).map Grid.toRows)
private def box12446_0_gram18_run0 : Option (Grid 12) := box12446_0_gram18_run0Rows.map Grid.ofRows
private theorem box12446_0_gram18_run0_eq : (box12446_0_gram16_right.bind (run row12446Orientation.signs 9 0x32a663b4b384849363a032a0a23093a4a031)) = box12446_0_gram18_run0 := by decide +kernel

private theorem box12446_0_gram18_run : box12446_0_gram16_right.bind (run row12446Orientation.signs 9 0x32a663b4b384849363a032a0a23093a4a031) = box12446_0_gram18_run0 :=
  box12446_0_gram18_run0_eq

def box12446_0_gram18 : Tree 12 := .close 9 0x32a663b4b384849363a032a0a23093a4a031
private theorem box12446_0_gram18_checked : box12446_0_gram18.checkToFrom row12446Orientation.signs (fun _ => false) box12446_0_gram16_right = true :=
  Tree.checkToFrom_close_eq box12446_0_gram18_run (by decide +kernel)

def box12446_0_gram16 : Tree 12 := .split 5 0xa194914393a463a44031 3 10 (-82478536781258) box12446_0_gram17 box12446_0_gram18
private theorem box12446_0_gram16_checked : box12446_0_gram16.checkToFrom row12446Orientation.signs (fun _ => false) box12446_0_gram15_left = true :=
  Tree.checkToFrom_split_eq box12446_0_gram16_run box12446_0_gram16_left_eq box12446_0_gram16_right_eq box12446_0_gram17_checked box12446_0_gram18_checked

private def box12446_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_0_gram15_right.bind (run row12446Orientation.signs 13 0x20646043634242314031324021404320421063b463a442534031))).map Grid.toRows)
private def box12446_0_gram19_run0 : Option (Grid 12) := box12446_0_gram19_run0Rows.map Grid.ofRows
private theorem box12446_0_gram19_run0_eq : (box12446_0_gram15_right.bind (run row12446Orientation.signs 13 0x20646043634242314031324021404320421063b463a442534031)) = box12446_0_gram19_run0 := by decide +kernel

private theorem box12446_0_gram19_run : box12446_0_gram15_right.bind (run row12446Orientation.signs 13 0x20646043634242314031324021404320421063b463a442534031) = box12446_0_gram19_run0 :=
  box12446_0_gram19_run0_eq

def box12446_0_gram19 : Tree 12 := .close 13 0x20646043634242314031324021404320421063b463a442534031
private theorem box12446_0_gram19_checked : box12446_0_gram19.checkToFrom row12446Orientation.signs (fun _ => false) box12446_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box12446_0_gram19_run (by decide +kernel)

def box12446_0_gram15 : Tree 12 := .split 1 0xa083 3 4 (36045336527855) box12446_0_gram16 box12446_0_gram19
private theorem box12446_0_gram15_checked : box12446_0_gram15.checkToFrom row12446Orientation.signs (fun _ => false) box12446_0_gram14_left = true :=
  Tree.checkToFrom_split_eq box12446_0_gram15_run box12446_0_gram15_left_eq box12446_0_gram15_right_eq box12446_0_gram16_checked box12446_0_gram19_checked

private def box12446_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_0_gram14_right.bind (run row12446Orientation.signs 13 0x63a2a372637232a1a231762163a072302130321021a370a3a031))).map Grid.toRows)
private def box12446_0_gram20_run0 : Option (Grid 12) := box12446_0_gram20_run0Rows.map Grid.ofRows
private theorem box12446_0_gram20_run0_eq : (box12446_0_gram14_right.bind (run row12446Orientation.signs 13 0x63a2a372637232a1a231762163a072302130321021a370a3a031)) = box12446_0_gram20_run0 := by decide +kernel

private theorem box12446_0_gram20_run : box12446_0_gram14_right.bind (run row12446Orientation.signs 13 0x63a2a372637232a1a231762163a072302130321021a370a3a031) = box12446_0_gram20_run0 :=
  box12446_0_gram20_run0_eq

def box12446_0_gram20 : Tree 12 := .close 13 0x63a2a372637232a1a231762163a072302130321021a370a3a031
private theorem box12446_0_gram20_checked : box12446_0_gram20.checkToFrom row12446Orientation.signs (fun _ => false) box12446_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box12446_0_gram20_run (by decide +kernel)

def box12446_0_gram14 : Tree 12 := .split 2 0xa0414031 3 10 (-60887531900654) box12446_0_gram15 box12446_0_gram20
private theorem box12446_0_gram14_checked : box12446_0_gram14.checkToFrom row12446Orientation.signs (fun _ => false) box12446_0_gram13_left = true :=
  Tree.checkToFrom_split_eq box12446_0_gram14_run box12446_0_gram14_left_eq box12446_0_gram14_right_eq box12446_0_gram15_checked box12446_0_gram20_checked

private def box12446_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_0_gram13_right.bind (run row12446Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12446_0_gram21_run0 : Option (Grid 12) := box12446_0_gram21_run0Rows.map Grid.ofRows
private theorem box12446_0_gram21_run0_eq : (box12446_0_gram13_right.bind (run row12446Orientation.signs 2 0x43204031)) = box12446_0_gram21_run0 := by decide +kernel

private theorem box12446_0_gram21_run : box12446_0_gram13_right.bind (run row12446Orientation.signs 2 0x43204031) = box12446_0_gram21_run0 :=
  box12446_0_gram21_run0_eq

def box12446_0_gram21 : Tree 12 := .close 2 0x43204031
private theorem box12446_0_gram21_checked : box12446_0_gram21.checkToFrom row12446Orientation.signs (fun _ => false) box12446_0_gram13_right = true :=
  Tree.checkToFrom_close_eq box12446_0_gram21_run (by decide +kernel)

def box12446_0_gram13 : Tree 12 := .split 0 0x0 3 4 (58480794981800) box12446_0_gram14 box12446_0_gram21
private theorem box12446_0_gram13_checked : box12446_0_gram13.checkToFrom row12446Orientation.signs (fun _ => false) box12446_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box12446_0_gram13_run box12446_0_gram13_left_eq box12446_0_gram13_right_eq box12446_0_gram14_checked box12446_0_gram21_checked

def box12446_0_gram1 : Tree 12 := .split 0 0x0 3 10 (-104069541661861) box12446_0_gram2 box12446_0_gram13
private theorem box12446_0_gram1_checked : box12446_0_gram1.checkToFrom row12446Orientation.signs (fun _ => false) box12446_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box12446_0_gram1_run box12446_0_gram1_left_eq box12446_0_gram1_right_eq box12446_0_gram2_checked box12446_0_gram13_checked

private def box12446_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12446_0_gram0_right.bind (run row12446Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12446_0_gram22_run0 : Option (Grid 12) := box12446_0_gram22_run0Rows.map Grid.ofRows
private theorem box12446_0_gram22_run0_eq : (box12446_0_gram0_right.bind (run row12446Orientation.signs 1 0x3041)) = box12446_0_gram22_run0 := by decide +kernel

private theorem box12446_0_gram22_run : box12446_0_gram0_right.bind (run row12446Orientation.signs 1 0x3041) = box12446_0_gram22_run0 :=
  box12446_0_gram22_run0_eq

def box12446_0_gram22 : Tree 12 := .close 1 0x3041
private theorem box12446_0_gram22_checked : box12446_0_gram22.checkToFrom row12446Orientation.signs (fun _ => false) box12446_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box12446_0_gram22_run (by decide +kernel)

def box12446_0_gram0 : Tree 12 := .split 10 0x21306120a27663b4b1a461a4a372327021303210 3 4 (103351711889691) box12446_0_gram1 box12446_0_gram22
private theorem box12446_0_gram0_checked : box12446_0_gram0.checkToFrom row12446Orientation.signs (fun _ => false) box12446_0_start = true :=
  Tree.checkToFrom_split_eq box12446_0_gram0_run box12446_0_gram0_left_eq box12446_0_gram0_right_eq box12446_0_gram1_checked box12446_0_gram22_checked

def box12446_0 : CoherenceTree 12 := .box box12446_0_gram0

theorem box12446_0_checked : box12446_0.withAngles row12446Pattern row12446Orientation.signs row12446Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12446Pattern) (s := row12446Orientation.signs) (cuts := row12446Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box12446_0_gram0)
    box12446_0_start_eq box12446_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
