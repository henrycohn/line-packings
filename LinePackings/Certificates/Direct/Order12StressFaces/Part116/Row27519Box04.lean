module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part116.Row27519Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part116.Row27519Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27519 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27519_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27519Pattern row27519Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box27519_4_start : Option (Grid 12) := box27519_4_startRows.map Grid.ofRows
private theorem box27519_4_start_eq : (some (angleStart row27519Pattern row27519Cuts (205265626766245, 205635062673177))) = box27519_4_start := by decide +kernel

private def box27519_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_4_start.bind (run row27519Orientation.signs 6 0x9174718484a1a18484a1a185))).map Grid.toRows)
private def box27519_4_gram0_run0 : Option (Grid 12) := box27519_4_gram0_run0Rows.map Grid.ofRows
private theorem box27519_4_gram0_run0_eq : (box27519_4_start.bind (run row27519Orientation.signs 6 0x9174718484a1a18484a1a185)) = box27519_4_gram0_run0 := by decide +kernel

private theorem box27519_4_gram0_run : box27519_4_start.bind (run row27519Orientation.signs 6 0x9174718484a1a18484a1a185) = box27519_4_gram0_run0 :=
  box27519_4_gram0_run0_eq

private def box27519_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_4_gram0_run0 0 0 5 9 (-100090846813959) false).map Grid.toRows)
private def box27519_4_gram0_left : Option (Grid 12) := box27519_4_gram0_leftRows.map Grid.ofRows
private theorem box27519_4_gram0_left_eq : splitChild? row27519Orientation.signs box27519_4_gram0_run0 0 0 5 9 (-100090846813959) false = box27519_4_gram0_left := by decide +kernel

private def box27519_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_4_gram0_run0 0 0 5 9 (-100090846813959) true).map Grid.toRows)
private def box27519_4_gram0_right : Option (Grid 12) := box27519_4_gram0_rightRows.map Grid.ofRows
private theorem box27519_4_gram0_right_eq : splitChild? row27519Orientation.signs box27519_4_gram0_run0 0 0 5 9 (-100090846813959) true = box27519_4_gram0_right := by decide +kernel

private def box27519_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_4_gram0_left.bind (run row27519Orientation.signs 6 0x602121606094967171949153))).map Grid.toRows)
private def box27519_4_gram1_run0 : Option (Grid 12) := box27519_4_gram1_run0Rows.map Grid.ofRows
private theorem box27519_4_gram1_run0_eq : (box27519_4_gram0_left.bind (run row27519Orientation.signs 6 0x602121606094967171949153)) = box27519_4_gram1_run0 := by decide +kernel

private theorem box27519_4_gram1_run : box27519_4_gram0_left.bind (run row27519Orientation.signs 6 0x602121606094967171949153) = box27519_4_gram1_run0 :=
  box27519_4_gram1_run0_eq

private def box27519_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_4_gram1_run0 0 0 1 9 (102307100761578) false).map Grid.toRows)
private def box27519_4_gram1_left : Option (Grid 12) := box27519_4_gram1_leftRows.map Grid.ofRows
private theorem box27519_4_gram1_left_eq : splitChild? row27519Orientation.signs box27519_4_gram1_run0 0 0 1 9 (102307100761578) false = box27519_4_gram1_left := by decide +kernel

private def box27519_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_4_gram1_run0 0 0 1 9 (102307100761578) true).map Grid.toRows)
private def box27519_4_gram1_right : Option (Grid 12) := box27519_4_gram1_rightRows.map Grid.ofRows
private theorem box27519_4_gram1_right_eq : splitChild? row27519Orientation.signs box27519_4_gram1_run0 0 0 1 9 (102307100761578) true = box27519_4_gram1_right := by decide +kernel

private def box27519_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_4_gram1_left.bind (run row27519Orientation.signs 22 0x9310917497649064607276917091967140317190762060947184849360727062769143917091967198319031))).map Grid.toRows)
private def box27519_4_gram2_run0 : Option (Grid 12) := box27519_4_gram2_run0Rows.map Grid.ofRows
private theorem box27519_4_gram2_run0_eq : (box27519_4_gram1_left.bind (run row27519Orientation.signs 22 0x9310917497649064607276917091967140317190762060947184849360727062769143917091967198319031)) = box27519_4_gram2_run0 := by decide +kernel

private theorem box27519_4_gram2_run : box27519_4_gram1_left.bind (run row27519Orientation.signs 22 0x9310917497649064607276917091967140317190762060947184849360727062769143917091967198319031) = box27519_4_gram2_run0 :=
  box27519_4_gram2_run0_eq

def box27519_4_gram2 : Tree 12 := .close 22 0x9310917497649064607276917091967140317190762060947184849360727062769143917091967198319031
private theorem box27519_4_gram2_checked : box27519_4_gram2.checkToFrom row27519Orientation.signs (fun _ => false) box27519_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box27519_4_gram2_run (by decide +kernel)

private def box27519_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_4_gram1_right.bind (run row27519Orientation.signs 28 0x216063946094706276919671602121606094a784718484a19671ba95a195718484a1403160212160951065b9a19560944391509190319510))).map Grid.toRows)
private def box27519_4_gram3_run0 : Option (Grid 12) := box27519_4_gram3_run0Rows.map Grid.ofRows
private theorem box27519_4_gram3_run0_eq : (box27519_4_gram1_right.bind (run row27519Orientation.signs 28 0x216063946094706276919671602121606094a784718484a19671ba95a195718484a1403160212160951065b9a19560944391509190319510)) = box27519_4_gram3_run0 := by decide +kernel

private theorem box27519_4_gram3_run : box27519_4_gram1_right.bind (run row27519Orientation.signs 28 0x216063946094706276919671602121606094a784718484a19671ba95a195718484a1403160212160951065b9a19560944391509190319510) = box27519_4_gram3_run0 :=
  box27519_4_gram3_run0_eq

private def box27519_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_4_gram3_run0 0 0 1 9 (125180883371982) false).map Grid.toRows)
private def box27519_4_gram3_left : Option (Grid 12) := box27519_4_gram3_leftRows.map Grid.ofRows
private theorem box27519_4_gram3_left_eq : splitChild? row27519Orientation.signs box27519_4_gram3_run0 0 0 1 9 (125180883371982) false = box27519_4_gram3_left := by decide +kernel

private def box27519_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_4_gram3_run0 0 0 1 9 (125180883371982) true).map Grid.toRows)
private def box27519_4_gram3_right : Option (Grid 12) := box27519_4_gram3_rightRows.map Grid.ofRows
private theorem box27519_4_gram3_right_eq : splitChild? row27519Orientation.signs box27519_4_gram3_run0 0 0 1 9 (125180883371982) true = box27519_4_gram3_right := by decide +kernel

private def box27519_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_4_gram3_left.bind (run row27519Orientation.signs 32 0x918696b598a565848564865465b385638672637286a17691a67196718271a761864185417341543171909740762061209510a6b96394609465b363726072706276915491739143917091509140919671903171903210))).map Grid.toRows)
private def box27519_4_gram4_run0 : Option (Grid 12) := box27519_4_gram4_run0Rows.map Grid.ofRows
private theorem box27519_4_gram4_run0_eq : (box27519_4_gram3_left.bind (run row27519Orientation.signs 32 0x918696b598a565848564865465b385638672637286a17691a67196718271a761864185417341543171909740762061209510a6b96394609465b363726072706276915491739143917091509140919671903171903210)) = box27519_4_gram4_run0 := by decide +kernel

private def box27519_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_4_gram4_run0.bind (run row27519Orientation.signs 11 0x918696b598a565848564865465b385638672637286a1))).map Grid.toRows)
private def box27519_4_gram4_run32 : Option (Grid 12) := box27519_4_gram4_run32Rows.map Grid.ofRows
private theorem box27519_4_gram4_run32_eq : (box27519_4_gram4_run0.bind (run row27519Orientation.signs 11 0x918696b598a565848564865465b385638672637286a1)) = box27519_4_gram4_run32 := by decide +kernel

private theorem box27519_4_gram4_run : box27519_4_gram3_left.bind (run row27519Orientation.signs 43 0x918696b598a565848564865465b385638672637286a17691a67196718271a761864185417341543171909740762061209510a6b96394609465b363726072706276915491739143917091509140919671903171903210) = box27519_4_gram4_run32 :=
  run_from_eq row27519Orientation.signs 32 11 0x918696b598a565848564865465b385638672637286a17691a67196718271a761864185417341543171909740762061209510a6b96394609465b363726072706276915491739143917091509140919671903171903210 box27519_4_gram4_run0_eq (box27519_4_gram4_run32_eq)

def box27519_4_gram4 : Tree 12 := .close 43 0x918696b598a565848564865465b385638672637286a17691a67196718271a761864185417341543171909740762061209510a6b96394609465b363726072706276915491739143917091509140919671903171903210
private theorem box27519_4_gram4_checked : box27519_4_gram4.checkToFrom row27519Orientation.signs (fun _ => false) box27519_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box27519_4_gram4_run (by decide +kernel)

private def box27519_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_4_gram3_right.bind (run row27519Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27519_4_gram5_run0 : Option (Grid 12) := box27519_4_gram5_run0Rows.map Grid.ofRows
private theorem box27519_4_gram5_run0_eq : (box27519_4_gram3_right.bind (run row27519Orientation.signs 1 0x9051)) = box27519_4_gram5_run0 := by decide +kernel

private theorem box27519_4_gram5_run : box27519_4_gram3_right.bind (run row27519Orientation.signs 1 0x9051) = box27519_4_gram5_run0 :=
  box27519_4_gram5_run0_eq

def box27519_4_gram5 : Tree 12 := .close 1 0x9051
private theorem box27519_4_gram5_checked : box27519_4_gram5.checkToFrom row27519Orientation.signs (fun _ => false) box27519_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box27519_4_gram5_run (by decide +kernel)

def box27519_4_gram3 : Tree 12 := .split 28 0x216063946094706276919671602121606094a784718484a19671ba95a195718484a1403160212160951065b9a19560944391509190319510 1 9 (125180883371982) box27519_4_gram4 box27519_4_gram5
private theorem box27519_4_gram3_checked : box27519_4_gram3.checkToFrom row27519Orientation.signs (fun _ => false) box27519_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box27519_4_gram3_run box27519_4_gram3_left_eq box27519_4_gram3_right_eq box27519_4_gram4_checked box27519_4_gram5_checked

def box27519_4_gram1 : Tree 12 := .split 6 0x602121606094967171949153 1 9 (102307100761578) box27519_4_gram2 box27519_4_gram3
private theorem box27519_4_gram1_checked : box27519_4_gram1.checkToFrom row27519Orientation.signs (fun _ => false) box27519_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27519_4_gram1_run box27519_4_gram1_left_eq box27519_4_gram1_right_eq box27519_4_gram2_checked box27519_4_gram3_checked

private theorem box27519_4_gram6_run : box27519_4_gram0_right.bind (run row27519Orientation.signs 0 0x0) = box27519_4_gram0_right :=
  run_from_zero row27519Orientation.signs 0 box27519_4_gram0_right

private def box27519_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_4_gram0_right 0 0 1 9 (131097299106973) false).map Grid.toRows)
private def box27519_4_gram6_left : Option (Grid 12) := box27519_4_gram6_leftRows.map Grid.ofRows
private theorem box27519_4_gram6_left_eq : splitChild? row27519Orientation.signs box27519_4_gram0_right 0 0 1 9 (131097299106973) false = box27519_4_gram6_left := by decide +kernel

private def box27519_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_4_gram0_right 0 0 1 9 (131097299106973) true).map Grid.toRows)
private def box27519_4_gram6_right : Option (Grid 12) := box27519_4_gram6_rightRows.map Grid.ofRows
private theorem box27519_4_gram6_right_eq : splitChild? row27519Orientation.signs box27519_4_gram0_right 0 0 1 9 (131097299106973) true = box27519_4_gram6_right := by decide +kernel

private theorem box27519_4_gram7_run : box27519_4_gram6_left.bind (run row27519Orientation.signs 0 0x0) = box27519_4_gram6_left :=
  run_from_zero row27519Orientation.signs 0 box27519_4_gram6_left

private def box27519_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_4_gram6_left 0 0 5 9 (-58997893370935) false).map Grid.toRows)
private def box27519_4_gram7_left : Option (Grid 12) := box27519_4_gram7_leftRows.map Grid.ofRows
private theorem box27519_4_gram7_left_eq : splitChild? row27519Orientation.signs box27519_4_gram6_left 0 0 5 9 (-58997893370935) false = box27519_4_gram7_left := by decide +kernel

private def box27519_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_4_gram6_left 0 0 5 9 (-58997893370935) true).map Grid.toRows)
private def box27519_4_gram7_right : Option (Grid 12) := box27519_4_gram7_rightRows.map Grid.ofRows
private theorem box27519_4_gram7_right_eq : splitChild? row27519Orientation.signs box27519_4_gram6_left 0 0 5 9 (-58997893370935) true = box27519_4_gram7_right := by decide +kernel

private def box27519_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_4_gram7_left.bind (run row27519Orientation.signs 25 0x3210213032103270213032107062327021303210609470627691967171907062769160949671719070627691ba9560949671))).map Grid.toRows)
private def box27519_4_gram8_run0 : Option (Grid 12) := box27519_4_gram8_run0Rows.map Grid.ofRows
private theorem box27519_4_gram8_run0_eq : (box27519_4_gram7_left.bind (run row27519Orientation.signs 25 0x3210213032103270213032107062327021303210609470627691967171907062769160949671719070627691ba9560949671)) = box27519_4_gram8_run0 := by decide +kernel

private theorem box27519_4_gram8_run : box27519_4_gram7_left.bind (run row27519Orientation.signs 25 0x3210213032103270213032107062327021303210609470627691967171907062769160949671719070627691ba9560949671) = box27519_4_gram8_run0 :=
  box27519_4_gram8_run0_eq

private def box27519_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_4_gram8_run0 0 0 1 9 (93828417323871) false).map Grid.toRows)
private def box27519_4_gram8_left : Option (Grid 12) := box27519_4_gram8_leftRows.map Grid.ofRows
private theorem box27519_4_gram8_left_eq : splitChild? row27519Orientation.signs box27519_4_gram8_run0 0 0 1 9 (93828417323871) false = box27519_4_gram8_left := by decide +kernel

private def box27519_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_4_gram8_run0 0 0 1 9 (93828417323871) true).map Grid.toRows)
private def box27519_4_gram8_right : Option (Grid 12) := box27519_4_gram8_rightRows.map Grid.ofRows
private theorem box27519_4_gram8_right_eq : splitChild? row27519Orientation.signs box27519_4_gram8_run0 0 0 1 9 (93828417323871) true = box27519_4_gram8_right := by decide +kernel

private def box27519_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_4_gram8_left.bind (run row27519Orientation.signs 8 0x60949064607276917091967190317190))).map Grid.toRows)
private def box27519_4_gram9_run0 : Option (Grid 12) := box27519_4_gram9_run0Rows.map Grid.ofRows
private theorem box27519_4_gram9_run0_eq : (box27519_4_gram8_left.bind (run row27519Orientation.signs 8 0x60949064607276917091967190317190)) = box27519_4_gram9_run0 := by decide +kernel

private theorem box27519_4_gram9_run : box27519_4_gram8_left.bind (run row27519Orientation.signs 8 0x60949064607276917091967190317190) = box27519_4_gram9_run0 :=
  box27519_4_gram9_run0_eq

def box27519_4_gram9 : Tree 12 := .close 8 0x60949064607276917091967190317190
private theorem box27519_4_gram9_checked : box27519_4_gram9.checkToFrom row27519Orientation.signs (fun _ => false) box27519_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box27519_4_gram9_run (by decide +kernel)

private def box27519_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_4_gram8_right.bind (run row27519Orientation.signs 32 0xa18686a5a165817465b3a68185615361862171902130a6b9a1b5b165817465b3b16386726372706276918271864173419631719032709740612063946094637270627691967173414031719032706094706276914391967190317190))).map Grid.toRows)
private def box27519_4_gram10_run0 : Option (Grid 12) := box27519_4_gram10_run0Rows.map Grid.ofRows
private theorem box27519_4_gram10_run0_eq : (box27519_4_gram8_right.bind (run row27519Orientation.signs 32 0xa18686a5a165817465b3a68185615361862171902130a6b9a1b5b165817465b3b16386726372706276918271864173419631719032709740612063946094637270627691967173414031719032706094706276914391967190317190)) = box27519_4_gram10_run0 := by decide +kernel

private def box27519_4_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_4_gram10_run0.bind (run row27519Orientation.signs 14 0xa18686a5a165817465b3a68185615361862171902130a6b9a1b5b165))).map Grid.toRows)
private def box27519_4_gram10_run32 : Option (Grid 12) := box27519_4_gram10_run32Rows.map Grid.ofRows
private theorem box27519_4_gram10_run32_eq : (box27519_4_gram10_run0.bind (run row27519Orientation.signs 14 0xa18686a5a165817465b3a68185615361862171902130a6b9a1b5b165)) = box27519_4_gram10_run32 := by decide +kernel

private theorem box27519_4_gram10_run : box27519_4_gram8_right.bind (run row27519Orientation.signs 46 0xa18686a5a165817465b3a68185615361862171902130a6b9a1b5b165817465b3b16386726372706276918271864173419631719032709740612063946094637270627691967173414031719032706094706276914391967190317190) = box27519_4_gram10_run32 :=
  run_from_eq row27519Orientation.signs 32 14 0xa18686a5a165817465b3a68185615361862171902130a6b9a1b5b165817465b3b16386726372706276918271864173419631719032709740612063946094637270627691967173414031719032706094706276914391967190317190 box27519_4_gram10_run0_eq (box27519_4_gram10_run32_eq)

def box27519_4_gram10 : Tree 12 := .close 46 0xa18686a5a165817465b3a68185615361862171902130a6b9a1b5b165817465b3b16386726372706276918271864173419631719032709740612063946094637270627691967173414031719032706094706276914391967190317190
private theorem box27519_4_gram10_checked : box27519_4_gram10.checkToFrom row27519Orientation.signs (fun _ => false) box27519_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box27519_4_gram10_run (by decide +kernel)

def box27519_4_gram8 : Tree 12 := .split 25 0x3210213032103270213032107062327021303210609470627691967171907062769160949671719070627691ba9560949671 1 9 (93828417323871) box27519_4_gram9 box27519_4_gram10
private theorem box27519_4_gram8_checked : box27519_4_gram8.checkToFrom row27519Orientation.signs (fun _ => false) box27519_4_gram7_left = true :=
  Tree.checkToFrom_split_eq box27519_4_gram8_run box27519_4_gram8_left_eq box27519_4_gram8_right_eq box27519_4_gram9_checked box27519_4_gram10_checked

private def box27519_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_4_gram7_right.bind (run row27519Orientation.signs 2 0x95baba95))).map Grid.toRows)
private def box27519_4_gram11_run0 : Option (Grid 12) := box27519_4_gram11_run0Rows.map Grid.ofRows
private theorem box27519_4_gram11_run0_eq : (box27519_4_gram7_right.bind (run row27519Orientation.signs 2 0x95baba95)) = box27519_4_gram11_run0 := by decide +kernel

private theorem box27519_4_gram11_run : box27519_4_gram7_right.bind (run row27519Orientation.signs 2 0x95baba95) = box27519_4_gram11_run0 :=
  box27519_4_gram11_run0_eq

def box27519_4_gram11 : Tree 12 := .close 2 0x95baba95
private theorem box27519_4_gram11_checked : box27519_4_gram11.checkToFrom row27519Orientation.signs (fun _ => false) box27519_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box27519_4_gram11_run (by decide +kernel)

def box27519_4_gram7 : Tree 12 := .split 0 0x0 5 9 (-58997893370935) box27519_4_gram8 box27519_4_gram11
private theorem box27519_4_gram7_checked : box27519_4_gram7.checkToFrom row27519Orientation.signs (fun _ => false) box27519_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box27519_4_gram7_run box27519_4_gram7_left_eq box27519_4_gram7_right_eq box27519_4_gram8_checked box27519_4_gram11_checked

private def box27519_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_4_gram6_right.bind (run row27519Orientation.signs 2 0x96b198a1))).map Grid.toRows)
private def box27519_4_gram12_run0 : Option (Grid 12) := box27519_4_gram12_run0Rows.map Grid.ofRows
private theorem box27519_4_gram12_run0_eq : (box27519_4_gram6_right.bind (run row27519Orientation.signs 2 0x96b198a1)) = box27519_4_gram12_run0 := by decide +kernel

private theorem box27519_4_gram12_run : box27519_4_gram6_right.bind (run row27519Orientation.signs 2 0x96b198a1) = box27519_4_gram12_run0 :=
  box27519_4_gram12_run0_eq

private def box27519_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_4_gram12_run0 0 0 5 9 (-58997893370935) false).map Grid.toRows)
private def box27519_4_gram12_left : Option (Grid 12) := box27519_4_gram12_leftRows.map Grid.ofRows
private theorem box27519_4_gram12_left_eq : splitChild? row27519Orientation.signs box27519_4_gram12_run0 0 0 5 9 (-58997893370935) false = box27519_4_gram12_left := by decide +kernel

private def box27519_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_4_gram12_run0 0 0 5 9 (-58997893370935) true).map Grid.toRows)
private def box27519_4_gram12_right : Option (Grid 12) := box27519_4_gram12_rightRows.map Grid.ofRows
private theorem box27519_4_gram12_right_eq : splitChild? row27519Orientation.signs box27519_4_gram12_run0 0 0 5 9 (-58997893370935) true = box27519_4_gram12_right := by decide +kernel

private def box27519_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_4_gram12_left.bind (run row27519Orientation.signs 9 0xa784718484a1a193a6b9b8a9a3b5ba95b195))).map Grid.toRows)
private def box27519_4_gram13_run0 : Option (Grid 12) := box27519_4_gram13_run0Rows.map Grid.ofRows
private theorem box27519_4_gram13_run0_eq : (box27519_4_gram12_left.bind (run row27519Orientation.signs 9 0xa784718484a1a193a6b9b8a9a3b5ba95b195)) = box27519_4_gram13_run0 := by decide +kernel

private theorem box27519_4_gram13_run : box27519_4_gram12_left.bind (run row27519Orientation.signs 9 0xa784718484a1a193a6b9b8a9a3b5ba95b195) = box27519_4_gram13_run0 :=
  box27519_4_gram13_run0_eq

private def box27519_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_4_gram13_run0 0 0 1 9 (156396942925085) false).map Grid.toRows)
private def box27519_4_gram13_left : Option (Grid 12) := box27519_4_gram13_leftRows.map Grid.ofRows
private theorem box27519_4_gram13_left_eq : splitChild? row27519Orientation.signs box27519_4_gram13_run0 0 0 1 9 (156396942925085) false = box27519_4_gram13_left := by decide +kernel

private def box27519_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_4_gram13_run0 0 0 1 9 (156396942925085) true).map Grid.toRows)
private def box27519_4_gram13_right : Option (Grid 12) := box27519_4_gram13_rightRows.map Grid.ofRows
private theorem box27519_4_gram13_right_eq : splitChild? row27519Orientation.signs box27519_4_gram13_run0 0 0 1 9 (156396942925085) true = box27519_4_gram13_right := by decide +kernel

private def box27519_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_4_gram13_left.bind (run row27519Orientation.signs 32 0xa186a165619465b36352a6b186a1ba81a681b861526196318621213032103265a16563a465b3637282b186a176a1a681a761b2615261739071903270216097403210b3a9a3b565b3867263727062a6b182b176a1b281a671a761b2618641602173907190216061203210b3a960947062a6b165b1b8a17691a3414031602121605210639471946194609481934391509140919031))).map Grid.toRows)
private def box27519_4_gram14_run0 : Option (Grid 12) := box27519_4_gram14_run0Rows.map Grid.ofRows
private theorem box27519_4_gram14_run0_eq : (box27519_4_gram13_left.bind (run row27519Orientation.signs 32 0xa186a165619465b36352a6b186a1ba81a681b861526196318621213032103265a16563a465b3637282b186a176a1a681a761b2615261739071903270216097403210b3a9a3b565b3867263727062a6b182b176a1b281a671a761b2618641602173907190216061203210b3a960947062a6b165b1b8a17691a3414031602121605210639471946194609481934391509140919031)) = box27519_4_gram14_run0 := by decide +kernel

private def box27519_4_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_4_gram14_run0.bind (run row27519Orientation.signs 32 0xa186a165619465b36352a6b186a1ba81a681b861526196318621213032103265a16563a465b3637282b186a176a1a681a761b2615261739071903270216097403210b3a9a3b565b3867263727062a6b182b176a1))).map Grid.toRows)
private def box27519_4_gram14_run32 : Option (Grid 12) := box27519_4_gram14_run32Rows.map Grid.ofRows
private theorem box27519_4_gram14_run32_eq : (box27519_4_gram14_run0.bind (run row27519Orientation.signs 32 0xa186a165619465b36352a6b186a1ba81a681b861526196318621213032103265a16563a465b3637282b186a176a1a681a761b2615261739071903270216097403210b3a9a3b565b3867263727062a6b182b176a1)) = box27519_4_gram14_run32 := by decide +kernel

private def box27519_4_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_4_gram14_run32.bind (run row27519Orientation.signs 10 0xa186a165619465b36352a6b186a1ba81a681b861))).map Grid.toRows)
private def box27519_4_gram14_run64 : Option (Grid 12) := box27519_4_gram14_run64Rows.map Grid.ofRows
private theorem box27519_4_gram14_run64_eq : (box27519_4_gram14_run32.bind (run row27519Orientation.signs 10 0xa186a165619465b36352a6b186a1ba81a681b861)) = box27519_4_gram14_run64 := by decide +kernel

private theorem box27519_4_gram14_run : box27519_4_gram13_left.bind (run row27519Orientation.signs 74 0xa186a165619465b36352a6b186a1ba81a681b861526196318621213032103265a16563a465b3637282b186a176a1a681a761b2615261739071903270216097403210b3a9a3b565b3867263727062a6b182b176a1b281a671a761b2618641602173907190216061203210b3a960947062a6b165b1b8a17691a3414031602121605210639471946194609481934391509140919031) = box27519_4_gram14_run64 :=
  run_from_eq row27519Orientation.signs 32 42 0xa186a165619465b36352a6b186a1ba81a681b861526196318621213032103265a16563a465b3637282b186a176a1a681a761b2615261739071903270216097403210b3a9a3b565b3867263727062a6b182b176a1b281a671a761b2618641602173907190216061203210b3a960947062a6b165b1b8a17691a3414031602121605210639471946194609481934391509140919031 box27519_4_gram14_run0_eq (run_from_eq row27519Orientation.signs 32 10 0xa186a165619465b36352a6b186a1ba81a681b861526196318621213032103265a16563a465b3637282b186a176a1a681a761b2615261739071903270216097403210b3a9a3b565b3867263727062a6b182b176a1 box27519_4_gram14_run32_eq (box27519_4_gram14_run64_eq))

def box27519_4_gram14 : Tree 12 := .close 74 0xa186a165619465b36352a6b186a1ba81a681b861526196318621213032103265a16563a465b3637282b186a176a1a681a761b2615261739071903270216097403210b3a9a3b565b3867263727062a6b182b176a1b281a671a761b2618641602173907190216061203210b3a960947062a6b165b1b8a17691a3414031602121605210639471946194609481934391509140919031
private theorem box27519_4_gram14_checked : box27519_4_gram14.checkToFrom row27519Orientation.signs (fun _ => false) box27519_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box27519_4_gram14_run (by decide +kernel)

private def box27519_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_4_gram13_right.bind (run row27519Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27519_4_gram15_run0 : Option (Grid 12) := box27519_4_gram15_run0Rows.map Grid.ofRows
private theorem box27519_4_gram15_run0_eq : (box27519_4_gram13_right.bind (run row27519Orientation.signs 1 0x9051)) = box27519_4_gram15_run0 := by decide +kernel

private theorem box27519_4_gram15_run : box27519_4_gram13_right.bind (run row27519Orientation.signs 1 0x9051) = box27519_4_gram15_run0 :=
  box27519_4_gram15_run0_eq

def box27519_4_gram15 : Tree 12 := .close 1 0x9051
private theorem box27519_4_gram15_checked : box27519_4_gram15.checkToFrom row27519Orientation.signs (fun _ => false) box27519_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box27519_4_gram15_run (by decide +kernel)

def box27519_4_gram13 : Tree 12 := .split 9 0xa784718484a1a193a6b9b8a9a3b5ba95b195 1 9 (156396942925085) box27519_4_gram14 box27519_4_gram15
private theorem box27519_4_gram13_checked : box27519_4_gram13.checkToFrom row27519Orientation.signs (fun _ => false) box27519_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box27519_4_gram13_run box27519_4_gram13_left_eq box27519_4_gram13_right_eq box27519_4_gram14_checked box27519_4_gram15_checked

private def box27519_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_4_gram12_right.bind (run row27519Orientation.signs 2 0x95baba95))).map Grid.toRows)
private def box27519_4_gram16_run0 : Option (Grid 12) := box27519_4_gram16_run0Rows.map Grid.ofRows
private theorem box27519_4_gram16_run0_eq : (box27519_4_gram12_right.bind (run row27519Orientation.signs 2 0x95baba95)) = box27519_4_gram16_run0 := by decide +kernel

private theorem box27519_4_gram16_run : box27519_4_gram12_right.bind (run row27519Orientation.signs 2 0x95baba95) = box27519_4_gram16_run0 :=
  box27519_4_gram16_run0_eq

def box27519_4_gram16 : Tree 12 := .close 2 0x95baba95
private theorem box27519_4_gram16_checked : box27519_4_gram16.checkToFrom row27519Orientation.signs (fun _ => false) box27519_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box27519_4_gram16_run (by decide +kernel)

def box27519_4_gram12 : Tree 12 := .split 2 0x96b198a1 5 9 (-58997893370935) box27519_4_gram13 box27519_4_gram16
private theorem box27519_4_gram12_checked : box27519_4_gram12.checkToFrom row27519Orientation.signs (fun _ => false) box27519_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box27519_4_gram12_run box27519_4_gram12_left_eq box27519_4_gram12_right_eq box27519_4_gram13_checked box27519_4_gram16_checked

def box27519_4_gram6 : Tree 12 := .split 0 0x0 1 9 (131097299106973) box27519_4_gram7 box27519_4_gram12
private theorem box27519_4_gram6_checked : box27519_4_gram6.checkToFrom row27519Orientation.signs (fun _ => false) box27519_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27519_4_gram6_run box27519_4_gram6_left_eq box27519_4_gram6_right_eq box27519_4_gram7_checked box27519_4_gram12_checked

def box27519_4_gram0 : Tree 12 := .split 6 0x9174718484a1a18484a1a185 5 9 (-100090846813959) box27519_4_gram1 box27519_4_gram6
private theorem box27519_4_gram0_checked : box27519_4_gram0.checkToFrom row27519Orientation.signs (fun _ => false) box27519_4_start = true :=
  Tree.checkToFrom_split_eq box27519_4_gram0_run box27519_4_gram0_left_eq box27519_4_gram0_right_eq box27519_4_gram1_checked box27519_4_gram6_checked

def box27519_4 : CoherenceTree 12 := .box box27519_4_gram0

theorem box27519_4_checked : box27519_4.withAngles row27519Pattern row27519Orientation.signs row27519Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27519Pattern) (s := row27519Orientation.signs) (cuts := row27519Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27519_4_gram0)
    box27519_4_start_eq box27519_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
