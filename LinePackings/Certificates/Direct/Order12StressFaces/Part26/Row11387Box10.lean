module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11387Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11387Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11387 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11387_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11387Pattern row11387Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box11387_10_start : Option (Grid 12) := box11387_10_startRows.map Grid.ofRows
private theorem box11387_10_start_eq : (some (angleStart row11387Pattern row11387Cuts (207482242207841, 207851678114774))) = box11387_10_start := by decide +kernel

private def box11387_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_10_start.bind (run row11387Orientation.signs 16 0x763221303276507276324031327676324381327676323276a384a18487638143))).map Grid.toRows)
private def box11387_10_gram0_run0 : Option (Grid 12) := box11387_10_gram0_run0Rows.map Grid.ofRows
private theorem box11387_10_gram0_run0_eq : (box11387_10_start.bind (run row11387Orientation.signs 16 0x763221303276507276324031327676324381327676323276a384a18487638143)) = box11387_10_gram0_run0 := by decide +kernel

private theorem box11387_10_gram0_run : box11387_10_start.bind (run row11387Orientation.signs 16 0x763221303276507276324031327676324381327676323276a384a18487638143) = box11387_10_gram0_run0 :=
  box11387_10_gram0_run0_eq

private def box11387_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_10_gram0_run0 0 0 0 5 (109194241525077) false).map Grid.toRows)
private def box11387_10_gram0_left : Option (Grid 12) := box11387_10_gram0_leftRows.map Grid.ofRows
private theorem box11387_10_gram0_left_eq : splitChild? row11387Orientation.signs box11387_10_gram0_run0 0 0 0 5 (109194241525077) false = box11387_10_gram0_left := by decide +kernel

private def box11387_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_10_gram0_run0 0 0 0 5 (109194241525077) true).map Grid.toRows)
private def box11387_10_gram0_right : Option (Grid 12) := box11387_10_gram0_rightRows.map Grid.ofRows
private theorem box11387_10_gram0_right_eq : splitChild? row11387Orientation.signs box11387_10_gram0_run0 0 0 0 5 (109194241525077) true = box11387_10_gram0_right := by decide +kernel

private theorem box11387_10_gram1_run : box11387_10_gram0_left.bind (run row11387Orientation.signs 0 0x0) = box11387_10_gram0_left :=
  run_from_zero row11387Orientation.signs 0 box11387_10_gram0_left

private def box11387_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_10_gram0_left 0 0 3 5 (-113283935030875) false).map Grid.toRows)
private def box11387_10_gram1_left : Option (Grid 12) := box11387_10_gram1_leftRows.map Grid.ofRows
private theorem box11387_10_gram1_left_eq : splitChild? row11387Orientation.signs box11387_10_gram0_left 0 0 3 5 (-113283935030875) false = box11387_10_gram1_left := by decide +kernel

private def box11387_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_10_gram0_left 0 0 3 5 (-113283935030875) true).map Grid.toRows)
private def box11387_10_gram1_right : Option (Grid 12) := box11387_10_gram1_rightRows.map Grid.ofRows
private theorem box11387_10_gram1_right_eq : splitChild? row11387Orientation.signs box11387_10_gram0_left 0 0 3 5 (-113283935030875) true = box11387_10_gram1_right := by decide +kernel

private def box11387_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_10_gram1_left.bind (run row11387Orientation.signs 32 0x632161a881a681638143a15261325132324121304320321061a8638481638143a15264326132324140312140213043204210321040314021214021304320324140314021214021304320324140312130432032414031213043206452615265323241403143204253403143505130))).map Grid.toRows)
private def box11387_10_gram2_run0 : Option (Grid 12) := box11387_10_gram2_run0Rows.map Grid.ofRows
private theorem box11387_10_gram2_run0_eq : (box11387_10_gram1_left.bind (run row11387Orientation.signs 32 0x632161a881a681638143a15261325132324121304320321061a8638481638143a15264326132324140312140213043204210321040314021214021304320324140314021214021304320324140312130432032414031213043206452615265323241403143204253403143505130)) = box11387_10_gram2_run0 := by decide +kernel

private def box11387_10_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_10_gram2_run0.bind (run row11387Orientation.signs 23 0x632161a881a681638143a15261325132324121304320321061a8638481638143a152643261323241403121402130))).map Grid.toRows)
private def box11387_10_gram2_run32 : Option (Grid 12) := box11387_10_gram2_run32Rows.map Grid.ofRows
private theorem box11387_10_gram2_run32_eq : (box11387_10_gram2_run0.bind (run row11387Orientation.signs 23 0x632161a881a681638143a15261325132324121304320321061a8638481638143a152643261323241403121402130)) = box11387_10_gram2_run32 := by decide +kernel

private theorem box11387_10_gram2_run : box11387_10_gram1_left.bind (run row11387Orientation.signs 55 0x632161a881a681638143a15261325132324121304320321061a8638481638143a15264326132324140312140213043204210321040314021214021304320324140314021214021304320324140312130432032414031213043206452615265323241403143204253403143505130) = box11387_10_gram2_run32 :=
  run_from_eq row11387Orientation.signs 32 23 0x632161a881a681638143a15261325132324121304320321061a8638481638143a15264326132324140312140213043204210321040314021214021304320324140314021214021304320324140312130432032414031213043206452615265323241403143204253403143505130 box11387_10_gram2_run0_eq (box11387_10_gram2_run32_eq)

def box11387_10_gram2 : Tree 12 := .close 55 0x632161a881a681638143a15261325132324121304320321061a8638481638143a15264326132324140312140213043204210321040314021214021304320324140314021214021304320324140312130432032414031213043206452615265323241403143204253403143505130
private theorem box11387_10_gram2_checked : box11387_10_gram2.checkToFrom row11387Orientation.signs (fun _ => false) box11387_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box11387_10_gram2_run (by decide +kernel)

private def box11387_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_10_gram1_right.bind (run row11387Orientation.signs 1 0x6573))).map Grid.toRows)
private def box11387_10_gram3_run0 : Option (Grid 12) := box11387_10_gram3_run0Rows.map Grid.ofRows
private theorem box11387_10_gram3_run0_eq : (box11387_10_gram1_right.bind (run row11387Orientation.signs 1 0x6573)) = box11387_10_gram3_run0 := by decide +kernel

private theorem box11387_10_gram3_run : box11387_10_gram1_right.bind (run row11387Orientation.signs 1 0x6573) = box11387_10_gram3_run0 :=
  box11387_10_gram3_run0_eq

private def box11387_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_10_gram3_run0 0 0 0 5 (66799980194663) false).map Grid.toRows)
private def box11387_10_gram3_left : Option (Grid 12) := box11387_10_gram3_leftRows.map Grid.ofRows
private theorem box11387_10_gram3_left_eq : splitChild? row11387Orientation.signs box11387_10_gram3_run0 0 0 0 5 (66799980194663) false = box11387_10_gram3_left := by decide +kernel

private def box11387_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_10_gram3_run0 0 0 0 5 (66799980194663) true).map Grid.toRows)
private def box11387_10_gram3_right : Option (Grid 12) := box11387_10_gram3_rightRows.map Grid.ofRows
private theorem box11387_10_gram3_right_eq : splitChild? row11387Orientation.signs box11387_10_gram3_run0 0 0 0 5 (66799980194663) true = box11387_10_gram3_right := by decide +kernel

private def box11387_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_10_gram3_left.bind (run row11387Orientation.signs 16 0x512082768753a352a1527632213053203210a03121303210a152215051305120))).map Grid.toRows)
private def box11387_10_gram4_run0 : Option (Grid 12) := box11387_10_gram4_run0Rows.map Grid.ofRows
private theorem box11387_10_gram4_run0_eq : (box11387_10_gram3_left.bind (run row11387Orientation.signs 16 0x512082768753a352a1527632213053203210a03121303210a152215051305120)) = box11387_10_gram4_run0 := by decide +kernel

private theorem box11387_10_gram4_run : box11387_10_gram3_left.bind (run row11387Orientation.signs 16 0x512082768753a352a1527632213053203210a03121303210a152215051305120) = box11387_10_gram4_run0 :=
  box11387_10_gram4_run0_eq

private def box11387_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_10_gram4_run0 0 0 0 5 (45602849529456) false).map Grid.toRows)
private def box11387_10_gram4_left : Option (Grid 12) := box11387_10_gram4_leftRows.map Grid.ofRows
private theorem box11387_10_gram4_left_eq : splitChild? row11387Orientation.signs box11387_10_gram4_run0 0 0 0 5 (45602849529456) false = box11387_10_gram4_left := by decide +kernel

private def box11387_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_10_gram4_run0 0 0 0 5 (45602849529456) true).map Grid.toRows)
private def box11387_10_gram4_right : Option (Grid 12) := box11387_10_gram4_rightRows.map Grid.ofRows
private theorem box11387_10_gram4_right_eq : splitChild? row11387Orientation.signs box11387_10_gram4_run0 0 0 0 5 (45602849529456) true = box11387_10_gram4_right := by decide +kernel

private def box11387_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_10_gram4_left.bind (run row11387Orientation.signs 2 0x51305120))).map Grid.toRows)
private def box11387_10_gram5_run0 : Option (Grid 12) := box11387_10_gram5_run0Rows.map Grid.ofRows
private theorem box11387_10_gram5_run0_eq : (box11387_10_gram4_left.bind (run row11387Orientation.signs 2 0x51305120)) = box11387_10_gram5_run0 := by decide +kernel

private theorem box11387_10_gram5_run : box11387_10_gram4_left.bind (run row11387Orientation.signs 2 0x51305120) = box11387_10_gram5_run0 :=
  box11387_10_gram5_run0_eq

def box11387_10_gram5 : Tree 12 := .close 2 0x51305120
private theorem box11387_10_gram5_checked : box11387_10_gram5.checkToFrom row11387Orientation.signs (fun _ => false) box11387_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box11387_10_gram5_run (by decide +kernel)

private def box11387_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_10_gram4_right.bind (run row11387Orientation.signs 21 0xa17551a2a152a231a721a521a35021303210a28682767285a7838753a152a052a0518250215051305310))).map Grid.toRows)
private def box11387_10_gram6_run0 : Option (Grid 12) := box11387_10_gram6_run0Rows.map Grid.ofRows
private theorem box11387_10_gram6_run0_eq : (box11387_10_gram4_right.bind (run row11387Orientation.signs 21 0xa17551a2a152a231a721a521a35021303210a28682767285a7838753a152a052a0518250215051305310)) = box11387_10_gram6_run0 := by decide +kernel

private theorem box11387_10_gram6_run : box11387_10_gram4_right.bind (run row11387Orientation.signs 21 0xa17551a2a152a231a721a521a35021303210a28682767285a7838753a152a052a0518250215051305310) = box11387_10_gram6_run0 :=
  box11387_10_gram6_run0_eq

def box11387_10_gram6 : Tree 12 := .close 21 0xa17551a2a152a231a721a521a35021303210a28682767285a7838753a152a052a0518250215051305310
private theorem box11387_10_gram6_checked : box11387_10_gram6.checkToFrom row11387Orientation.signs (fun _ => false) box11387_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box11387_10_gram6_run (by decide +kernel)

def box11387_10_gram4 : Tree 12 := .split 16 0x512082768753a352a1527632213053203210a03121303210a152215051305120 0 5 (45602849529456) box11387_10_gram5 box11387_10_gram6
private theorem box11387_10_gram4_checked : box11387_10_gram4.checkToFrom row11387Orientation.signs (fun _ => false) box11387_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box11387_10_gram4_run box11387_10_gram4_left_eq box11387_10_gram4_right_eq box11387_10_gram5_checked box11387_10_gram6_checked

private def box11387_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_10_gram3_right.bind (run row11387Orientation.signs 3 0x537665806072))).map Grid.toRows)
private def box11387_10_gram7_run0 : Option (Grid 12) := box11387_10_gram7_run0Rows.map Grid.ofRows
private theorem box11387_10_gram7_run0_eq : (box11387_10_gram3_right.bind (run row11387Orientation.signs 3 0x537665806072)) = box11387_10_gram7_run0 := by decide +kernel

private theorem box11387_10_gram7_run : box11387_10_gram3_right.bind (run row11387Orientation.signs 3 0x537665806072) = box11387_10_gram7_run0 :=
  box11387_10_gram7_run0_eq

private def box11387_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_10_gram7_run0 0 0 3 5 (-81760694127401) false).map Grid.toRows)
private def box11387_10_gram7_left : Option (Grid 12) := box11387_10_gram7_leftRows.map Grid.ofRows
private theorem box11387_10_gram7_left_eq : splitChild? row11387Orientation.signs box11387_10_gram7_run0 0 0 3 5 (-81760694127401) false = box11387_10_gram7_left := by decide +kernel

private def box11387_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_10_gram7_run0 0 0 3 5 (-81760694127401) true).map Grid.toRows)
private def box11387_10_gram7_right : Option (Grid 12) := box11387_10_gram7_rightRows.map Grid.ofRows
private theorem box11387_10_gram7_right_eq : splitChild? row11387Orientation.signs box11387_10_gram7_run0 0 0 3 5 (-81760694127401) true = box11387_10_gram7_right := by decide +kernel

private def box11387_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_10_gram7_left.bind (run row11387Orientation.signs 11 0x4031435040314350a172a762a7868276875340314350))).map Grid.toRows)
private def box11387_10_gram8_run0 : Option (Grid 12) := box11387_10_gram8_run0Rows.map Grid.ofRows
private theorem box11387_10_gram8_run0_eq : (box11387_10_gram7_left.bind (run row11387Orientation.signs 11 0x4031435040314350a172a762a7868276875340314350)) = box11387_10_gram8_run0 := by decide +kernel

private theorem box11387_10_gram8_run : box11387_10_gram7_left.bind (run row11387Orientation.signs 11 0x4031435040314350a172a762a7868276875340314350) = box11387_10_gram8_run0 :=
  box11387_10_gram8_run0_eq

private def box11387_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_10_gram8_run0 0 0 0 5 (87997110859870) false).map Grid.toRows)
private def box11387_10_gram8_left : Option (Grid 12) := box11387_10_gram8_leftRows.map Grid.ofRows
private theorem box11387_10_gram8_left_eq : splitChild? row11387Orientation.signs box11387_10_gram8_run0 0 0 0 5 (87997110859870) false = box11387_10_gram8_left := by decide +kernel

private def box11387_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_10_gram8_run0 0 0 0 5 (87997110859870) true).map Grid.toRows)
private def box11387_10_gram8_right : Option (Grid 12) := box11387_10_gram8_rightRows.map Grid.ofRows
private theorem box11387_10_gram8_right_eq : splitChild? row11387Orientation.signs box11387_10_gram8_run0 0 0 0 5 (87997110859870) true = box11387_10_gram8_right := by decide +kernel

private def box11387_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_10_gram8_left.bind (run row11387Orientation.signs 3 0x728582502150))).map Grid.toRows)
private def box11387_10_gram9_run0 : Option (Grid 12) := box11387_10_gram9_run0Rows.map Grid.ofRows
private theorem box11387_10_gram9_run0_eq : (box11387_10_gram8_left.bind (run row11387Orientation.signs 3 0x728582502150)) = box11387_10_gram9_run0 := by decide +kernel

private theorem box11387_10_gram9_run : box11387_10_gram8_left.bind (run row11387Orientation.signs 3 0x728582502150) = box11387_10_gram9_run0 :=
  box11387_10_gram9_run0_eq

private def box11387_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_10_gram9_run0 0 0 3 5 (-97522314579138) false).map Grid.toRows)
private def box11387_10_gram9_left : Option (Grid 12) := box11387_10_gram9_leftRows.map Grid.ofRows
private theorem box11387_10_gram9_left_eq : splitChild? row11387Orientation.signs box11387_10_gram9_run0 0 0 3 5 (-97522314579138) false = box11387_10_gram9_left := by decide +kernel

private def box11387_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_10_gram9_run0 0 0 3 5 (-97522314579138) true).map Grid.toRows)
private def box11387_10_gram9_right : Option (Grid 12) := box11387_10_gram9_rightRows.map Grid.ofRows
private theorem box11387_10_gram9_right_eq : splitChild? row11387Orientation.signs box11387_10_gram9_run0 0 0 3 5 (-97522314579138) true = box11387_10_gram9_right := by decide +kernel

private def box11387_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_10_gram9_left.bind (run row11387Orientation.signs 32 0x107371a2a732703270a1a721a780a730a1302130a310321021a7a28672858273a172a762a0527081a051a0318170a786a28682767285a3658273875370538143a15243505130))).map Grid.toRows)
private def box11387_10_gram10_run0 : Option (Grid 12) := box11387_10_gram10_run0Rows.map Grid.ofRows
private theorem box11387_10_gram10_run0_eq : (box11387_10_gram9_left.bind (run row11387Orientation.signs 32 0x107371a2a732703270a1a721a780a730a1302130a310321021a7a28672858273a172a762a0527081a051a0318170a786a28682767285a3658273875370538143a15243505130)) = box11387_10_gram10_run0 := by decide +kernel

private def box11387_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_10_gram10_run0.bind (run row11387Orientation.signs 3 0x107371a2a732))).map Grid.toRows)
private def box11387_10_gram10_run32 : Option (Grid 12) := box11387_10_gram10_run32Rows.map Grid.ofRows
private theorem box11387_10_gram10_run32_eq : (box11387_10_gram10_run0.bind (run row11387Orientation.signs 3 0x107371a2a732)) = box11387_10_gram10_run32 := by decide +kernel

private theorem box11387_10_gram10_run : box11387_10_gram9_left.bind (run row11387Orientation.signs 35 0x107371a2a732703270a1a721a780a730a1302130a310321021a7a28672858273a172a762a0527081a051a0318170a786a28682767285a3658273875370538143a15243505130) = box11387_10_gram10_run32 :=
  run_from_eq row11387Orientation.signs 32 3 0x107371a2a732703270a1a721a780a730a1302130a310321021a7a28672858273a172a762a0527081a051a0318170a786a28682767285a3658273875370538143a15243505130 box11387_10_gram10_run0_eq (box11387_10_gram10_run32_eq)

def box11387_10_gram10 : Tree 12 := .close 35 0x107371a2a732703270a1a721a780a730a1302130a310321021a7a28672858273a172a762a0527081a051a0318170a786a28682767285a3658273875370538143a15243505130
private theorem box11387_10_gram10_checked : box11387_10_gram10.checkToFrom row11387Orientation.signs (fun _ => false) box11387_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box11387_10_gram10_run (by decide +kernel)

private def box11387_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_10_gram9_right.bind (run row11387Orientation.signs 18 0x1073705371a2a76270322130321021a7a786a28676857285708565836573875382538053))).map Grid.toRows)
private def box11387_10_gram11_run0 : Option (Grid 12) := box11387_10_gram11_run0Rows.map Grid.ofRows
private theorem box11387_10_gram11_run0_eq : (box11387_10_gram9_right.bind (run row11387Orientation.signs 18 0x1073705371a2a76270322130321021a7a786a28676857285708565836573875382538053)) = box11387_10_gram11_run0 := by decide +kernel

private theorem box11387_10_gram11_run : box11387_10_gram9_right.bind (run row11387Orientation.signs 18 0x1073705371a2a76270322130321021a7a786a28676857285708565836573875382538053) = box11387_10_gram11_run0 :=
  box11387_10_gram11_run0_eq

def box11387_10_gram11 : Tree 12 := .close 18 0x1073705371a2a76270322130321021a7a786a28676857285708565836573875382538053
private theorem box11387_10_gram11_checked : box11387_10_gram11.checkToFrom row11387Orientation.signs (fun _ => false) box11387_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box11387_10_gram11_run (by decide +kernel)

def box11387_10_gram9 : Tree 12 := .split 3 0x728582502150 3 5 (-97522314579138) box11387_10_gram10 box11387_10_gram11
private theorem box11387_10_gram9_checked : box11387_10_gram9.checkToFrom row11387Orientation.signs (fun _ => false) box11387_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box11387_10_gram9_run box11387_10_gram9_left_eq box11387_10_gram9_right_eq box11387_10_gram10_checked box11387_10_gram11_checked

private def box11387_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_10_gram8_right.bind (run row11387Orientation.signs 13 0xa031a130a310a031a380a15051404053a052a031403143505130))).map Grid.toRows)
private def box11387_10_gram12_run0 : Option (Grid 12) := box11387_10_gram12_run0Rows.map Grid.ofRows
private theorem box11387_10_gram12_run0_eq : (box11387_10_gram8_right.bind (run row11387Orientation.signs 13 0xa031a130a310a031a380a15051404053a052a031403143505130)) = box11387_10_gram12_run0 := by decide +kernel

private theorem box11387_10_gram12_run : box11387_10_gram8_right.bind (run row11387Orientation.signs 13 0xa031a130a310a031a380a15051404053a052a031403143505130) = box11387_10_gram12_run0 :=
  box11387_10_gram12_run0_eq

def box11387_10_gram12 : Tree 12 := .close 13 0xa031a130a310a031a380a15051404053a052a031403143505130
private theorem box11387_10_gram12_checked : box11387_10_gram12.checkToFrom row11387Orientation.signs (fun _ => false) box11387_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box11387_10_gram12_run (by decide +kernel)

def box11387_10_gram8 : Tree 12 := .split 11 0x4031435040314350a172a762a7868276875340314350 0 5 (87997110859870) box11387_10_gram9 box11387_10_gram12
private theorem box11387_10_gram8_checked : box11387_10_gram8.checkToFrom row11387Orientation.signs (fun _ => false) box11387_10_gram7_left = true :=
  Tree.checkToFrom_split_eq box11387_10_gram8_run box11387_10_gram8_left_eq box11387_10_gram8_right_eq box11387_10_gram9_checked box11387_10_gram12_checked

private def box11387_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_10_gram7_right.bind (run row11387Orientation.signs 4 0x7685658365738753))).map Grid.toRows)
private def box11387_10_gram13_run0 : Option (Grid 12) := box11387_10_gram13_run0Rows.map Grid.ofRows
private theorem box11387_10_gram13_run0_eq : (box11387_10_gram7_right.bind (run row11387Orientation.signs 4 0x7685658365738753)) = box11387_10_gram13_run0 := by decide +kernel

private theorem box11387_10_gram13_run : box11387_10_gram7_right.bind (run row11387Orientation.signs 4 0x7685658365738753) = box11387_10_gram13_run0 :=
  box11387_10_gram13_run0_eq

def box11387_10_gram13 : Tree 12 := .close 4 0x7685658365738753
private theorem box11387_10_gram13_checked : box11387_10_gram13.checkToFrom row11387Orientation.signs (fun _ => false) box11387_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box11387_10_gram13_run (by decide +kernel)

def box11387_10_gram7 : Tree 12 := .split 3 0x537665806072 3 5 (-81760694127401) box11387_10_gram8 box11387_10_gram13
private theorem box11387_10_gram7_checked : box11387_10_gram7.checkToFrom row11387Orientation.signs (fun _ => false) box11387_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box11387_10_gram7_run box11387_10_gram7_left_eq box11387_10_gram7_right_eq box11387_10_gram8_checked box11387_10_gram13_checked

def box11387_10_gram3 : Tree 12 := .split 1 0x6573 0 5 (66799980194663) box11387_10_gram4 box11387_10_gram7
private theorem box11387_10_gram3_checked : box11387_10_gram3.checkToFrom row11387Orientation.signs (fun _ => false) box11387_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box11387_10_gram3_run box11387_10_gram3_left_eq box11387_10_gram3_right_eq box11387_10_gram4_checked box11387_10_gram7_checked

def box11387_10_gram1 : Tree 12 := .split 0 0x0 3 5 (-113283935030875) box11387_10_gram2 box11387_10_gram3
private theorem box11387_10_gram1_checked : box11387_10_gram1.checkToFrom row11387Orientation.signs (fun _ => false) box11387_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box11387_10_gram1_run box11387_10_gram1_left_eq box11387_10_gram1_right_eq box11387_10_gram2_checked box11387_10_gram3_checked

private def box11387_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_10_gram0_right.bind (run row11387Orientation.signs 11 0x81a6a186618381638143a1726130a783605265808750))).map Grid.toRows)
private def box11387_10_gram14_run0 : Option (Grid 12) := box11387_10_gram14_run0Rows.map Grid.ofRows
private theorem box11387_10_gram14_run0_eq : (box11387_10_gram0_right.bind (run row11387Orientation.signs 11 0x81a6a186618381638143a1726130a783605265808750)) = box11387_10_gram14_run0 := by decide +kernel

private theorem box11387_10_gram14_run : box11387_10_gram0_right.bind (run row11387Orientation.signs 11 0x81a6a186618381638143a1726130a783605265808750) = box11387_10_gram14_run0 :=
  box11387_10_gram14_run0_eq

def box11387_10_gram14 : Tree 12 := .close 11 0x81a6a186618381638143a1726130a783605265808750
private theorem box11387_10_gram14_checked : box11387_10_gram14.checkToFrom row11387Orientation.signs (fun _ => false) box11387_10_gram0_right = true :=
  Tree.checkToFrom_close_eq box11387_10_gram14_run (by decide +kernel)

def box11387_10_gram0 : Tree 12 := .split 16 0x763221303276507276324031327676324381327676323276a384a18487638143 0 5 (109194241525077) box11387_10_gram1 box11387_10_gram14
private theorem box11387_10_gram0_checked : box11387_10_gram0.checkToFrom row11387Orientation.signs (fun _ => false) box11387_10_start = true :=
  Tree.checkToFrom_split_eq box11387_10_gram0_run box11387_10_gram0_left_eq box11387_10_gram0_right_eq box11387_10_gram1_checked box11387_10_gram14_checked

def box11387_10 : CoherenceTree 12 := .box box11387_10_gram0

theorem box11387_10_checked : box11387_10.withAngles row11387Pattern row11387Orientation.signs row11387Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11387Pattern) (s := row11387Orientation.signs) (cuts := row11387Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box11387_10_gram0)
    box11387_10_start_eq box11387_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
