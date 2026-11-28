module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22002Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22002Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22002 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22002_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22002Pattern row22002Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box22002_11_start : Option (Grid 12) := box22002_11_startRows.map Grid.ofRows
private theorem box22002_11_start_eq : (some (angleStart row22002Pattern row22002Cuts (209329421742506, 209698857649439))) = box22002_11_start := by decide +kernel

private def box22002_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_11_start.bind (run row22002Orientation.signs 20 0x73b9a3b8b3a8a3b8b3a8a3b8b3a8a3b8b3a873a887b9a3b8b3a898b3a3b8b3a8a3b8b3a954814381))).map Grid.toRows)
private def box22002_11_gram0_run0 : Option (Grid 12) := box22002_11_gram0_run0Rows.map Grid.ofRows
private theorem box22002_11_gram0_run0_eq : (box22002_11_start.bind (run row22002Orientation.signs 20 0x73b9a3b8b3a8a3b8b3a8a3b8b3a8a3b8b3a873a887b9a3b8b3a898b3a3b8b3a8a3b8b3a954814381)) = box22002_11_gram0_run0 := by decide +kernel

private theorem box22002_11_gram0_run : box22002_11_start.bind (run row22002Orientation.signs 20 0x73b9a3b8b3a8a3b8b3a8a3b8b3a8a3b8b3a873a887b9a3b8b3a898b3a3b8b3a8a3b8b3a954814381) = box22002_11_gram0_run0 :=
  box22002_11_gram0_run0_eq

private def box22002_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_11_gram0_run0 0 0 1 6 (-119386672495197) false).map Grid.toRows)
private def box22002_11_gram0_left : Option (Grid 12) := box22002_11_gram0_leftRows.map Grid.ofRows
private theorem box22002_11_gram0_left_eq : splitChild? row22002Orientation.signs box22002_11_gram0_run0 0 0 1 6 (-119386672495197) false = box22002_11_gram0_left := by decide +kernel

private def box22002_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_11_gram0_run0 0 0 1 6 (-119386672495197) true).map Grid.toRows)
private def box22002_11_gram0_right : Option (Grid 12) := box22002_11_gram0_rightRows.map Grid.ofRows
private theorem box22002_11_gram0_right_eq : splitChild? row22002Orientation.signs box22002_11_gram0_run0 0 0 1 6 (-119386672495197) true = box22002_11_gram0_right := by decide +kernel

private def box22002_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_11_gram0_left.bind (run row22002Orientation.signs 6 0x215332102153a64221303210))).map Grid.toRows)
private def box22002_11_gram1_run0 : Option (Grid 12) := box22002_11_gram1_run0Rows.map Grid.ofRows
private theorem box22002_11_gram1_run0_eq : (box22002_11_gram0_left.bind (run row22002Orientation.signs 6 0x215332102153a64221303210)) = box22002_11_gram1_run0 := by decide +kernel

private theorem box22002_11_gram1_run : box22002_11_gram0_left.bind (run row22002Orientation.signs 6 0x215332102153a64221303210) = box22002_11_gram1_run0 :=
  box22002_11_gram1_run0_eq

private def box22002_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_11_gram1_run0 0 0 1 6 (-164141156922386) false).map Grid.toRows)
private def box22002_11_gram1_left : Option (Grid 12) := box22002_11_gram1_leftRows.map Grid.ofRows
private theorem box22002_11_gram1_left_eq : splitChild? row22002Orientation.signs box22002_11_gram1_run0 0 0 1 6 (-164141156922386) false = box22002_11_gram1_left := by decide +kernel

private def box22002_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_11_gram1_run0 0 0 1 6 (-164141156922386) true).map Grid.toRows)
private def box22002_11_gram1_right : Option (Grid 12) := box22002_11_gram1_rightRows.map Grid.ofRows
private theorem box22002_11_gram1_right_eq : splitChild? row22002Orientation.signs box22002_11_gram1_run0 0 0 1 6 (-164141156922386) true = box22002_11_gram1_right := by decide +kernel

private def box22002_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_11_gram1_left.bind (run row22002Orientation.signs 1 0x6510))).map Grid.toRows)
private def box22002_11_gram2_run0 : Option (Grid 12) := box22002_11_gram2_run0Rows.map Grid.ofRows
private theorem box22002_11_gram2_run0_eq : (box22002_11_gram1_left.bind (run row22002Orientation.signs 1 0x6510)) = box22002_11_gram2_run0 := by decide +kernel

private theorem box22002_11_gram2_run : box22002_11_gram1_left.bind (run row22002Orientation.signs 1 0x6510) = box22002_11_gram2_run0 :=
  box22002_11_gram2_run0_eq

def box22002_11_gram2 : Tree 12 := .close 1 0x6510
private theorem box22002_11_gram2_checked : box22002_11_gram2.checkToFrom row22002Orientation.signs (fun _ => false) box22002_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box22002_11_gram2_run (by decide +kernel)

private theorem box22002_11_gram3_run : box22002_11_gram1_right.bind (run row22002Orientation.signs 0 0x0) = box22002_11_gram1_right :=
  run_from_zero row22002Orientation.signs 0 box22002_11_gram1_right

private def box22002_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_11_gram1_right 0 0 1 2 (88202709849727) false).map Grid.toRows)
private def box22002_11_gram3_left : Option (Grid 12) := box22002_11_gram3_leftRows.map Grid.ofRows
private theorem box22002_11_gram3_left_eq : splitChild? row22002Orientation.signs box22002_11_gram1_right 0 0 1 2 (88202709849727) false = box22002_11_gram3_left := by decide +kernel

private def box22002_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_11_gram1_right 0 0 1 2 (88202709849727) true).map Grid.toRows)
private def box22002_11_gram3_right : Option (Grid 12) := box22002_11_gram3_rightRows.map Grid.ofRows
private theorem box22002_11_gram3_right_eq : splitChild? row22002Orientation.signs box22002_11_gram1_right 0 0 1 2 (88202709849727) true = box22002_11_gram3_right := by decide +kernel

private def box22002_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_11_gram3_left.bind (run row22002Orientation.signs 5 0x62a7a243325143213210))).map Grid.toRows)
private def box22002_11_gram4_run0 : Option (Grid 12) := box22002_11_gram4_run0Rows.map Grid.ofRows
private theorem box22002_11_gram4_run0_eq : (box22002_11_gram3_left.bind (run row22002Orientation.signs 5 0x62a7a243325143213210)) = box22002_11_gram4_run0 := by decide +kernel

private theorem box22002_11_gram4_run : box22002_11_gram3_left.bind (run row22002Orientation.signs 5 0x62a7a243325143213210) = box22002_11_gram4_run0 :=
  box22002_11_gram4_run0_eq

def box22002_11_gram4 : Tree 12 := .close 5 0x62a7a243325143213210
private theorem box22002_11_gram4_checked : box22002_11_gram4.checkToFrom row22002Orientation.signs (fun _ => false) box22002_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box22002_11_gram4_run (by decide +kernel)

private def box22002_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_11_gram3_right.bind (run row22002Orientation.signs 1 0x6021))).map Grid.toRows)
private def box22002_11_gram5_run0 : Option (Grid 12) := box22002_11_gram5_run0Rows.map Grid.ofRows
private theorem box22002_11_gram5_run0_eq : (box22002_11_gram3_right.bind (run row22002Orientation.signs 1 0x6021)) = box22002_11_gram5_run0 := by decide +kernel

private theorem box22002_11_gram5_run : box22002_11_gram3_right.bind (run row22002Orientation.signs 1 0x6021) = box22002_11_gram5_run0 :=
  box22002_11_gram5_run0_eq

def box22002_11_gram5 : Tree 12 := .close 1 0x6021
private theorem box22002_11_gram5_checked : box22002_11_gram5.checkToFrom row22002Orientation.signs (fun _ => false) box22002_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box22002_11_gram5_run (by decide +kernel)

def box22002_11_gram3 : Tree 12 := .split 0 0x0 1 2 (88202709849727) box22002_11_gram4 box22002_11_gram5
private theorem box22002_11_gram3_checked : box22002_11_gram3.checkToFrom row22002Orientation.signs (fun _ => false) box22002_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box22002_11_gram3_run box22002_11_gram3_left_eq box22002_11_gram3_right_eq box22002_11_gram4_checked box22002_11_gram5_checked

def box22002_11_gram1 : Tree 12 := .split 6 0x215332102153a64221303210 1 6 (-164141156922386) box22002_11_gram2 box22002_11_gram3
private theorem box22002_11_gram1_checked : box22002_11_gram1.checkToFrom row22002Orientation.signs (fun _ => false) box22002_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box22002_11_gram1_run box22002_11_gram1_left_eq box22002_11_gram1_right_eq box22002_11_gram2_checked box22002_11_gram3_checked

private def box22002_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_11_gram0_right.bind (run row22002Orientation.signs 10 0xa6422130321082a3215321303210215321303210))).map Grid.toRows)
private def box22002_11_gram6_run0 : Option (Grid 12) := box22002_11_gram6_run0Rows.map Grid.ofRows
private theorem box22002_11_gram6_run0_eq : (box22002_11_gram0_right.bind (run row22002Orientation.signs 10 0xa6422130321082a3215321303210215321303210)) = box22002_11_gram6_run0 := by decide +kernel

private theorem box22002_11_gram6_run : box22002_11_gram0_right.bind (run row22002Orientation.signs 10 0xa6422130321082a3215321303210215321303210) = box22002_11_gram6_run0 :=
  box22002_11_gram6_run0_eq

private def box22002_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_11_gram6_run0 0 0 1 6 (-74631522224400) false).map Grid.toRows)
private def box22002_11_gram6_left : Option (Grid 12) := box22002_11_gram6_leftRows.map Grid.ofRows
private theorem box22002_11_gram6_left_eq : splitChild? row22002Orientation.signs box22002_11_gram6_run0 0 0 1 6 (-74631522224400) false = box22002_11_gram6_left := by decide +kernel

private def box22002_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_11_gram6_run0 0 0 1 6 (-74631522224400) true).map Grid.toRows)
private def box22002_11_gram6_right : Option (Grid 12) := box22002_11_gram6_rightRows.map Grid.ofRows
private theorem box22002_11_gram6_right_eq : splitChild? row22002Orientation.signs box22002_11_gram6_run0 0 0 1 6 (-74631522224400) true = box22002_11_gram6_right := by decide +kernel

private theorem box22002_11_gram7_run : box22002_11_gram6_left.bind (run row22002Orientation.signs 0 0x0) = box22002_11_gram6_left :=
  run_from_zero row22002Orientation.signs 0 box22002_11_gram6_left

private def box22002_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_11_gram6_left 0 0 1 2 (88202709849727) false).map Grid.toRows)
private def box22002_11_gram7_left : Option (Grid 12) := box22002_11_gram7_leftRows.map Grid.ofRows
private theorem box22002_11_gram7_left_eq : splitChild? row22002Orientation.signs box22002_11_gram6_left 0 0 1 2 (88202709849727) false = box22002_11_gram7_left := by decide +kernel

private def box22002_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_11_gram6_left 0 0 1 2 (88202709849727) true).map Grid.toRows)
private def box22002_11_gram7_right : Option (Grid 12) := box22002_11_gram7_rightRows.map Grid.ofRows
private theorem box22002_11_gram7_right_eq : splitChild? row22002Orientation.signs box22002_11_gram6_left 0 0 1 2 (88202709849727) true = box22002_11_gram7_right := by decide +kernel

private def box22002_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_11_gram7_left.bind (run row22002Orientation.signs 5 0x62a7a243325143213210))).map Grid.toRows)
private def box22002_11_gram8_run0 : Option (Grid 12) := box22002_11_gram8_run0Rows.map Grid.ofRows
private theorem box22002_11_gram8_run0_eq : (box22002_11_gram7_left.bind (run row22002Orientation.signs 5 0x62a7a243325143213210)) = box22002_11_gram8_run0 := by decide +kernel

private theorem box22002_11_gram8_run : box22002_11_gram7_left.bind (run row22002Orientation.signs 5 0x62a7a243325143213210) = box22002_11_gram8_run0 :=
  box22002_11_gram8_run0_eq

def box22002_11_gram8 : Tree 12 := .close 5 0x62a7a243325143213210
private theorem box22002_11_gram8_checked : box22002_11_gram8.checkToFrom row22002Orientation.signs (fun _ => false) box22002_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box22002_11_gram8_run (by decide +kernel)

private def box22002_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_11_gram7_right.bind (run row22002Orientation.signs 32 0x70647420706474207064405154215321432150212130742032107064213074203210706421307420321070644051542150212130742032107064213074203210706474327051405154214321502121303210716471527432543243212130321021303210))).map Grid.toRows)
private def box22002_11_gram9_run0 : Option (Grid 12) := box22002_11_gram9_run0Rows.map Grid.ofRows
private theorem box22002_11_gram9_run0_eq : (box22002_11_gram7_right.bind (run row22002Orientation.signs 32 0x70647420706474207064405154215321432150212130742032107064213074203210706421307420321070644051542150212130742032107064213074203210706474327051405154214321502121303210716471527432543243212130321021303210)) = box22002_11_gram9_run0 := by decide +kernel

private def box22002_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_11_gram9_run0.bind (run row22002Orientation.signs 18 0x706474207064742070644051542153214321502121307420321070642130742032107064))).map Grid.toRows)
private def box22002_11_gram9_run32 : Option (Grid 12) := box22002_11_gram9_run32Rows.map Grid.ofRows
private theorem box22002_11_gram9_run32_eq : (box22002_11_gram9_run0.bind (run row22002Orientation.signs 18 0x706474207064742070644051542153214321502121307420321070642130742032107064)) = box22002_11_gram9_run32 := by decide +kernel

private theorem box22002_11_gram9_run : box22002_11_gram7_right.bind (run row22002Orientation.signs 50 0x70647420706474207064405154215321432150212130742032107064213074203210706421307420321070644051542150212130742032107064213074203210706474327051405154214321502121303210716471527432543243212130321021303210) = box22002_11_gram9_run32 :=
  run_from_eq row22002Orientation.signs 32 18 0x70647420706474207064405154215321432150212130742032107064213074203210706421307420321070644051542150212130742032107064213074203210706474327051405154214321502121303210716471527432543243212130321021303210 box22002_11_gram9_run0_eq (box22002_11_gram9_run32_eq)

private def box22002_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_11_gram9_run32 0 0 1 6 (-97009097359799) false).map Grid.toRows)
private def box22002_11_gram9_left : Option (Grid 12) := box22002_11_gram9_leftRows.map Grid.ofRows
private theorem box22002_11_gram9_left_eq : splitChild? row22002Orientation.signs box22002_11_gram9_run32 0 0 1 6 (-97009097359799) false = box22002_11_gram9_left := by decide +kernel

private def box22002_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_11_gram9_run32 0 0 1 6 (-97009097359799) true).map Grid.toRows)
private def box22002_11_gram9_right : Option (Grid 12) := box22002_11_gram9_rightRows.map Grid.ofRows
private theorem box22002_11_gram9_right_eq : splitChild? row22002Orientation.signs box22002_11_gram9_run32 0 0 1 6 (-97009097359799) true = box22002_11_gram9_right := by decide +kernel

private def box22002_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_11_gram9_left.bind (run row22002Orientation.signs 32 0xa27343a2736263414231a27343a27362634173217164a27343a2637273626341732174207164a27343a2736263414031732174207164a27343a2736263414031732174207164a27343a2736263414031732174207164a27343a27051732174207164a27370517321742073207120716470517420712071647051742071207164705174207120716470647420))).map Grid.toRows)
private def box22002_11_gram10_run0 : Option (Grid 12) := box22002_11_gram10_run0Rows.map Grid.ofRows
private theorem box22002_11_gram10_run0_eq : (box22002_11_gram9_left.bind (run row22002Orientation.signs 32 0xa27343a2736263414231a27343a27362634173217164a27343a2637273626341732174207164a27343a2736263414031732174207164a27343a2736263414031732174207164a27343a2736263414031732174207164a27343a27051732174207164a27370517321742073207120716470517420712071647051742071207164705174207120716470647420)) = box22002_11_gram10_run0 := by decide +kernel

private def box22002_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_11_gram10_run0.bind (run row22002Orientation.signs 32 0xa27343a2736263414231a27343a27362634173217164a27343a2637273626341732174207164a27343a2736263414031732174207164a27343a2736263414031732174207164a27343a27362))).map Grid.toRows)
private def box22002_11_gram10_run32 : Option (Grid 12) := box22002_11_gram10_run32Rows.map Grid.ofRows
private theorem box22002_11_gram10_run32_eq : (box22002_11_gram10_run0.bind (run row22002Orientation.signs 32 0xa27343a2736263414231a27343a27362634173217164a27343a2637273626341732174207164a27343a2736263414031732174207164a27343a2736263414031732174207164a27343a27362)) = box22002_11_gram10_run32 := by decide +kernel

private def box22002_11_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_11_gram10_run32.bind (run row22002Orientation.signs 6 0xa27343a2736263414231a273))).map Grid.toRows)
private def box22002_11_gram10_run64 : Option (Grid 12) := box22002_11_gram10_run64Rows.map Grid.ofRows
private theorem box22002_11_gram10_run64_eq : (box22002_11_gram10_run32.bind (run row22002Orientation.signs 6 0xa27343a2736263414231a273)) = box22002_11_gram10_run64 := by decide +kernel

private theorem box22002_11_gram10_run : box22002_11_gram9_left.bind (run row22002Orientation.signs 70 0xa27343a2736263414231a27343a27362634173217164a27343a2637273626341732174207164a27343a2736263414031732174207164a27343a2736263414031732174207164a27343a2736263414031732174207164a27343a27051732174207164a27370517321742073207120716470517420712071647051742071207164705174207120716470647420) = box22002_11_gram10_run64 :=
  run_from_eq row22002Orientation.signs 32 38 0xa27343a2736263414231a27343a27362634173217164a27343a2637273626341732174207164a27343a2736263414031732174207164a27343a2736263414031732174207164a27343a2736263414031732174207164a27343a27051732174207164a27370517321742073207120716470517420712071647051742071207164705174207120716470647420 box22002_11_gram10_run0_eq (run_from_eq row22002Orientation.signs 32 6 0xa27343a2736263414231a27343a27362634173217164a27343a2637273626341732174207164a27343a2736263414031732174207164a27343a2736263414031732174207164a27343a27362 box22002_11_gram10_run32_eq (box22002_11_gram10_run64_eq))

private def box22002_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_11_gram10_run64 0 0 1 6 (-108197884927498) false).map Grid.toRows)
private def box22002_11_gram10_left : Option (Grid 12) := box22002_11_gram10_leftRows.map Grid.ofRows
private theorem box22002_11_gram10_left_eq : splitChild? row22002Orientation.signs box22002_11_gram10_run64 0 0 1 6 (-108197884927498) false = box22002_11_gram10_left := by decide +kernel

private def box22002_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_11_gram10_run64 0 0 1 6 (-108197884927498) true).map Grid.toRows)
private def box22002_11_gram10_right : Option (Grid 12) := box22002_11_gram10_rightRows.map Grid.ofRows
private theorem box22002_11_gram10_right_eq : splitChild? row22002Orientation.signs box22002_11_gram10_run64 0 0 1 6 (-108197884927498) true = box22002_11_gram10_right := by decide +kernel

private def box22002_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_11_gram10_left.bind (run row22002Orientation.signs 14 0xa372a231a3b8b3a82196a16492a3a693a27391637362a34243616341))).map Grid.toRows)
private def box22002_11_gram11_run0 : Option (Grid 12) := box22002_11_gram11_run0Rows.map Grid.ofRows
private theorem box22002_11_gram11_run0_eq : (box22002_11_gram10_left.bind (run row22002Orientation.signs 14 0xa372a231a3b8b3a82196a16492a3a693a27391637362a34243616341)) = box22002_11_gram11_run0 := by decide +kernel

private theorem box22002_11_gram11_run : box22002_11_gram10_left.bind (run row22002Orientation.signs 14 0xa372a231a3b8b3a82196a16492a3a693a27391637362a34243616341) = box22002_11_gram11_run0 :=
  box22002_11_gram11_run0_eq

def box22002_11_gram11 : Tree 12 := .close 14 0xa372a231a3b8b3a82196a16492a3a693a27391637362a34243616341
private theorem box22002_11_gram11_checked : box22002_11_gram11.checkToFrom row22002Orientation.signs (fun _ => false) box22002_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box22002_11_gram11_run (by decide +kernel)

private def box22002_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_11_gram10_right.bind (run row22002Orientation.signs 32 0xb2a3a283a273b25382537362b352a34282a16341a231423185ba53ba81baa3b8b3a8b175a164a5b382b3b2a3a693a273b25343a27362a342a532753263414231b3a9a3b8b3a8a27343a27362a34263414231b3a9a3b8b3a8a27343a27362a34263414231b3a9a27343a27362a34263414231a27343a27362a132436163414231a27343a2637273626341423173217164b2a3a27343a2736263414231))).map Grid.toRows)
private def box22002_11_gram12_run0 : Option (Grid 12) := box22002_11_gram12_run0Rows.map Grid.ofRows
private theorem box22002_11_gram12_run0_eq : (box22002_11_gram10_right.bind (run row22002Orientation.signs 32 0xb2a3a283a273b25382537362b352a34282a16341a231423185ba53ba81baa3b8b3a8b175a164a5b382b3b2a3a693a273b25343a27362a342a532753263414231b3a9a3b8b3a8a27343a27362a34263414231b3a9a3b8b3a8a27343a27362a34263414231b3a9a27343a27362a34263414231a27343a27362a132436163414231a27343a2637273626341423173217164b2a3a27343a2736263414231)) = box22002_11_gram12_run0 := by decide +kernel

private def box22002_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_11_gram12_run0.bind (run row22002Orientation.signs 32 0xb2a3a283a273b25382537362b352a34282a16341a231423185ba53ba81baa3b8b3a8b175a164a5b382b3b2a3a693a273b25343a27362a342a532753263414231b3a9a3b8b3a8a27343a27362a34263414231b3a9a3b8b3a8a27343a2))).map Grid.toRows)
private def box22002_11_gram12_run32 : Option (Grid 12) := box22002_11_gram12_run32Rows.map Grid.ofRows
private theorem box22002_11_gram12_run32_eq : (box22002_11_gram12_run0.bind (run row22002Orientation.signs 32 0xb2a3a283a273b25382537362b352a34282a16341a231423185ba53ba81baa3b8b3a8b175a164a5b382b3b2a3a693a273b25343a27362a342a532753263414231b3a9a3b8b3a8a27343a27362a34263414231b3a9a3b8b3a8a27343a2)) = box22002_11_gram12_run32 := by decide +kernel

private def box22002_11_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_11_gram12_run32.bind (run row22002Orientation.signs 14 0xb2a3a283a273b25382537362b352a34282a16341a231423185ba53ba))).map Grid.toRows)
private def box22002_11_gram12_run64 : Option (Grid 12) := box22002_11_gram12_run64Rows.map Grid.ofRows
private theorem box22002_11_gram12_run64_eq : (box22002_11_gram12_run32.bind (run row22002Orientation.signs 14 0xb2a3a283a273b25382537362b352a34282a16341a231423185ba53ba)) = box22002_11_gram12_run64 := by decide +kernel

private theorem box22002_11_gram12_run : box22002_11_gram10_right.bind (run row22002Orientation.signs 78 0xb2a3a283a273b25382537362b352a34282a16341a231423185ba53ba81baa3b8b3a8b175a164a5b382b3b2a3a693a273b25343a27362a342a532753263414231b3a9a3b8b3a8a27343a27362a34263414231b3a9a3b8b3a8a27343a27362a34263414231b3a9a27343a27362a34263414231a27343a27362a132436163414231a27343a2637273626341423173217164b2a3a27343a2736263414231) = box22002_11_gram12_run64 :=
  run_from_eq row22002Orientation.signs 32 46 0xb2a3a283a273b25382537362b352a34282a16341a231423185ba53ba81baa3b8b3a8b175a164a5b382b3b2a3a693a273b25343a27362a342a532753263414231b3a9a3b8b3a8a27343a27362a34263414231b3a9a3b8b3a8a27343a27362a34263414231b3a9a27343a27362a34263414231a27343a27362a132436163414231a27343a2637273626341423173217164b2a3a27343a2736263414231 box22002_11_gram12_run0_eq (run_from_eq row22002Orientation.signs 32 14 0xb2a3a283a273b25382537362b352a34282a16341a231423185ba53ba81baa3b8b3a8b175a164a5b382b3b2a3a693a273b25343a27362a342a532753263414231b3a9a3b8b3a8a27343a27362a34263414231b3a9a3b8b3a8a27343a2 box22002_11_gram12_run32_eq (box22002_11_gram12_run64_eq))

def box22002_11_gram12 : Tree 12 := .close 78 0xb2a3a283a273b25382537362b352a34282a16341a231423185ba53ba81baa3b8b3a8b175a164a5b382b3b2a3a693a273b25343a27362a342a532753263414231b3a9a3b8b3a8a27343a27362a34263414231b3a9a3b8b3a8a27343a27362a34263414231b3a9a27343a27362a34263414231a27343a27362a132436163414231a27343a2637273626341423173217164b2a3a27343a2736263414231
private theorem box22002_11_gram12_checked : box22002_11_gram12.checkToFrom row22002Orientation.signs (fun _ => false) box22002_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box22002_11_gram12_run (by decide +kernel)

def box22002_11_gram10 : Tree 12 := .split 70 0xa27343a2736263414231a27343a27362634173217164a27343a2637273626341732174207164a27343a2736263414031732174207164a27343a2736263414031732174207164a27343a2736263414031732174207164a27343a27051732174207164a27370517321742073207120716470517420712071647051742071207164705174207120716470647420 1 6 (-108197884927498) box22002_11_gram11 box22002_11_gram12
private theorem box22002_11_gram10_checked : box22002_11_gram10.checkToFrom row22002Orientation.signs (fun _ => false) box22002_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box22002_11_gram10_run box22002_11_gram10_left_eq box22002_11_gram10_right_eq box22002_11_gram11_checked box22002_11_gram12_checked

private def box22002_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_11_gram9_right.bind (run row22002Orientation.signs 3 0x705171207164))).map Grid.toRows)
private def box22002_11_gram13_run0 : Option (Grid 12) := box22002_11_gram13_run0Rows.map Grid.ofRows
private theorem box22002_11_gram13_run0_eq : (box22002_11_gram9_right.bind (run row22002Orientation.signs 3 0x705171207164)) = box22002_11_gram13_run0 := by decide +kernel

private theorem box22002_11_gram13_run : box22002_11_gram9_right.bind (run row22002Orientation.signs 3 0x705171207164) = box22002_11_gram13_run0 :=
  box22002_11_gram13_run0_eq

private def box22002_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_11_gram13_run0 0 0 1 6 (-85820309792100) false).map Grid.toRows)
private def box22002_11_gram13_left : Option (Grid 12) := box22002_11_gram13_leftRows.map Grid.ofRows
private theorem box22002_11_gram13_left_eq : splitChild? row22002Orientation.signs box22002_11_gram13_run0 0 0 1 6 (-85820309792100) false = box22002_11_gram13_left := by decide +kernel

private def box22002_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_11_gram13_run0 0 0 1 6 (-85820309792100) true).map Grid.toRows)
private def box22002_11_gram13_right : Option (Grid 12) := box22002_11_gram13_rightRows.map Grid.ofRows
private theorem box22002_11_gram13_right_eq : splitChild? row22002Orientation.signs box22002_11_gram13_run0 0 0 1 6 (-85820309792100) true = box22002_11_gram13_right := by decide +kernel

private def box22002_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_11_gram13_left.bind (run row22002Orientation.signs 18 0x7164742043a24031a27343a2705173217164a27373217420732071207164705174207164))).map Grid.toRows)
private def box22002_11_gram14_run0 : Option (Grid 12) := box22002_11_gram14_run0Rows.map Grid.ofRows
private theorem box22002_11_gram14_run0_eq : (box22002_11_gram13_left.bind (run row22002Orientation.signs 18 0x7164742043a24031a27343a2705173217164a27373217420732071207164705174207164)) = box22002_11_gram14_run0 := by decide +kernel

private theorem box22002_11_gram14_run : box22002_11_gram13_left.bind (run row22002Orientation.signs 18 0x7164742043a24031a27343a2705173217164a27373217420732071207164705174207164) = box22002_11_gram14_run0 :=
  box22002_11_gram14_run0_eq

private def box22002_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_11_gram14_run0 0 0 1 2 (98152901325997) false).map Grid.toRows)
private def box22002_11_gram14_left : Option (Grid 12) := box22002_11_gram14_leftRows.map Grid.ofRows
private theorem box22002_11_gram14_left_eq : splitChild? row22002Orientation.signs box22002_11_gram14_run0 0 0 1 2 (98152901325997) false = box22002_11_gram14_left := by decide +kernel

private def box22002_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_11_gram14_run0 0 0 1 2 (98152901325997) true).map Grid.toRows)
private def box22002_11_gram14_right : Option (Grid 12) := box22002_11_gram14_rightRows.map Grid.ofRows
private theorem box22002_11_gram14_right_eq : splitChild? row22002Orientation.signs box22002_11_gram14_run0 0 0 1 2 (98152901325997) true = box22002_11_gram14_right := by decide +kernel

private def box22002_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_11_gram14_left.bind (run row22002Orientation.signs 10 0x32a7a2838253a342423173215321432171203210))).map Grid.toRows)
private def box22002_11_gram15_run0 : Option (Grid 12) := box22002_11_gram15_run0Rows.map Grid.ofRows
private theorem box22002_11_gram15_run0_eq : (box22002_11_gram14_left.bind (run row22002Orientation.signs 10 0x32a7a2838253a342423173215321432171203210)) = box22002_11_gram15_run0 := by decide +kernel

private theorem box22002_11_gram15_run : box22002_11_gram14_left.bind (run row22002Orientation.signs 10 0x32a7a2838253a342423173215321432171203210) = box22002_11_gram15_run0 :=
  box22002_11_gram15_run0_eq

def box22002_11_gram15 : Tree 12 := .close 10 0x32a7a2838253a342423173215321432171203210
private theorem box22002_11_gram15_checked : box22002_11_gram15.checkToFrom row22002Orientation.signs (fun _ => false) box22002_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box22002_11_gram15_run (by decide +kernel)

private def box22002_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_11_gram14_right.bind (run row22002Orientation.signs 23 0xa2838253a243a3424231532143212130a3b8b3a843a2a3423210a3b8b375a2737532732153214321213071203210))).map Grid.toRows)
private def box22002_11_gram16_run0 : Option (Grid 12) := box22002_11_gram16_run0Rows.map Grid.ofRows
private theorem box22002_11_gram16_run0_eq : (box22002_11_gram14_right.bind (run row22002Orientation.signs 23 0xa2838253a243a3424231532143212130a3b8b3a843a2a3423210a3b8b375a2737532732153214321213071203210)) = box22002_11_gram16_run0 := by decide +kernel

private theorem box22002_11_gram16_run : box22002_11_gram14_right.bind (run row22002Orientation.signs 23 0xa2838253a243a3424231532143212130a3b8b3a843a2a3423210a3b8b375a2737532732153214321213071203210) = box22002_11_gram16_run0 :=
  box22002_11_gram16_run0_eq

def box22002_11_gram16 : Tree 12 := .close 23 0xa2838253a243a3424231532143212130a3b8b3a843a2a3423210a3b8b375a2737532732153214321213071203210
private theorem box22002_11_gram16_checked : box22002_11_gram16.checkToFrom row22002Orientation.signs (fun _ => false) box22002_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box22002_11_gram16_run (by decide +kernel)

def box22002_11_gram14 : Tree 12 := .split 18 0x7164742043a24031a27343a2705173217164a27373217420732071207164705174207164 1 2 (98152901325997) box22002_11_gram15 box22002_11_gram16
private theorem box22002_11_gram14_checked : box22002_11_gram14.checkToFrom row22002Orientation.signs (fun _ => false) box22002_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box22002_11_gram14_run box22002_11_gram14_left_eq box22002_11_gram14_right_eq box22002_11_gram15_checked box22002_11_gram16_checked

private def box22002_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_11_gram13_right.bind (run row22002Orientation.signs 14 0x76212130321021767164716274327132736273616341632173206310))).map Grid.toRows)
private def box22002_11_gram17_run0 : Option (Grid 12) := box22002_11_gram17_run0Rows.map Grid.ofRows
private theorem box22002_11_gram17_run0_eq : (box22002_11_gram13_right.bind (run row22002Orientation.signs 14 0x76212130321021767164716274327132736273616341632173206310)) = box22002_11_gram17_run0 := by decide +kernel

private theorem box22002_11_gram17_run : box22002_11_gram13_right.bind (run row22002Orientation.signs 14 0x76212130321021767164716274327132736273616341632173206310) = box22002_11_gram17_run0 :=
  box22002_11_gram17_run0_eq

def box22002_11_gram17 : Tree 12 := .close 14 0x76212130321021767164716274327132736273616341632173206310
private theorem box22002_11_gram17_checked : box22002_11_gram17.checkToFrom row22002Orientation.signs (fun _ => false) box22002_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box22002_11_gram17_run (by decide +kernel)

def box22002_11_gram13 : Tree 12 := .split 3 0x705171207164 1 6 (-85820309792100) box22002_11_gram14 box22002_11_gram17
private theorem box22002_11_gram13_checked : box22002_11_gram13.checkToFrom row22002Orientation.signs (fun _ => false) box22002_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box22002_11_gram13_run box22002_11_gram13_left_eq box22002_11_gram13_right_eq box22002_11_gram14_checked box22002_11_gram17_checked

def box22002_11_gram9 : Tree 12 := .split 50 0x70647420706474207064405154215321432150212130742032107064213074203210706421307420321070644051542150212130742032107064213074203210706474327051405154214321502121303210716471527432543243212130321021303210 1 6 (-97009097359799) box22002_11_gram10 box22002_11_gram13
private theorem box22002_11_gram9_checked : box22002_11_gram9.checkToFrom row22002Orientation.signs (fun _ => false) box22002_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box22002_11_gram9_run box22002_11_gram9_left_eq box22002_11_gram9_right_eq box22002_11_gram10_checked box22002_11_gram13_checked

def box22002_11_gram7 : Tree 12 := .split 0 0x0 1 2 (88202709849727) box22002_11_gram8 box22002_11_gram9
private theorem box22002_11_gram7_checked : box22002_11_gram7.checkToFrom row22002Orientation.signs (fun _ => false) box22002_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box22002_11_gram7_run box22002_11_gram7_left_eq box22002_11_gram7_right_eq box22002_11_gram8_checked box22002_11_gram9_checked

private def box22002_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_11_gram6_right.bind (run row22002Orientation.signs 2 0x43616310))).map Grid.toRows)
private def box22002_11_gram18_run0 : Option (Grid 12) := box22002_11_gram18_run0Rows.map Grid.ofRows
private theorem box22002_11_gram18_run0_eq : (box22002_11_gram6_right.bind (run row22002Orientation.signs 2 0x43616310)) = box22002_11_gram18_run0 := by decide +kernel

private theorem box22002_11_gram18_run : box22002_11_gram6_right.bind (run row22002Orientation.signs 2 0x43616310) = box22002_11_gram18_run0 :=
  box22002_11_gram18_run0_eq

private def box22002_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_11_gram18_run0 0 0 1 2 (88202709849727) false).map Grid.toRows)
private def box22002_11_gram18_left : Option (Grid 12) := box22002_11_gram18_leftRows.map Grid.ofRows
private theorem box22002_11_gram18_left_eq : splitChild? row22002Orientation.signs box22002_11_gram18_run0 0 0 1 2 (88202709849727) false = box22002_11_gram18_left := by decide +kernel

private def box22002_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_11_gram18_run0 0 0 1 2 (88202709849727) true).map Grid.toRows)
private def box22002_11_gram18_right : Option (Grid 12) := box22002_11_gram18_rightRows.map Grid.ofRows
private theorem box22002_11_gram18_right_eq : splitChild? row22002Orientation.signs box22002_11_gram18_run0 0 0 1 2 (88202709849727) true = box22002_11_gram18_right := by decide +kernel

private def box22002_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_11_gram18_left.bind (run row22002Orientation.signs 5 0x32616341324143213210))).map Grid.toRows)
private def box22002_11_gram19_run0 : Option (Grid 12) := box22002_11_gram19_run0Rows.map Grid.ofRows
private theorem box22002_11_gram19_run0_eq : (box22002_11_gram18_left.bind (run row22002Orientation.signs 5 0x32616341324143213210)) = box22002_11_gram19_run0 := by decide +kernel

private theorem box22002_11_gram19_run : box22002_11_gram18_left.bind (run row22002Orientation.signs 5 0x32616341324143213210) = box22002_11_gram19_run0 :=
  box22002_11_gram19_run0_eq

def box22002_11_gram19 : Tree 12 := .close 5 0x32616341324143213210
private theorem box22002_11_gram19_checked : box22002_11_gram19.checkToFrom row22002Orientation.signs (fun _ => false) box22002_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box22002_11_gram19_run (by decide +kernel)

private def box22002_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_11_gram18_right.bind (run row22002Orientation.signs 28 0x7165716471626532613263416321532143212130742071203210706474326132634142314031632143212130321065425432432121303210))).map Grid.toRows)
private def box22002_11_gram20_run0 : Option (Grid 12) := box22002_11_gram20_run0Rows.map Grid.ofRows
private theorem box22002_11_gram20_run0_eq : (box22002_11_gram18_right.bind (run row22002Orientation.signs 28 0x7165716471626532613263416321532143212130742071203210706474326132634142314031632143212130321065425432432121303210)) = box22002_11_gram20_run0 := by decide +kernel

private theorem box22002_11_gram20_run : box22002_11_gram18_right.bind (run row22002Orientation.signs 28 0x7165716471626532613263416321532143212130742071203210706474326132634142314031632143212130321065425432432121303210) = box22002_11_gram20_run0 :=
  box22002_11_gram20_run0_eq

def box22002_11_gram20 : Tree 12 := .close 28 0x7165716471626532613263416321532143212130742071203210706474326132634142314031632143212130321065425432432121303210
private theorem box22002_11_gram20_checked : box22002_11_gram20.checkToFrom row22002Orientation.signs (fun _ => false) box22002_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box22002_11_gram20_run (by decide +kernel)

def box22002_11_gram18 : Tree 12 := .split 2 0x43616310 1 2 (88202709849727) box22002_11_gram19 box22002_11_gram20
private theorem box22002_11_gram18_checked : box22002_11_gram18.checkToFrom row22002Orientation.signs (fun _ => false) box22002_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box22002_11_gram18_run box22002_11_gram18_left_eq box22002_11_gram18_right_eq box22002_11_gram19_checked box22002_11_gram20_checked

def box22002_11_gram6 : Tree 12 := .split 10 0xa6422130321082a3215321303210215321303210 1 6 (-74631522224400) box22002_11_gram7 box22002_11_gram18
private theorem box22002_11_gram6_checked : box22002_11_gram6.checkToFrom row22002Orientation.signs (fun _ => false) box22002_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box22002_11_gram6_run box22002_11_gram6_left_eq box22002_11_gram6_right_eq box22002_11_gram7_checked box22002_11_gram18_checked

def box22002_11_gram0 : Tree 12 := .split 20 0x73b9a3b8b3a8a3b8b3a8a3b8b3a8a3b8b3a873a887b9a3b8b3a898b3a3b8b3a8a3b8b3a954814381 1 6 (-119386672495197) box22002_11_gram1 box22002_11_gram6
private theorem box22002_11_gram0_checked : box22002_11_gram0.checkToFrom row22002Orientation.signs (fun _ => false) box22002_11_start = true :=
  Tree.checkToFrom_split_eq box22002_11_gram0_run box22002_11_gram0_left_eq box22002_11_gram0_right_eq box22002_11_gram1_checked box22002_11_gram6_checked

def box22002_11 : CoherenceTree 12 := .box box22002_11_gram0

theorem box22002_11_checked : box22002_11.withAngles row22002Pattern row22002Orientation.signs row22002Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22002Pattern) (s := row22002Orientation.signs) (cuts := row22002Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box22002_11_gram0)
    box22002_11_start_eq box22002_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
