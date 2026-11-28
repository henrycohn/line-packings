module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22002Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22002Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22002 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22002_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22002Pattern row22002Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box22002_10_start : Option (Grid 12) := box22002_10_startRows.map Grid.ofRows
private theorem box22002_10_start_eq : (some (angleStart row22002Pattern row22002Cuts (208959985835573, 209329421742506))) = box22002_10_start := by decide +kernel

private def box22002_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_10_start.bind (run row22002Orientation.signs 16 0x73b9a3b8b3a8a3b8b3a873a887b9a3b8b3a898b3a3b8b3a8a3b8b3a954814381))).map Grid.toRows)
private def box22002_10_gram0_run0 : Option (Grid 12) := box22002_10_gram0_run0Rows.map Grid.ofRows
private theorem box22002_10_gram0_run0_eq : (box22002_10_start.bind (run row22002Orientation.signs 16 0x73b9a3b8b3a8a3b8b3a873a887b9a3b8b3a898b3a3b8b3a8a3b8b3a954814381)) = box22002_10_gram0_run0 := by decide +kernel

private theorem box22002_10_gram0_run : box22002_10_start.bind (run row22002Orientation.signs 16 0x73b9a3b8b3a8a3b8b3a873a887b9a3b8b3a898b3a3b8b3a8a3b8b3a954814381) = box22002_10_gram0_run0 :=
  box22002_10_gram0_run0_eq

private def box22002_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_10_gram0_run0 0 0 1 6 (-119041957386040) false).map Grid.toRows)
private def box22002_10_gram0_left : Option (Grid 12) := box22002_10_gram0_leftRows.map Grid.ofRows
private theorem box22002_10_gram0_left_eq : splitChild? row22002Orientation.signs box22002_10_gram0_run0 0 0 1 6 (-119041957386040) false = box22002_10_gram0_left := by decide +kernel

private def box22002_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_10_gram0_run0 0 0 1 6 (-119041957386040) true).map Grid.toRows)
private def box22002_10_gram0_right : Option (Grid 12) := box22002_10_gram0_rightRows.map Grid.ofRows
private theorem box22002_10_gram0_right_eq : splitChild? row22002Orientation.signs box22002_10_gram0_run0 0 0 1 6 (-119041957386040) true = box22002_10_gram0_right := by decide +kernel

private def box22002_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_10_gram0_left.bind (run row22002Orientation.signs 15 0x215332108693213032102153213032102153321098b32153635121303210))).map Grid.toRows)
private def box22002_10_gram1_run0 : Option (Grid 12) := box22002_10_gram1_run0Rows.map Grid.ofRows
private theorem box22002_10_gram1_run0_eq : (box22002_10_gram0_left.bind (run row22002Orientation.signs 15 0x215332108693213032102153213032102153321098b32153635121303210)) = box22002_10_gram1_run0 := by decide +kernel

private theorem box22002_10_gram1_run : box22002_10_gram0_left.bind (run row22002Orientation.signs 15 0x215332108693213032102153213032102153321098b32153635121303210) = box22002_10_gram1_run0 :=
  box22002_10_gram1_run0_eq

private def box22002_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_10_gram1_run0 0 0 1 6 (-164173171646174) false).map Grid.toRows)
private def box22002_10_gram1_left : Option (Grid 12) := box22002_10_gram1_leftRows.map Grid.ofRows
private theorem box22002_10_gram1_left_eq : splitChild? row22002Orientation.signs box22002_10_gram1_run0 0 0 1 6 (-164173171646174) false = box22002_10_gram1_left := by decide +kernel

private def box22002_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_10_gram1_run0 0 0 1 6 (-164173171646174) true).map Grid.toRows)
private def box22002_10_gram1_right : Option (Grid 12) := box22002_10_gram1_rightRows.map Grid.ofRows
private theorem box22002_10_gram1_right_eq : splitChild? row22002Orientation.signs box22002_10_gram1_run0 0 0 1 6 (-164173171646174) true = box22002_10_gram1_right := by decide +kernel

private def box22002_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_10_gram1_left.bind (run row22002Orientation.signs 1 0x6510))).map Grid.toRows)
private def box22002_10_gram2_run0 : Option (Grid 12) := box22002_10_gram2_run0Rows.map Grid.ofRows
private theorem box22002_10_gram2_run0_eq : (box22002_10_gram1_left.bind (run row22002Orientation.signs 1 0x6510)) = box22002_10_gram2_run0 := by decide +kernel

private theorem box22002_10_gram2_run : box22002_10_gram1_left.bind (run row22002Orientation.signs 1 0x6510) = box22002_10_gram2_run0 :=
  box22002_10_gram2_run0_eq

def box22002_10_gram2 : Tree 12 := .close 1 0x6510
private theorem box22002_10_gram2_checked : box22002_10_gram2.checkToFrom row22002Orientation.signs (fun _ => false) box22002_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box22002_10_gram2_run (by decide +kernel)

private def box22002_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_10_gram1_right.bind (run row22002Orientation.signs 2 0x82648641))).map Grid.toRows)
private def box22002_10_gram3_run0 : Option (Grid 12) := box22002_10_gram3_run0Rows.map Grid.ofRows
private theorem box22002_10_gram3_run0_eq : (box22002_10_gram1_right.bind (run row22002Orientation.signs 2 0x82648641)) = box22002_10_gram3_run0 := by decide +kernel

private theorem box22002_10_gram3_run : box22002_10_gram1_right.bind (run row22002Orientation.signs 2 0x82648641) = box22002_10_gram3_run0 :=
  box22002_10_gram3_run0_eq

private def box22002_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_10_gram3_run0 0 0 1 2 (87413832839167) false).map Grid.toRows)
private def box22002_10_gram3_left : Option (Grid 12) := box22002_10_gram3_leftRows.map Grid.ofRows
private theorem box22002_10_gram3_left_eq : splitChild? row22002Orientation.signs box22002_10_gram3_run0 0 0 1 2 (87413832839167) false = box22002_10_gram3_left := by decide +kernel

private def box22002_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_10_gram3_run0 0 0 1 2 (87413832839167) true).map Grid.toRows)
private def box22002_10_gram3_right : Option (Grid 12) := box22002_10_gram3_rightRows.map Grid.ofRows
private theorem box22002_10_gram3_right_eq : splitChild? row22002Orientation.signs box22002_10_gram3_run0 0 0 1 2 (87413832839167) true = box22002_10_gram3_right := by decide +kernel

private def box22002_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_10_gram3_left.bind (run row22002Orientation.signs 16 0x32a7a297736592a3a283a2438243634243513251654182415431532143213210))).map Grid.toRows)
private def box22002_10_gram4_run0 : Option (Grid 12) := box22002_10_gram4_run0Rows.map Grid.ofRows
private theorem box22002_10_gram4_run0_eq : (box22002_10_gram3_left.bind (run row22002Orientation.signs 16 0x32a7a297736592a3a283a2438243634243513251654182415431532143213210)) = box22002_10_gram4_run0 := by decide +kernel

private theorem box22002_10_gram4_run : box22002_10_gram3_left.bind (run row22002Orientation.signs 16 0x32a7a297736592a3a283a2438243634243513251654182415431532143213210) = box22002_10_gram4_run0 :=
  box22002_10_gram4_run0_eq

def box22002_10_gram4 : Tree 12 := .close 16 0x32a7a297736592a3a283a2438243634243513251654182415431532143213210
private theorem box22002_10_gram4_checked : box22002_10_gram4.checkToFrom row22002Orientation.signs (fun _ => false) box22002_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box22002_10_gram4_run (by decide +kernel)

private def box22002_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_10_gram3_right.bind (run row22002Orientation.signs 1 0x6021))).map Grid.toRows)
private def box22002_10_gram5_run0 : Option (Grid 12) := box22002_10_gram5_run0Rows.map Grid.ofRows
private theorem box22002_10_gram5_run0_eq : (box22002_10_gram3_right.bind (run row22002Orientation.signs 1 0x6021)) = box22002_10_gram5_run0 := by decide +kernel

private theorem box22002_10_gram5_run : box22002_10_gram3_right.bind (run row22002Orientation.signs 1 0x6021) = box22002_10_gram5_run0 :=
  box22002_10_gram5_run0_eq

def box22002_10_gram5 : Tree 12 := .close 1 0x6021
private theorem box22002_10_gram5_checked : box22002_10_gram5.checkToFrom row22002Orientation.signs (fun _ => false) box22002_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box22002_10_gram5_run (by decide +kernel)

def box22002_10_gram3 : Tree 12 := .split 2 0x82648641 1 2 (87413832839167) box22002_10_gram4 box22002_10_gram5
private theorem box22002_10_gram3_checked : box22002_10_gram3.checkToFrom row22002Orientation.signs (fun _ => false) box22002_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box22002_10_gram3_run box22002_10_gram3_left_eq box22002_10_gram3_right_eq box22002_10_gram4_checked box22002_10_gram5_checked

def box22002_10_gram1 : Tree 12 := .split 15 0x215332108693213032102153213032102153321098b32153635121303210 1 6 (-164173171646174) box22002_10_gram2 box22002_10_gram3
private theorem box22002_10_gram1_checked : box22002_10_gram1.checkToFrom row22002Orientation.signs (fun _ => false) box22002_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box22002_10_gram1_run box22002_10_gram1_left_eq box22002_10_gram1_right_eq box22002_10_gram2_checked box22002_10_gram3_checked

private def box22002_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_10_gram0_right.bind (run row22002Orientation.signs 14 0x2130321082a321533210213032102153213032102153213032102153))).map Grid.toRows)
private def box22002_10_gram6_run0 : Option (Grid 12) := box22002_10_gram6_run0Rows.map Grid.ofRows
private theorem box22002_10_gram6_run0_eq : (box22002_10_gram0_right.bind (run row22002Orientation.signs 14 0x2130321082a321533210213032102153213032102153213032102153)) = box22002_10_gram6_run0 := by decide +kernel

private theorem box22002_10_gram6_run : box22002_10_gram0_right.bind (run row22002Orientation.signs 14 0x2130321082a321533210213032102153213032102153213032102153) = box22002_10_gram6_run0 :=
  box22002_10_gram6_run0_eq

private def box22002_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_10_gram6_run0 0 0 1 6 (-73910159822375) false).map Grid.toRows)
private def box22002_10_gram6_left : Option (Grid 12) := box22002_10_gram6_leftRows.map Grid.ofRows
private theorem box22002_10_gram6_left_eq : splitChild? row22002Orientation.signs box22002_10_gram6_run0 0 0 1 6 (-73910159822375) false = box22002_10_gram6_left := by decide +kernel

private def box22002_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_10_gram6_run0 0 0 1 6 (-73910159822375) true).map Grid.toRows)
private def box22002_10_gram6_right : Option (Grid 12) := box22002_10_gram6_rightRows.map Grid.ofRows
private theorem box22002_10_gram6_right_eq : splitChild? row22002Orientation.signs box22002_10_gram6_run0 0 0 1 6 (-73910159822375) true = box22002_10_gram6_right := by decide +kernel

private theorem box22002_10_gram7_run : box22002_10_gram6_left.bind (run row22002Orientation.signs 0 0x0) = box22002_10_gram6_left :=
  run_from_zero row22002Orientation.signs 0 box22002_10_gram6_left

private def box22002_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_10_gram6_left 0 0 1 2 (87413832839167) false).map Grid.toRows)
private def box22002_10_gram7_left : Option (Grid 12) := box22002_10_gram7_leftRows.map Grid.ofRows
private theorem box22002_10_gram7_left_eq : splitChild? row22002Orientation.signs box22002_10_gram6_left 0 0 1 2 (87413832839167) false = box22002_10_gram7_left := by decide +kernel

private def box22002_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_10_gram6_left 0 0 1 2 (87413832839167) true).map Grid.toRows)
private def box22002_10_gram7_right : Option (Grid 12) := box22002_10_gram7_rightRows.map Grid.ofRows
private theorem box22002_10_gram7_right_eq : splitChild? row22002Orientation.signs box22002_10_gram6_left 0 0 1 2 (87413832839167) true = box22002_10_gram7_right := by decide +kernel

private def box22002_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_10_gram7_left.bind (run row22002Orientation.signs 4 0x62a7a24343213210))).map Grid.toRows)
private def box22002_10_gram8_run0 : Option (Grid 12) := box22002_10_gram8_run0Rows.map Grid.ofRows
private theorem box22002_10_gram8_run0_eq : (box22002_10_gram7_left.bind (run row22002Orientation.signs 4 0x62a7a24343213210)) = box22002_10_gram8_run0 := by decide +kernel

private theorem box22002_10_gram8_run : box22002_10_gram7_left.bind (run row22002Orientation.signs 4 0x62a7a24343213210) = box22002_10_gram8_run0 :=
  box22002_10_gram8_run0_eq

def box22002_10_gram8 : Tree 12 := .close 4 0x62a7a24343213210
private theorem box22002_10_gram8_checked : box22002_10_gram8.checkToFrom row22002Orientation.signs (fun _ => false) box22002_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box22002_10_gram8_run (by decide +kernel)

private def box22002_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_10_gram7_right.bind (run row22002Orientation.signs 32 0x43a2a27373a97321432174207320712032107164706421307420321070644051542150212130742032107064405174325432705153214321502121303210716471527432432121303210))).map Grid.toRows)
private def box22002_10_gram9_run0 : Option (Grid 12) := box22002_10_gram9_run0Rows.map Grid.ofRows
private theorem box22002_10_gram9_run0_eq : (box22002_10_gram7_right.bind (run row22002Orientation.signs 32 0x43a2a27373a97321432174207320712032107164706421307420321070644051542150212130742032107064405174325432705153214321502121303210716471527432432121303210)) = box22002_10_gram9_run0 := by decide +kernel

private def box22002_10_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_10_gram9_run0.bind (run row22002Orientation.signs 5 0x43a2a27373a973214321))).map Grid.toRows)
private def box22002_10_gram9_run32 : Option (Grid 12) := box22002_10_gram9_run32Rows.map Grid.ofRows
private theorem box22002_10_gram9_run32_eq : (box22002_10_gram9_run0.bind (run row22002Orientation.signs 5 0x43a2a27373a973214321)) = box22002_10_gram9_run32 := by decide +kernel

private theorem box22002_10_gram9_run : box22002_10_gram7_right.bind (run row22002Orientation.signs 37 0x43a2a27373a97321432174207320712032107164706421307420321070644051542150212130742032107064405174325432705153214321502121303210716471527432432121303210) = box22002_10_gram9_run32 :=
  run_from_eq row22002Orientation.signs 32 5 0x43a2a27373a97321432174207320712032107164706421307420321070644051542150212130742032107064405174325432705153214321502121303210716471527432432121303210 box22002_10_gram9_run0_eq (box22002_10_gram9_run32_eq)

private def box22002_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_10_gram9_run32 0 0 1 6 (-96476058604208) false).map Grid.toRows)
private def box22002_10_gram9_left : Option (Grid 12) := box22002_10_gram9_leftRows.map Grid.ofRows
private theorem box22002_10_gram9_left_eq : splitChild? row22002Orientation.signs box22002_10_gram9_run32 0 0 1 6 (-96476058604208) false = box22002_10_gram9_left := by decide +kernel

private def box22002_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_10_gram9_run32 0 0 1 6 (-96476058604208) true).map Grid.toRows)
private def box22002_10_gram9_right : Option (Grid 12) := box22002_10_gram9_rightRows.map Grid.ofRows
private theorem box22002_10_gram9_right_eq : splitChild? row22002Orientation.signs box22002_10_gram9_run32 0 0 1 6 (-96476058604208) true = box22002_10_gram9_right := by decide +kernel

private def box22002_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_10_gram9_left.bind (run row22002Orientation.signs 30 0x32a773b5a2b3b253a3427532b3a9a3b8b3a8b2a3a2737362a34263414231a27343a273626341a27343a273626341a27343a273217164a27373626341))).map Grid.toRows)
private def box22002_10_gram10_run0 : Option (Grid 12) := box22002_10_gram10_run0Rows.map Grid.ofRows
private theorem box22002_10_gram10_run0_eq : (box22002_10_gram9_left.bind (run row22002Orientation.signs 30 0x32a773b5a2b3b253a3427532b3a9a3b8b3a8b2a3a2737362a34263414231a27343a273626341a27343a273626341a27343a273217164a27373626341)) = box22002_10_gram10_run0 := by decide +kernel

private theorem box22002_10_gram10_run : box22002_10_gram9_left.bind (run row22002Orientation.signs 30 0x32a773b5a2b3b253a3427532b3a9a3b8b3a8b2a3a2737362a34263414231a27343a273626341a27343a273626341a27343a273217164a27373626341) = box22002_10_gram10_run0 :=
  box22002_10_gram10_run0_eq

def box22002_10_gram10 : Tree 12 := .close 30 0x32a773b5a2b3b253a3427532b3a9a3b8b3a8b2a3a2737362a34263414231a27343a273626341a27343a273626341a27343a273217164a27373626341
private theorem box22002_10_gram10_checked : box22002_10_gram10.checkToFrom row22002Orientation.signs (fun _ => false) box22002_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box22002_10_gram10_run (by decide +kernel)

private theorem box22002_10_gram11_run : box22002_10_gram9_right.bind (run row22002Orientation.signs 0 0x0) = box22002_10_gram9_right :=
  run_from_zero row22002Orientation.signs 0 box22002_10_gram9_right

private def box22002_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_10_gram9_right 0 0 1 6 (-85193109213292) false).map Grid.toRows)
private def box22002_10_gram11_left : Option (Grid 12) := box22002_10_gram11_leftRows.map Grid.ofRows
private theorem box22002_10_gram11_left_eq : splitChild? row22002Orientation.signs box22002_10_gram9_right 0 0 1 6 (-85193109213292) false = box22002_10_gram11_left := by decide +kernel

private def box22002_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_10_gram9_right 0 0 1 6 (-85193109213292) true).map Grid.toRows)
private def box22002_10_gram11_right : Option (Grid 12) := box22002_10_gram11_rightRows.map Grid.ofRows
private theorem box22002_10_gram11_right_eq : splitChild? row22002Orientation.signs box22002_10_gram9_right 0 0 1 6 (-85193109213292) true = box22002_10_gram11_right := by decide +kernel

private def box22002_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_10_gram11_left.bind (run row22002Orientation.signs 7 0xa27343a273217164a27373626310))).map Grid.toRows)
private def box22002_10_gram12_run0 : Option (Grid 12) := box22002_10_gram12_run0Rows.map Grid.ofRows
private theorem box22002_10_gram12_run0_eq : (box22002_10_gram11_left.bind (run row22002Orientation.signs 7 0xa27343a273217164a27373626310)) = box22002_10_gram12_run0 := by decide +kernel

private theorem box22002_10_gram12_run : box22002_10_gram11_left.bind (run row22002Orientation.signs 7 0xa27343a273217164a27373626310) = box22002_10_gram12_run0 :=
  box22002_10_gram12_run0_eq

private def box22002_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_10_gram12_run0 0 0 1 2 (97394315982115) false).map Grid.toRows)
private def box22002_10_gram12_left : Option (Grid 12) := box22002_10_gram12_leftRows.map Grid.ofRows
private theorem box22002_10_gram12_left_eq : splitChild? row22002Orientation.signs box22002_10_gram12_run0 0 0 1 2 (97394315982115) false = box22002_10_gram12_left := by decide +kernel

private def box22002_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_10_gram12_run0 0 0 1 2 (97394315982115) true).map Grid.toRows)
private def box22002_10_gram12_right : Option (Grid 12) := box22002_10_gram12_rightRows.map Grid.ofRows
private theorem box22002_10_gram12_right_eq : splitChild? row22002Orientation.signs box22002_10_gram12_run0 0 0 1 2 (97394315982115) true = box22002_10_gram12_right := by decide +kernel

private def box22002_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_10_gram12_left.bind (run row22002Orientation.signs 6 0xa2838253a243a34242314321))).map Grid.toRows)
private def box22002_10_gram13_run0 : Option (Grid 12) := box22002_10_gram13_run0Rows.map Grid.ofRows
private theorem box22002_10_gram13_run0_eq : (box22002_10_gram12_left.bind (run row22002Orientation.signs 6 0xa2838253a243a34242314321)) = box22002_10_gram13_run0 := by decide +kernel

private theorem box22002_10_gram13_run : box22002_10_gram12_left.bind (run row22002Orientation.signs 6 0xa2838253a243a34242314321) = box22002_10_gram13_run0 :=
  box22002_10_gram13_run0_eq

def box22002_10_gram13 : Tree 12 := .close 6 0xa2838253a243a34242314321
private theorem box22002_10_gram13_checked : box22002_10_gram13.checkToFrom row22002Orientation.signs (fun _ => false) box22002_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box22002_10_gram13_run (by decide +kernel)

private def box22002_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_10_gram12_right.bind (run row22002Orientation.signs 14 0xa24343a2a3b8b3a8b375a34275324231732153214321213071203210))).map Grid.toRows)
private def box22002_10_gram14_run0 : Option (Grid 12) := box22002_10_gram14_run0Rows.map Grid.ofRows
private theorem box22002_10_gram14_run0_eq : (box22002_10_gram12_right.bind (run row22002Orientation.signs 14 0xa24343a2a3b8b3a8b375a34275324231732153214321213071203210)) = box22002_10_gram14_run0 := by decide +kernel

private theorem box22002_10_gram14_run : box22002_10_gram12_right.bind (run row22002Orientation.signs 14 0xa24343a2a3b8b3a8b375a34275324231732153214321213071203210) = box22002_10_gram14_run0 :=
  box22002_10_gram14_run0_eq

def box22002_10_gram14 : Tree 12 := .close 14 0xa24343a2a3b8b3a8b375a34275324231732153214321213071203210
private theorem box22002_10_gram14_checked : box22002_10_gram14.checkToFrom row22002Orientation.signs (fun _ => false) box22002_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box22002_10_gram14_run (by decide +kernel)

def box22002_10_gram12 : Tree 12 := .split 7 0xa27343a273217164a27373626310 1 2 (97394315982115) box22002_10_gram13 box22002_10_gram14
private theorem box22002_10_gram12_checked : box22002_10_gram12.checkToFrom row22002Orientation.signs (fun _ => false) box22002_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box22002_10_gram12_run box22002_10_gram12_left_eq box22002_10_gram12_right_eq box22002_10_gram13_checked box22002_10_gram14_checked

private def box22002_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_10_gram11_right.bind (run row22002Orientation.signs 6 0x762121303210217671647162))).map Grid.toRows)
private def box22002_10_gram15_run0 : Option (Grid 12) := box22002_10_gram15_run0Rows.map Grid.ofRows
private theorem box22002_10_gram15_run0_eq : (box22002_10_gram11_right.bind (run row22002Orientation.signs 6 0x762121303210217671647162)) = box22002_10_gram15_run0 := by decide +kernel

private theorem box22002_10_gram15_run : box22002_10_gram11_right.bind (run row22002Orientation.signs 6 0x762121303210217671647162) = box22002_10_gram15_run0 :=
  box22002_10_gram15_run0_eq

def box22002_10_gram15 : Tree 12 := .close 6 0x762121303210217671647162
private theorem box22002_10_gram15_checked : box22002_10_gram15.checkToFrom row22002Orientation.signs (fun _ => false) box22002_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box22002_10_gram15_run (by decide +kernel)

def box22002_10_gram11 : Tree 12 := .split 0 0x0 1 6 (-85193109213292) box22002_10_gram12 box22002_10_gram15
private theorem box22002_10_gram11_checked : box22002_10_gram11.checkToFrom row22002Orientation.signs (fun _ => false) box22002_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box22002_10_gram11_run box22002_10_gram11_left_eq box22002_10_gram11_right_eq box22002_10_gram12_checked box22002_10_gram15_checked

def box22002_10_gram9 : Tree 12 := .split 37 0x43a2a27373a97321432174207320712032107164706421307420321070644051542150212130742032107064405174325432705153214321502121303210716471527432432121303210 1 6 (-96476058604208) box22002_10_gram10 box22002_10_gram11
private theorem box22002_10_gram9_checked : box22002_10_gram9.checkToFrom row22002Orientation.signs (fun _ => false) box22002_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box22002_10_gram9_run box22002_10_gram9_left_eq box22002_10_gram9_right_eq box22002_10_gram10_checked box22002_10_gram11_checked

def box22002_10_gram7 : Tree 12 := .split 0 0x0 1 2 (87413832839167) box22002_10_gram8 box22002_10_gram9
private theorem box22002_10_gram7_checked : box22002_10_gram7.checkToFrom row22002Orientation.signs (fun _ => false) box22002_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box22002_10_gram7_run box22002_10_gram7_left_eq box22002_10_gram7_right_eq box22002_10_gram8_checked box22002_10_gram9_checked

private def box22002_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_10_gram6_right.bind (run row22002Orientation.signs 2 0x43616310))).map Grid.toRows)
private def box22002_10_gram16_run0 : Option (Grid 12) := box22002_10_gram16_run0Rows.map Grid.ofRows
private theorem box22002_10_gram16_run0_eq : (box22002_10_gram6_right.bind (run row22002Orientation.signs 2 0x43616310)) = box22002_10_gram16_run0 := by decide +kernel

private theorem box22002_10_gram16_run : box22002_10_gram6_right.bind (run row22002Orientation.signs 2 0x43616310) = box22002_10_gram16_run0 :=
  box22002_10_gram16_run0_eq

private def box22002_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_10_gram16_run0 0 0 1 2 (87413832839167) false).map Grid.toRows)
private def box22002_10_gram16_left : Option (Grid 12) := box22002_10_gram16_leftRows.map Grid.ofRows
private theorem box22002_10_gram16_left_eq : splitChild? row22002Orientation.signs box22002_10_gram16_run0 0 0 1 2 (87413832839167) false = box22002_10_gram16_left := by decide +kernel

private def box22002_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_10_gram16_run0 0 0 1 2 (87413832839167) true).map Grid.toRows)
private def box22002_10_gram16_right : Option (Grid 12) := box22002_10_gram16_rightRows.map Grid.ofRows
private theorem box22002_10_gram16_right_eq : splitChild? row22002Orientation.signs box22002_10_gram16_run0 0 0 1 2 (87413832839167) true = box22002_10_gram16_right := by decide +kernel

private def box22002_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_10_gram16_left.bind (run row22002Orientation.signs 5 0x32616341324143213210))).map Grid.toRows)
private def box22002_10_gram17_run0 : Option (Grid 12) := box22002_10_gram17_run0Rows.map Grid.ofRows
private theorem box22002_10_gram17_run0_eq : (box22002_10_gram16_left.bind (run row22002Orientation.signs 5 0x32616341324143213210)) = box22002_10_gram17_run0 := by decide +kernel

private theorem box22002_10_gram17_run : box22002_10_gram16_left.bind (run row22002Orientation.signs 5 0x32616341324143213210) = box22002_10_gram17_run0 :=
  box22002_10_gram17_run0_eq

def box22002_10_gram17 : Tree 12 := .close 5 0x32616341324143213210
private theorem box22002_10_gram17_checked : box22002_10_gram17.checkToFrom row22002Orientation.signs (fun _ => false) box22002_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box22002_10_gram17_run (by decide +kernel)

private def box22002_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_10_gram16_right.bind (run row22002Orientation.signs 21 0x716571647162653261326341632143212130742071203210706465427432543142314031432121303210))).map Grid.toRows)
private def box22002_10_gram18_run0 : Option (Grid 12) := box22002_10_gram18_run0Rows.map Grid.ofRows
private theorem box22002_10_gram18_run0_eq : (box22002_10_gram16_right.bind (run row22002Orientation.signs 21 0x716571647162653261326341632143212130742071203210706465427432543142314031432121303210)) = box22002_10_gram18_run0 := by decide +kernel

private theorem box22002_10_gram18_run : box22002_10_gram16_right.bind (run row22002Orientation.signs 21 0x716571647162653261326341632143212130742071203210706465427432543142314031432121303210) = box22002_10_gram18_run0 :=
  box22002_10_gram18_run0_eq

def box22002_10_gram18 : Tree 12 := .close 21 0x716571647162653261326341632143212130742071203210706465427432543142314031432121303210
private theorem box22002_10_gram18_checked : box22002_10_gram18.checkToFrom row22002Orientation.signs (fun _ => false) box22002_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box22002_10_gram18_run (by decide +kernel)

def box22002_10_gram16 : Tree 12 := .split 2 0x43616310 1 2 (87413832839167) box22002_10_gram17 box22002_10_gram18
private theorem box22002_10_gram16_checked : box22002_10_gram16.checkToFrom row22002Orientation.signs (fun _ => false) box22002_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box22002_10_gram16_run box22002_10_gram16_left_eq box22002_10_gram16_right_eq box22002_10_gram17_checked box22002_10_gram18_checked

def box22002_10_gram6 : Tree 12 := .split 14 0x2130321082a321533210213032102153213032102153213032102153 1 6 (-73910159822375) box22002_10_gram7 box22002_10_gram16
private theorem box22002_10_gram6_checked : box22002_10_gram6.checkToFrom row22002Orientation.signs (fun _ => false) box22002_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box22002_10_gram6_run box22002_10_gram6_left_eq box22002_10_gram6_right_eq box22002_10_gram7_checked box22002_10_gram16_checked

def box22002_10_gram0 : Tree 12 := .split 16 0x73b9a3b8b3a8a3b8b3a873a887b9a3b8b3a898b3a3b8b3a8a3b8b3a954814381 1 6 (-119041957386040) box22002_10_gram1 box22002_10_gram6
private theorem box22002_10_gram0_checked : box22002_10_gram0.checkToFrom row22002Orientation.signs (fun _ => false) box22002_10_start = true :=
  Tree.checkToFrom_split_eq box22002_10_gram0_run box22002_10_gram0_left_eq box22002_10_gram0_right_eq box22002_10_gram1_checked box22002_10_gram6_checked

def box22002_10 : CoherenceTree 12 := .box box22002_10_gram0

theorem box22002_10_checked : box22002_10.withAngles row22002Pattern row22002Orientation.signs row22002Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22002Pattern) (s := row22002Orientation.signs) (cuts := row22002Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box22002_10_gram0)
    box22002_10_start_eq box22002_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
