module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27923 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27923_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27923Pattern row27923Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box27923_10_start : Option (Grid 12) := box27923_10_startRows.map Grid.ofRows
private theorem box27923_10_start_eq : (some (angleStart row27923Pattern row27923Cuts (207482242207841, 207851678114774))) = box27923_10_start := by decide +kernel

private def box27923_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_10_start.bind (run row27923Orientation.signs 3 0xa184b1527190))).map Grid.toRows)
private def box27923_10_gram0_run0 : Option (Grid 12) := box27923_10_gram0_run0Rows.map Grid.ofRows
private theorem box27923_10_gram0_run0_eq : (box27923_10_start.bind (run row27923Orientation.signs 3 0xa184b1527190)) = box27923_10_gram0_run0 := by decide +kernel

private theorem box27923_10_gram0_run : box27923_10_start.bind (run row27923Orientation.signs 3 0xa184b1527190) = box27923_10_gram0_run0 :=
  box27923_10_gram0_run0_eq

private def box27923_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_10_gram0_run0 0 0 3 7 (118224929257558) false).map Grid.toRows)
private def box27923_10_gram0_left : Option (Grid 12) := box27923_10_gram0_leftRows.map Grid.ofRows
private theorem box27923_10_gram0_left_eq : splitChild? row27923Orientation.signs box27923_10_gram0_run0 0 0 3 7 (118224929257558) false = box27923_10_gram0_left := by decide +kernel

private def box27923_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_10_gram0_run0 0 0 3 7 (118224929257558) true).map Grid.toRows)
private def box27923_10_gram0_right : Option (Grid 12) := box27923_10_gram0_rightRows.map Grid.ofRows
private theorem box27923_10_gram0_right_eq : splitChild? row27923Orientation.signs box27923_10_gram0_run0 0 0 3 7 (118224929257558) true = box27923_10_gram0_right := by decide +kernel

private theorem box27923_10_gram1_run : box27923_10_gram0_left.bind (run row27923Orientation.signs 0 0x0) = box27923_10_gram0_left :=
  run_from_zero row27923Orientation.signs 0 box27923_10_gram0_left

private def box27923_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_10_gram0_left 0 0 1 7 (-113548599474462) false).map Grid.toRows)
private def box27923_10_gram1_left : Option (Grid 12) := box27923_10_gram1_leftRows.map Grid.ofRows
private theorem box27923_10_gram1_left_eq : splitChild? row27923Orientation.signs box27923_10_gram0_left 0 0 1 7 (-113548599474462) false = box27923_10_gram1_left := by decide +kernel

private def box27923_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_10_gram0_left 0 0 1 7 (-113548599474462) true).map Grid.toRows)
private def box27923_10_gram1_right : Option (Grid 12) := box27923_10_gram1_rightRows.map Grid.ofRows
private theorem box27923_10_gram1_right_eq : splitChild? row27923Orientation.signs box27923_10_gram0_left 0 0 1 7 (-113548599474462) true = box27923_10_gram1_right := by decide +kernel

private def box27923_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_10_gram1_left.bind (run row27923Orientation.signs 9 0x312032b8b231321032b821b5b175b7818271))).map Grid.toRows)
private def box27923_10_gram2_run0 : Option (Grid 12) := box27923_10_gram2_run0Rows.map Grid.ofRows
private theorem box27923_10_gram2_run0_eq : (box27923_10_gram1_left.bind (run row27923Orientation.signs 9 0x312032b8b231321032b821b5b175b7818271)) = box27923_10_gram2_run0 := by decide +kernel

private theorem box27923_10_gram2_run : box27923_10_gram1_left.bind (run row27923Orientation.signs 9 0x312032b8b231321032b821b5b175b7818271) = box27923_10_gram2_run0 :=
  box27923_10_gram2_run0_eq

def box27923_10_gram2 : Tree 12 := .close 9 0x312032b8b231321032b821b5b175b7818271
private theorem box27923_10_gram2_checked : box27923_10_gram2.checkToFrom row27923Orientation.signs (fun _ => false) box27923_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box27923_10_gram2_run (by decide +kernel)

private theorem box27923_10_gram3_run : box27923_10_gram1_right.bind (run row27923Orientation.signs 0 0x0) = box27923_10_gram1_right :=
  run_from_zero row27923Orientation.signs 0 box27923_10_gram1_right

private def box27923_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_10_gram1_right 0 0 3 7 (73411554828950) false).map Grid.toRows)
private def box27923_10_gram3_left : Option (Grid 12) := box27923_10_gram3_leftRows.map Grid.ofRows
private theorem box27923_10_gram3_left_eq : splitChild? row27923Orientation.signs box27923_10_gram1_right 0 0 3 7 (73411554828950) false = box27923_10_gram3_left := by decide +kernel

private def box27923_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_10_gram1_right 0 0 3 7 (73411554828950) true).map Grid.toRows)
private def box27923_10_gram3_right : Option (Grid 12) := box27923_10_gram3_rightRows.map Grid.ofRows
private theorem box27923_10_gram3_right_eq : splitChild? row27923Orientation.signs box27923_10_gram1_right 0 0 3 7 (73411554828950) true = box27923_10_gram3_right := by decide +kernel

private def box27923_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_10_gram3_left.bind (run row27923Orientation.signs 12 0xb398b475b783b9735471b398b97373b8b398b783b973b753))).map Grid.toRows)
private def box27923_10_gram4_run0 : Option (Grid 12) := box27923_10_gram4_run0Rows.map Grid.ofRows
private theorem box27923_10_gram4_run0_eq : (box27923_10_gram3_left.bind (run row27923Orientation.signs 12 0xb398b475b783b9735471b398b97373b8b398b783b973b753)) = box27923_10_gram4_run0 := by decide +kernel

private theorem box27923_10_gram4_run : box27923_10_gram3_left.bind (run row27923Orientation.signs 12 0xb398b475b783b9735471b398b97373b8b398b783b973b753) = box27923_10_gram4_run0 :=
  box27923_10_gram4_run0_eq

private def box27923_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_10_gram4_run0 0 0 1 7 (-75574688959059) false).map Grid.toRows)
private def box27923_10_gram4_left : Option (Grid 12) := box27923_10_gram4_leftRows.map Grid.ofRows
private theorem box27923_10_gram4_left_eq : splitChild? row27923Orientation.signs box27923_10_gram4_run0 0 0 1 7 (-75574688959059) false = box27923_10_gram4_left := by decide +kernel

private def box27923_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_10_gram4_run0 0 0 1 7 (-75574688959059) true).map Grid.toRows)
private def box27923_10_gram4_right : Option (Grid 12) := box27923_10_gram4_rightRows.map Grid.ofRows
private theorem box27923_10_gram4_right_eq : splitChild? row27923Orientation.signs box27923_10_gram4_run0 0 0 1 7 (-75574688959059) true = box27923_10_gram4_right := by decide +kernel

private def box27923_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_10_gram4_left.bind (run row27923Orientation.signs 5 0xb73171b5b175b783b173))).map Grid.toRows)
private def box27923_10_gram5_run0 : Option (Grid 12) := box27923_10_gram5_run0Rows.map Grid.ofRows
private theorem box27923_10_gram5_run0_eq : (box27923_10_gram4_left.bind (run row27923Orientation.signs 5 0xb73171b5b175b783b173)) = box27923_10_gram5_run0 := by decide +kernel

private theorem box27923_10_gram5_run : box27923_10_gram4_left.bind (run row27923Orientation.signs 5 0xb73171b5b175b783b173) = box27923_10_gram5_run0 :=
  box27923_10_gram5_run0_eq

def box27923_10_gram5 : Tree 12 := .close 5 0xb73171b5b175b783b173
private theorem box27923_10_gram5_checked : box27923_10_gram5.checkToFrom row27923Orientation.signs (fun _ => false) box27923_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box27923_10_gram5_run (by decide +kernel)

private def box27923_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_10_gram4_right.bind (run row27923Orientation.signs 5 0xb731b1747154b1735471))).map Grid.toRows)
private def box27923_10_gram6_run0 : Option (Grid 12) := box27923_10_gram6_run0Rows.map Grid.ofRows
private theorem box27923_10_gram6_run0_eq : (box27923_10_gram4_right.bind (run row27923Orientation.signs 5 0xb731b1747154b1735471)) = box27923_10_gram6_run0 := by decide +kernel

private theorem box27923_10_gram6_run : box27923_10_gram4_right.bind (run row27923Orientation.signs 5 0xb731b1747154b1735471) = box27923_10_gram6_run0 :=
  box27923_10_gram6_run0_eq

def box27923_10_gram6 : Tree 12 := .close 5 0xb731b1747154b1735471
private theorem box27923_10_gram6_checked : box27923_10_gram6.checkToFrom row27923Orientation.signs (fun _ => false) box27923_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box27923_10_gram6_run (by decide +kernel)

def box27923_10_gram4 : Tree 12 := .split 12 0xb398b475b783b9735471b398b97373b8b398b783b973b753 1 7 (-75574688959059) box27923_10_gram5 box27923_10_gram6
private theorem box27923_10_gram4_checked : box27923_10_gram4.checkToFrom row27923Orientation.signs (fun _ => false) box27923_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box27923_10_gram4_run box27923_10_gram4_left_eq box27923_10_gram4_right_eq box27923_10_gram5_checked box27923_10_gram6_checked

private theorem box27923_10_gram7_run : box27923_10_gram3_right.bind (run row27923Orientation.signs 0 0x0) = box27923_10_gram3_right :=
  run_from_zero row27923Orientation.signs 0 box27923_10_gram3_right

private def box27923_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_10_gram3_right 0 0 1 7 (-68977159169356) false).map Grid.toRows)
private def box27923_10_gram7_left : Option (Grid 12) := box27923_10_gram7_leftRows.map Grid.ofRows
private theorem box27923_10_gram7_left_eq : splitChild? row27923Orientation.signs box27923_10_gram3_right 0 0 1 7 (-68977159169356) false = box27923_10_gram7_left := by decide +kernel

private def box27923_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_10_gram3_right 0 0 1 7 (-68977159169356) true).map Grid.toRows)
private def box27923_10_gram7_right : Option (Grid 12) := box27923_10_gram7_rightRows.map Grid.ofRows
private theorem box27923_10_gram7_right_eq : splitChild? row27923Orientation.signs box27923_10_gram3_right 0 0 1 7 (-68977159169356) true = box27923_10_gram7_right := by decide +kernel

private def box27923_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_10_gram7_left.bind (run row27923Orientation.signs 6 0x928382733210213082713271))).map Grid.toRows)
private def box27923_10_gram8_run0 : Option (Grid 12) := box27923_10_gram8_run0Rows.map Grid.ofRows
private theorem box27923_10_gram8_run0_eq : (box27923_10_gram7_left.bind (run row27923Orientation.signs 6 0x928382733210213082713271)) = box27923_10_gram8_run0 := by decide +kernel

private theorem box27923_10_gram8_run : box27923_10_gram7_left.bind (run row27923Orientation.signs 6 0x928382733210213082713271) = box27923_10_gram8_run0 :=
  box27923_10_gram8_run0_eq

private def box27923_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_10_gram8_run0 0 0 3 7 (95818242043254) false).map Grid.toRows)
private def box27923_10_gram8_left : Option (Grid 12) := box27923_10_gram8_leftRows.map Grid.ofRows
private theorem box27923_10_gram8_left_eq : splitChild? row27923Orientation.signs box27923_10_gram8_run0 0 0 3 7 (95818242043254) false = box27923_10_gram8_left := by decide +kernel

private def box27923_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_10_gram8_run0 0 0 3 7 (95818242043254) true).map Grid.toRows)
private def box27923_10_gram8_right : Option (Grid 12) := box27923_10_gram8_rightRows.map Grid.ofRows
private theorem box27923_10_gram8_right_eq : splitChild? row27923Orientation.signs box27923_10_gram8_run0 0 0 3 7 (95818242043254) true = box27923_10_gram8_right := by decide +kernel

private def box27923_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_10_gram8_left.bind (run row27923Orientation.signs 1 0x9783))).map Grid.toRows)
private def box27923_10_gram9_run0 : Option (Grid 12) := box27923_10_gram9_run0Rows.map Grid.ofRows
private theorem box27923_10_gram9_run0_eq : (box27923_10_gram8_left.bind (run row27923Orientation.signs 1 0x9783)) = box27923_10_gram9_run0 := by decide +kernel

private theorem box27923_10_gram9_run : box27923_10_gram8_left.bind (run row27923Orientation.signs 1 0x9783) = box27923_10_gram9_run0 :=
  box27923_10_gram9_run0_eq

private def box27923_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_10_gram9_run0 0 0 1 7 (-91262879321909) false).map Grid.toRows)
private def box27923_10_gram9_left : Option (Grid 12) := box27923_10_gram9_leftRows.map Grid.ofRows
private theorem box27923_10_gram9_left_eq : splitChild? row27923Orientation.signs box27923_10_gram9_run0 0 0 1 7 (-91262879321909) false = box27923_10_gram9_left := by decide +kernel

private def box27923_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_10_gram9_run0 0 0 1 7 (-91262879321909) true).map Grid.toRows)
private def box27923_10_gram9_right : Option (Grid 12) := box27923_10_gram9_rightRows.map Grid.ofRows
private theorem box27923_10_gram9_right_eq : splitChild? row27923Orientation.signs box27923_10_gram9_run0 0 0 1 7 (-91262879321909) true = box27923_10_gram9_right := by decide +kernel

private def box27923_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_10_gram9_left.bind (run row27923Orientation.signs 31 0x53213210b398b175b973b75365b252715321502121303210b39821303210b783b283b973b753532121303210213032102173504385b25471437182713271))).map Grid.toRows)
private def box27923_10_gram10_run0 : Option (Grid 12) := box27923_10_gram10_run0Rows.map Grid.ofRows
private theorem box27923_10_gram10_run0_eq : (box27923_10_gram9_left.bind (run row27923Orientation.signs 31 0x53213210b398b175b973b75365b252715321502121303210b39821303210b783b283b973b753532121303210213032102173504385b25471437182713271)) = box27923_10_gram10_run0 := by decide +kernel

private theorem box27923_10_gram10_run : box27923_10_gram9_left.bind (run row27923Orientation.signs 31 0x53213210b398b175b973b75365b252715321502121303210b39821303210b783b283b973b753532121303210213032102173504385b25471437182713271) = box27923_10_gram10_run0 :=
  box27923_10_gram10_run0_eq

private def box27923_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_10_gram10_run0 0 0 3 7 (84614898436102) false).map Grid.toRows)
private def box27923_10_gram10_left : Option (Grid 12) := box27923_10_gram10_leftRows.map Grid.ofRows
private theorem box27923_10_gram10_left_eq : splitChild? row27923Orientation.signs box27923_10_gram10_run0 0 0 3 7 (84614898436102) false = box27923_10_gram10_left := by decide +kernel

private def box27923_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_10_gram10_run0 0 0 3 7 (84614898436102) true).map Grid.toRows)
private def box27923_10_gram10_right : Option (Grid 12) := box27923_10_gram10_rightRows.map Grid.ofRows
private theorem box27923_10_gram10_right_eq : splitChild? row27923Orientation.signs box27923_10_gram10_run0 0 0 3 7 (84614898436102) true = box27923_10_gram10_right := by decide +kernel

private def box27923_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_10_gram10_left.bind (run row27923Orientation.signs 32 0x926596a465b364b3957363b2635243b152b132b1b481b271b231b32153219480213095b885b7528792b6b4759475b175b783b283b973967395738573927390738073b75376b265b26352b152703232b1b251b2314031b32153214350632095b85287b175b7839783b2838573b1526052b2317031))).map Grid.toRows)
private def box27923_10_gram11_run0 : Option (Grid 12) := box27923_10_gram11_run0Rows.map Grid.ofRows
private theorem box27923_10_gram11_run0_eq : (box27923_10_gram10_left.bind (run row27923Orientation.signs 32 0x926596a465b364b3957363b2635243b152b132b1b481b271b231b32153219480213095b885b7528792b6b4759475b175b783b283b973967395738573927390738073b75376b265b26352b152703232b1b251b2314031b32153214350632095b85287b175b7839783b2838573b1526052b2317031)) = box27923_10_gram11_run0 := by decide +kernel

private def box27923_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_10_gram11_run0.bind (run row27923Orientation.signs 26 0x926596a465b364b3957363b2635243b152b132b1b481b271b231b32153219480213095b885b7528792b6b4759475b175b783b283))).map Grid.toRows)
private def box27923_10_gram11_run32 : Option (Grid 12) := box27923_10_gram11_run32Rows.map Grid.ofRows
private theorem box27923_10_gram11_run32_eq : (box27923_10_gram11_run0.bind (run row27923Orientation.signs 26 0x926596a465b364b3957363b2635243b152b132b1b481b271b231b32153219480213095b885b7528792b6b4759475b175b783b283)) = box27923_10_gram11_run32 := by decide +kernel

private theorem box27923_10_gram11_run : box27923_10_gram10_left.bind (run row27923Orientation.signs 58 0x926596a465b364b3957363b2635243b152b132b1b481b271b231b32153219480213095b885b7528792b6b4759475b175b783b283b973967395738573927390738073b75376b265b26352b152703232b1b251b2314031b32153214350632095b85287b175b7839783b2838573b1526052b2317031) = box27923_10_gram11_run32 :=
  run_from_eq row27923Orientation.signs 32 26 0x926596a465b364b3957363b2635243b152b132b1b481b271b231b32153219480213095b885b7528792b6b4759475b175b783b283b973967395738573927390738073b75376b265b26352b152703232b1b251b2314031b32153214350632095b85287b175b7839783b2838573b1526052b2317031 box27923_10_gram11_run0_eq (box27923_10_gram11_run32_eq)

def box27923_10_gram11 : Tree 12 := .close 58 0x926596a465b364b3957363b2635243b152b132b1b481b271b231b32153219480213095b885b7528792b6b4759475b175b783b283b973967395738573927390738073b75376b265b26352b152703232b1b251b2314031b32153214350632095b85287b175b7839783b2838573b1526052b2317031
private theorem box27923_10_gram11_checked : box27923_10_gram11.checkToFrom row27923Orientation.signs (fun _ => false) box27923_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box27923_10_gram11_run (by decide +kernel)

private def box27923_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_10_gram10_right.bind (run row27923Orientation.signs 32 0x96a464b396526352b48143715271b3215321947043502130321095b85287b4759475b17565b3b783b283928395738573927382739073b7536352b1327132703254714051b2317031b321532150212130321050975287b17565b3b783b283957385738273b1327132b321532121306320321095b85287b175b7839783b2838573217390736352b1526052703250323271b2317031))).map Grid.toRows)
private def box27923_10_gram12_run0 : Option (Grid 12) := box27923_10_gram12_run0Rows.map Grid.ofRows
private theorem box27923_10_gram12_run0_eq : (box27923_10_gram10_right.bind (run row27923Orientation.signs 32 0x96a464b396526352b48143715271b3215321947043502130321095b85287b4759475b17565b3b783b283928395738573927382739073b7536352b1327132703254714051b2317031b321532150212130321050975287b17565b3b783b283957385738273b1327132b321532121306320321095b85287b175b7839783b2838573217390736352b1526052703250323271b2317031)) = box27923_10_gram12_run0 := by decide +kernel

private def box27923_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_10_gram12_run0.bind (run row27923Orientation.signs 32 0x96a464b396526352b48143715271b3215321947043502130321095b85287b4759475b17565b3b783b283928395738573927382739073b7536352b1327132703254714051b2317031b32153215021213032105097))).map Grid.toRows)
private def box27923_10_gram12_run32 : Option (Grid 12) := box27923_10_gram12_run32Rows.map Grid.ofRows
private theorem box27923_10_gram12_run32_eq : (box27923_10_gram12_run0.bind (run row27923Orientation.signs 32 0x96a464b396526352b48143715271b3215321947043502130321095b85287b4759475b17565b3b783b283928395738573927382739073b7536352b1327132703254714051b2317031b32153215021213032105097)) = box27923_10_gram12_run32 := by decide +kernel

private def box27923_10_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_10_gram12_run32.bind (run row27923Orientation.signs 10 0x96a464b396526352b48143715271b32153219470))).map Grid.toRows)
private def box27923_10_gram12_run64 : Option (Grid 12) := box27923_10_gram12_run64Rows.map Grid.ofRows
private theorem box27923_10_gram12_run64_eq : (box27923_10_gram12_run32.bind (run row27923Orientation.signs 10 0x96a464b396526352b48143715271b32153219470)) = box27923_10_gram12_run64 := by decide +kernel

private theorem box27923_10_gram12_run : box27923_10_gram10_right.bind (run row27923Orientation.signs 74 0x96a464b396526352b48143715271b3215321947043502130321095b85287b4759475b17565b3b783b283928395738573927382739073b7536352b1327132703254714051b2317031b321532150212130321050975287b17565b3b783b283957385738273b1327132b321532121306320321095b85287b175b7839783b2838573217390736352b1526052703250323271b2317031) = box27923_10_gram12_run64 :=
  run_from_eq row27923Orientation.signs 32 42 0x96a464b396526352b48143715271b3215321947043502130321095b85287b4759475b17565b3b783b283928395738573927382739073b7536352b1327132703254714051b2317031b321532150212130321050975287b17565b3b783b283957385738273b1327132b321532121306320321095b85287b175b7839783b2838573217390736352b1526052703250323271b2317031 box27923_10_gram12_run0_eq (run_from_eq row27923Orientation.signs 32 10 0x96a464b396526352b48143715271b3215321947043502130321095b85287b4759475b17565b3b783b283928395738573927382739073b7536352b1327132703254714051b2317031b32153215021213032105097 box27923_10_gram12_run32_eq (box27923_10_gram12_run64_eq))

def box27923_10_gram12 : Tree 12 := .close 74 0x96a464b396526352b48143715271b3215321947043502130321095b85287b4759475b17565b3b783b283928395738573927382739073b7536352b1327132703254714051b2317031b321532150212130321050975287b17565b3b783b283957385738273b1327132b321532121306320321095b85287b175b7839783b2838573217390736352b1526052703250323271b2317031
private theorem box27923_10_gram12_checked : box27923_10_gram12.checkToFrom row27923Orientation.signs (fun _ => false) box27923_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box27923_10_gram12_run (by decide +kernel)

def box27923_10_gram10 : Tree 12 := .split 31 0x53213210b398b175b973b75365b252715321502121303210b39821303210b783b283b973b753532121303210213032102173504385b25471437182713271 3 7 (84614898436102) box27923_10_gram11 box27923_10_gram12
private theorem box27923_10_gram10_checked : box27923_10_gram10.checkToFrom row27923Orientation.signs (fun _ => false) box27923_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box27923_10_gram10_run box27923_10_gram10_left_eq box27923_10_gram10_right_eq box27923_10_gram11_checked box27923_10_gram12_checked

private def box27923_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_10_gram9_right.bind (run row27923Orientation.signs 6 0x854195b3b973b75354715371))).map Grid.toRows)
private def box27923_10_gram13_run0 : Option (Grid 12) := box27923_10_gram13_run0Rows.map Grid.ofRows
private theorem box27923_10_gram13_run0_eq : (box27923_10_gram9_right.bind (run row27923Orientation.signs 6 0x854195b3b973b75354715371)) = box27923_10_gram13_run0 := by decide +kernel

private theorem box27923_10_gram13_run : box27923_10_gram9_right.bind (run row27923Orientation.signs 6 0x854195b3b973b75354715371) = box27923_10_gram13_run0 :=
  box27923_10_gram13_run0_eq

private def box27923_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_10_gram13_run0 0 0 3 7 (84614898436102) false).map Grid.toRows)
private def box27923_10_gram13_left : Option (Grid 12) := box27923_10_gram13_leftRows.map Grid.ofRows
private theorem box27923_10_gram13_left_eq : splitChild? row27923Orientation.signs box27923_10_gram13_run0 0 0 3 7 (84614898436102) false = box27923_10_gram13_left := by decide +kernel

private def box27923_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_10_gram13_run0 0 0 3 7 (84614898436102) true).map Grid.toRows)
private def box27923_10_gram13_right : Option (Grid 12) := box27923_10_gram13_rightRows.map Grid.ofRows
private theorem box27923_10_gram13_right_eq : splitChild? row27923Orientation.signs box27923_10_gram13_run0 0 0 3 7 (84614898436102) true = box27923_10_gram13_right := by decide +kernel

private def box27923_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_10_gram13_left.bind (run row27923Orientation.signs 32 0xb21021a991b8a2b692b6b2a6a295b175ba84b084a574a1748193b7839573b2739273b753ba4332b1a891a791b981b481a281847192715341b031321096b895b843b891b8a398b19885b7b387b475b175a1748193b783b2738273b75332b1a891a791b9815341862161b021b0a8b943b891b8ba98b198b387b475b175a194b0848193b783b273b753b98194815341b031403143b891b8b398b4759475b175b084b783b9814371b03195b8b198b387b4754375b175b783978395738573917381738073b75353717031))).map Grid.toRows)
private def box27923_10_gram14_run0 : Option (Grid 12) := box27923_10_gram14_run0Rows.map Grid.ofRows
private theorem box27923_10_gram14_run0_eq : (box27923_10_gram13_left.bind (run row27923Orientation.signs 32 0xb21021a991b8a2b692b6b2a6a295b175ba84b084a574a1748193b7839573b2739273b753ba4332b1a891a791b981b481a281847192715341b031321096b895b843b891b8a398b19885b7b387b475b175a1748193b783b2738273b75332b1a891a791b9815341862161b021b0a8b943b891b8ba98b198b387b475b175a194b0848193b783b273b753b98194815341b031403143b891b8b398b4759475b175b084b783b9814371b03195b8b198b387b4754375b175b783978395738573917381738073b75353717031)) = box27923_10_gram14_run0 := by decide +kernel

private def box27923_10_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_10_gram14_run0.bind (run row27923Orientation.signs 32 0xb21021a991b8a2b692b6b2a6a295b175ba84b084a574a1748193b7839573b2739273b753ba4332b1a891a791b981b481a281847192715341b031321096b895b843b891b8a398b19885b7b387b475b175a1748193b783b2738273b75332b1a891a791b9815341862161b021b0a8b943b891b8ba98b198b387b475b175a194b0848193b783b273b753))).map Grid.toRows)
private def box27923_10_gram14_run32 : Option (Grid 12) := box27923_10_gram14_run32Rows.map Grid.ofRows
private theorem box27923_10_gram14_run32_eq : (box27923_10_gram14_run0.bind (run row27923Orientation.signs 32 0xb21021a991b8a2b692b6b2a6a295b175ba84b084a574a1748193b7839573b2739273b753ba4332b1a891a791b981b481a281847192715341b031321096b895b843b891b8a398b19885b7b387b475b175a1748193b783b2738273b75332b1a891a791b9815341862161b021b0a8b943b891b8ba98b198b387b475b175a194b0848193b783b273b753)) = box27923_10_gram14_run32 := by decide +kernel

private def box27923_10_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_10_gram14_run32.bind (run row27923Orientation.signs 32 0xb21021a991b8a2b692b6b2a6a295b175ba84b084a574a1748193b7839573b2739273b753ba4332b1a891a791b981b481a281847192715341b031321096b895b843b891b8a398b198))).map Grid.toRows)
private def box27923_10_gram14_run64 : Option (Grid 12) := box27923_10_gram14_run64Rows.map Grid.ofRows
private theorem box27923_10_gram14_run64_eq : (box27923_10_gram14_run32.bind (run row27923Orientation.signs 32 0xb21021a991b8a2b692b6b2a6a295b175ba84b084a574a1748193b7839573b2739273b753ba4332b1a891a791b981b481a281847192715341b031321096b895b843b891b8a398b198)) = box27923_10_gram14_run64 := by decide +kernel

private def box27923_10_gram14_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_10_gram14_run64.bind (run row27923Orientation.signs 4 0xb21021a991b8a2b6))).map Grid.toRows)
private def box27923_10_gram14_run96 : Option (Grid 12) := box27923_10_gram14_run96Rows.map Grid.ofRows
private theorem box27923_10_gram14_run96_eq : (box27923_10_gram14_run64.bind (run row27923Orientation.signs 4 0xb21021a991b8a2b6)) = box27923_10_gram14_run96 := by decide +kernel

private theorem box27923_10_gram14_run : box27923_10_gram13_left.bind (run row27923Orientation.signs 100 0xb21021a991b8a2b692b6b2a6a295b175ba84b084a574a1748193b7839573b2739273b753ba4332b1a891a791b981b481a281847192715341b031321096b895b843b891b8a398b19885b7b387b475b175a1748193b783b2738273b75332b1a891a791b9815341862161b021b0a8b943b891b8ba98b198b387b475b175a194b0848193b783b273b753b98194815341b031403143b891b8b398b4759475b175b084b783b9814371b03195b8b198b387b4754375b175b783978395738573917381738073b75353717031) = box27923_10_gram14_run96 :=
  run_from_eq row27923Orientation.signs 32 68 0xb21021a991b8a2b692b6b2a6a295b175ba84b084a574a1748193b7839573b2739273b753ba4332b1a891a791b981b481a281847192715341b031321096b895b843b891b8a398b19885b7b387b475b175a1748193b783b2738273b75332b1a891a791b9815341862161b021b0a8b943b891b8ba98b198b387b475b175a194b0848193b783b273b753b98194815341b031403143b891b8b398b4759475b175b084b783b9814371b03195b8b198b387b4754375b175b783978395738573917381738073b75353717031 box27923_10_gram14_run0_eq (run_from_eq row27923Orientation.signs 32 36 0xb21021a991b8a2b692b6b2a6a295b175ba84b084a574a1748193b7839573b2739273b753ba4332b1a891a791b981b481a281847192715341b031321096b895b843b891b8a398b19885b7b387b475b175a1748193b783b2738273b75332b1a891a791b9815341862161b021b0a8b943b891b8ba98b198b387b475b175a194b0848193b783b273b753 box27923_10_gram14_run32_eq (run_from_eq row27923Orientation.signs 32 4 0xb21021a991b8a2b692b6b2a6a295b175ba84b084a574a1748193b7839573b2739273b753ba4332b1a891a791b981b481a281847192715341b031321096b895b843b891b8a398b198 box27923_10_gram14_run64_eq (box27923_10_gram14_run96_eq)))

def box27923_10_gram14 : Tree 12 := .close 100 0xb21021a991b8a2b692b6b2a6a295b175ba84b084a574a1748193b7839573b2739273b753ba4332b1a891a791b981b481a281847192715341b031321096b895b843b891b8a398b19885b7b387b475b175a1748193b783b2738273b75332b1a891a791b9815341862161b021b0a8b943b891b8ba98b198b387b475b175a194b0848193b783b273b753b98194815341b031403143b891b8b398b4759475b175b084b783b9814371b03195b8b198b387b4754375b175b783978395738573917381738073b75353717031
private theorem box27923_10_gram14_checked : box27923_10_gram14.checkToFrom row27923Orientation.signs (fun _ => false) box27923_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box27923_10_gram14_run (by decide +kernel)

private def box27923_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_10_gram13_right.bind (run row27923Orientation.signs 22 0xb398827343503210b97321303210b398b783b9739173502121303210b3989783b97381732173b75353713271))).map Grid.toRows)
private def box27923_10_gram15_run0 : Option (Grid 12) := box27923_10_gram15_run0Rows.map Grid.ofRows
private theorem box27923_10_gram15_run0_eq : (box27923_10_gram13_right.bind (run row27923Orientation.signs 22 0xb398827343503210b97321303210b398b783b9739173502121303210b3989783b97381732173b75353713271)) = box27923_10_gram15_run0 := by decide +kernel

private theorem box27923_10_gram15_run : box27923_10_gram13_right.bind (run row27923Orientation.signs 22 0xb398827343503210b97321303210b398b783b9739173502121303210b3989783b97381732173b75353713271) = box27923_10_gram15_run0 :=
  box27923_10_gram15_run0_eq

private def box27923_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_10_gram15_run0 0 0 1 7 (-80120019245633) false).map Grid.toRows)
private def box27923_10_gram15_left : Option (Grid 12) := box27923_10_gram15_leftRows.map Grid.ofRows
private theorem box27923_10_gram15_left_eq : splitChild? row27923Orientation.signs box27923_10_gram15_run0 0 0 1 7 (-80120019245633) false = box27923_10_gram15_left := by decide +kernel

private def box27923_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_10_gram15_run0 0 0 1 7 (-80120019245633) true).map Grid.toRows)
private def box27923_10_gram15_right : Option (Grid 12) := box27923_10_gram15_rightRows.map Grid.ofRows
private theorem box27923_10_gram15_right_eq : splitChild? row27923Orientation.signs box27923_10_gram15_run0 0 0 1 7 (-80120019245633) true = box27923_10_gram15_right := by decide +kernel

private def box27923_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_10_gram15_left.bind (run row27923Orientation.signs 32 0xa2b6a295a574a7939273b253ba43a35292a1a281527121303210b398a2b6a395a574a174b97392738273b253ba43a891a791a391527121303210a897b475a174b783a7912130b398a194a784a1848193b97395739173b753947184715471537143713271))).map Grid.toRows)
private def box27923_10_gram16_run0 : Option (Grid 12) := box27923_10_gram16_run0Rows.map Grid.ofRows
private theorem box27923_10_gram16_run0_eq : (box27923_10_gram15_left.bind (run row27923Orientation.signs 32 0xa2b6a295a574a7939273b253ba43a35292a1a281527121303210b398a2b6a395a574a174b97392738273b253ba43a891a791a391527121303210a897b475a174b783a7912130b398a194a784a1848193b97395739173b753947184715471537143713271)) = box27923_10_gram16_run0 := by decide +kernel

private def box27923_10_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_10_gram16_run0.bind (run row27923Orientation.signs 18 0xa2b6a295a574a7939273b253ba43a35292a1a281527121303210b398a2b6a395a574a174))).map Grid.toRows)
private def box27923_10_gram16_run32 : Option (Grid 12) := box27923_10_gram16_run32Rows.map Grid.ofRows
private theorem box27923_10_gram16_run32_eq : (box27923_10_gram16_run0.bind (run row27923Orientation.signs 18 0xa2b6a295a574a7939273b253ba43a35292a1a281527121303210b398a2b6a395a574a174)) = box27923_10_gram16_run32 := by decide +kernel

private theorem box27923_10_gram16_run : box27923_10_gram15_left.bind (run row27923Orientation.signs 50 0xa2b6a295a574a7939273b253ba43a35292a1a281527121303210b398a2b6a395a574a174b97392738273b253ba43a891a791a391527121303210a897b475a174b783a7912130b398a194a784a1848193b97395739173b753947184715471537143713271) = box27923_10_gram16_run32 :=
  run_from_eq row27923Orientation.signs 32 18 0xa2b6a295a574a7939273b253ba43a35292a1a281527121303210b398a2b6a395a574a174b97392738273b253ba43a891a791a391527121303210a897b475a174b783a7912130b398a194a784a1848193b97395739173b753947184715471537143713271 box27923_10_gram16_run0_eq (box27923_10_gram16_run32_eq)

def box27923_10_gram16 : Tree 12 := .close 50 0xa2b6a295a574a7939273b253ba43a35292a1a281527121303210b398a2b6a395a574a174b97392738273b253ba43a891a791a391527121303210a897b475a174b783a7912130b398a194a784a1848193b97395739173b753947184715471537143713271
private theorem box27923_10_gram16_checked : box27923_10_gram16.checkToFrom row27923Orientation.signs (fun _ => false) box27923_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box27923_10_gram16_run (by decide +kernel)

private def box27923_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_10_gram15_right.bind (run row27923Orientation.signs 32 0x21a9a2b692a5a574a174b2739273ba43a352a7912180321095b8b398a395a295b475a784a184a574a174b783b97392738273a791a29195718571847121803270b398a194a784a184b9739573917381738073b7539471847154715371437192717031))).map Grid.toRows)
private def box27923_10_gram17_run0 : Option (Grid 12) := box27923_10_gram17_run0Rows.map Grid.ofRows
private theorem box27923_10_gram17_run0_eq : (box27923_10_gram15_right.bind (run row27923Orientation.signs 32 0x21a9a2b692a5a574a174b2739273ba43a352a7912180321095b8b398a395a295b475a784a184a574a174b783b97392738273a791a29195718571847121803270b398a194a784a184b9739573917381738073b7539471847154715371437192717031)) = box27923_10_gram17_run0 := by decide +kernel

private def box27923_10_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_10_gram17_run0.bind (run row27923Orientation.signs 17 0x21a9a2b692a5a574a174b2739273ba43a352a7912180321095b8b398a395a295b475))).map Grid.toRows)
private def box27923_10_gram17_run32 : Option (Grid 12) := box27923_10_gram17_run32Rows.map Grid.ofRows
private theorem box27923_10_gram17_run32_eq : (box27923_10_gram17_run0.bind (run row27923Orientation.signs 17 0x21a9a2b692a5a574a174b2739273ba43a352a7912180321095b8b398a395a295b475)) = box27923_10_gram17_run32 := by decide +kernel

private theorem box27923_10_gram17_run : box27923_10_gram15_right.bind (run row27923Orientation.signs 49 0x21a9a2b692a5a574a174b2739273ba43a352a7912180321095b8b398a395a295b475a784a184a574a174b783b97392738273a791a29195718571847121803270b398a194a784a184b9739573917381738073b7539471847154715371437192717031) = box27923_10_gram17_run32 :=
  run_from_eq row27923Orientation.signs 32 17 0x21a9a2b692a5a574a174b2739273ba43a352a7912180321095b8b398a395a295b475a784a184a574a174b783b97392738273a791a29195718571847121803270b398a194a784a184b9739573917381738073b7539471847154715371437192717031 box27923_10_gram17_run0_eq (box27923_10_gram17_run32_eq)

def box27923_10_gram17 : Tree 12 := .close 49 0x21a9a2b692a5a574a174b2739273ba43a352a7912180321095b8b398a395a295b475a784a184a574a174b783b97392738273a791a29195718571847121803270b398a194a784a184b9739573917381738073b7539471847154715371437192717031
private theorem box27923_10_gram17_checked : box27923_10_gram17.checkToFrom row27923Orientation.signs (fun _ => false) box27923_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box27923_10_gram17_run (by decide +kernel)

def box27923_10_gram15 : Tree 12 := .split 22 0xb398827343503210b97321303210b398b783b9739173502121303210b3989783b97381732173b75353713271 1 7 (-80120019245633) box27923_10_gram16 box27923_10_gram17
private theorem box27923_10_gram15_checked : box27923_10_gram15.checkToFrom row27923Orientation.signs (fun _ => false) box27923_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box27923_10_gram15_run box27923_10_gram15_left_eq box27923_10_gram15_right_eq box27923_10_gram16_checked box27923_10_gram17_checked

def box27923_10_gram13 : Tree 12 := .split 6 0x854195b3b973b75354715371 3 7 (84614898436102) box27923_10_gram14 box27923_10_gram15
private theorem box27923_10_gram13_checked : box27923_10_gram13.checkToFrom row27923Orientation.signs (fun _ => false) box27923_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box27923_10_gram13_run box27923_10_gram13_left_eq box27923_10_gram13_right_eq box27923_10_gram14_checked box27923_10_gram15_checked

def box27923_10_gram9 : Tree 12 := .split 1 0x9783 1 7 (-91262879321909) box27923_10_gram10 box27923_10_gram13
private theorem box27923_10_gram9_checked : box27923_10_gram9.checkToFrom row27923Orientation.signs (fun _ => false) box27923_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box27923_10_gram9_run box27923_10_gram9_left_eq box27923_10_gram9_right_eq box27923_10_gram10_checked box27923_10_gram13_checked

private def box27923_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_10_gram8_right.bind (run row27923Orientation.signs 13 0x9572532150212130321092838273213032102130321021733271))).map Grid.toRows)
private def box27923_10_gram18_run0 : Option (Grid 12) := box27923_10_gram18_run0Rows.map Grid.ofRows
private theorem box27923_10_gram18_run0_eq : (box27923_10_gram8_right.bind (run row27923Orientation.signs 13 0x9572532150212130321092838273213032102130321021733271)) = box27923_10_gram18_run0 := by decide +kernel

private theorem box27923_10_gram18_run : box27923_10_gram8_right.bind (run row27923Orientation.signs 13 0x9572532150212130321092838273213032102130321021733271) = box27923_10_gram18_run0 :=
  box27923_10_gram18_run0_eq

private def box27923_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_10_gram18_run0 0 0 1 7 (-91262879321909) false).map Grid.toRows)
private def box27923_10_gram18_left : Option (Grid 12) := box27923_10_gram18_leftRows.map Grid.ofRows
private theorem box27923_10_gram18_left_eq : splitChild? row27923Orientation.signs box27923_10_gram18_run0 0 0 1 7 (-91262879321909) false = box27923_10_gram18_left := by decide +kernel

private def box27923_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_10_gram18_run0 0 0 1 7 (-91262879321909) true).map Grid.toRows)
private def box27923_10_gram18_right : Option (Grid 12) := box27923_10_gram18_rightRows.map Grid.ofRows
private theorem box27923_10_gram18_right_eq : splitChild? row27923Orientation.signs box27923_10_gram18_run0 0 0 1 7 (-91262879321909) true = box27923_10_gram18_right := by decide +kernel

private def box27923_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_10_gram18_left.bind (run row27923Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27923_10_gram19_run0 : Option (Grid 12) := box27923_10_gram19_run0Rows.map Grid.ofRows
private theorem box27923_10_gram19_run0_eq : (box27923_10_gram18_left.bind (run row27923Orientation.signs 3 0x321021733271)) = box27923_10_gram19_run0 := by decide +kernel

private theorem box27923_10_gram19_run : box27923_10_gram18_left.bind (run row27923Orientation.signs 3 0x321021733271) = box27923_10_gram19_run0 :=
  box27923_10_gram19_run0_eq

def box27923_10_gram19 : Tree 12 := .close 3 0x321021733271
private theorem box27923_10_gram19_checked : box27923_10_gram19.checkToFrom row27923Orientation.signs (fun _ => false) box27923_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box27923_10_gram19_run (by decide +kernel)

private def box27923_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_10_gram18_right.bind (run row27923Orientation.signs 1 0x4350))).map Grid.toRows)
private def box27923_10_gram20_run0 : Option (Grid 12) := box27923_10_gram20_run0Rows.map Grid.ofRows
private theorem box27923_10_gram20_run0_eq : (box27923_10_gram18_right.bind (run row27923Orientation.signs 1 0x4350)) = box27923_10_gram20_run0 := by decide +kernel

private theorem box27923_10_gram20_run : box27923_10_gram18_right.bind (run row27923Orientation.signs 1 0x4350) = box27923_10_gram20_run0 :=
  box27923_10_gram20_run0_eq

private def box27923_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_10_gram20_run0 0 0 3 7 (107021585650406) false).map Grid.toRows)
private def box27923_10_gram20_left : Option (Grid 12) := box27923_10_gram20_leftRows.map Grid.ofRows
private theorem box27923_10_gram20_left_eq : splitChild? row27923Orientation.signs box27923_10_gram20_run0 0 0 3 7 (107021585650406) false = box27923_10_gram20_left := by decide +kernel

private def box27923_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_10_gram20_run0 0 0 3 7 (107021585650406) true).map Grid.toRows)
private def box27923_10_gram20_right : Option (Grid 12) := box27923_10_gram20_rightRows.map Grid.ofRows
private theorem box27923_10_gram20_right_eq : splitChild? row27923Orientation.signs box27923_10_gram20_run0 0 0 3 7 (107021585650406) true = box27923_10_gram20_right := by decide +kernel

private def box27923_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_10_gram20_left.bind (run row27923Orientation.signs 2 0x92739783))).map Grid.toRows)
private def box27923_10_gram21_run0 : Option (Grid 12) := box27923_10_gram21_run0Rows.map Grid.ofRows
private theorem box27923_10_gram21_run0_eq : (box27923_10_gram20_left.bind (run row27923Orientation.signs 2 0x92739783)) = box27923_10_gram21_run0 := by decide +kernel

private theorem box27923_10_gram21_run : box27923_10_gram20_left.bind (run row27923Orientation.signs 2 0x92739783) = box27923_10_gram21_run0 :=
  box27923_10_gram21_run0_eq

private def box27923_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_10_gram21_run0 0 0 1 7 (-80120019245633) false).map Grid.toRows)
private def box27923_10_gram21_left : Option (Grid 12) := box27923_10_gram21_leftRows.map Grid.ofRows
private theorem box27923_10_gram21_left_eq : splitChild? row27923Orientation.signs box27923_10_gram21_run0 0 0 1 7 (-80120019245633) false = box27923_10_gram21_left := by decide +kernel

private def box27923_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_10_gram21_run0 0 0 1 7 (-80120019245633) true).map Grid.toRows)
private def box27923_10_gram21_right : Option (Grid 12) := box27923_10_gram21_rightRows.map Grid.ofRows
private theorem box27923_10_gram21_right_eq : splitChild? row27923Orientation.signs box27923_10_gram21_run0 0 0 1 7 (-80120019245633) true = box27923_10_gram21_right := by decide +kernel

private def box27923_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_10_gram21_left.bind (run row27923Orientation.signs 32 0x96a464b3965263529470321064a9b3986395b4759475926565b3965263527032b7815271405153219470965021303210b17565b3b973957392739073b75365b252715321213063203210b283b25363526052703250325471537143718271527132717031))).map Grid.toRows)
private def box27923_10_gram22_run0 : Option (Grid 12) := box27923_10_gram22_run0Rows.map Grid.ofRows
private theorem box27923_10_gram22_run0_eq : (box27923_10_gram21_left.bind (run row27923Orientation.signs 32 0x96a464b3965263529470321064a9b3986395b4759475926565b3965263527032b7815271405153219470965021303210b17565b3b973957392739073b75365b252715321213063203210b283b25363526052703250325471537143718271527132717031)) = box27923_10_gram22_run0 := by decide +kernel

private def box27923_10_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_10_gram22_run0.bind (run row27923Orientation.signs 18 0x96a464b3965263529470321064a9b3986395b4759475926565b3965263527032b7815271))).map Grid.toRows)
private def box27923_10_gram22_run32 : Option (Grid 12) := box27923_10_gram22_run32Rows.map Grid.ofRows
private theorem box27923_10_gram22_run32_eq : (box27923_10_gram22_run0.bind (run row27923Orientation.signs 18 0x96a464b3965263529470321064a9b3986395b4759475926565b3965263527032b7815271)) = box27923_10_gram22_run32 := by decide +kernel

private theorem box27923_10_gram22_run : box27923_10_gram21_left.bind (run row27923Orientation.signs 50 0x96a464b3965263529470321064a9b3986395b4759475926565b3965263527032b7815271405153219470965021303210b17565b3b973957392739073b75365b252715321213063203210b283b25363526052703250325471537143718271527132717031) = box27923_10_gram22_run32 :=
  run_from_eq row27923Orientation.signs 32 18 0x96a464b3965263529470321064a9b3986395b4759475926565b3965263527032b7815271405153219470965021303210b17565b3b973957392739073b75365b252715321213063203210b283b25363526052703250325471537143718271527132717031 box27923_10_gram22_run0_eq (box27923_10_gram22_run32_eq)

def box27923_10_gram22 : Tree 12 := .close 50 0x96a464b3965263529470321064a9b3986395b4759475926565b3965263527032b7815271405153219470965021303210b17565b3b973957392739073b75365b252715321213063203210b283b25363526052703250325471537143718271527132717031
private theorem box27923_10_gram22_checked : box27923_10_gram22.checkToFrom row27923Orientation.signs (fun _ => false) box27923_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box27923_10_gram22_run (by decide +kernel)

private def box27923_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_10_gram21_right.bind (run row27923Orientation.signs 32 0x21a9a2b692a5a574a174ba43a543a352a791a395a295b475a574a174b753b253a791a291b398a194a784a184b97394718471b39894758193b97395739173b7535471537143715271))).map Grid.toRows)
private def box27923_10_gram23_run0 : Option (Grid 12) := box27923_10_gram23_run0Rows.map Grid.ofRows
private theorem box27923_10_gram23_run0_eq : (box27923_10_gram21_right.bind (run row27923Orientation.signs 32 0x21a9a2b692a5a574a174ba43a543a352a791a395a295b475a574a174b753b253a791a291b398a194a784a184b97394718471b39894758193b97395739173b7535471537143715271)) = box27923_10_gram23_run0 := by decide +kernel

private def box27923_10_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_10_gram23_run0.bind (run row27923Orientation.signs 4 0x21a9a2b692a5a574))).map Grid.toRows)
private def box27923_10_gram23_run32 : Option (Grid 12) := box27923_10_gram23_run32Rows.map Grid.ofRows
private theorem box27923_10_gram23_run32_eq : (box27923_10_gram23_run0.bind (run row27923Orientation.signs 4 0x21a9a2b692a5a574)) = box27923_10_gram23_run32 := by decide +kernel

private theorem box27923_10_gram23_run : box27923_10_gram21_right.bind (run row27923Orientation.signs 36 0x21a9a2b692a5a574a174ba43a543a352a791a395a295b475a574a174b753b253a791a291b398a194a784a184b97394718471b39894758193b97395739173b7535471537143715271) = box27923_10_gram23_run32 :=
  run_from_eq row27923Orientation.signs 32 4 0x21a9a2b692a5a574a174ba43a543a352a791a395a295b475a574a174b753b253a791a291b398a194a784a184b97394718471b39894758193b97395739173b7535471537143715271 box27923_10_gram23_run0_eq (box27923_10_gram23_run32_eq)

def box27923_10_gram23 : Tree 12 := .close 36 0x21a9a2b692a5a574a174ba43a543a352a791a395a295b475a574a174b753b253a791a291b398a194a784a184b97394718471b39894758193b97395739173b7535471537143715271
private theorem box27923_10_gram23_checked : box27923_10_gram23.checkToFrom row27923Orientation.signs (fun _ => false) box27923_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box27923_10_gram23_run (by decide +kernel)

def box27923_10_gram21 : Tree 12 := .split 2 0x92739783 1 7 (-80120019245633) box27923_10_gram22 box27923_10_gram23
private theorem box27923_10_gram21_checked : box27923_10_gram21.checkToFrom row27923Orientation.signs (fun _ => false) box27923_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box27923_10_gram21_run box27923_10_gram21_left_eq box27923_10_gram21_right_eq box27923_10_gram22_checked box27923_10_gram23_checked

private def box27923_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_10_gram20_right.bind (run row27923Orientation.signs 32 0x635465b3546364536352437152715321435064a994a66395947596a465b364b35273965263527132547143715271321064a9b475947565b3928395738273965263527132547152715321948021303210639565b3928395738273527390738073b7539652713270324081527153219650213063203210609565b39283957365739273527390738073813270325271532150212130632032106052527121309783827350436352437132717031))).map Grid.toRows)
private def box27923_10_gram24_run0 : Option (Grid 12) := box27923_10_gram24_run0Rows.map Grid.ofRows
private theorem box27923_10_gram24_run0_eq : (box27923_10_gram20_right.bind (run row27923Orientation.signs 32 0x635465b3546364536352437152715321435064a994a66395947596a465b364b35273965263527132547143715271321064a9b475947565b3928395738273965263527132547152715321948021303210639565b3928395738273527390738073b7539652713270324081527153219650213063203210609565b39283957365739273527390738073813270325271532150212130632032106052527121309783827350436352437132717031)) = box27923_10_gram24_run0 := by decide +kernel

private def box27923_10_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_10_gram24_run0.bind (run row27923Orientation.signs 32 0x635465b3546364536352437152715321435064a994a66395947596a465b364b35273965263527132547143715271321064a9b475947565b3928395738273965263527132547152715321948021303210639565b3928395738273527390738073b75396527132703240815271))).map Grid.toRows)
private def box27923_10_gram24_run32 : Option (Grid 12) := box27923_10_gram24_run32Rows.map Grid.ofRows
private theorem box27923_10_gram24_run32_eq : (box27923_10_gram24_run0.bind (run row27923Orientation.signs 32 0x635465b3546364536352437152715321435064a994a66395947596a465b364b35273965263527132547143715271321064a9b475947565b3928395738273965263527132547152715321948021303210639565b3928395738273527390738073b75396527132703240815271)) = box27923_10_gram24_run32 := by decide +kernel

private def box27923_10_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_10_gram24_run32.bind (run row27923Orientation.signs 22 0x635465b3546364536352437152715321435064a994a66395947596a465b364b3527396526352713254714371))).map Grid.toRows)
private def box27923_10_gram24_run64 : Option (Grid 12) := box27923_10_gram24_run64Rows.map Grid.ofRows
private theorem box27923_10_gram24_run64_eq : (box27923_10_gram24_run32.bind (run row27923Orientation.signs 22 0x635465b3546364536352437152715321435064a994a66395947596a465b364b3527396526352713254714371)) = box27923_10_gram24_run64 := by decide +kernel

private theorem box27923_10_gram24_run : box27923_10_gram20_right.bind (run row27923Orientation.signs 86 0x635465b3546364536352437152715321435064a994a66395947596a465b364b35273965263527132547143715271321064a9b475947565b3928395738273965263527132547152715321948021303210639565b3928395738273527390738073b7539652713270324081527153219650213063203210609565b39283957365739273527390738073813270325271532150212130632032106052527121309783827350436352437132717031) = box27923_10_gram24_run64 :=
  run_from_eq row27923Orientation.signs 32 54 0x635465b3546364536352437152715321435064a994a66395947596a465b364b35273965263527132547143715271321064a9b475947565b3928395738273965263527132547152715321948021303210639565b3928395738273527390738073b7539652713270324081527153219650213063203210609565b39283957365739273527390738073813270325271532150212130632032106052527121309783827350436352437132717031 box27923_10_gram24_run0_eq (run_from_eq row27923Orientation.signs 32 22 0x635465b3546364536352437152715321435064a994a66395947596a465b364b35273965263527132547143715271321064a9b475947565b3928395738273965263527132547152715321948021303210639565b3928395738273527390738073b75396527132703240815271 box27923_10_gram24_run32_eq (box27923_10_gram24_run64_eq))

def box27923_10_gram24 : Tree 12 := .close 86 0x635465b3546364536352437152715321435064a994a66395947596a465b364b35273965263527132547143715271321064a9b475947565b3928395738273965263527132547152715321948021303210639565b3928395738273527390738073b7539652713270324081527153219650213063203210609565b39283957365739273527390738073813270325271532150212130632032106052527121309783827350436352437132717031
private theorem box27923_10_gram24_checked : box27923_10_gram24.checkToFrom row27923Orientation.signs (fun _ => false) box27923_10_gram20_right = true :=
  Tree.checkToFrom_close_eq box27923_10_gram24_run (by decide +kernel)

def box27923_10_gram20 : Tree 12 := .split 1 0x4350 3 7 (107021585650406) box27923_10_gram21 box27923_10_gram24
private theorem box27923_10_gram20_checked : box27923_10_gram20.checkToFrom row27923Orientation.signs (fun _ => false) box27923_10_gram18_right = true :=
  Tree.checkToFrom_split_eq box27923_10_gram20_run box27923_10_gram20_left_eq box27923_10_gram20_right_eq box27923_10_gram21_checked box27923_10_gram24_checked

def box27923_10_gram18 : Tree 12 := .split 13 0x9572532150212130321092838273213032102130321021733271 1 7 (-91262879321909) box27923_10_gram19 box27923_10_gram20
private theorem box27923_10_gram18_checked : box27923_10_gram18.checkToFrom row27923Orientation.signs (fun _ => false) box27923_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box27923_10_gram18_run box27923_10_gram18_left_eq box27923_10_gram18_right_eq box27923_10_gram19_checked box27923_10_gram20_checked

def box27923_10_gram8 : Tree 12 := .split 6 0x928382733210213082713271 3 7 (95818242043254) box27923_10_gram9 box27923_10_gram18
private theorem box27923_10_gram8_checked : box27923_10_gram8.checkToFrom row27923Orientation.signs (fun _ => false) box27923_10_gram7_left = true :=
  Tree.checkToFrom_split_eq box27923_10_gram8_run box27923_10_gram8_left_eq box27923_10_gram8_right_eq box27923_10_gram9_checked box27923_10_gram18_checked

private def box27923_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_10_gram7_right.bind (run row27923Orientation.signs 4 0x5174547171545471))).map Grid.toRows)
private def box27923_10_gram25_run0 : Option (Grid 12) := box27923_10_gram25_run0Rows.map Grid.ofRows
private theorem box27923_10_gram25_run0_eq : (box27923_10_gram7_right.bind (run row27923Orientation.signs 4 0x5174547171545471)) = box27923_10_gram25_run0 := by decide +kernel

private theorem box27923_10_gram25_run : box27923_10_gram7_right.bind (run row27923Orientation.signs 4 0x5174547171545471) = box27923_10_gram25_run0 :=
  box27923_10_gram25_run0_eq

def box27923_10_gram25 : Tree 12 := .close 4 0x5174547171545471
private theorem box27923_10_gram25_checked : box27923_10_gram25.checkToFrom row27923Orientation.signs (fun _ => false) box27923_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box27923_10_gram25_run (by decide +kernel)

def box27923_10_gram7 : Tree 12 := .split 0 0x0 1 7 (-68977159169356) box27923_10_gram8 box27923_10_gram25
private theorem box27923_10_gram7_checked : box27923_10_gram7.checkToFrom row27923Orientation.signs (fun _ => false) box27923_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box27923_10_gram7_run box27923_10_gram7_left_eq box27923_10_gram7_right_eq box27923_10_gram8_checked box27923_10_gram25_checked

def box27923_10_gram3 : Tree 12 := .split 0 0x0 3 7 (73411554828950) box27923_10_gram4 box27923_10_gram7
private theorem box27923_10_gram3_checked : box27923_10_gram3.checkToFrom row27923Orientation.signs (fun _ => false) box27923_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box27923_10_gram3_run box27923_10_gram3_left_eq box27923_10_gram3_right_eq box27923_10_gram4_checked box27923_10_gram7_checked

def box27923_10_gram1 : Tree 12 := .split 0 0x0 1 7 (-113548599474462) box27923_10_gram2 box27923_10_gram3
private theorem box27923_10_gram1_checked : box27923_10_gram1.checkToFrom row27923Orientation.signs (fun _ => false) box27923_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27923_10_gram1_run box27923_10_gram1_left_eq box27923_10_gram1_right_eq box27923_10_gram2_checked box27923_10_gram3_checked

private def box27923_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_10_gram0_right.bind (run row27923Orientation.signs 3 0x321021303275))).map Grid.toRows)
private def box27923_10_gram26_run0 : Option (Grid 12) := box27923_10_gram26_run0Rows.map Grid.ofRows
private theorem box27923_10_gram26_run0_eq : (box27923_10_gram0_right.bind (run row27923Orientation.signs 3 0x321021303275)) = box27923_10_gram26_run0 := by decide +kernel

private theorem box27923_10_gram26_run : box27923_10_gram0_right.bind (run row27923Orientation.signs 3 0x321021303275) = box27923_10_gram26_run0 :=
  box27923_10_gram26_run0_eq

private def box27923_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_10_gram26_run0 0 0 1 7 (-70131091711655) false).map Grid.toRows)
private def box27923_10_gram26_left : Option (Grid 12) := box27923_10_gram26_leftRows.map Grid.ofRows
private theorem box27923_10_gram26_left_eq : splitChild? row27923Orientation.signs box27923_10_gram26_run0 0 0 1 7 (-70131091711655) false = box27923_10_gram26_left := by decide +kernel

private def box27923_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_10_gram26_run0 0 0 1 7 (-70131091711655) true).map Grid.toRows)
private def box27923_10_gram26_right : Option (Grid 12) := box27923_10_gram26_rightRows.map Grid.ofRows
private theorem box27923_10_gram26_right_eq : splitChild? row27923Orientation.signs box27923_10_gram26_run0 0 0 1 7 (-70131091711655) true = box27923_10_gram26_right := by decide +kernel

private def box27923_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_10_gram26_left.bind (run row27923Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27923_10_gram27_run0 : Option (Grid 12) := box27923_10_gram27_run0Rows.map Grid.ofRows
private theorem box27923_10_gram27_run0_eq : (box27923_10_gram26_left.bind (run row27923Orientation.signs 2 0x31203271)) = box27923_10_gram27_run0 := by decide +kernel

private theorem box27923_10_gram27_run : box27923_10_gram26_left.bind (run row27923Orientation.signs 2 0x31203271) = box27923_10_gram27_run0 :=
  box27923_10_gram27_run0_eq

def box27923_10_gram27 : Tree 12 := .close 2 0x31203271
private theorem box27923_10_gram27_checked : box27923_10_gram27.checkToFrom row27923Orientation.signs (fun _ => false) box27923_10_gram26_left = true :=
  Tree.checkToFrom_close_eq box27923_10_gram27_run (by decide +kernel)

private def box27923_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_10_gram26_right.bind (run row27923Orientation.signs 13 0x3210327121303210715454713271213071545471327171545471))).map Grid.toRows)
private def box27923_10_gram28_run0 : Option (Grid 12) := box27923_10_gram28_run0Rows.map Grid.ofRows
private theorem box27923_10_gram28_run0_eq : (box27923_10_gram26_right.bind (run row27923Orientation.signs 13 0x3210327121303210715454713271213071545471327171545471)) = box27923_10_gram28_run0 := by decide +kernel

private theorem box27923_10_gram28_run : box27923_10_gram26_right.bind (run row27923Orientation.signs 13 0x3210327121303210715454713271213071545471327171545471) = box27923_10_gram28_run0 :=
  box27923_10_gram28_run0_eq

def box27923_10_gram28 : Tree 12 := .close 13 0x3210327121303210715454713271213071545471327171545471
private theorem box27923_10_gram28_checked : box27923_10_gram28.checkToFrom row27923Orientation.signs (fun _ => false) box27923_10_gram26_right = true :=
  Tree.checkToFrom_close_eq box27923_10_gram28_run (by decide +kernel)

def box27923_10_gram26 : Tree 12 := .split 3 0x321021303275 1 7 (-70131091711655) box27923_10_gram27 box27923_10_gram28
private theorem box27923_10_gram26_checked : box27923_10_gram26.checkToFrom row27923Orientation.signs (fun _ => false) box27923_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27923_10_gram26_run box27923_10_gram26_left_eq box27923_10_gram26_right_eq box27923_10_gram27_checked box27923_10_gram28_checked

def box27923_10_gram0 : Tree 12 := .split 3 0xa184b1527190 3 7 (118224929257558) box27923_10_gram1 box27923_10_gram26
private theorem box27923_10_gram0_checked : box27923_10_gram0.checkToFrom row27923Orientation.signs (fun _ => false) box27923_10_start = true :=
  Tree.checkToFrom_split_eq box27923_10_gram0_run box27923_10_gram0_left_eq box27923_10_gram0_right_eq box27923_10_gram1_checked box27923_10_gram26_checked

def box27923_10 : CoherenceTree 12 := .box box27923_10_gram0

theorem box27923_10_checked : box27923_10.withAngles row27923Pattern row27923Orientation.signs row27923Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27923Pattern) (s := row27923Orientation.signs) (cuts := row27923Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27923_10_gram0)
    box27923_10_start_eq box27923_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
