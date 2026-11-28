module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22827Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22827Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22827 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22827_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22827Pattern row22827Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box22827_10_start : Option (Grid 12) := box22827_10_startRows.map Grid.ofRows
private theorem box22827_10_start_eq : (some (angleStart row22827Pattern row22827Cuts (208221114021707, 208590549928640))) = box22827_10_start := by decide +kernel

private def box22827_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_10_start.bind (run row22827Orientation.signs 21 0x215321303210215321303210215321303210b37564902130321064b9b3a9b1752153a382738273513280))).map Grid.toRows)
private def box22827_10_gram0_run0 : Option (Grid 12) := box22827_10_gram0_run0Rows.map Grid.ofRows
private theorem box22827_10_gram0_run0_eq : (box22827_10_start.bind (run row22827Orientation.signs 21 0x215321303210215321303210215321303210b37564902130321064b9b3a9b1752153a382738273513280)) = box22827_10_gram0_run0 := by decide +kernel

private theorem box22827_10_gram0_run : box22827_10_start.bind (run row22827Orientation.signs 21 0x215321303210215321303210215321303210b37564902130321064b9b3a9b1752153a382738273513280) = box22827_10_gram0_run0 :=
  box22827_10_gram0_run0_eq

private def box22827_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_10_gram0_run0 0 0 6 10 (97030251432368) false).map Grid.toRows)
private def box22827_10_gram0_left : Option (Grid 12) := box22827_10_gram0_leftRows.map Grid.ofRows
private theorem box22827_10_gram0_left_eq : splitChild? row22827Orientation.signs box22827_10_gram0_run0 0 0 6 10 (97030251432368) false = box22827_10_gram0_left := by decide +kernel

private def box22827_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_10_gram0_run0 0 0 6 10 (97030251432368) true).map Grid.toRows)
private def box22827_10_gram0_right : Option (Grid 12) := box22827_10_gram0_rightRows.map Grid.ofRows
private theorem box22827_10_gram0_right_eq : splitChild? row22827Orientation.signs box22827_10_gram0_run0 0 0 6 10 (97030251432368) true = box22827_10_gram0_right := by decide +kernel

private def box22827_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_10_gram0_left.bind (run row22827Orientation.signs 19 0x502132102153213032102153213032102153a182803221303210215321303210215321303210))).map Grid.toRows)
private def box22827_10_gram1_run0 : Option (Grid 12) := box22827_10_gram1_run0Rows.map Grid.ofRows
private theorem box22827_10_gram1_run0_eq : (box22827_10_gram0_left.bind (run row22827Orientation.signs 19 0x502132102153213032102153213032102153a182803221303210215321303210215321303210)) = box22827_10_gram1_run0 := by decide +kernel

private theorem box22827_10_gram1_run : box22827_10_gram0_left.bind (run row22827Orientation.signs 19 0x502132102153213032102153213032102153a182803221303210215321303210215321303210) = box22827_10_gram1_run0 :=
  box22827_10_gram1_run0_eq

private def box22827_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_10_gram1_run0 0 0 6 10 (61809206458413) false).map Grid.toRows)
private def box22827_10_gram1_left : Option (Grid 12) := box22827_10_gram1_leftRows.map Grid.ofRows
private theorem box22827_10_gram1_left_eq : splitChild? row22827Orientation.signs box22827_10_gram1_run0 0 0 6 10 (61809206458413) false = box22827_10_gram1_left := by decide +kernel

private def box22827_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_10_gram1_run0 0 0 6 10 (61809206458413) true).map Grid.toRows)
private def box22827_10_gram1_right : Option (Grid 12) := box22827_10_gram1_rightRows.map Grid.ofRows
private theorem box22827_10_gram1_right_eq : splitChild? row22827Orientation.signs box22827_10_gram1_run0 0 0 6 10 (61809206458413) true = box22827_10_gram1_right := by decide +kernel

private def box22827_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_10_gram1_left.bind (run row22827Orientation.signs 1 0xb8a6))).map Grid.toRows)
private def box22827_10_gram2_run0 : Option (Grid 12) := box22827_10_gram2_run0Rows.map Grid.ofRows
private theorem box22827_10_gram2_run0_eq : (box22827_10_gram1_left.bind (run row22827Orientation.signs 1 0xb8a6)) = box22827_10_gram2_run0 := by decide +kernel

private theorem box22827_10_gram2_run : box22827_10_gram1_left.bind (run row22827Orientation.signs 1 0xb8a6) = box22827_10_gram2_run0 :=
  box22827_10_gram2_run0_eq

def box22827_10_gram2 : Tree 12 := .close 1 0xb8a6
private theorem box22827_10_gram2_checked : box22827_10_gram2.checkToFrom row22827Orientation.signs (fun _ => false) box22827_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box22827_10_gram2_run (by decide +kernel)

private theorem box22827_10_gram3_run : box22827_10_gram1_right.bind (run row22827Orientation.signs 0 0x0) = box22827_10_gram1_right :=
  run_from_zero row22827Orientation.signs 0 box22827_10_gram1_right

private def box22827_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_10_gram1_right 0 0 4 6 (-58490744951568) false).map Grid.toRows)
private def box22827_10_gram3_left : Option (Grid 12) := box22827_10_gram3_leftRows.map Grid.ofRows
private theorem box22827_10_gram3_left_eq : splitChild? row22827Orientation.signs box22827_10_gram1_right 0 0 4 6 (-58490744951568) false = box22827_10_gram3_left := by decide +kernel

private def box22827_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_10_gram1_right 0 0 4 6 (-58490744951568) true).map Grid.toRows)
private def box22827_10_gram3_right : Option (Grid 12) := box22827_10_gram3_rightRows.map Grid.ofRows
private theorem box22827_10_gram3_right_eq : splitChild? row22827Orientation.signs box22827_10_gram1_right 0 0 4 6 (-58490744951568) true = box22827_10_gram3_right := by decide +kernel

private def box22827_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_10_gram3_left.bind (run row22827Orientation.signs 1 0x6184))).map Grid.toRows)
private def box22827_10_gram4_run0 : Option (Grid 12) := box22827_10_gram4_run0Rows.map Grid.ofRows
private theorem box22827_10_gram4_run0_eq : (box22827_10_gram3_left.bind (run row22827Orientation.signs 1 0x6184)) = box22827_10_gram4_run0 := by decide +kernel

private theorem box22827_10_gram4_run : box22827_10_gram3_left.bind (run row22827Orientation.signs 1 0x6184) = box22827_10_gram4_run0 :=
  box22827_10_gram4_run0_eq

private def box22827_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_10_gram4_run0 0 0 6 10 (79419728945390) false).map Grid.toRows)
private def box22827_10_gram4_left : Option (Grid 12) := box22827_10_gram4_leftRows.map Grid.ofRows
private theorem box22827_10_gram4_left_eq : splitChild? row22827Orientation.signs box22827_10_gram4_run0 0 0 6 10 (79419728945390) false = box22827_10_gram4_left := by decide +kernel

private def box22827_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_10_gram4_run0 0 0 6 10 (79419728945390) true).map Grid.toRows)
private def box22827_10_gram4_right : Option (Grid 12) := box22827_10_gram4_rightRows.map Grid.ofRows
private theorem box22827_10_gram4_right_eq : splitChild? row22827Orientation.signs box22827_10_gram4_run0 0 0 6 10 (79419728945390) true = box22827_10_gram4_right := by decide +kernel

private def box22827_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_10_gram4_left.bind (run row22827Orientation.signs 6 0x85b6619498ba65b7b8a676a4))).map Grid.toRows)
private def box22827_10_gram5_run0 : Option (Grid 12) := box22827_10_gram5_run0Rows.map Grid.ofRows
private theorem box22827_10_gram5_run0_eq : (box22827_10_gram4_left.bind (run row22827Orientation.signs 6 0x85b6619498ba65b7b8a676a4)) = box22827_10_gram5_run0 := by decide +kernel

private theorem box22827_10_gram5_run : box22827_10_gram4_left.bind (run row22827Orientation.signs 6 0x85b6619498ba65b7b8a676a4) = box22827_10_gram5_run0 :=
  box22827_10_gram5_run0_eq

private def box22827_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_10_gram5_run0 0 0 4 6 (-74442036685123) false).map Grid.toRows)
private def box22827_10_gram5_left : Option (Grid 12) := box22827_10_gram5_leftRows.map Grid.ofRows
private theorem box22827_10_gram5_left_eq : splitChild? row22827Orientation.signs box22827_10_gram5_run0 0 0 4 6 (-74442036685123) false = box22827_10_gram5_left := by decide +kernel

private def box22827_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_10_gram5_run0 0 0 4 6 (-74442036685123) true).map Grid.toRows)
private def box22827_10_gram5_right : Option (Grid 12) := box22827_10_gram5_rightRows.map Grid.ofRows
private theorem box22827_10_gram5_right_eq : splitChild? row22827Orientation.signs box22827_10_gram5_run0 0 0 4 6 (-74442036685123) true = box22827_10_gram5_right := by decide +kernel

private def box22827_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_10_gram5_left.bind (run row22827Orientation.signs 11 0x7640762040966094706470626490409676a460949064))).map Grid.toRows)
private def box22827_10_gram6_run0 : Option (Grid 12) := box22827_10_gram6_run0Rows.map Grid.ofRows
private theorem box22827_10_gram6_run0_eq : (box22827_10_gram5_left.bind (run row22827Orientation.signs 11 0x7640762040966094706470626490409676a460949064)) = box22827_10_gram6_run0 := by decide +kernel

private theorem box22827_10_gram6_run : box22827_10_gram5_left.bind (run row22827Orientation.signs 11 0x7640762040966094706470626490409676a460949064) = box22827_10_gram6_run0 :=
  box22827_10_gram6_run0_eq

def box22827_10_gram6 : Tree 12 := .close 11 0x7640762040966094706470626490409676a460949064
private theorem box22827_10_gram6_checked : box22827_10_gram6.checkToFrom row22827Orientation.signs (fun _ => false) box22827_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box22827_10_gram6_run (by decide +kernel)

private def box22827_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_10_gram5_right.bind (run row22827Orientation.signs 32 0x87b585939562756265b895b7658485327532548195418510321073b9b3a8a3862185b3759164819380529130851073b963b9b3a885b7b9869186619461849864976487649264819384ba98a6b4a6b48676a491a4a964a1649064))).map Grid.toRows)
private def box22827_10_gram7_run0 : Option (Grid 12) := box22827_10_gram7_run0Rows.map Grid.ofRows
private theorem box22827_10_gram7_run0_eq : (box22827_10_gram5_right.bind (run row22827Orientation.signs 32 0x87b585939562756265b895b7658485327532548195418510321073b9b3a8a3862185b3759164819380529130851073b963b9b3a885b7b9869186619461849864976487649264819384ba98a6b4a6b48676a491a4a964a1649064)) = box22827_10_gram7_run0 := by decide +kernel

private def box22827_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_10_gram7_run0.bind (run row22827Orientation.signs 13 0x87b585939562756265b895b76584853275325481954185103210))).map Grid.toRows)
private def box22827_10_gram7_run32 : Option (Grid 12) := box22827_10_gram7_run32Rows.map Grid.ofRows
private theorem box22827_10_gram7_run32_eq : (box22827_10_gram7_run0.bind (run row22827Orientation.signs 13 0x87b585939562756265b895b76584853275325481954185103210)) = box22827_10_gram7_run32 := by decide +kernel

private theorem box22827_10_gram7_run : box22827_10_gram5_right.bind (run row22827Orientation.signs 45 0x87b585939562756265b895b7658485327532548195418510321073b9b3a8a3862185b3759164819380529130851073b963b9b3a885b7b9869186619461849864976487649264819384ba98a6b4a6b48676a491a4a964a1649064) = box22827_10_gram7_run32 :=
  run_from_eq row22827Orientation.signs 32 13 0x87b585939562756265b895b7658485327532548195418510321073b9b3a8a3862185b3759164819380529130851073b963b9b3a885b7b9869186619461849864976487649264819384ba98a6b4a6b48676a491a4a964a1649064 box22827_10_gram7_run0_eq (box22827_10_gram7_run32_eq)

def box22827_10_gram7 : Tree 12 := .close 45 0x87b585939562756265b895b7658485327532548195418510321073b9b3a8a3862185b3759164819380529130851073b963b9b3a885b7b9869186619461849864976487649264819384ba98a6b4a6b48676a491a4a964a1649064
private theorem box22827_10_gram7_checked : box22827_10_gram7.checkToFrom row22827Orientation.signs (fun _ => false) box22827_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box22827_10_gram7_run (by decide +kernel)

def box22827_10_gram5 : Tree 12 := .split 6 0x85b6619498ba65b7b8a676a4 4 6 (-74442036685123) box22827_10_gram6 box22827_10_gram7
private theorem box22827_10_gram5_checked : box22827_10_gram5.checkToFrom row22827Orientation.signs (fun _ => false) box22827_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box22827_10_gram5_run box22827_10_gram5_left_eq box22827_10_gram5_right_eq box22827_10_gram6_checked box22827_10_gram7_checked

private def box22827_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_10_gram4_right.bind (run row22827Orientation.signs 28 0x91b742a7b186b3756194a26442a7a26473b991b742a7b375a26473b9b3a842a7a3969764a26498ba63a842a7b9a6b8a692a642a676a4a264))).map Grid.toRows)
private def box22827_10_gram8_run0 : Option (Grid 12) := box22827_10_gram8_run0Rows.map Grid.ofRows
private theorem box22827_10_gram8_run0_eq : (box22827_10_gram4_right.bind (run row22827Orientation.signs 28 0x91b742a7b186b3756194a26442a7a26473b991b742a7b375a26473b9b3a842a7a3969764a26498ba63a842a7b9a6b8a692a642a676a4a264)) = box22827_10_gram8_run0 := by decide +kernel

private theorem box22827_10_gram8_run : box22827_10_gram4_right.bind (run row22827Orientation.signs 28 0x91b742a7b186b3756194a26442a7a26473b991b742a7b375a26473b9b3a842a7a3969764a26498ba63a842a7b9a6b8a692a642a676a4a264) = box22827_10_gram8_run0 :=
  box22827_10_gram8_run0_eq

private def box22827_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_10_gram8_run0 0 0 4 6 (-74442036685123) false).map Grid.toRows)
private def box22827_10_gram8_left : Option (Grid 12) := box22827_10_gram8_leftRows.map Grid.ofRows
private theorem box22827_10_gram8_left_eq : splitChild? row22827Orientation.signs box22827_10_gram8_run0 0 0 4 6 (-74442036685123) false = box22827_10_gram8_left := by decide +kernel

private def box22827_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_10_gram8_run0 0 0 4 6 (-74442036685123) true).map Grid.toRows)
private def box22827_10_gram8_right : Option (Grid 12) := box22827_10_gram8_rightRows.map Grid.ofRows
private theorem box22827_10_gram8_right_eq : splitChild? row22827Orientation.signs box22827_10_gram8_run0 0 0 4 6 (-74442036685123) true = box22827_10_gram8_right := by decide +kernel

private def box22827_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_10_gram8_left.bind (run row22827Orientation.signs 23 0x83baa3b9b3a9a3b8b3a8a3b6b986a386b375a96475326490631073b9b9a698a64096619460946184a96497649064))).map Grid.toRows)
private def box22827_10_gram9_run0 : Option (Grid 12) := box22827_10_gram9_run0Rows.map Grid.ofRows
private theorem box22827_10_gram9_run0_eq : (box22827_10_gram8_left.bind (run row22827Orientation.signs 23 0x83baa3b9b3a9a3b8b3a8a3b6b986a386b375a96475326490631073b9b9a698a64096619460946184a96497649064)) = box22827_10_gram9_run0 := by decide +kernel

private theorem box22827_10_gram9_run : box22827_10_gram8_left.bind (run row22827Orientation.signs 23 0x83baa3b9b3a9a3b8b3a8a3b6b986a386b375a96475326490631073b9b9a698a64096619460946184a96497649064) = box22827_10_gram9_run0 :=
  box22827_10_gram9_run0_eq

def box22827_10_gram9 : Tree 12 := .close 23 0x83baa3b9b3a9a3b8b3a8a3b6b986a386b375a96475326490631073b9b9a698a64096619460946184a96497649064
private theorem box22827_10_gram9_checked : box22827_10_gram9.checkToFrom row22827Orientation.signs (fun _ => false) box22827_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box22827_10_gram9_run (by decide +kernel)

private def box22827_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_10_gram8_right.bind (run row22827Orientation.signs 32 0x85baa5b885b7a58785b687b5b89385937532657153718761a5b973b995b7a5b685b6b986b375619491849764876471646572956295327532657184ba73b9b9a698a6b4a6b48676a46194a96497649264))).map Grid.toRows)
private def box22827_10_gram10_run0 : Option (Grid 12) := box22827_10_gram10_run0Rows.map Grid.ofRows
private theorem box22827_10_gram10_run0_eq : (box22827_10_gram8_right.bind (run row22827Orientation.signs 32 0x85baa5b885b7a58785b687b5b89385937532657153718761a5b973b995b7a5b685b6b986b375619491849764876471646572956295327532657184ba73b9b9a698a6b4a6b48676a46194a96497649264)) = box22827_10_gram10_run0 := by decide +kernel

private def box22827_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_10_gram10_run0.bind (run row22827Orientation.signs 8 0x85baa5b885b7a58785b687b5b8938593))).map Grid.toRows)
private def box22827_10_gram10_run32 : Option (Grid 12) := box22827_10_gram10_run32Rows.map Grid.ofRows
private theorem box22827_10_gram10_run32_eq : (box22827_10_gram10_run0.bind (run row22827Orientation.signs 8 0x85baa5b885b7a58785b687b5b8938593)) = box22827_10_gram10_run32 := by decide +kernel

private theorem box22827_10_gram10_run : box22827_10_gram8_right.bind (run row22827Orientation.signs 40 0x85baa5b885b7a58785b687b5b89385937532657153718761a5b973b995b7a5b685b6b986b375619491849764876471646572956295327532657184ba73b9b9a698a6b4a6b48676a46194a96497649264) = box22827_10_gram10_run32 :=
  run_from_eq row22827Orientation.signs 32 8 0x85baa5b885b7a58785b687b5b89385937532657153718761a5b973b995b7a5b685b6b986b375619491849764876471646572956295327532657184ba73b9b9a698a6b4a6b48676a46194a96497649264 box22827_10_gram10_run0_eq (box22827_10_gram10_run32_eq)

def box22827_10_gram10 : Tree 12 := .close 40 0x85baa5b885b7a58785b687b5b89385937532657153718761a5b973b995b7a5b685b6b986b375619491849764876471646572956295327532657184ba73b9b9a698a6b4a6b48676a46194a96497649264
private theorem box22827_10_gram10_checked : box22827_10_gram10.checkToFrom row22827Orientation.signs (fun _ => false) box22827_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box22827_10_gram10_run (by decide +kernel)

def box22827_10_gram8 : Tree 12 := .split 28 0x91b742a7b186b3756194a26442a7a26473b991b742a7b375a26473b9b3a842a7a3969764a26498ba63a842a7b9a6b8a692a642a676a4a264 4 6 (-74442036685123) box22827_10_gram9 box22827_10_gram10
private theorem box22827_10_gram8_checked : box22827_10_gram8.checkToFrom row22827Orientation.signs (fun _ => false) box22827_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box22827_10_gram8_run box22827_10_gram8_left_eq box22827_10_gram8_right_eq box22827_10_gram9_checked box22827_10_gram10_checked

def box22827_10_gram4 : Tree 12 := .split 1 0x6184 6 10 (79419728945390) box22827_10_gram5 box22827_10_gram8
private theorem box22827_10_gram4_checked : box22827_10_gram4.checkToFrom row22827Orientation.signs (fun _ => false) box22827_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box22827_10_gram4_run box22827_10_gram4_left_eq box22827_10_gram4_right_eq box22827_10_gram5_checked box22827_10_gram8_checked

private theorem box22827_10_gram11_run : box22827_10_gram3_right.bind (run row22827Orientation.signs 0 0x0) = box22827_10_gram3_right :=
  run_from_zero row22827Orientation.signs 0 box22827_10_gram3_right

private def box22827_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_10_gram3_right 0 0 6 10 (79419728945390) false).map Grid.toRows)
private def box22827_10_gram11_left : Option (Grid 12) := box22827_10_gram11_leftRows.map Grid.ofRows
private theorem box22827_10_gram11_left_eq : splitChild? row22827Orientation.signs box22827_10_gram3_right 0 0 6 10 (79419728945390) false = box22827_10_gram11_left := by decide +kernel

private def box22827_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_10_gram3_right 0 0 6 10 (79419728945390) true).map Grid.toRows)
private def box22827_10_gram11_right : Option (Grid 12) := box22827_10_gram11_rightRows.map Grid.ofRows
private theorem box22827_10_gram11_right_eq : splitChild? row22827Orientation.signs box22827_10_gram3_right 0 0 6 10 (79419728945390) true = box22827_10_gram11_right := by decide +kernel

private def box22827_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_10_gram11_left.bind (run row22827Orientation.signs 5 0x85b665b742a7b8a676a4))).map Grid.toRows)
private def box22827_10_gram12_run0 : Option (Grid 12) := box22827_10_gram12_run0Rows.map Grid.ofRows
private theorem box22827_10_gram12_run0_eq : (box22827_10_gram11_left.bind (run row22827Orientation.signs 5 0x85b665b742a7b8a676a4)) = box22827_10_gram12_run0 := by decide +kernel

private theorem box22827_10_gram12_run : box22827_10_gram11_left.bind (run row22827Orientation.signs 5 0x85b665b742a7b8a676a4) = box22827_10_gram12_run0 :=
  box22827_10_gram12_run0_eq

private def box22827_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_10_gram12_run0 0 0 4 6 (-42539453218013) false).map Grid.toRows)
private def box22827_10_gram12_left : Option (Grid 12) := box22827_10_gram12_leftRows.map Grid.ofRows
private theorem box22827_10_gram12_left_eq : splitChild? row22827Orientation.signs box22827_10_gram12_run0 0 0 4 6 (-42539453218013) false = box22827_10_gram12_left := by decide +kernel

private def box22827_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_10_gram12_run0 0 0 4 6 (-42539453218013) true).map Grid.toRows)
private def box22827_10_gram12_right : Option (Grid 12) := box22827_10_gram12_rightRows.map Grid.ofRows
private theorem box22827_10_gram12_right_eq : splitChild? row22827Orientation.signs box22827_10_gram12_run0 0 0 4 6 (-42539453218013) true = box22827_10_gram12_right := by decide +kernel

private def box22827_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_10_gram12_left.bind (run row22827Orientation.signs 32 0xa48787b575628532321065b82185658481932153538285323210218591849864215353825481857185b798a68764826498ba84bab4a6b486427676a4a9645462))).map Grid.toRows)
private def box22827_10_gram13_run0 : Option (Grid 12) := box22827_10_gram13_run0Rows.map Grid.ofRows
private theorem box22827_10_gram13_run0_eq : (box22827_10_gram12_left.bind (run row22827Orientation.signs 32 0xa48787b575628532321065b82185658481932153538285323210218591849864215353825481857185b798a68764826498ba84bab4a6b486427676a4a9645462)) = box22827_10_gram13_run0 := by decide +kernel

private theorem box22827_10_gram13_run : box22827_10_gram12_left.bind (run row22827Orientation.signs 32 0xa48787b575628532321065b82185658481932153538285323210218591849864215353825481857185b798a68764826498ba84bab4a6b486427676a4a9645462) = box22827_10_gram13_run0 :=
  box22827_10_gram13_run0_eq

def box22827_10_gram13 : Tree 12 := .close 32 0xa48787b575628532321065b82185658481932153538285323210218591849864215353825481857185b798a68764826498ba84bab4a6b486427676a4a9645462
private theorem box22827_10_gram13_checked : box22827_10_gram13.checkToFrom row22827Orientation.signs (fun _ => false) box22827_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box22827_10_gram13_run (by decide +kernel)

private def box22827_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_10_gram12_right.bind (run row22827Orientation.signs 17 0x843243212130428787b5328582538532857185b78764826484bab4a6b486427676a4))).map Grid.toRows)
private def box22827_10_gram14_run0 : Option (Grid 12) := box22827_10_gram14_run0Rows.map Grid.ofRows
private theorem box22827_10_gram14_run0_eq : (box22827_10_gram12_right.bind (run row22827Orientation.signs 17 0x843243212130428787b5328582538532857185b78764826484bab4a6b486427676a4)) = box22827_10_gram14_run0 := by decide +kernel

private theorem box22827_10_gram14_run : box22827_10_gram12_right.bind (run row22827Orientation.signs 17 0x843243212130428787b5328582538532857185b78764826484bab4a6b486427676a4) = box22827_10_gram14_run0 :=
  box22827_10_gram14_run0_eq

def box22827_10_gram14 : Tree 12 := .close 17 0x843243212130428787b5328582538532857185b78764826484bab4a6b486427676a4
private theorem box22827_10_gram14_checked : box22827_10_gram14.checkToFrom row22827Orientation.signs (fun _ => false) box22827_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box22827_10_gram14_run (by decide +kernel)

def box22827_10_gram12 : Tree 12 := .split 5 0x85b665b742a7b8a676a4 4 6 (-42539453218013) box22827_10_gram13 box22827_10_gram14
private theorem box22827_10_gram12_checked : box22827_10_gram12.checkToFrom row22827Orientation.signs (fun _ => false) box22827_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box22827_10_gram12_run box22827_10_gram12_left_eq box22827_10_gram12_right_eq box22827_10_gram13_checked box22827_10_gram14_checked

private def box22827_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_10_gram11_right.bind (run row22827Orientation.signs 3 0x98ba63a8b8a6))).map Grid.toRows)
private def box22827_10_gram15_run0 : Option (Grid 12) := box22827_10_gram15_run0Rows.map Grid.ofRows
private theorem box22827_10_gram15_run0_eq : (box22827_10_gram11_right.bind (run row22827Orientation.signs 3 0x98ba63a8b8a6)) = box22827_10_gram15_run0 := by decide +kernel

private theorem box22827_10_gram15_run : box22827_10_gram11_right.bind (run row22827Orientation.signs 3 0x98ba63a8b8a6) = box22827_10_gram15_run0 :=
  box22827_10_gram15_run0_eq

private def box22827_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_10_gram15_run0 0 0 4 6 (-42539453218013) false).map Grid.toRows)
private def box22827_10_gram15_left : Option (Grid 12) := box22827_10_gram15_leftRows.map Grid.ofRows
private theorem box22827_10_gram15_left_eq : splitChild? row22827Orientation.signs box22827_10_gram15_run0 0 0 4 6 (-42539453218013) false = box22827_10_gram15_left := by decide +kernel

private def box22827_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_10_gram15_run0 0 0 4 6 (-42539453218013) true).map Grid.toRows)
private def box22827_10_gram15_right : Option (Grid 12) := box22827_10_gram15_rightRows.map Grid.ofRows
private theorem box22827_10_gram15_right_eq : splitChild? row22827Orientation.signs box22827_10_gram15_run0 0 0 4 6 (-42539453218013) true = box22827_10_gram15_right := by decide +kernel

private def box22827_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_10_gram15_left.bind (run row22827Orientation.signs 32 0x73b963b9b38673b5b375753273b963b9b38673b5b37573b963b9b38673b5b37573b963b9b38673b5b37573b963b9b38673b5b37573b963b9b38673b5b37573b963b9b38673b5b37573b963b9b386b37573b963b9b386b37573b963b9b986b386918498a6a9749864976484ba63a9b4a6b48676a4))).map Grid.toRows)
private def box22827_10_gram16_run0 : Option (Grid 12) := box22827_10_gram16_run0Rows.map Grid.ofRows
private theorem box22827_10_gram16_run0_eq : (box22827_10_gram15_left.bind (run row22827Orientation.signs 32 0x73b963b9b38673b5b375753273b963b9b38673b5b37573b963b9b38673b5b37573b963b9b38673b5b37573b963b9b38673b5b37573b963b9b38673b5b37573b963b9b38673b5b37573b963b9b386b37573b963b9b386b37573b963b9b986b386918498a6a9749864976484ba63a9b4a6b48676a4)) = box22827_10_gram16_run0 := by decide +kernel

private def box22827_10_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_10_gram16_run0.bind (run row22827Orientation.signs 26 0x73b963b9b38673b5b375753273b963b9b38673b5b37573b963b9b38673b5b37573b963b9b38673b5b37573b963b9b38673b5b375))).map Grid.toRows)
private def box22827_10_gram16_run32 : Option (Grid 12) := box22827_10_gram16_run32Rows.map Grid.ofRows
private theorem box22827_10_gram16_run32_eq : (box22827_10_gram16_run0.bind (run row22827Orientation.signs 26 0x73b963b9b38673b5b375753273b963b9b38673b5b37573b963b9b38673b5b37573b963b9b38673b5b37573b963b9b38673b5b375)) = box22827_10_gram16_run32 := by decide +kernel

private theorem box22827_10_gram16_run : box22827_10_gram15_left.bind (run row22827Orientation.signs 58 0x73b963b9b38673b5b375753273b963b9b38673b5b37573b963b9b38673b5b37573b963b9b38673b5b37573b963b9b38673b5b37573b963b9b38673b5b37573b963b9b38673b5b37573b963b9b386b37573b963b9b386b37573b963b9b986b386918498a6a9749864976484ba63a9b4a6b48676a4) = box22827_10_gram16_run32 :=
  run_from_eq row22827Orientation.signs 32 26 0x73b963b9b38673b5b375753273b963b9b38673b5b37573b963b9b38673b5b37573b963b9b38673b5b37573b963b9b38673b5b37573b963b9b38673b5b37573b963b9b38673b5b37573b963b9b386b37573b963b9b386b37573b963b9b986b386918498a6a9749864976484ba63a9b4a6b48676a4 box22827_10_gram16_run0_eq (box22827_10_gram16_run32_eq)

private def box22827_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_10_gram16_run32 0 0 6 10 (88224990188879) false).map Grid.toRows)
private def box22827_10_gram16_left : Option (Grid 12) := box22827_10_gram16_leftRows.map Grid.ofRows
private theorem box22827_10_gram16_left_eq : splitChild? row22827Orientation.signs box22827_10_gram16_run32 0 0 6 10 (88224990188879) false = box22827_10_gram16_left := by decide +kernel

private def box22827_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_10_gram16_run32 0 0 6 10 (88224990188879) true).map Grid.toRows)
private def box22827_10_gram16_right : Option (Grid 12) := box22827_10_gram16_rightRows.map Grid.ofRows
private theorem box22827_10_gram16_right_eq : splitChild? row22827Orientation.signs box22827_10_gram16_run32 0 0 6 10 (88224990188879) true = box22827_10_gram16_right := by decide +kernel

private def box22827_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_10_gram16_left.bind (run row22827Orientation.signs 29 0x312032b821b8b375b175b7a47194b284b184918497648264b8938193b253753284ba73b9b3a8b8a698a6b4a6b2a6a386427673b5b37576a47532))).map Grid.toRows)
private def box22827_10_gram17_run0 : Option (Grid 12) := box22827_10_gram17_run0Rows.map Grid.ofRows
private theorem box22827_10_gram17_run0_eq : (box22827_10_gram16_left.bind (run row22827Orientation.signs 29 0x312032b821b8b375b175b7a47194b284b184918497648264b8938193b253753284ba73b9b3a8b8a698a6b4a6b2a6a386427673b5b37576a47532)) = box22827_10_gram17_run0 := by decide +kernel

private theorem box22827_10_gram17_run : box22827_10_gram16_left.bind (run row22827Orientation.signs 29 0x312032b821b8b375b175b7a47194b284b184918497648264b8938193b253753284ba73b9b3a8b8a698a6b4a6b2a6a386427673b5b37576a47532) = box22827_10_gram17_run0 :=
  box22827_10_gram17_run0_eq

def box22827_10_gram17 : Tree 12 := .close 29 0x312032b821b8b375b175b7a47194b284b184918497648264b8938193b253753284ba73b9b3a8b8a698a6b4a6b2a6a386427673b5b37576a47532
private theorem box22827_10_gram17_checked : box22827_10_gram17.checkToFrom row22827Orientation.signs (fun _ => false) box22827_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box22827_10_gram17_run (by decide +kernel)

private def box22827_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_10_gram16_right.bind (run row22827Orientation.signs 13 0xb263b253b3a9a3b863b8b3a8b9a6b8a6a386b375a964b8937532))).map Grid.toRows)
private def box22827_10_gram18_run0 : Option (Grid 12) := box22827_10_gram18_run0Rows.map Grid.ofRows
private theorem box22827_10_gram18_run0_eq : (box22827_10_gram16_right.bind (run row22827Orientation.signs 13 0xb263b253b3a9a3b863b8b3a8b9a6b8a6a386b375a964b8937532)) = box22827_10_gram18_run0 := by decide +kernel

private theorem box22827_10_gram18_run : box22827_10_gram16_right.bind (run row22827Orientation.signs 13 0xb263b253b3a9a3b863b8b3a8b9a6b8a6a386b375a964b8937532) = box22827_10_gram18_run0 :=
  box22827_10_gram18_run0_eq

def box22827_10_gram18 : Tree 12 := .close 13 0xb263b253b3a9a3b863b8b3a8b9a6b8a6a386b375a964b8937532
private theorem box22827_10_gram18_checked : box22827_10_gram18.checkToFrom row22827Orientation.signs (fun _ => false) box22827_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box22827_10_gram18_run (by decide +kernel)

def box22827_10_gram16 : Tree 12 := .split 58 0x73b963b9b38673b5b375753273b963b9b38673b5b37573b963b9b38673b5b37573b963b9b38673b5b37573b963b9b38673b5b37573b963b9b38673b5b37573b963b9b38673b5b37573b963b9b386b37573b963b9b386b37573b963b9b986b386918498a6a9749864976484ba63a9b4a6b48676a4 6 10 (88224990188879) box22827_10_gram17 box22827_10_gram18
private theorem box22827_10_gram16_checked : box22827_10_gram16.checkToFrom row22827Orientation.signs (fun _ => false) box22827_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box22827_10_gram16_run box22827_10_gram16_left_eq box22827_10_gram16_right_eq box22827_10_gram17_checked box22827_10_gram18_checked

private def box22827_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_10_gram15_right.bind (run row22827Orientation.signs 32 0x853285b787a53285825353827562a5b965a895b7a5b685b695839562756265a8a5b685b665b865a8a5b68532321065a8a5b62153538285322130321065a8a5b6215353828532321065a8a5b6b986658421535482538285325481851085b785b698a6a97497648764926482648064546298ba84ba65b7b9a6b4a6b486427676a4))).map Grid.toRows)
private def box22827_10_gram19_run0 : Option (Grid 12) := box22827_10_gram19_run0Rows.map Grid.ofRows
private theorem box22827_10_gram19_run0_eq : (box22827_10_gram15_right.bind (run row22827Orientation.signs 32 0x853285b787a53285825353827562a5b965a895b7a5b685b695839562756265a8a5b685b665b865a8a5b68532321065a8a5b62153538285322130321065a8a5b6215353828532321065a8a5b6b986658421535482538285325481851085b785b698a6a97497648764926482648064546298ba84ba65b7b9a6b4a6b486427676a4)) = box22827_10_gram19_run0 := by decide +kernel

private def box22827_10_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_10_gram19_run0.bind (run row22827Orientation.signs 32 0x853285b787a53285825353827562a5b965a895b7a5b685b695839562756265a8a5b685b665b865a8a5b68532321065a8a5b62153538285322130321065a8a5b6))).map Grid.toRows)
private def box22827_10_gram19_run32 : Option (Grid 12) := box22827_10_gram19_run32Rows.map Grid.ofRows
private theorem box22827_10_gram19_run32_eq : (box22827_10_gram19_run0.bind (run row22827Orientation.signs 32 0x853285b787a53285825353827562a5b965a895b7a5b685b695839562756265a8a5b685b665b865a8a5b68532321065a8a5b62153538285322130321065a8a5b6)) = box22827_10_gram19_run32 := by decide +kernel

private theorem box22827_10_gram19_run : box22827_10_gram15_right.bind (run row22827Orientation.signs 64 0x853285b787a53285825353827562a5b965a895b7a5b685b695839562756265a8a5b685b665b865a8a5b68532321065a8a5b62153538285322130321065a8a5b6215353828532321065a8a5b6b986658421535482538285325481851085b785b698a6a97497648764926482648064546298ba84ba65b7b9a6b4a6b486427676a4) = box22827_10_gram19_run32 :=
  run_from_eq row22827Orientation.signs 32 32 0x853285b787a53285825353827562a5b965a895b7a5b685b695839562756265a8a5b685b665b865a8a5b68532321065a8a5b62153538285322130321065a8a5b6215353828532321065a8a5b6b986658421535482538285325481851085b785b698a6a97497648764926482648064546298ba84ba65b7b9a6b4a6b486427676a4 box22827_10_gram19_run0_eq (box22827_10_gram19_run32_eq)

def box22827_10_gram19 : Tree 12 := .close 64 0x853285b787a53285825353827562a5b965a895b7a5b685b695839562756265a8a5b685b665b865a8a5b68532321065a8a5b62153538285322130321065a8a5b6215353828532321065a8a5b6b986658421535482538285325481851085b785b698a6a97497648764926482648064546298ba84ba65b7b9a6b4a6b486427676a4
private theorem box22827_10_gram19_checked : box22827_10_gram19.checkToFrom row22827Orientation.signs (fun _ => false) box22827_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box22827_10_gram19_run (by decide +kernel)

def box22827_10_gram15 : Tree 12 := .split 3 0x98ba63a8b8a6 4 6 (-42539453218013) box22827_10_gram16 box22827_10_gram19
private theorem box22827_10_gram15_checked : box22827_10_gram15.checkToFrom row22827Orientation.signs (fun _ => false) box22827_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box22827_10_gram15_run box22827_10_gram15_left_eq box22827_10_gram15_right_eq box22827_10_gram16_checked box22827_10_gram19_checked

def box22827_10_gram11 : Tree 12 := .split 0 0x0 6 10 (79419728945390) box22827_10_gram12 box22827_10_gram15
private theorem box22827_10_gram11_checked : box22827_10_gram11.checkToFrom row22827Orientation.signs (fun _ => false) box22827_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box22827_10_gram11_run box22827_10_gram11_left_eq box22827_10_gram11_right_eq box22827_10_gram12_checked box22827_10_gram15_checked

def box22827_10_gram3 : Tree 12 := .split 0 0x0 4 6 (-58490744951568) box22827_10_gram4 box22827_10_gram11
private theorem box22827_10_gram3_checked : box22827_10_gram3.checkToFrom row22827Orientation.signs (fun _ => false) box22827_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box22827_10_gram3_run box22827_10_gram3_left_eq box22827_10_gram3_right_eq box22827_10_gram4_checked box22827_10_gram11_checked

def box22827_10_gram1 : Tree 12 := .split 19 0x502132102153213032102153213032102153a182803221303210215321303210215321303210 6 10 (61809206458413) box22827_10_gram2 box22827_10_gram3
private theorem box22827_10_gram1_checked : box22827_10_gram1.checkToFrom row22827Orientation.signs (fun _ => false) box22827_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box22827_10_gram1_run box22827_10_gram1_left_eq box22827_10_gram1_right_eq box22827_10_gram2_checked box22827_10_gram3_checked

private def box22827_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_10_gram0_right.bind (run row22827Orientation.signs 32 0x53b6b38663a963a8a3b665b263a8a3b6b253321063a963a8a3b6b386b89398632153321063a963a8a3b6b375b27373b5b386b8712130321063a963a82153873221303210))).map Grid.toRows)
private def box22827_10_gram20_run0 : Option (Grid 12) := box22827_10_gram20_run0Rows.map Grid.ofRows
private theorem box22827_10_gram20_run0_eq : (box22827_10_gram0_right.bind (run row22827Orientation.signs 32 0x53b6b38663a963a8a3b665b263a8a3b6b253321063a963a8a3b6b386b89398632153321063a963a8a3b6b375b27373b5b386b8712130321063a963a82153873221303210)) = box22827_10_gram20_run0 := by decide +kernel

private def box22827_10_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_10_gram20_run0.bind (run row22827Orientation.signs 2 0x53b6b386))).map Grid.toRows)
private def box22827_10_gram20_run32 : Option (Grid 12) := box22827_10_gram20_run32Rows.map Grid.ofRows
private theorem box22827_10_gram20_run32_eq : (box22827_10_gram20_run0.bind (run row22827Orientation.signs 2 0x53b6b386)) = box22827_10_gram20_run32 := by decide +kernel

private theorem box22827_10_gram20_run : box22827_10_gram0_right.bind (run row22827Orientation.signs 34 0x53b6b38663a963a8a3b665b263a8a3b6b253321063a963a8a3b6b386b89398632153321063a963a8a3b6b375b27373b5b386b8712130321063a963a82153873221303210) = box22827_10_gram20_run32 :=
  run_from_eq row22827Orientation.signs 32 2 0x53b6b38663a963a8a3b665b263a8a3b6b253321063a963a8a3b6b386b89398632153321063a963a8a3b6b375b27373b5b386b8712130321063a963a82153873221303210 box22827_10_gram20_run0_eq (box22827_10_gram20_run32_eq)

def box22827_10_gram20 : Tree 12 := .close 34 0x53b6b38663a963a8a3b665b263a8a3b6b253321063a963a8a3b6b386b89398632153321063a963a8a3b6b375b27373b5b386b8712130321063a963a82153873221303210
private theorem box22827_10_gram20_checked : box22827_10_gram20.checkToFrom row22827Orientation.signs (fun _ => false) box22827_10_gram0_right = true :=
  Tree.checkToFrom_close_eq box22827_10_gram20_run (by decide +kernel)

def box22827_10_gram0 : Tree 12 := .split 21 0x215321303210215321303210215321303210b37564902130321064b9b3a9b1752153a382738273513280 6 10 (97030251432368) box22827_10_gram1 box22827_10_gram20
private theorem box22827_10_gram0_checked : box22827_10_gram0.checkToFrom row22827Orientation.signs (fun _ => false) box22827_10_start = true :=
  Tree.checkToFrom_split_eq box22827_10_gram0_run box22827_10_gram0_left_eq box22827_10_gram0_right_eq box22827_10_gram1_checked box22827_10_gram20_checked

def box22827_10 : CoherenceTree 12 := .box box22827_10_gram0

theorem box22827_10_checked : box22827_10.withAngles row22827Pattern row22827Orientation.signs row22827Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22827Pattern) (s := row22827Orientation.signs) (cuts := row22827Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box22827_10_gram0)
    box22827_10_start_eq box22827_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
