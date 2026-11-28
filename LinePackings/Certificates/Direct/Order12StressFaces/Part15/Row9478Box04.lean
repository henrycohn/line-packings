module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9478Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9478Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9478 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9478_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9478Pattern row9478Cuts (207482242207841, 208221114021707)))).map Grid.toRows)
private def box9478_4_start : Option (Grid 12) := box9478_4_startRows.map Grid.ofRows
private theorem box9478_4_start_eq : (some (angleStart row9478Pattern row9478Cuts (207482242207841, 208221114021707))) = box9478_4_start := by decide +kernel

private def box9478_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9478_4_start.bind (run row9478Orientation.signs 32 0xb18470838173403143804310a8b9a7b987b9b5a9a798a8b785a7a397b987b4879387a295403143804310a8b9a7b987b974a9a798a8b7b987a7b987b9a798a8b7b98792a5a29540314380431087b985a9a798a8b7b98792a5a295927587935142726140212140))).map Grid.toRows)
private def box9478_4_gram0_run0 : Option (Grid 12) := box9478_4_gram0_run0Rows.map Grid.ofRows
private theorem box9478_4_gram0_run0_eq : (box9478_4_start.bind (run row9478Orientation.signs 32 0xb18470838173403143804310a8b9a7b987b9b5a9a798a8b785a7a397b987b4879387a295403143804310a8b9a7b987b974a9a798a8b7b987a7b987b9a798a8b7b98792a5a29540314380431087b985a9a798a8b7b98792a5a295927587935142726140212140)) = box9478_4_gram0_run0 := by decide +kernel

private def box9478_4_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9478_4_gram0_run0.bind (run row9478Orientation.signs 19 0xb18470838173403143804310a8b9a7b987b9b5a9a798a8b785a7a397b987b4879387a2954031))).map Grid.toRows)
private def box9478_4_gram0_run32 : Option (Grid 12) := box9478_4_gram0_run32Rows.map Grid.ofRows
private theorem box9478_4_gram0_run32_eq : (box9478_4_gram0_run0.bind (run row9478Orientation.signs 19 0xb18470838173403143804310a8b9a7b987b9b5a9a798a8b785a7a397b987b4879387a2954031)) = box9478_4_gram0_run32 := by decide +kernel

private theorem box9478_4_gram0_run : box9478_4_start.bind (run row9478Orientation.signs 51 0xb18470838173403143804310a8b9a7b987b9b5a9a798a8b785a7a397b987b4879387a295403143804310a8b9a7b987b974a9a798a8b7b987a7b987b9a798a8b7b98792a5a29540314380431087b985a9a798a8b7b98792a5a295927587935142726140212140) = box9478_4_gram0_run32 :=
  run_from_eq row9478Orientation.signs 32 19 0xb18470838173403143804310a8b9a7b987b9b5a9a798a8b785a7a397b987b4879387a295403143804310a8b9a7b987b974a9a798a8b7b987a7b987b9a798a8b7b98792a5a29540314380431087b985a9a798a8b7b98792a5a295927587935142726140212140 box9478_4_gram0_run0_eq (box9478_4_gram0_run32_eq)

private def box9478_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9478Orientation.signs box9478_4_gram0_run32 0 0 4 7 (-130223625398800) false).map Grid.toRows)
private def box9478_4_gram0_left : Option (Grid 12) := box9478_4_gram0_leftRows.map Grid.ofRows
private theorem box9478_4_gram0_left_eq : splitChild? row9478Orientation.signs box9478_4_gram0_run32 0 0 4 7 (-130223625398800) false = box9478_4_gram0_left := by decide +kernel

private def box9478_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9478Orientation.signs box9478_4_gram0_run32 0 0 4 7 (-130223625398800) true).map Grid.toRows)
private def box9478_4_gram0_right : Option (Grid 12) := box9478_4_gram0_rightRows.map Grid.ofRows
private theorem box9478_4_gram0_right_eq : splitChild? row9478Orientation.signs box9478_4_gram0_run32 0 0 4 7 (-130223625398800) true = box9478_4_gram0_right := by decide +kernel

private def box9478_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9478_4_gram0_left.bind (run row9478Orientation.signs 32 0x92ba72985187a295b27185418231213092ba21b6a29572a45492b172b27192ba86b9729854a721b6a295b2718231324092ba729821b6a29572a4b271823140314380213092ba729821b6a29572a4b27182313240743092ba729821b6a29572a49643b2718231213092ba729821b6a295b27182314031438032407430213092ba729821b6a29572a4b27182314031438032407430213092ba7298a087a073a342b27182314031438032402140729882314031438032402140b1844031438051b7b487b1878174437182414031438043103210))).map Grid.toRows)
private def box9478_4_gram1_run0 : Option (Grid 12) := box9478_4_gram1_run0Rows.map Grid.ofRows
private theorem box9478_4_gram1_run0_eq : (box9478_4_gram0_left.bind (run row9478Orientation.signs 32 0x92ba72985187a295b27185418231213092ba21b6a29572a45492b172b27192ba86b9729854a721b6a295b2718231324092ba729821b6a29572a4b271823140314380213092ba729821b6a29572a4b27182313240743092ba729821b6a29572a49643b2718231213092ba729821b6a295b27182314031438032407430213092ba729821b6a29572a4b27182314031438032407430213092ba7298a087a073a342b27182314031438032402140729882314031438032402140b1844031438051b7b487b1878174437182414031438043103210)) = box9478_4_gram1_run0 := by decide +kernel

private def box9478_4_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9478_4_gram1_run0.bind (run row9478Orientation.signs 32 0x92ba72985187a295b27185418231213092ba21b6a29572a45492b172b27192ba86b9729854a721b6a295b2718231324092ba729821b6a29572a4b271823140314380213092ba729821b6a29572a4b27182313240743092ba729821b6a29572a49643b2718231213092ba729821b6a295b27182314031438032407430213092ba729821b6a29572a4b2718231403143803240))).map Grid.toRows)
private def box9478_4_gram1_run32 : Option (Grid 12) := box9478_4_gram1_run32Rows.map Grid.ofRows
private theorem box9478_4_gram1_run32_eq : (box9478_4_gram1_run0.bind (run row9478Orientation.signs 32 0x92ba72985187a295b27185418231213092ba21b6a29572a45492b172b27192ba86b9729854a721b6a295b2718231324092ba729821b6a29572a4b271823140314380213092ba729821b6a29572a4b27182313240743092ba729821b6a29572a49643b2718231213092ba729821b6a295b27182314031438032407430213092ba729821b6a29572a4b2718231403143803240)) = box9478_4_gram1_run32 := by decide +kernel

private def box9478_4_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9478_4_gram1_run32.bind (run row9478Orientation.signs 32 0x92ba72985187a295b27185418231213092ba21b6a29572a45492b172b27192ba86b9729854a721b6a295b2718231324092ba729821b6a29572a4b271823140314380213092ba729821b6a29572a4b2718231))).map Grid.toRows)
private def box9478_4_gram1_run64 : Option (Grid 12) := box9478_4_gram1_run64Rows.map Grid.ofRows
private theorem box9478_4_gram1_run64_eq : (box9478_4_gram1_run32.bind (run row9478Orientation.signs 32 0x92ba72985187a295b27185418231213092ba21b6a29572a45492b172b27192ba86b9729854a721b6a295b2718231324092ba729821b6a29572a4b271823140314380213092ba729821b6a29572a4b2718231)) = box9478_4_gram1_run64 := by decide +kernel

private def box9478_4_gram1_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9478_4_gram1_run64.bind (run row9478Orientation.signs 9 0x92ba72985187a295b27185418231213092ba))).map Grid.toRows)
private def box9478_4_gram1_run96 : Option (Grid 12) := box9478_4_gram1_run96Rows.map Grid.ofRows
private theorem box9478_4_gram1_run96_eq : (box9478_4_gram1_run64.bind (run row9478Orientation.signs 9 0x92ba72985187a295b27185418231213092ba)) = box9478_4_gram1_run96 := by decide +kernel

private theorem box9478_4_gram1_run : box9478_4_gram0_left.bind (run row9478Orientation.signs 105 0x92ba72985187a295b27185418231213092ba21b6a29572a45492b172b27192ba86b9729854a721b6a295b2718231324092ba729821b6a29572a4b271823140314380213092ba729821b6a29572a4b27182313240743092ba729821b6a29572a49643b2718231213092ba729821b6a295b27182314031438032407430213092ba729821b6a29572a4b27182314031438032407430213092ba7298a087a073a342b27182314031438032402140729882314031438032402140b1844031438051b7b487b1878174437182414031438043103210) = box9478_4_gram1_run96 :=
  run_from_eq row9478Orientation.signs 32 73 0x92ba72985187a295b27185418231213092ba21b6a29572a45492b172b27192ba86b9729854a721b6a295b2718231324092ba729821b6a29572a4b271823140314380213092ba729821b6a29572a4b27182313240743092ba729821b6a29572a49643b2718231213092ba729821b6a295b27182314031438032407430213092ba729821b6a29572a4b27182314031438032407430213092ba7298a087a073a342b27182314031438032402140729882314031438032402140b1844031438051b7b487b1878174437182414031438043103210 box9478_4_gram1_run0_eq (run_from_eq row9478Orientation.signs 32 41 0x92ba72985187a295b27185418231213092ba21b6a29572a45492b172b27192ba86b9729854a721b6a295b2718231324092ba729821b6a29572a4b271823140314380213092ba729821b6a29572a4b27182313240743092ba729821b6a29572a49643b2718231213092ba729821b6a295b27182314031438032407430213092ba729821b6a29572a4b2718231403143803240 box9478_4_gram1_run32_eq (run_from_eq row9478Orientation.signs 32 9 0x92ba72985187a295b27185418231213092ba21b6a29572a45492b172b27192ba86b9729854a721b6a295b2718231324092ba729821b6a29572a4b271823140314380213092ba729821b6a29572a4b2718231 box9478_4_gram1_run64_eq (box9478_4_gram1_run96_eq)))

private def box9478_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9478Orientation.signs box9478_4_gram1_run96 0 0 3 4 (82456613094616) false).map Grid.toRows)
private def box9478_4_gram1_left : Option (Grid 12) := box9478_4_gram1_leftRows.map Grid.ofRows
private theorem box9478_4_gram1_left_eq : splitChild? row9478Orientation.signs box9478_4_gram1_run96 0 0 3 4 (82456613094616) false = box9478_4_gram1_left := by decide +kernel

private def box9478_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9478Orientation.signs box9478_4_gram1_run96 0 0 3 4 (82456613094616) true).map Grid.toRows)
private def box9478_4_gram1_right : Option (Grid 12) := box9478_4_gram1_rightRows.map Grid.ofRows
private theorem box9478_4_gram1_right_eq : splitChild? row9478Orientation.signs box9478_4_gram1_run96 0 0 3 4 (82456613094616) true = box9478_4_gram1_right := by decide +kernel

private def box9478_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9478_4_gram1_left.bind (run row9478Orientation.signs 32 0x842042b882b6b486b2a5a2958675804386a2653253804380a24082403240a42092ba82b6b2a5a295867563a450a4a0834083a643804354925362a3426571b2713240))).map Grid.toRows)
private def box9478_4_gram2_run0 : Option (Grid 12) := box9478_4_gram2_run0Rows.map Grid.ofRows
private theorem box9478_4_gram2_run0_eq : (box9478_4_gram1_left.bind (run row9478Orientation.signs 32 0x842042b882b6b486b2a5a2958675804386a2653253804380a24082403240a42092ba82b6b2a5a295867563a450a4a0834083a643804354925362a3426571b2713240)) = box9478_4_gram2_run0 := by decide +kernel

private def box9478_4_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9478_4_gram2_run0.bind (run row9478Orientation.signs 1 0x8420))).map Grid.toRows)
private def box9478_4_gram2_run32 : Option (Grid 12) := box9478_4_gram2_run32Rows.map Grid.ofRows
private theorem box9478_4_gram2_run32_eq : (box9478_4_gram2_run0.bind (run row9478Orientation.signs 1 0x8420)) = box9478_4_gram2_run32 := by decide +kernel

private theorem box9478_4_gram2_run : box9478_4_gram1_left.bind (run row9478Orientation.signs 33 0x842042b882b6b486b2a5a2958675804386a2653253804380a24082403240a42092ba82b6b2a5a295867563a450a4a0834083a643804354925362a3426571b2713240) = box9478_4_gram2_run32 :=
  run_from_eq row9478Orientation.signs 32 1 0x842042b882b6b486b2a5a2958675804386a2653253804380a24082403240a42092ba82b6b2a5a295867563a450a4a0834083a643804354925362a3426571b2713240 box9478_4_gram2_run0_eq (box9478_4_gram2_run32_eq)

def box9478_4_gram2 : Tree 12 := .close 33 0x842042b882b6b486b2a5a2958675804386a2653253804380a24082403240a42092ba82b6b2a5a295867563a450a4a0834083a643804354925362a3426571b2713240
private theorem box9478_4_gram2_checked : box9478_4_gram2.checkToFrom row9478Orientation.signs (fun _ => false) box9478_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box9478_4_gram2_run (by decide +kernel)

private def box9478_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9478_4_gram1_right.bind (run row9478Orientation.signs 1 0x7043))).map Grid.toRows)
private def box9478_4_gram3_run0 : Option (Grid 12) := box9478_4_gram3_run0Rows.map Grid.ofRows
private theorem box9478_4_gram3_run0_eq : (box9478_4_gram1_right.bind (run row9478Orientation.signs 1 0x7043)) = box9478_4_gram3_run0 := by decide +kernel

private theorem box9478_4_gram3_run : box9478_4_gram1_right.bind (run row9478Orientation.signs 1 0x7043) = box9478_4_gram3_run0 :=
  box9478_4_gram3_run0_eq

def box9478_4_gram3 : Tree 12 := .close 1 0x7043
private theorem box9478_4_gram3_checked : box9478_4_gram3.checkToFrom row9478Orientation.signs (fun _ => false) box9478_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box9478_4_gram3_run (by decide +kernel)

def box9478_4_gram1 : Tree 12 := .split 105 0x92ba72985187a295b27185418231213092ba21b6a29572a45492b172b27192ba86b9729854a721b6a295b2718231324092ba729821b6a29572a4b271823140314380213092ba729821b6a29572a4b27182313240743092ba729821b6a29572a49643b2718231213092ba729821b6a295b27182314031438032407430213092ba729821b6a29572a4b27182314031438032407430213092ba7298a087a073a342b27182314031438032402140729882314031438032402140b1844031438051b7b487b1878174437182414031438043103210 3 4 (82456613094616) box9478_4_gram2 box9478_4_gram3
private theorem box9478_4_gram1_checked : box9478_4_gram1.checkToFrom row9478Orientation.signs (fun _ => false) box9478_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box9478_4_gram1_run box9478_4_gram1_left_eq box9478_4_gram1_right_eq box9478_4_gram2_checked box9478_4_gram3_checked

private def box9478_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9478_4_gram0_right.bind (run row9478Orientation.signs 32 0x8054408385a2549250924382908240829042804282314031432143802130321082b985a7b2a592a5a295429521845084a274a7545492827082b975a954a782b6b29696a574a592a5a295429586756574a274a75482718241214086b954a75476927672a472949674))).map Grid.toRows)
private def box9478_4_gram4_run0 : Option (Grid 12) := box9478_4_gram4_run0Rows.map Grid.ofRows
private theorem box9478_4_gram4_run0_eq : (box9478_4_gram0_right.bind (run row9478Orientation.signs 32 0x8054408385a2549250924382908240829042804282314031432143802130321082b985a7b2a592a5a295429521845084a274a7545492827082b975a954a782b6b29696a574a592a5a295429586756574a274a75482718241214086b954a75476927672a472949674)) = box9478_4_gram4_run0 := by decide +kernel

private def box9478_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9478_4_gram4_run0.bind (run row9478Orientation.signs 20 0x8054408385a2549250924382908240829042804282314031432143802130321082b985a7b2a592a5))).map Grid.toRows)
private def box9478_4_gram4_run32 : Option (Grid 12) := box9478_4_gram4_run32Rows.map Grid.ofRows
private theorem box9478_4_gram4_run32_eq : (box9478_4_gram4_run0.bind (run row9478Orientation.signs 20 0x8054408385a2549250924382908240829042804282314031432143802130321082b985a7b2a592a5)) = box9478_4_gram4_run32 := by decide +kernel

private theorem box9478_4_gram4_run : box9478_4_gram0_right.bind (run row9478Orientation.signs 52 0x8054408385a2549250924382908240829042804282314031432143802130321082b985a7b2a592a5a295429521845084a274a7545492827082b975a954a782b6b29696a574a592a5a295429586756574a274a75482718241214086b954a75476927672a472949674) = box9478_4_gram4_run32 :=
  run_from_eq row9478Orientation.signs 32 20 0x8054408385a2549250924382908240829042804282314031432143802130321082b985a7b2a592a5a295429521845084a274a7545492827082b975a954a782b6b29696a574a592a5a295429586756574a274a75482718241214086b954a75476927672a472949674 box9478_4_gram4_run0_eq (box9478_4_gram4_run32_eq)

def box9478_4_gram4 : Tree 12 := .close 52 0x8054408385a2549250924382908240829042804282314031432143802130321082b985a7b2a592a5a295429521845084a274a7545492827082b975a954a782b6b29696a574a592a5a295429586756574a274a75482718241214086b954a75476927672a472949674
private theorem box9478_4_gram4_checked : box9478_4_gram4.checkToFrom row9478Orientation.signs (fun _ => false) box9478_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box9478_4_gram4_run (by decide +kernel)

def box9478_4_gram0 : Tree 12 := .split 51 0xb18470838173403143804310a8b9a7b987b9b5a9a798a8b785a7a397b987b4879387a295403143804310a8b9a7b987b974a9a798a8b7b987a7b987b9a798a8b7b98792a5a29540314380431087b985a9a798a8b7b98792a5a295927587935142726140212140 4 7 (-130223625398800) box9478_4_gram1 box9478_4_gram4
private theorem box9478_4_gram0_checked : box9478_4_gram0.checkToFrom row9478Orientation.signs (fun _ => false) box9478_4_start = true :=
  Tree.checkToFrom_split_eq box9478_4_gram0_run box9478_4_gram0_left_eq box9478_4_gram0_right_eq box9478_4_gram1_checked box9478_4_gram4_checked

def box9478_4 : CoherenceTree 12 := .box box9478_4_gram0

theorem box9478_4_checked : box9478_4.withAngles row9478Pattern row9478Orientation.signs row9478Cuts
    (fun _ _ => false) (207482242207841, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9478Pattern) (s := row9478Orientation.signs) (cuts := row9478Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 208221114021707)) (t := box9478_4_gram0)
    box9478_4_start_eq box9478_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
