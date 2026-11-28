module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11137 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11137_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11137Pattern row11137Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box11137_1_start : Option (Grid 12) := box11137_1_startRows.map Grid.ofRows
private theorem box11137_1_start_eq : (some (angleStart row11137Pattern row11137Cuts (204157319045446, 204526754952379))) = box11137_1_start := by decide +kernel

private def box11137_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_1_start.bind (run row11137Orientation.signs 25 0x82a5b671a2b5b295b175917575a953a995b76597519775a9b3a895b7b3a793a753a7ba97a19782a49384b184a08351424021))).map Grid.toRows)
private def box11137_1_gram0_run0 : Option (Grid 12) := box11137_1_gram0_run0Rows.map Grid.ofRows
private theorem box11137_1_gram0_run0_eq : (box11137_1_start.bind (run row11137Orientation.signs 25 0x82a5b671a2b5b295b175917575a953a995b76597519775a9b3a895b7b3a793a753a7ba97a19782a49384b184a08351424021)) = box11137_1_gram0_run0 := by decide +kernel

private theorem box11137_1_gram0_run : box11137_1_start.bind (run row11137Orientation.signs 25 0x82a5b671a2b5b295b175917575a953a995b76597519775a9b3a895b7b3a793a753a7ba97a19782a49384b184a08351424021) = box11137_1_gram0_run0 :=
  box11137_1_gram0_run0_eq

private def box11137_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_1_gram0_run0 0 0 1 10 (103395418684976) false).map Grid.toRows)
private def box11137_1_gram0_left : Option (Grid 12) := box11137_1_gram0_leftRows.map Grid.ofRows
private theorem box11137_1_gram0_left_eq : splitChild? row11137Orientation.signs box11137_1_gram0_run0 0 0 1 10 (103395418684976) false = box11137_1_gram0_left := by decide +kernel

private def box11137_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_1_gram0_run0 0 0 1 10 (103395418684976) true).map Grid.toRows)
private def box11137_1_gram0_right : Option (Grid 12) := box11137_1_gram0_rightRows.map Grid.ofRows
private theorem box11137_1_gram0_right_eq : splitChild? row11137Orientation.signs box11137_1_gram0_run0 0 0 1 10 (103395418684976) true = box11137_1_gram0_right := by decide +kernel

private def box11137_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_1_gram0_left.bind (run row11137Orientation.signs 32 0x10535362506263a153a165716071a64151a0a150321075a950a995b751b7b1975097a087709590756194a96491a371a390a370a3a6719071a6419041a031214075a963a791a7a964a16471a370a340a1a671a641a031))).map Grid.toRows)
private def box11137_1_gram1_run0 : Option (Grid 12) := box11137_1_gram1_run0Rows.map Grid.ofRows
private theorem box11137_1_gram1_run0_eq : (box11137_1_gram0_left.bind (run row11137Orientation.signs 32 0x10535362506263a153a165716071a64151a0a150321075a950a995b751b7b1975097a087709590756194a96491a371a390a370a3a6719071a6419041a031214075a963a791a7a964a16471a370a340a1a671a641a031)) = box11137_1_gram1_run0 := by decide +kernel

private def box11137_1_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_1_gram1_run0.bind (run row11137Orientation.signs 11 0x10535362506263a153a165716071a64151a0a1503210))).map Grid.toRows)
private def box11137_1_gram1_run32 : Option (Grid 12) := box11137_1_gram1_run32Rows.map Grid.ofRows
private theorem box11137_1_gram1_run32_eq : (box11137_1_gram1_run0.bind (run row11137Orientation.signs 11 0x10535362506263a153a165716071a64151a0a1503210)) = box11137_1_gram1_run32 := by decide +kernel

private theorem box11137_1_gram1_run : box11137_1_gram0_left.bind (run row11137Orientation.signs 43 0x10535362506263a153a165716071a64151a0a150321075a950a995b751b7b1975097a087709590756194a96491a371a390a370a3a6719071a6419041a031214075a963a791a7a964a16471a370a340a1a671a641a031) = box11137_1_gram1_run32 :=
  run_from_eq row11137Orientation.signs 32 11 0x10535362506263a153a165716071a64151a0a150321075a950a995b751b7b1975097a087709590756194a96491a371a390a370a3a6719071a6419041a031214075a963a791a7a964a16471a370a340a1a671a641a031 box11137_1_gram1_run0_eq (box11137_1_gram1_run32_eq)

def box11137_1_gram1 : Tree 12 := .close 43 0x10535362506263a153a165716071a64151a0a150321075a950a995b751b7b1975097a087709590756194a96491a371a390a370a3a6719071a6419041a031214075a963a791a7a964a16471a370a340a1a671a641a031
private theorem box11137_1_gram1_checked : box11137_1_gram1.checkToFrom row11137Orientation.signs (fun _ => false) box11137_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box11137_1_gram1_run (by decide +kernel)

private def box11137_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_1_gram0_right.bind (run row11137Orientation.signs 8 0xb496b6949041b496b6944081b49681a3))).map Grid.toRows)
private def box11137_1_gram2_run0 : Option (Grid 12) := box11137_1_gram2_run0Rows.map Grid.ofRows
private theorem box11137_1_gram2_run0_eq : (box11137_1_gram0_right.bind (run row11137Orientation.signs 8 0xb496b6949041b496b6944081b49681a3)) = box11137_1_gram2_run0 := by decide +kernel

private theorem box11137_1_gram2_run : box11137_1_gram0_right.bind (run row11137Orientation.signs 8 0xb496b6949041b496b6944081b49681a3) = box11137_1_gram2_run0 :=
  box11137_1_gram2_run0_eq

private def box11137_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_1_gram2_run0 0 0 1 10 (140162666071222) false).map Grid.toRows)
private def box11137_1_gram2_left : Option (Grid 12) := box11137_1_gram2_leftRows.map Grid.ofRows
private theorem box11137_1_gram2_left_eq : splitChild? row11137Orientation.signs box11137_1_gram2_run0 0 0 1 10 (140162666071222) false = box11137_1_gram2_left := by decide +kernel

private def box11137_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_1_gram2_run0 0 0 1 10 (140162666071222) true).map Grid.toRows)
private def box11137_1_gram2_right : Option (Grid 12) := box11137_1_gram2_rightRows.map Grid.ofRows
private theorem box11137_1_gram2_right_eq : splitChild? row11137Orientation.signs box11137_1_gram2_run0 0 0 1 10 (140162666071222) true = box11137_1_gram2_right := by decide +kernel

private def box11137_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_1_gram2_left.bind (run row11137Orientation.signs 9 0xb694b496b694b496b694b496b694b496b694))).map Grid.toRows)
private def box11137_1_gram3_run0 : Option (Grid 12) := box11137_1_gram3_run0Rows.map Grid.ofRows
private theorem box11137_1_gram3_run0_eq : (box11137_1_gram2_left.bind (run row11137Orientation.signs 9 0xb694b496b694b496b694b496b694b496b694)) = box11137_1_gram3_run0 := by decide +kernel

private theorem box11137_1_gram3_run : box11137_1_gram2_left.bind (run row11137Orientation.signs 9 0xb694b496b694b496b694b496b694b496b694) = box11137_1_gram3_run0 :=
  box11137_1_gram3_run0_eq

private def box11137_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_1_gram3_run0 0 0 1 10 (121779042378099) false).map Grid.toRows)
private def box11137_1_gram3_left : Option (Grid 12) := box11137_1_gram3_leftRows.map Grid.ofRows
private theorem box11137_1_gram3_left_eq : splitChild? row11137Orientation.signs box11137_1_gram3_run0 0 0 1 10 (121779042378099) false = box11137_1_gram3_left := by decide +kernel

private def box11137_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_1_gram3_run0 0 0 1 10 (121779042378099) true).map Grid.toRows)
private def box11137_1_gram3_right : Option (Grid 12) := box11137_1_gram3_rightRows.map Grid.ofRows
private theorem box11137_1_gram3_right_eq : splitChild? row11137Orientation.signs box11137_1_gram3_run0 0 0 1 10 (121779042378099) true = box11137_1_gram3_right := by decide +kernel

private def box11137_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_1_gram3_left.bind (run row11137Orientation.signs 8 0x971070a990a5a09590a390a150a1a031))).map Grid.toRows)
private def box11137_1_gram4_run0 : Option (Grid 12) := box11137_1_gram4_run0Rows.map Grid.ofRows
private theorem box11137_1_gram4_run0_eq : (box11137_1_gram3_left.bind (run row11137Orientation.signs 8 0x971070a990a5a09590a390a150a1a031)) = box11137_1_gram4_run0 := by decide +kernel

private theorem box11137_1_gram4_run : box11137_1_gram3_left.bind (run row11137Orientation.signs 8 0x971070a990a5a09590a390a150a1a031) = box11137_1_gram4_run0 :=
  box11137_1_gram4_run0_eq

def box11137_1_gram4 : Tree 12 := .close 8 0x971070a990a5a09590a390a150a1a031
private theorem box11137_1_gram4_checked : box11137_1_gram4.checkToFrom row11137Orientation.signs (fun _ => false) box11137_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box11137_1_gram4_run (by decide +kernel)

private def box11137_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_1_gram3_right.bind (run row11137Orientation.signs 32 0x312032bab3a8a2b521a4b2a3ba83a2535362b342ba32432121303210b2a8b4962176a2b572b5b694b2a3b6718240324021403210b496b18343814081b6712140b1a381a3))).map Grid.toRows)
private def box11137_1_gram5_run0 : Option (Grid 12) := box11137_1_gram5_run0Rows.map Grid.ofRows
private theorem box11137_1_gram5_run0_eq : (box11137_1_gram3_right.bind (run row11137Orientation.signs 32 0x312032bab3a8a2b521a4b2a3ba83a2535362b342ba32432121303210b2a8b4962176a2b572b5b694b2a3b6718240324021403210b496b18343814081b6712140b1a381a3)) = box11137_1_gram5_run0 := by decide +kernel

private def box11137_1_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_1_gram5_run0.bind (run row11137Orientation.signs 2 0x312032ba))).map Grid.toRows)
private def box11137_1_gram5_run32 : Option (Grid 12) := box11137_1_gram5_run32Rows.map Grid.ofRows
private theorem box11137_1_gram5_run32_eq : (box11137_1_gram5_run0.bind (run row11137Orientation.signs 2 0x312032ba)) = box11137_1_gram5_run32 := by decide +kernel

private theorem box11137_1_gram5_run : box11137_1_gram3_right.bind (run row11137Orientation.signs 34 0x312032bab3a8a2b521a4b2a3ba83a2535362b342ba32432121303210b2a8b4962176a2b572b5b694b2a3b6718240324021403210b496b18343814081b6712140b1a381a3) = box11137_1_gram5_run32 :=
  run_from_eq row11137Orientation.signs 32 2 0x312032bab3a8a2b521a4b2a3ba83a2535362b342ba32432121303210b2a8b4962176a2b572b5b694b2a3b6718240324021403210b496b18343814081b6712140b1a381a3 box11137_1_gram5_run0_eq (box11137_1_gram5_run32_eq)

def box11137_1_gram5 : Tree 12 := .close 34 0x312032bab3a8a2b521a4b2a3ba83a2535362b342ba32432121303210b2a8b4962176a2b572b5b694b2a3b6718240324021403210b496b18343814081b6712140b1a381a3
private theorem box11137_1_gram5_checked : box11137_1_gram5.checkToFrom row11137Orientation.signs (fun _ => false) box11137_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box11137_1_gram5_run (by decide +kernel)

def box11137_1_gram3 : Tree 12 := .split 9 0xb694b496b694b496b694b496b694b496b694 1 10 (121779042378099) box11137_1_gram4 box11137_1_gram5
private theorem box11137_1_gram3_checked : box11137_1_gram3.checkToFrom row11137Orientation.signs (fun _ => false) box11137_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box11137_1_gram3_run box11137_1_gram3_left_eq box11137_1_gram3_right_eq box11137_1_gram4_checked box11137_1_gram5_checked

private def box11137_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_1_gram2_right.bind (run row11137Orientation.signs 7 0x64b9b68186716184b1a381a371a3))).map Grid.toRows)
private def box11137_1_gram6_run0 : Option (Grid 12) := box11137_1_gram6_run0Rows.map Grid.ofRows
private theorem box11137_1_gram6_run0_eq : (box11137_1_gram2_right.bind (run row11137Orientation.signs 7 0x64b9b68186716184b1a381a371a3)) = box11137_1_gram6_run0 := by decide +kernel

private theorem box11137_1_gram6_run : box11137_1_gram2_right.bind (run row11137Orientation.signs 7 0x64b9b68186716184b1a381a371a3) = box11137_1_gram6_run0 :=
  box11137_1_gram6_run0_eq

def box11137_1_gram6 : Tree 12 := .close 7 0x64b9b68186716184b1a381a371a3
private theorem box11137_1_gram6_checked : box11137_1_gram6.checkToFrom row11137Orientation.signs (fun _ => false) box11137_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box11137_1_gram6_run (by decide +kernel)

def box11137_1_gram2 : Tree 12 := .split 8 0xb496b6949041b496b6944081b49681a3 1 10 (140162666071222) box11137_1_gram3 box11137_1_gram6
private theorem box11137_1_gram2_checked : box11137_1_gram2.checkToFrom row11137Orientation.signs (fun _ => false) box11137_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box11137_1_gram2_run box11137_1_gram2_left_eq box11137_1_gram2_right_eq box11137_1_gram3_checked box11137_1_gram6_checked

def box11137_1_gram0 : Tree 12 := .split 25 0x82a5b671a2b5b295b175917575a953a995b76597519775a9b3a895b7b3a793a753a7ba97a19782a49384b184a08351424021 1 10 (103395418684976) box11137_1_gram1 box11137_1_gram2
private theorem box11137_1_gram0_checked : box11137_1_gram0.checkToFrom row11137Orientation.signs (fun _ => false) box11137_1_start = true :=
  Tree.checkToFrom_split_eq box11137_1_gram0_run box11137_1_gram0_left_eq box11137_1_gram0_right_eq box11137_1_gram1_checked box11137_1_gram2_checked

def box11137_1 : CoherenceTree 12 := .box box11137_1_gram0

theorem box11137_1_checked : box11137_1.withAngles row11137Pattern row11137Orientation.signs row11137Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11137Pattern) (s := row11137Orientation.signs) (cuts := row11137Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box11137_1_gram0)
    box11137_1_start_eq box11137_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
