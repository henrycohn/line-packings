module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12135Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12135Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12135 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12135_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12135Pattern row12135Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box12135_11_start : Option (Grid 12) := box12135_11_startRows.map Grid.ofRows
private theorem box12135_11_start_eq : (some (angleStart row12135Pattern row12135Cuts (207851678114774, 208221114021707))) = box12135_11_start := by decide +kernel

private def box12135_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_11_start.bind (run row12135Orientation.signs 32 0x21303210213032109586b28696b582b5b76521303210759864979586b28696b582b59285b2652130321095b865b8b3989586b28696b582b5b86565b89586b28696b5b86565b8b865b385917451a365824371))).map Grid.toRows)
private def box12135_11_gram0_run0 : Option (Grid 12) := box12135_11_gram0_run0Rows.map Grid.ofRows
private theorem box12135_11_gram0_run0_eq : (box12135_11_start.bind (run row12135Orientation.signs 32 0x21303210213032109586b28696b582b5b76521303210759864979586b28696b582b59285b2652130321095b865b8b3989586b28696b582b5b86565b89586b28696b5b86565b8b865b385917451a365824371)) = box12135_11_gram0_run0 := by decide +kernel

private def box12135_11_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_11_gram0_run0.bind (run row12135Orientation.signs 9 0x21303210213032109586b28696b582b5b765))).map Grid.toRows)
private def box12135_11_gram0_run32 : Option (Grid 12) := box12135_11_gram0_run32Rows.map Grid.ofRows
private theorem box12135_11_gram0_run32_eq : (box12135_11_gram0_run0.bind (run row12135Orientation.signs 9 0x21303210213032109586b28696b582b5b765)) = box12135_11_gram0_run32 := by decide +kernel

private theorem box12135_11_gram0_run : box12135_11_start.bind (run row12135Orientation.signs 41 0x21303210213032109586b28696b582b5b76521303210759864979586b28696b582b59285b2652130321095b865b8b3989586b28696b582b5b86565b89586b28696b5b86565b8b865b385917451a365824371) = box12135_11_gram0_run32 :=
  run_from_eq row12135Orientation.signs 32 9 0x21303210213032109586b28696b582b5b76521303210759864979586b28696b582b59285b2652130321095b865b8b3989586b28696b582b5b86565b89586b28696b5b86565b8b865b385917451a365824371 box12135_11_gram0_run0_eq (box12135_11_gram0_run32_eq)

private def box12135_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_11_gram0_run32 0 0 7 11 (131327430834777) false).map Grid.toRows)
private def box12135_11_gram0_left : Option (Grid 12) := box12135_11_gram0_leftRows.map Grid.ofRows
private theorem box12135_11_gram0_left_eq : splitChild? row12135Orientation.signs box12135_11_gram0_run32 0 0 7 11 (131327430834777) false = box12135_11_gram0_left := by decide +kernel

private def box12135_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_11_gram0_run32 0 0 7 11 (131327430834777) true).map Grid.toRows)
private def box12135_11_gram0_right : Option (Grid 12) := box12135_11_gram0_rightRows.map Grid.ofRows
private theorem box12135_11_gram0_right_eq : splitChild? row12135Orientation.signs box12135_11_gram0_run32 0 0 7 11 (131327430834777) true = box12135_11_gram0_right := by decide +kernel

private def box12135_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_11_gram0_left.bind (run row12135Orientation.signs 32 0x72b172412130321042b721b7429772b6b18481b38153b7a2b471b27192712130321072ba51b721b7b3758465b194b7a2b172b471b27164802130321072ba21b784656084b172b2714031648021304310321072ba21b784656084b2714031648021304310321021b7b1946084b1a3403164ba43a5b495b3758465425372baa6b754b75197548775b672b6))).map Grid.toRows)
private def box12135_11_gram1_run0 : Option (Grid 12) := box12135_11_gram1_run0Rows.map Grid.ofRows
private theorem box12135_11_gram1_run0_eq : (box12135_11_gram0_left.bind (run row12135Orientation.signs 32 0x72b172412130321042b721b7429772b6b18481b38153b7a2b471b27192712130321072ba51b721b7b3758465b194b7a2b172b471b27164802130321072ba21b784656084b172b2714031648021304310321072ba21b784656084b2714031648021304310321021b7b1946084b1a3403164ba43a5b495b3758465425372baa6b754b75197548775b672b6)) = box12135_11_gram1_run0 := by decide +kernel

private def box12135_11_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_11_gram1_run0.bind (run row12135Orientation.signs 32 0x72b172412130321042b721b7429772b6b18481b38153b7a2b471b27192712130321072ba51b721b7b3758465b194b7a2b172b471b27164802130321072ba21b784656084b172b2714031))).map Grid.toRows)
private def box12135_11_gram1_run32 : Option (Grid 12) := box12135_11_gram1_run32Rows.map Grid.ofRows
private theorem box12135_11_gram1_run32_eq : (box12135_11_gram1_run0.bind (run row12135Orientation.signs 32 0x72b172412130321042b721b7429772b6b18481b38153b7a2b471b27192712130321072ba51b721b7b3758465b194b7a2b172b471b27164802130321072ba21b784656084b172b2714031)) = box12135_11_gram1_run32 := by decide +kernel

private def box12135_11_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_11_gram1_run32.bind (run row12135Orientation.signs 5 0x72b172412130321042b7))).map Grid.toRows)
private def box12135_11_gram1_run64 : Option (Grid 12) := box12135_11_gram1_run64Rows.map Grid.ofRows
private theorem box12135_11_gram1_run64_eq : (box12135_11_gram1_run32.bind (run row12135Orientation.signs 5 0x72b172412130321042b7)) = box12135_11_gram1_run64 := by decide +kernel

private theorem box12135_11_gram1_run : box12135_11_gram0_left.bind (run row12135Orientation.signs 69 0x72b172412130321042b721b7429772b6b18481b38153b7a2b471b27192712130321072ba51b721b7b3758465b194b7a2b172b471b27164802130321072ba21b784656084b172b2714031648021304310321072ba21b784656084b2714031648021304310321021b7b1946084b1a3403164ba43a5b495b3758465425372baa6b754b75197548775b672b6) = box12135_11_gram1_run64 :=
  run_from_eq row12135Orientation.signs 32 37 0x72b172412130321042b721b7429772b6b18481b38153b7a2b471b27192712130321072ba51b721b7b3758465b194b7a2b172b471b27164802130321072ba21b784656084b172b2714031648021304310321072ba21b784656084b2714031648021304310321021b7b1946084b1a3403164ba43a5b495b3758465425372baa6b754b75197548775b672b6 box12135_11_gram1_run0_eq (run_from_eq row12135Orientation.signs 32 5 0x72b172412130321042b721b7429772b6b18481b38153b7a2b471b27192712130321072ba51b721b7b3758465b194b7a2b172b471b27164802130321072ba21b784656084b172b2714031 box12135_11_gram1_run32_eq (box12135_11_gram1_run64_eq))

def box12135_11_gram1 : Tree 12 := .close 69 0x72b172412130321042b721b7429772b6b18481b38153b7a2b471b27192712130321072ba51b721b7b3758465b194b7a2b172b471b27164802130321072ba21b784656084b172b2714031648021304310321072ba21b784656084b2714031648021304310321021b7b1946084b1a3403164ba43a5b495b3758465425372baa6b754b75197548775b672b6
private theorem box12135_11_gram1_checked : box12135_11_gram1.checkToFrom row12135Orientation.signs (fun _ => false) box12135_11_gram0_left = true :=
  Tree.checkToFrom_close_eq box12135_11_gram1_run (by decide +kernel)

private def box12135_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_11_gram0_right.bind (run row12135Orientation.signs 1 0xb497))).map Grid.toRows)
private def box12135_11_gram2_run0 : Option (Grid 12) := box12135_11_gram2_run0Rows.map Grid.ofRows
private theorem box12135_11_gram2_run0_eq : (box12135_11_gram0_right.bind (run row12135Orientation.signs 1 0xb497)) = box12135_11_gram2_run0 := by decide +kernel

private theorem box12135_11_gram2_run : box12135_11_gram0_right.bind (run row12135Orientation.signs 1 0xb497) = box12135_11_gram2_run0 :=
  box12135_11_gram2_run0_eq

private def box12135_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_11_gram2_run0 0 0 7 11 (167968253748484) false).map Grid.toRows)
private def box12135_11_gram2_left : Option (Grid 12) := box12135_11_gram2_leftRows.map Grid.ofRows
private theorem box12135_11_gram2_left_eq : splitChild? row12135Orientation.signs box12135_11_gram2_run0 0 0 7 11 (167968253748484) false = box12135_11_gram2_left := by decide +kernel

private def box12135_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_11_gram2_run0 0 0 7 11 (167968253748484) true).map Grid.toRows)
private def box12135_11_gram2_right : Option (Grid 12) := box12135_11_gram2_rightRows.map Grid.ofRows
private theorem box12135_11_gram2_right_eq : splitChild? row12135Orientation.signs box12135_11_gram2_run0 0 0 7 11 (167968253748484) true = box12135_11_gram2_right := by decide +kernel

private def box12135_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_11_gram2_left.bind (run row12135Orientation.signs 18 0x72412130321042b721b742a7429772b6b27192712130321021b7b194b174917474ba72b6))).map Grid.toRows)
private def box12135_11_gram3_run0 : Option (Grid 12) := box12135_11_gram3_run0Rows.map Grid.ofRows
private theorem box12135_11_gram3_run0_eq : (box12135_11_gram2_left.bind (run row12135Orientation.signs 18 0x72412130321042b721b742a7429772b6b27192712130321021b7b194b174917474ba72b6)) = box12135_11_gram3_run0 := by decide +kernel

private theorem box12135_11_gram3_run : box12135_11_gram2_left.bind (run row12135Orientation.signs 18 0x72412130321042b721b742a7429772b6b27192712130321021b7b194b174917474ba72b6) = box12135_11_gram3_run0 :=
  box12135_11_gram3_run0_eq

def box12135_11_gram3 : Tree 12 := .close 18 0x72412130321042b721b742a7429772b6b27192712130321021b7b194b174917474ba72b6
private theorem box12135_11_gram3_checked : box12135_11_gram3.checkToFrom row12135Orientation.signs (fun _ => false) box12135_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box12135_11_gram3_run (by decide +kernel)

private def box12135_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_11_gram2_right.bind (run row12135Orientation.signs 32 0x431040b8b897b786b08660848064b0624031431064ba43ba84b997b886a7b897b097a687b376637560849041403143ba84b964b997b896b875b8a8b7a6b7b497b387b876))).map Grid.toRows)
private def box12135_11_gram4_run0 : Option (Grid 12) := box12135_11_gram4_run0Rows.map Grid.ofRows
private theorem box12135_11_gram4_run0_eq : (box12135_11_gram2_right.bind (run row12135Orientation.signs 32 0x431040b8b897b786b08660848064b0624031431064ba43ba84b997b886a7b897b097a687b376637560849041403143ba84b964b997b896b875b8a8b7a6b7b497b387b876)) = box12135_11_gram4_run0 := by decide +kernel

private def box12135_11_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_11_gram4_run0.bind (run row12135Orientation.signs 2 0x431040b8))).map Grid.toRows)
private def box12135_11_gram4_run32 : Option (Grid 12) := box12135_11_gram4_run32Rows.map Grid.ofRows
private theorem box12135_11_gram4_run32_eq : (box12135_11_gram4_run0.bind (run row12135Orientation.signs 2 0x431040b8)) = box12135_11_gram4_run32 := by decide +kernel

private theorem box12135_11_gram4_run : box12135_11_gram2_right.bind (run row12135Orientation.signs 34 0x431040b8b897b786b08660848064b0624031431064ba43ba84b997b886a7b897b097a687b376637560849041403143ba84b964b997b896b875b8a8b7a6b7b497b387b876) = box12135_11_gram4_run32 :=
  run_from_eq row12135Orientation.signs 32 2 0x431040b8b897b786b08660848064b0624031431064ba43ba84b997b886a7b897b097a687b376637560849041403143ba84b964b997b896b875b8a8b7a6b7b497b387b876 box12135_11_gram4_run0_eq (box12135_11_gram4_run32_eq)

def box12135_11_gram4 : Tree 12 := .close 34 0x431040b8b897b786b08660848064b0624031431064ba43ba84b997b886a7b897b097a687b376637560849041403143ba84b964b997b896b875b8a8b7a6b7b497b387b876
private theorem box12135_11_gram4_checked : box12135_11_gram4.checkToFrom row12135Orientation.signs (fun _ => false) box12135_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box12135_11_gram4_run (by decide +kernel)

def box12135_11_gram2 : Tree 12 := .split 1 0xb497 7 11 (167968253748484) box12135_11_gram3 box12135_11_gram4
private theorem box12135_11_gram2_checked : box12135_11_gram2.checkToFrom row12135Orientation.signs (fun _ => false) box12135_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box12135_11_gram2_run box12135_11_gram2_left_eq box12135_11_gram2_right_eq box12135_11_gram3_checked box12135_11_gram4_checked

def box12135_11_gram0 : Tree 12 := .split 41 0x21303210213032109586b28696b582b5b76521303210759864979586b28696b582b59285b2652130321095b865b8b3989586b28696b582b5b86565b89586b28696b5b86565b8b865b385917451a365824371 7 11 (131327430834777) box12135_11_gram1 box12135_11_gram2
private theorem box12135_11_gram0_checked : box12135_11_gram0.checkToFrom row12135Orientation.signs (fun _ => false) box12135_11_start = true :=
  Tree.checkToFrom_split_eq box12135_11_gram0_run box12135_11_gram0_left_eq box12135_11_gram0_right_eq box12135_11_gram1_checked box12135_11_gram2_checked

def box12135_11 : CoherenceTree 12 := .box box12135_11_gram0

theorem box12135_11_checked : box12135_11.withAngles row12135Pattern row12135Orientation.signs row12135Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12135Pattern) (s := row12135Orientation.signs) (cuts := row12135Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box12135_11_gram0)
    box12135_11_start_eq box12135_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
