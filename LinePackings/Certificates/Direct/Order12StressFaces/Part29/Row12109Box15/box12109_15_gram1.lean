module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box15.Bounds

/-! # Gram checks for row 12109 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12109_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram0_left.bind (run row12109Orientation.signs 2 0xa2853280))).map Grid.toRows)
private def box12109_15_gram1_run0 : Option (Grid 12) := box12109_15_gram1_run0Rows.map Grid.ofRows
private theorem box12109_15_gram1_run0_eq : (box12109_15_gram0_left.bind (run row12109Orientation.signs 2 0xa2853280)) = box12109_15_gram1_run0 := by decide +kernel

private theorem box12109_15_gram1_run : box12109_15_gram0_left.bind (run row12109Orientation.signs 2 0xa2853280) = box12109_15_gram1_run0 :=
  box12109_15_gram1_run0_eq

private def box12109_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram1_run0 0 0 2 3 (78024223401531) false).map Grid.toRows)
private def box12109_15_gram1_left : Option (Grid 12) := box12109_15_gram1_leftRows.map Grid.ofRows
private theorem box12109_15_gram1_left_eq : splitChild? row12109Orientation.signs box12109_15_gram1_run0 0 0 2 3 (78024223401531) false = box12109_15_gram1_left := by decide +kernel

private def box12109_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram1_run0 0 0 2 3 (78024223401531) true).map Grid.toRows)
private def box12109_15_gram1_right : Option (Grid 12) := box12109_15_gram1_rightRows.map Grid.ofRows
private theorem box12109_15_gram1_right_eq : splitChild? row12109Orientation.signs box12109_15_gram1_run0 0 0 2 3 (78024223401531) true = box12109_15_gram1_right := by decide +kernel

private theorem box12109_15_gram2_run : box12109_15_gram1_left.bind (run row12109Orientation.signs 0 0x0) = box12109_15_gram1_left :=
  run_from_zero row12109Orientation.signs 0 box12109_15_gram1_left

private def box12109_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram1_left 0 0 2 8 (-164743236225480) false).map Grid.toRows)
private def box12109_15_gram2_left : Option (Grid 12) := box12109_15_gram2_leftRows.map Grid.ofRows
private theorem box12109_15_gram2_left_eq : splitChild? row12109Orientation.signs box12109_15_gram1_left 0 0 2 8 (-164743236225480) false = box12109_15_gram2_left := by decide +kernel

private def box12109_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram1_left 0 0 2 8 (-164743236225480) true).map Grid.toRows)
private def box12109_15_gram2_right : Option (Grid 12) := box12109_15_gram2_rightRows.map Grid.ofRows
private theorem box12109_15_gram2_right_eq : splitChild? row12109Orientation.signs box12109_15_gram1_left 0 0 2 8 (-164743236225480) true = box12109_15_gram2_right := by decide +kernel

private def box12109_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram2_left.bind (run row12109Orientation.signs 8 0x52833280803232808032328080323280))).map Grid.toRows)
private def box12109_15_gram3_run0 : Option (Grid 12) := box12109_15_gram3_run0Rows.map Grid.ofRows
private theorem box12109_15_gram3_run0_eq : (box12109_15_gram2_left.bind (run row12109Orientation.signs 8 0x52833280803232808032328080323280)) = box12109_15_gram3_run0 := by decide +kernel

private theorem box12109_15_gram3_run : box12109_15_gram2_left.bind (run row12109Orientation.signs 8 0x52833280803232808032328080323280) = box12109_15_gram3_run0 :=
  box12109_15_gram3_run0_eq

def box12109_15_gram3 : Tree 12 := .close 8 0x52833280803232808032328080323280
private theorem box12109_15_gram3_checked : box12109_15_gram3.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box12109_15_gram3_run (by decide +kernel)

private def box12109_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram2_right.bind (run row12109Orientation.signs 2 0x72b6b285))).map Grid.toRows)
private def box12109_15_gram4_run0 : Option (Grid 12) := box12109_15_gram4_run0Rows.map Grid.ofRows
private theorem box12109_15_gram4_run0_eq : (box12109_15_gram2_right.bind (run row12109Orientation.signs 2 0x72b6b285)) = box12109_15_gram4_run0 := by decide +kernel

private theorem box12109_15_gram4_run : box12109_15_gram2_right.bind (run row12109Orientation.signs 2 0x72b6b285) = box12109_15_gram4_run0 :=
  box12109_15_gram4_run0_eq

private def box12109_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram4_run0 0 0 2 3 (53950297677566) false).map Grid.toRows)
private def box12109_15_gram4_left : Option (Grid 12) := box12109_15_gram4_leftRows.map Grid.ofRows
private theorem box12109_15_gram4_left_eq : splitChild? row12109Orientation.signs box12109_15_gram4_run0 0 0 2 3 (53950297677566) false = box12109_15_gram4_left := by decide +kernel

private def box12109_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram4_run0 0 0 2 3 (53950297677566) true).map Grid.toRows)
private def box12109_15_gram4_right : Option (Grid 12) := box12109_15_gram4_rightRows.map Grid.ofRows
private theorem box12109_15_gram4_right_eq : splitChild? row12109Orientation.signs box12109_15_gram4_run0 0 0 2 3 (53950297677566) true = box12109_15_gram4_right := by decide +kernel

private def box12109_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram4_left.bind (run row12109Orientation.signs 4 0x51a2a132a2532130))).map Grid.toRows)
private def box12109_15_gram5_run0 : Option (Grid 12) := box12109_15_gram5_run0Rows.map Grid.ofRows
private theorem box12109_15_gram5_run0_eq : (box12109_15_gram4_left.bind (run row12109Orientation.signs 4 0x51a2a132a2532130)) = box12109_15_gram5_run0 := by decide +kernel

private theorem box12109_15_gram5_run : box12109_15_gram4_left.bind (run row12109Orientation.signs 4 0x51a2a132a2532130) = box12109_15_gram5_run0 :=
  box12109_15_gram5_run0_eq

private def box12109_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram5_run0 0 0 2 8 (-142265425513501) false).map Grid.toRows)
private def box12109_15_gram5_left : Option (Grid 12) := box12109_15_gram5_leftRows.map Grid.ofRows
private theorem box12109_15_gram5_left_eq : splitChild? row12109Orientation.signs box12109_15_gram5_run0 0 0 2 8 (-142265425513501) false = box12109_15_gram5_left := by decide +kernel

private def box12109_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram5_run0 0 0 2 8 (-142265425513501) true).map Grid.toRows)
private def box12109_15_gram5_right : Option (Grid 12) := box12109_15_gram5_rightRows.map Grid.ofRows
private theorem box12109_15_gram5_right_eq : splitChild? row12109Orientation.signs box12109_15_gram5_run0 0 0 2 8 (-142265425513501) true = box12109_15_gram5_right := by decide +kernel

private def box12109_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram5_left.bind (run row12109Orientation.signs 5 0x92b672b6b28572836582))).map Grid.toRows)
private def box12109_15_gram6_run0 : Option (Grid 12) := box12109_15_gram6_run0Rows.map Grid.ofRows
private theorem box12109_15_gram6_run0_eq : (box12109_15_gram5_left.bind (run row12109Orientation.signs 5 0x92b672b6b28572836582)) = box12109_15_gram6_run0 := by decide +kernel

private theorem box12109_15_gram6_run : box12109_15_gram5_left.bind (run row12109Orientation.signs 5 0x92b672b6b28572836582) = box12109_15_gram6_run0 :=
  box12109_15_gram6_run0_eq

private def box12109_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram6_run0 0 0 2 3 (41913334815584) false).map Grid.toRows)
private def box12109_15_gram6_left : Option (Grid 12) := box12109_15_gram6_leftRows.map Grid.ofRows
private theorem box12109_15_gram6_left_eq : splitChild? row12109Orientation.signs box12109_15_gram6_run0 0 0 2 3 (41913334815584) false = box12109_15_gram6_left := by decide +kernel

private def box12109_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram6_run0 0 0 2 3 (41913334815584) true).map Grid.toRows)
private def box12109_15_gram6_right : Option (Grid 12) := box12109_15_gram6_rightRows.map Grid.ofRows
private theorem box12109_15_gram6_right_eq : splitChild? row12109Orientation.signs box12109_15_gram6_run0 0 0 2 3 (41913334815584) true = box12109_15_gram6_right := by decide +kernel

private def box12109_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram6_left.bind (run row12109Orientation.signs 3 0x421051a22130))).map Grid.toRows)
private def box12109_15_gram7_run0 : Option (Grid 12) := box12109_15_gram7_run0Rows.map Grid.ofRows
private theorem box12109_15_gram7_run0_eq : (box12109_15_gram6_left.bind (run row12109Orientation.signs 3 0x421051a22130)) = box12109_15_gram7_run0 := by decide +kernel

private theorem box12109_15_gram7_run : box12109_15_gram6_left.bind (run row12109Orientation.signs 3 0x421051a22130) = box12109_15_gram7_run0 :=
  box12109_15_gram7_run0_eq

private def box12109_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram7_run0 0 0 2 8 (-153504330869491) false).map Grid.toRows)
private def box12109_15_gram7_left : Option (Grid 12) := box12109_15_gram7_leftRows.map Grid.ofRows
private theorem box12109_15_gram7_left_eq : splitChild? row12109Orientation.signs box12109_15_gram7_run0 0 0 2 8 (-153504330869491) false = box12109_15_gram7_left := by decide +kernel

private def box12109_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram7_run0 0 0 2 8 (-153504330869491) true).map Grid.toRows)
private def box12109_15_gram7_right : Option (Grid 12) := box12109_15_gram7_rightRows.map Grid.ofRows
private theorem box12109_15_gram7_right_eq : splitChild? row12109Orientation.signs box12109_15_gram7_run0 0 0 2 8 (-153504330869491) true = box12109_15_gram7_right := by decide +kernel

private def box12109_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram7_left.bind (run row12109Orientation.signs 10 0x632042714297b08263727132927172b6b2857283))).map Grid.toRows)
private def box12109_15_gram8_run0 : Option (Grid 12) := box12109_15_gram8_run0Rows.map Grid.ofRows
private theorem box12109_15_gram8_run0_eq : (box12109_15_gram7_left.bind (run row12109Orientation.signs 10 0x632042714297b08263727132927172b6b2857283)) = box12109_15_gram8_run0 := by decide +kernel

private theorem box12109_15_gram8_run : box12109_15_gram7_left.bind (run row12109Orientation.signs 10 0x632042714297b08263727132927172b6b2857283) = box12109_15_gram8_run0 :=
  box12109_15_gram8_run0_eq

private def box12109_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram8_run0 0 0 2 3 (35894853384593) false).map Grid.toRows)
private def box12109_15_gram8_left : Option (Grid 12) := box12109_15_gram8_leftRows.map Grid.ofRows
private theorem box12109_15_gram8_left_eq : splitChild? row12109Orientation.signs box12109_15_gram8_run0 0 0 2 3 (35894853384593) false = box12109_15_gram8_left := by decide +kernel

private def box12109_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram8_run0 0 0 2 3 (35894853384593) true).map Grid.toRows)
private def box12109_15_gram8_right : Option (Grid 12) := box12109_15_gram8_rightRows.map Grid.ofRows
private theorem box12109_15_gram8_right_eq : splitChild? row12109Orientation.signs box12109_15_gram8_run0 0 0 2 3 (35894853384593) true = box12109_15_gram8_right := by decide +kernel

private def box12109_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram8_left.bind (run row12109Orientation.signs 32 0x76baa63263b2b3726372617276baa6b7b27676baa6b7b3a7a63276baa6b776baa6b776baa372a632632061209174a25360b2a372637291727132b2767283a253a3722130))).map Grid.toRows)
private def box12109_15_gram9_run0 : Option (Grid 12) := box12109_15_gram9_run0Rows.map Grid.ofRows
private theorem box12109_15_gram9_run0_eq : (box12109_15_gram8_left.bind (run row12109Orientation.signs 32 0x76baa63263b2b3726372617276baa6b7b27676baa6b7b3a7a63276baa6b776baa6b776baa372a632632061209174a25360b2a372637291727132b2767283a253a3722130)) = box12109_15_gram9_run0 := by decide +kernel

private def box12109_15_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram9_run0.bind (run row12109Orientation.signs 2 0x76baa632))).map Grid.toRows)
private def box12109_15_gram9_run32 : Option (Grid 12) := box12109_15_gram9_run32Rows.map Grid.ofRows
private theorem box12109_15_gram9_run32_eq : (box12109_15_gram9_run0.bind (run row12109Orientation.signs 2 0x76baa632)) = box12109_15_gram9_run32 := by decide +kernel

private theorem box12109_15_gram9_run : box12109_15_gram8_left.bind (run row12109Orientation.signs 34 0x76baa63263b2b3726372617276baa6b7b27676baa6b7b3a7a63276baa6b776baa6b776baa372a632632061209174a25360b2a372637291727132b2767283a253a3722130) = box12109_15_gram9_run32 :=
  run_from_eq row12109Orientation.signs 32 2 0x76baa63263b2b3726372617276baa6b7b27676baa6b7b3a7a63276baa6b776baa6b776baa372a632632061209174a25360b2a372637291727132b2767283a253a3722130 box12109_15_gram9_run0_eq (box12109_15_gram9_run32_eq)

private def box12109_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram9_run32 0 0 2 8 (-159123783547486) false).map Grid.toRows)
private def box12109_15_gram9_left : Option (Grid 12) := box12109_15_gram9_leftRows.map Grid.ofRows
private theorem box12109_15_gram9_left_eq : splitChild? row12109Orientation.signs box12109_15_gram9_run32 0 0 2 8 (-159123783547486) false = box12109_15_gram9_left := by decide +kernel

private def box12109_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram9_run32 0 0 2 8 (-159123783547486) true).map Grid.toRows)
private def box12109_15_gram9_right : Option (Grid 12) := box12109_15_gram9_rightRows.map Grid.ofRows
private theorem box12109_15_gram9_right_eq : splitChild? row12109Orientation.signs box12109_15_gram9_run32 0 0 2 8 (-159123783547486) true = box12109_15_gram9_right := by decide +kernel

private def box12109_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram9_left.bind (run row12109Orientation.signs 32 0x719691a4978393829362613276919271632176baa9b7a6b792b6619463b2b3729172b962a632a132613264719271b2766194917476b263b2b372a3726372917271326132b2767283))).map Grid.toRows)
private def box12109_15_gram10_run0 : Option (Grid 12) := box12109_15_gram10_run0Rows.map Grid.ofRows
private theorem box12109_15_gram10_run0_eq : (box12109_15_gram9_left.bind (run row12109Orientation.signs 32 0x719691a4978393829362613276919271632176baa9b7a6b792b6619463b2b3729172b962a632a132613264719271b2766194917476b263b2b372a3726372917271326132b2767283)) = box12109_15_gram10_run0 := by decide +kernel

private def box12109_15_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram10_run0.bind (run row12109Orientation.signs 4 0x719691a497839382))).map Grid.toRows)
private def box12109_15_gram10_run32 : Option (Grid 12) := box12109_15_gram10_run32Rows.map Grid.ofRows
private theorem box12109_15_gram10_run32_eq : (box12109_15_gram10_run0.bind (run row12109Orientation.signs 4 0x719691a497839382)) = box12109_15_gram10_run32 := by decide +kernel

private theorem box12109_15_gram10_run : box12109_15_gram9_left.bind (run row12109Orientation.signs 36 0x719691a4978393829362613276919271632176baa9b7a6b792b6619463b2b3729172b962a632a132613264719271b2766194917476b263b2b372a3726372917271326132b2767283) = box12109_15_gram10_run32 :=
  run_from_eq row12109Orientation.signs 32 4 0x719691a4978393829362613276919271632176baa9b7a6b792b6619463b2b3729172b962a632a132613264719271b2766194917476b263b2b372a3726372917271326132b2767283 box12109_15_gram10_run0_eq (box12109_15_gram10_run32_eq)

def box12109_15_gram10 : Tree 12 := .close 36 0x719691a4978393829362613276919271632176baa9b7a6b792b6619463b2b3729172b962a632a132613264719271b2766194917476b263b2b372a3726372917271326132b2767283
private theorem box12109_15_gram10_checked : box12109_15_gram10.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box12109_15_gram10_run (by decide +kernel)

private def box12109_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram9_right.bind (run row12109Orientation.signs 32 0xb372b362b2616321619791a4619463726172b13276baa9b7a6b7b276b372b962a632a132927176baa6b7b276b1a491a46382a63276baa9b7a653b4a2869265826382a372b962a632a13292719174a25386b263b28692b372a372917286327132927192b672b6b276b285a2535382))).map Grid.toRows)
private def box12109_15_gram11_run0 : Option (Grid 12) := box12109_15_gram11_run0Rows.map Grid.ofRows
private theorem box12109_15_gram11_run0_eq : (box12109_15_gram9_right.bind (run row12109Orientation.signs 32 0xb372b362b2616321619791a4619463726172b13276baa9b7a6b7b276b372b962a632a132927176baa6b7b276b1a491a46382a63276baa9b7a653b4a2869265826382a372b962a632a13292719174a25386b263b28692b372a372917286327132927192b672b6b276b285a2535382)) = box12109_15_gram11_run0 := by decide +kernel

private def box12109_15_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram11_run0.bind (run row12109Orientation.signs 23 0xb372b362b2616321619791a4619463726172b13276baa9b7a6b7b276b372b962a632a132927176baa6b7b276b1a4))).map Grid.toRows)
private def box12109_15_gram11_run32 : Option (Grid 12) := box12109_15_gram11_run32Rows.map Grid.ofRows
private theorem box12109_15_gram11_run32_eq : (box12109_15_gram11_run0.bind (run row12109Orientation.signs 23 0xb372b362b2616321619791a4619463726172b13276baa9b7a6b7b276b372b962a632a132927176baa6b7b276b1a4)) = box12109_15_gram11_run32 := by decide +kernel

private theorem box12109_15_gram11_run : box12109_15_gram9_right.bind (run row12109Orientation.signs 55 0xb372b362b2616321619791a4619463726172b13276baa9b7a6b7b276b372b962a632a132927176baa6b7b276b1a491a46382a63276baa9b7a653b4a2869265826382a372b962a632a13292719174a25386b263b28692b372a372917286327132927192b672b6b276b285a2535382) = box12109_15_gram11_run32 :=
  run_from_eq row12109Orientation.signs 32 23 0xb372b362b2616321619791a4619463726172b13276baa9b7a6b7b276b372b962a632a132927176baa6b7b276b1a491a46382a63276baa9b7a653b4a2869265826382a372b962a632a13292719174a25386b263b28692b372a372917286327132927192b672b6b276b285a2535382 box12109_15_gram11_run0_eq (box12109_15_gram11_run32_eq)

def box12109_15_gram11 : Tree 12 := .close 55 0xb372b362b2616321619791a4619463726172b13276baa9b7a6b7b276b372b962a632a132927176baa6b7b276b1a491a46382a63276baa9b7a653b4a2869265826382a372b962a632a13292719174a25386b263b28692b372a372917286327132927192b672b6b276b285a2535382
private theorem box12109_15_gram11_checked : box12109_15_gram11.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram9_right = true :=
  Tree.checkToFrom_close_eq box12109_15_gram11_run (by decide +kernel)

def box12109_15_gram9 : Tree 12 := .split 34 0x76baa63263b2b3726372617276baa6b7b27676baa6b7b3a7a63276baa6b776baa6b776baa372a632632061209174a25360b2a372637291727132b2767283a253a3722130 2 8 (-159123783547486) box12109_15_gram10 box12109_15_gram11
private theorem box12109_15_gram9_checked : box12109_15_gram9.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram8_left = true :=
  Tree.checkToFrom_split_eq box12109_15_gram9_run box12109_15_gram9_left_eq box12109_15_gram9_right_eq box12109_15_gram10_checked box12109_15_gram11_checked

private def box12109_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram8_right.bind (run row12109Orientation.signs 11 0x72b67621619491747283917264327132427143212130))).map Grid.toRows)
private def box12109_15_gram12_run0 : Option (Grid 12) := box12109_15_gram12_run0Rows.map Grid.ofRows
private theorem box12109_15_gram12_run0_eq : (box12109_15_gram8_right.bind (run row12109Orientation.signs 11 0x72b67621619491747283917264327132427143212130)) = box12109_15_gram12_run0 := by decide +kernel

private theorem box12109_15_gram12_run : box12109_15_gram8_right.bind (run row12109Orientation.signs 11 0x72b67621619491747283917264327132427143212130) = box12109_15_gram12_run0 :=
  box12109_15_gram12_run0_eq

def box12109_15_gram12 : Tree 12 := .close 11 0x72b67621619491747283917264327132427143212130
private theorem box12109_15_gram12_checked : box12109_15_gram12.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box12109_15_gram12_run (by decide +kernel)

def box12109_15_gram8 : Tree 12 := .split 10 0x632042714297b08263727132927172b6b2857283 2 3 (35894853384593) box12109_15_gram9 box12109_15_gram12
private theorem box12109_15_gram8_checked : box12109_15_gram8.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box12109_15_gram8_run box12109_15_gram8_left_eq box12109_15_gram8_right_eq box12109_15_gram9_checked box12109_15_gram12_checked

private def box12109_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram7_right.bind (run row12109Orientation.signs 4 0xa25392b6b2857283))).map Grid.toRows)
private def box12109_15_gram13_run0 : Option (Grid 12) := box12109_15_gram13_run0Rows.map Grid.ofRows
private theorem box12109_15_gram13_run0_eq : (box12109_15_gram7_right.bind (run row12109Orientation.signs 4 0xa25392b6b2857283)) = box12109_15_gram13_run0 := by decide +kernel

private theorem box12109_15_gram13_run : box12109_15_gram7_right.bind (run row12109Orientation.signs 4 0xa25392b6b2857283) = box12109_15_gram13_run0 :=
  box12109_15_gram13_run0_eq

private def box12109_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram13_run0 0 0 2 3 (35894853384593) false).map Grid.toRows)
private def box12109_15_gram13_left : Option (Grid 12) := box12109_15_gram13_leftRows.map Grid.ofRows
private theorem box12109_15_gram13_left_eq : splitChild? row12109Orientation.signs box12109_15_gram13_run0 0 0 2 3 (35894853384593) false = box12109_15_gram13_left := by decide +kernel

private def box12109_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram13_run0 0 0 2 3 (35894853384593) true).map Grid.toRows)
private def box12109_15_gram13_right : Option (Grid 12) := box12109_15_gram13_rightRows.map Grid.ofRows
private theorem box12109_15_gram13_right_eq : splitChild? row12109Orientation.signs box12109_15_gram13_run0 0 0 2 3 (35894853384593) true = box12109_15_gram13_right := by decide +kernel

private def box12109_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram13_left.bind (run row12109Orientation.signs 32 0x746274324271431076baa6b772b642966472a632762176baa6b792b672b64296b285619491746472a3726372743276b1403176214310619464729172617276b140314310b8a792b6b285b1a46194917464726172a832a6326432a1324031431076bab8a7a253b4a274a26482a3726372a832a632b1324271403184bab1a7a25376b243a28692b372a3726372437291726152a832a13271325132927142714210429791747283a2535382a37291727132927121306320))).map Grid.toRows)
private def box12109_15_gram14_run0 : Option (Grid 12) := box12109_15_gram14_run0Rows.map Grid.ofRows
private theorem box12109_15_gram14_run0_eq : (box12109_15_gram13_left.bind (run row12109Orientation.signs 32 0x746274324271431076baa6b772b642966472a632762176baa6b792b672b64296b285619491746472a3726372743276b1403176214310619464729172617276b140314310b8a792b6b285b1a46194917464726172a832a6326432a1324031431076bab8a7a253b4a274a26482a3726372a832a632b1324271403184bab1a7a25376b243a28692b372a3726372437291726152a832a13271325132927142714210429791747283a2535382a37291727132927121306320)) = box12109_15_gram14_run0 := by decide +kernel

private def box12109_15_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram14_run0.bind (run row12109Orientation.signs 32 0x746274324271431076baa6b772b642966472a632762176baa6b792b672b64296b285619491746472a3726372743276b1403176214310619464729172617276b140314310b8a792b6b285b1a46194917464726172a832a6326432a1324031431076bab8a7a253b4a274a26482a3726372a832a632b132))).map Grid.toRows)
private def box12109_15_gram14_run32 : Option (Grid 12) := box12109_15_gram14_run32Rows.map Grid.ofRows
private theorem box12109_15_gram14_run32_eq : (box12109_15_gram14_run0.bind (run row12109Orientation.signs 32 0x746274324271431076baa6b772b642966472a632762176baa6b792b672b64296b285619491746472a3726372743276b1403176214310619464729172617276b140314310b8a792b6b285b1a46194917464726172a832a6326432a1324031431076bab8a7a253b4a274a26482a3726372a832a632b132)) = box12109_15_gram14_run32 := by decide +kernel

private def box12109_15_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram14_run32.bind (run row12109Orientation.signs 27 0x746274324271431076baa6b772b642966472a632762176baa6b792b672b64296b285619491746472a3726372743276b1403176214310))).map Grid.toRows)
private def box12109_15_gram14_run64 : Option (Grid 12) := box12109_15_gram14_run64Rows.map Grid.ofRows
private theorem box12109_15_gram14_run64_eq : (box12109_15_gram14_run32.bind (run row12109Orientation.signs 27 0x746274324271431076baa6b772b642966472a632762176baa6b792b672b64296b285619491746472a3726372743276b1403176214310)) = box12109_15_gram14_run64 := by decide +kernel

private theorem box12109_15_gram14_run : box12109_15_gram13_left.bind (run row12109Orientation.signs 91 0x746274324271431076baa6b772b642966472a632762176baa6b792b672b64296b285619491746472a3726372743276b1403176214310619464729172617276b140314310b8a792b6b285b1a46194917464726172a832a6326432a1324031431076bab8a7a253b4a274a26482a3726372a832a632b1324271403184bab1a7a25376b243a28692b372a3726372437291726152a832a13271325132927142714210429791747283a2535382a37291727132927121306320) = box12109_15_gram14_run64 :=
  run_from_eq row12109Orientation.signs 32 59 0x746274324271431076baa6b772b642966472a632762176baa6b792b672b64296b285619491746472a3726372743276b1403176214310619464729172617276b140314310b8a792b6b285b1a46194917464726172a832a6326432a1324031431076bab8a7a253b4a274a26482a3726372a832a632b1324271403184bab1a7a25376b243a28692b372a3726372437291726152a832a13271325132927142714210429791747283a2535382a37291727132927121306320 box12109_15_gram14_run0_eq (run_from_eq row12109Orientation.signs 32 27 0x746274324271431076baa6b772b642966472a632762176baa6b792b672b64296b285619491746472a3726372743276b1403176214310619464729172617276b140314310b8a792b6b285b1a46194917464726172a832a6326432a1324031431076bab8a7a253b4a274a26482a3726372a832a632b132 box12109_15_gram14_run32_eq (box12109_15_gram14_run64_eq))

def box12109_15_gram14 : Tree 12 := .close 91 0x746274324271431076baa6b772b642966472a632762176baa6b792b672b64296b285619491746472a3726372743276b1403176214310619464729172617276b140314310b8a792b6b285b1a46194917464726172a832a6326432a1324031431076bab8a7a253b4a274a26482a3726372a832a632b1324271403184bab1a7a25376b243a28692b372a3726372437291726152a832a13271325132927142714210429791747283a2535382a37291727132927121306320
private theorem box12109_15_gram14_checked : box12109_15_gram14.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box12109_15_gram14_run (by decide +kernel)

private def box12109_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram13_right.bind (run row12109Orientation.signs 14 0x72b67621619491746482917284524271429772838692713292712130))).map Grid.toRows)
private def box12109_15_gram15_run0 : Option (Grid 12) := box12109_15_gram15_run0Rows.map Grid.ofRows
private theorem box12109_15_gram15_run0_eq : (box12109_15_gram13_right.bind (run row12109Orientation.signs 14 0x72b67621619491746482917284524271429772838692713292712130)) = box12109_15_gram15_run0 := by decide +kernel

private theorem box12109_15_gram15_run : box12109_15_gram13_right.bind (run row12109Orientation.signs 14 0x72b67621619491746482917284524271429772838692713292712130) = box12109_15_gram15_run0 :=
  box12109_15_gram15_run0_eq

def box12109_15_gram15 : Tree 12 := .close 14 0x72b67621619491746482917284524271429772838692713292712130
private theorem box12109_15_gram15_checked : box12109_15_gram15.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box12109_15_gram15_run (by decide +kernel)

def box12109_15_gram13 : Tree 12 := .split 4 0xa25392b6b2857283 2 3 (35894853384593) box12109_15_gram14 box12109_15_gram15
private theorem box12109_15_gram13_checked : box12109_15_gram13.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box12109_15_gram13_run box12109_15_gram13_left_eq box12109_15_gram13_right_eq box12109_15_gram14_checked box12109_15_gram15_checked

def box12109_15_gram7 : Tree 12 := .split 3 0x421051a22130 2 8 (-153504330869491) box12109_15_gram8 box12109_15_gram13
private theorem box12109_15_gram7_checked : box12109_15_gram7.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box12109_15_gram7_run box12109_15_gram7_left_eq box12109_15_gram7_right_eq box12109_15_gram8_checked box12109_15_gram13_checked

private def box12109_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram6_right.bind (run row12109Orientation.signs 32 0xb172b162b27172b6b296b1a4a1946194762164b9a9b76194b4a2b9629271427164b9b2969174b4a29172b962a1327132927142714297b27691747283a25361527132513292712130))).map Grid.toRows)
private def box12109_15_gram16_run0 : Option (Grid 12) := box12109_15_gram16_run0Rows.map Grid.ofRows
private theorem box12109_15_gram16_run0_eq : (box12109_15_gram6_right.bind (run row12109Orientation.signs 32 0xb172b162b27172b6b296b1a4a1946194762164b9a9b76194b4a2b9629271427164b9b2969174b4a29172b962a1327132927142714297b27691747283a25361527132513292712130)) = box12109_15_gram16_run0 := by decide +kernel

private def box12109_15_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram16_run0.bind (run row12109Orientation.signs 4 0xb172b162b27172b6))).map Grid.toRows)
private def box12109_15_gram16_run32 : Option (Grid 12) := box12109_15_gram16_run32Rows.map Grid.ofRows
private theorem box12109_15_gram16_run32_eq : (box12109_15_gram16_run0.bind (run row12109Orientation.signs 4 0xb172b162b27172b6)) = box12109_15_gram16_run32 := by decide +kernel

private theorem box12109_15_gram16_run : box12109_15_gram6_right.bind (run row12109Orientation.signs 36 0xb172b162b27172b6b296b1a4a1946194762164b9a9b76194b4a2b9629271427164b9b2969174b4a29172b962a1327132927142714297b27691747283a25361527132513292712130) = box12109_15_gram16_run32 :=
  run_from_eq row12109Orientation.signs 32 4 0xb172b162b27172b6b296b1a4a1946194762164b9a9b76194b4a2b9629271427164b9b2969174b4a29172b962a1327132927142714297b27691747283a25361527132513292712130 box12109_15_gram16_run0_eq (box12109_15_gram16_run32_eq)

def box12109_15_gram16 : Tree 12 := .close 36 0xb172b162b27172b6b296b1a4a1946194762164b9a9b76194b4a2b9629271427164b9b2969174b4a29172b962a1327132927142714297b27691747283a25361527132513292712130
private theorem box12109_15_gram16_checked : box12109_15_gram16.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box12109_15_gram16_run (by decide +kernel)

def box12109_15_gram6 : Tree 12 := .split 5 0x92b672b6b28572836582 2 3 (41913334815584) box12109_15_gram7 box12109_15_gram16
private theorem box12109_15_gram6_checked : box12109_15_gram6.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box12109_15_gram6_run box12109_15_gram6_left_eq box12109_15_gram6_right_eq box12109_15_gram7_checked box12109_15_gram16_checked

private theorem box12109_15_gram17_run : box12109_15_gram5_right.bind (run row12109Orientation.signs 0 0x0) = box12109_15_gram5_right :=
  run_from_zero row12109Orientation.signs 0 box12109_15_gram5_right

private def box12109_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram5_right 0 0 2 3 (41913334815584) false).map Grid.toRows)
private def box12109_15_gram17_left : Option (Grid 12) := box12109_15_gram17_leftRows.map Grid.ofRows
private theorem box12109_15_gram17_left_eq : splitChild? row12109Orientation.signs box12109_15_gram5_right 0 0 2 3 (41913334815584) false = box12109_15_gram17_left := by decide +kernel

private def box12109_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram5_right 0 0 2 3 (41913334815584) true).map Grid.toRows)
private def box12109_15_gram17_right : Option (Grid 12) := box12109_15_gram17_rightRows.map Grid.ofRows
private theorem box12109_15_gram17_right_eq : splitChild? row12109Orientation.signs box12109_15_gram5_right 0 0 2 3 (41913334815584) true = box12109_15_gram17_right := by decide +kernel

private def box12109_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram17_left.bind (run row12109Orientation.signs 6 0x42979271728351a2a1322130))).map Grid.toRows)
private def box12109_15_gram18_run0 : Option (Grid 12) := box12109_15_gram18_run0Rows.map Grid.ofRows
private theorem box12109_15_gram18_run0_eq : (box12109_15_gram17_left.bind (run row12109Orientation.signs 6 0x42979271728351a2a1322130)) = box12109_15_gram18_run0 := by decide +kernel

private theorem box12109_15_gram18_run : box12109_15_gram17_left.bind (run row12109Orientation.signs 6 0x42979271728351a2a1322130) = box12109_15_gram18_run0 :=
  box12109_15_gram18_run0_eq

private def box12109_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram18_run0 0 0 2 8 (-131026520157511) false).map Grid.toRows)
private def box12109_15_gram18_left : Option (Grid 12) := box12109_15_gram18_leftRows.map Grid.ofRows
private theorem box12109_15_gram18_left_eq : splitChild? row12109Orientation.signs box12109_15_gram18_run0 0 0 2 8 (-131026520157511) false = box12109_15_gram18_left := by decide +kernel

private def box12109_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram18_run0 0 0 2 8 (-131026520157511) true).map Grid.toRows)
private def box12109_15_gram18_right : Option (Grid 12) := box12109_15_gram18_rightRows.map Grid.ofRows
private theorem box12109_15_gram18_right_eq : splitChild? row12109Orientation.signs box12109_15_gram18_run0 0 0 2 8 (-131026520157511) true = box12109_15_gram18_right := by decide +kernel

private def box12109_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram18_left.bind (run row12109Orientation.signs 27 0xa032a04140314310b1a476b2b4a2b372403192b6b285a2854372807381536152a132513270324271b8a742a77283a25365825382a832))).map Grid.toRows)
private def box12109_15_gram19_run0 : Option (Grid 12) := box12109_15_gram19_run0Rows.map Grid.ofRows
private theorem box12109_15_gram19_run0_eq : (box12109_15_gram18_left.bind (run row12109Orientation.signs 27 0xa032a04140314310b1a476b2b4a2b372403192b6b285a2854372807381536152a132513270324271b8a742a77283a25365825382a832)) = box12109_15_gram19_run0 := by decide +kernel

private theorem box12109_15_gram19_run : box12109_15_gram18_left.bind (run row12109Orientation.signs 27 0xa032a04140314310b1a476b2b4a2b372403192b6b285a2854372807381536152a132513270324271b8a742a77283a25365825382a832) = box12109_15_gram19_run0 :=
  box12109_15_gram19_run0_eq

private def box12109_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram19_run0 0 0 2 3 (35894853384593) false).map Grid.toRows)
private def box12109_15_gram19_left : Option (Grid 12) := box12109_15_gram19_leftRows.map Grid.ofRows
private theorem box12109_15_gram19_left_eq : splitChild? row12109Orientation.signs box12109_15_gram19_run0 0 0 2 3 (35894853384593) false = box12109_15_gram19_left := by decide +kernel

private def box12109_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram19_run0 0 0 2 3 (35894853384593) true).map Grid.toRows)
private def box12109_15_gram19_right : Option (Grid 12) := box12109_15_gram19_rightRows.map Grid.ofRows
private theorem box12109_15_gram19_right_eq : splitChild? row12109Orientation.signs box12109_15_gram19_run0 0 0 2 3 (35894853384593) true = box12109_15_gram19_right := by decide +kernel

private def box12109_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram19_left.bind (run row12109Orientation.signs 32 0x7264427372436472743276b14231762143104276b1a461944372917261726432b132a13276b1423140314310b4a7b2a792b6a285b1a46194917476b263b274a26472b372a37263724372b1726172a8327432b132a1327132427140314310b2a742a7a387a28572834372a83271324271403121304310))).map Grid.toRows)
private def box12109_15_gram20_run0 : Option (Grid 12) := box12109_15_gram20_run0Rows.map Grid.ofRows
private theorem box12109_15_gram20_run0_eq : (box12109_15_gram19_left.bind (run row12109Orientation.signs 32 0x7264427372436472743276b14231762143104276b1a461944372917261726432b132a13276b1423140314310b4a7b2a792b6a285b1a46194917476b263b274a26472b372a37263724372b1726172a8327432b132a1327132427140314310b2a742a7a387a28572834372a83271324271403121304310)) = box12109_15_gram20_run0 := by decide +kernel

private def box12109_15_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram20_run0.bind (run row12109Orientation.signs 27 0x7264427372436472743276b14231762143104276b1a461944372917261726432b132a13276b1423140314310b4a7b2a792b6a285b1a4))).map Grid.toRows)
private def box12109_15_gram20_run32 : Option (Grid 12) := box12109_15_gram20_run32Rows.map Grid.ofRows
private theorem box12109_15_gram20_run32_eq : (box12109_15_gram20_run0.bind (run row12109Orientation.signs 27 0x7264427372436472743276b14231762143104276b1a461944372917261726432b132a13276b1423140314310b4a7b2a792b6a285b1a4)) = box12109_15_gram20_run32 := by decide +kernel

private theorem box12109_15_gram20_run : box12109_15_gram19_left.bind (run row12109Orientation.signs 59 0x7264427372436472743276b14231762143104276b1a461944372917261726432b132a13276b1423140314310b4a7b2a792b6a285b1a46194917476b263b274a26472b372a37263724372b1726172a8327432b132a1327132427140314310b2a742a7a387a28572834372a83271324271403121304310) = box12109_15_gram20_run32 :=
  run_from_eq row12109Orientation.signs 32 27 0x7264427372436472743276b14231762143104276b1a461944372917261726432b132a13276b1423140314310b4a7b2a792b6a285b1a46194917476b263b274a26472b372a37263724372b1726172a8327432b132a1327132427140314310b2a742a7a387a28572834372a83271324271403121304310 box12109_15_gram20_run0_eq (box12109_15_gram20_run32_eq)

def box12109_15_gram20 : Tree 12 := .close 59 0x7264427372436472743276b14231762143104276b1a461944372917261726432b132a13276b1423140314310b4a7b2a792b6a285b1a46194917476b263b274a26472b372a37263724372b1726172a8327432b132a1327132427140314310b2a742a7a387a28572834372a83271324271403121304310
private theorem box12109_15_gram20_checked : box12109_15_gram20.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box12109_15_gram20_run (by decide +kernel)

private def box12109_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram19_right.bind (run row12109Orientation.signs 20 0x21b6b1a46194a1749174b4a274a2648291826182b17261728432b13281327132423184a021304310))).map Grid.toRows)
private def box12109_15_gram21_run0 : Option (Grid 12) := box12109_15_gram21_run0Rows.map Grid.ofRows
private theorem box12109_15_gram21_run0_eq : (box12109_15_gram19_right.bind (run row12109Orientation.signs 20 0x21b6b1a46194a1749174b4a274a2648291826182b17261728432b13281327132423184a021304310)) = box12109_15_gram21_run0 := by decide +kernel

private theorem box12109_15_gram21_run : box12109_15_gram19_right.bind (run row12109Orientation.signs 20 0x21b6b1a46194a1749174b4a274a2648291826182b17261728432b13281327132423184a021304310) = box12109_15_gram21_run0 :=
  box12109_15_gram21_run0_eq

def box12109_15_gram21 : Tree 12 := .close 20 0x21b6b1a46194a1749174b4a274a2648291826182b17261728432b13281327132423184a021304310
private theorem box12109_15_gram21_checked : box12109_15_gram21.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box12109_15_gram21_run (by decide +kernel)

def box12109_15_gram19 : Tree 12 := .split 27 0xa032a04140314310b1a476b2b4a2b372403192b6b285a2854372807381536152a132513270324271b8a742a77283a25365825382a832 2 3 (35894853384593) box12109_15_gram20 box12109_15_gram21
private theorem box12109_15_gram19_checked : box12109_15_gram19.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box12109_15_gram19_run box12109_15_gram19_left_eq box12109_15_gram19_right_eq box12109_15_gram20_checked box12109_15_gram21_checked

private def box12109_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram18_right.bind (run row12109Orientation.signs 32 0x326442734263724363b264828672b372637243727642843274324310b2a742a7b285a285a87474838473427372436482a8328432743240314310b8a742314031a84043104372a032a04142314031431076b2a132403174a243a24372427184a742a74297a387b285a2857283a832))).map Grid.toRows)
private def box12109_15_gram22_run0 : Option (Grid 12) := box12109_15_gram22_run0Rows.map Grid.ofRows
private theorem box12109_15_gram22_run0_eq : (box12109_15_gram18_right.bind (run row12109Orientation.signs 32 0x326442734263724363b264828672b372637243727642843274324310b2a742a7b285a285a87474838473427372436482a8328432743240314310b8a742314031a84043104372a032a04142314031431076b2a132403174a243a24372427184a742a74297a387b285a2857283a832)) = box12109_15_gram22_run0 := by decide +kernel

private def box12109_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram22_run0.bind (run row12109Orientation.signs 23 0x326442734263724363b264828672b372637243727642843274324310b2a742a7b285a285a8747483847342737243))).map Grid.toRows)
private def box12109_15_gram22_run32 : Option (Grid 12) := box12109_15_gram22_run32Rows.map Grid.ofRows
private theorem box12109_15_gram22_run32_eq : (box12109_15_gram22_run0.bind (run row12109Orientation.signs 23 0x326442734263724363b264828672b372637243727642843274324310b2a742a7b285a285a8747483847342737243)) = box12109_15_gram22_run32 := by decide +kernel

private theorem box12109_15_gram22_run : box12109_15_gram18_right.bind (run row12109Orientation.signs 55 0x326442734263724363b264828672b372637243727642843274324310b2a742a7b285a285a87474838473427372436482a8328432743240314310b8a742314031a84043104372a032a04142314031431076b2a132403174a243a24372427184a742a74297a387b285a2857283a832) = box12109_15_gram22_run32 :=
  run_from_eq row12109Orientation.signs 32 23 0x326442734263724363b264828672b372637243727642843274324310b2a742a7b285a285a87474838473427372436482a8328432743240314310b8a742314031a84043104372a032a04142314031431076b2a132403174a243a24372427184a742a74297a387b285a2857283a832 box12109_15_gram22_run0_eq (box12109_15_gram22_run32_eq)

def box12109_15_gram22 : Tree 12 := .close 55 0x326442734263724363b264828672b372637243727642843274324310b2a742a7b285a285a87474838473427372436482a8328432743240314310b8a742314031a84043104372a032a04142314031431076b2a132403174a243a24372427184a742a74297a387b285a2857283a832
private theorem box12109_15_gram22_checked : box12109_15_gram22.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box12109_15_gram22_run (by decide +kernel)

def box12109_15_gram18 : Tree 12 := .split 6 0x42979271728351a2a1322130 2 8 (-131026520157511) box12109_15_gram19 box12109_15_gram22
private theorem box12109_15_gram18_checked : box12109_15_gram18.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box12109_15_gram18_run box12109_15_gram18_left_eq box12109_15_gram18_right_eq box12109_15_gram19_checked box12109_15_gram22_checked

private def box12109_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram17_right.bind (run row12109Orientation.signs 6 0x43a242979271728361522130))).map Grid.toRows)
private def box12109_15_gram23_run0 : Option (Grid 12) := box12109_15_gram23_run0Rows.map Grid.ofRows
private theorem box12109_15_gram23_run0_eq : (box12109_15_gram17_right.bind (run row12109Orientation.signs 6 0x43a242979271728361522130)) = box12109_15_gram23_run0 := by decide +kernel

private theorem box12109_15_gram23_run : box12109_15_gram17_right.bind (run row12109Orientation.signs 6 0x43a242979271728361522130) = box12109_15_gram23_run0 :=
  box12109_15_gram23_run0_eq

private def box12109_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram23_run0 0 0 2 8 (-131026520157511) false).map Grid.toRows)
private def box12109_15_gram23_left : Option (Grid 12) := box12109_15_gram23_leftRows.map Grid.ofRows
private theorem box12109_15_gram23_left_eq : splitChild? row12109Orientation.signs box12109_15_gram23_run0 0 0 2 8 (-131026520157511) false = box12109_15_gram23_left := by decide +kernel

private def box12109_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram23_run0 0 0 2 8 (-131026520157511) true).map Grid.toRows)
private def box12109_15_gram23_right : Option (Grid 12) := box12109_15_gram23_rightRows.map Grid.ofRows
private theorem box12109_15_gram23_right_eq : splitChild? row12109Orientation.signs box12109_15_gram23_run0 0 0 2 8 (-131026520157511) true = box12109_15_gram23_right := by decide +kernel

private def box12109_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram23_left.bind (run row12109Orientation.signs 22 0x742142a772b642717621619491749172645271324271728365827285869275327132927192b672b6b2857283))).map Grid.toRows)
private def box12109_15_gram24_run0 : Option (Grid 12) := box12109_15_gram24_run0Rows.map Grid.ofRows
private theorem box12109_15_gram24_run0_eq : (box12109_15_gram23_left.bind (run row12109Orientation.signs 22 0x742142a772b642717621619491749172645271324271728365827285869275327132927192b672b6b2857283)) = box12109_15_gram24_run0 := by decide +kernel

private theorem box12109_15_gram24_run : box12109_15_gram23_left.bind (run row12109Orientation.signs 22 0x742142a772b642717621619491749172645271324271728365827285869275327132927192b672b6b2857283) = box12109_15_gram24_run0 :=
  box12109_15_gram24_run0_eq

def box12109_15_gram24 : Tree 12 := .close 22 0x742142a772b642717621619491749172645271324271728365827285869275327132927192b672b6b2857283
private theorem box12109_15_gram24_checked : box12109_15_gram24.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram23_left = true :=
  Tree.checkToFrom_close_eq box12109_15_gram24_run (by decide +kernel)

private def box12109_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram23_right.bind (run row12109Orientation.signs 32 0xb162b132b271b261b296b1a461949274a17491742174b453724374a264825482b372b96284526152a132713251324271432142a7b285a285728365825382a832))).map Grid.toRows)
private def box12109_15_gram25_run0 : Option (Grid 12) := box12109_15_gram25_run0Rows.map Grid.ofRows
private theorem box12109_15_gram25_run0_eq : (box12109_15_gram23_right.bind (run row12109Orientation.signs 32 0xb162b132b271b261b296b1a461949274a17491742174b453724374a264825482b372b96284526152a132713251324271432142a7b285a285728365825382a832)) = box12109_15_gram25_run0 := by decide +kernel

private theorem box12109_15_gram25_run : box12109_15_gram23_right.bind (run row12109Orientation.signs 32 0xb162b132b271b261b296b1a461949274a17491742174b453724374a264825482b372b96284526152a132713251324271432142a7b285a285728365825382a832) = box12109_15_gram25_run0 :=
  box12109_15_gram25_run0_eq

def box12109_15_gram25 : Tree 12 := .close 32 0xb162b132b271b261b296b1a461949274a17491742174b453724374a264825482b372b96284526152a132713251324271432142a7b285a285728365825382a832
private theorem box12109_15_gram25_checked : box12109_15_gram25.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram23_right = true :=
  Tree.checkToFrom_close_eq box12109_15_gram25_run (by decide +kernel)

def box12109_15_gram23 : Tree 12 := .split 6 0x43a242979271728361522130 2 8 (-131026520157511) box12109_15_gram24 box12109_15_gram25
private theorem box12109_15_gram23_checked : box12109_15_gram23.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box12109_15_gram23_run box12109_15_gram23_left_eq box12109_15_gram23_right_eq box12109_15_gram24_checked box12109_15_gram25_checked

def box12109_15_gram17 : Tree 12 := .split 0 0x0 2 3 (41913334815584) box12109_15_gram18 box12109_15_gram23
private theorem box12109_15_gram17_checked : box12109_15_gram17.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box12109_15_gram17_run box12109_15_gram17_left_eq box12109_15_gram17_right_eq box12109_15_gram18_checked box12109_15_gram23_checked

def box12109_15_gram5 : Tree 12 := .split 4 0x51a2a132a2532130 2 8 (-142265425513501) box12109_15_gram6 box12109_15_gram17
private theorem box12109_15_gram5_checked : box12109_15_gram5.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box12109_15_gram5_run box12109_15_gram5_left_eq box12109_15_gram5_right_eq box12109_15_gram6_checked box12109_15_gram17_checked

private def box12109_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram4_right.bind (run row12109Orientation.signs 7 0x4297927151a472834253a1322130))).map Grid.toRows)
private def box12109_15_gram26_run0 : Option (Grid 12) := box12109_15_gram26_run0Rows.map Grid.ofRows
private theorem box12109_15_gram26_run0_eq : (box12109_15_gram4_right.bind (run row12109Orientation.signs 7 0x4297927151a472834253a1322130)) = box12109_15_gram26_run0 := by decide +kernel

private theorem box12109_15_gram26_run : box12109_15_gram4_right.bind (run row12109Orientation.signs 7 0x4297927151a472834253a1322130) = box12109_15_gram26_run0 :=
  box12109_15_gram26_run0_eq

private def box12109_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram26_run0 0 0 2 8 (-142265425513501) false).map Grid.toRows)
private def box12109_15_gram26_left : Option (Grid 12) := box12109_15_gram26_leftRows.map Grid.ofRows
private theorem box12109_15_gram26_left_eq : splitChild? row12109Orientation.signs box12109_15_gram26_run0 0 0 2 8 (-142265425513501) false = box12109_15_gram26_left := by decide +kernel

private def box12109_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram26_run0 0 0 2 8 (-142265425513501) true).map Grid.toRows)
private def box12109_15_gram26_right : Option (Grid 12) := box12109_15_gram26_rightRows.map Grid.ofRows
private theorem box12109_15_gram26_right_eq : splitChild? row12109Orientation.signs box12109_15_gram26_run0 0 0 2 8 (-142265425513501) true = box12109_15_gram26_right := by decide +kernel

private def box12109_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram26_left.bind (run row12109Orientation.signs 16 0x72b67621619464b9b4a29172b9629271427192b672b6b276b285728371838132))).map Grid.toRows)
private def box12109_15_gram27_run0 : Option (Grid 12) := box12109_15_gram27_run0Rows.map Grid.ofRows
private theorem box12109_15_gram27_run0_eq : (box12109_15_gram26_left.bind (run row12109Orientation.signs 16 0x72b67621619464b9b4a29172b9629271427192b672b6b276b285728371838132)) = box12109_15_gram27_run0 := by decide +kernel

private theorem box12109_15_gram27_run : box12109_15_gram26_left.bind (run row12109Orientation.signs 16 0x72b67621619464b9b4a29172b9629271427192b672b6b276b285728371838132) = box12109_15_gram27_run0 :=
  box12109_15_gram27_run0_eq

def box12109_15_gram27 : Tree 12 := .close 16 0x72b67621619464b9b4a29172b9629271427192b672b6b276b285728371838132
private theorem box12109_15_gram27_checked : box12109_15_gram27.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram26_left = true :=
  Tree.checkToFrom_close_eq box12109_15_gram27_run (by decide +kernel)

private theorem box12109_15_gram28_run : box12109_15_gram26_right.bind (run row12109Orientation.signs 0 0x0) = box12109_15_gram26_right :=
  run_from_zero row12109Orientation.signs 0 box12109_15_gram26_right

private def box12109_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram26_right 0 0 2 3 (65987260539548) false).map Grid.toRows)
private def box12109_15_gram28_left : Option (Grid 12) := box12109_15_gram28_leftRows.map Grid.ofRows
private theorem box12109_15_gram28_left_eq : splitChild? row12109Orientation.signs box12109_15_gram26_right 0 0 2 3 (65987260539548) false = box12109_15_gram28_left := by decide +kernel

private def box12109_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram26_right 0 0 2 3 (65987260539548) true).map Grid.toRows)
private def box12109_15_gram28_right : Option (Grid 12) := box12109_15_gram28_rightRows.map Grid.ofRows
private theorem box12109_15_gram28_right_eq : splitChild? row12109Orientation.signs box12109_15_gram26_right 0 0 2 3 (65987260539548) true = box12109_15_gram28_right := by decide +kernel

private def box12109_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram28_left.bind (run row12109Orientation.signs 9 0x927172858692927191727521728351322130))).map Grid.toRows)
private def box12109_15_gram29_run0 : Option (Grid 12) := box12109_15_gram29_run0Rows.map Grid.ofRows
private theorem box12109_15_gram29_run0_eq : (box12109_15_gram28_left.bind (run row12109Orientation.signs 9 0x927172858692927191727521728351322130)) = box12109_15_gram29_run0 := by decide +kernel

private theorem box12109_15_gram29_run : box12109_15_gram28_left.bind (run row12109Orientation.signs 9 0x927172858692927191727521728351322130) = box12109_15_gram29_run0 :=
  box12109_15_gram29_run0_eq

private def box12109_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram29_run0 0 0 2 8 (-131026520157511) false).map Grid.toRows)
private def box12109_15_gram29_left : Option (Grid 12) := box12109_15_gram29_leftRows.map Grid.ofRows
private theorem box12109_15_gram29_left_eq : splitChild? row12109Orientation.signs box12109_15_gram29_run0 0 0 2 8 (-131026520157511) false = box12109_15_gram29_left := by decide +kernel

private def box12109_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram29_run0 0 0 2 8 (-131026520157511) true).map Grid.toRows)
private def box12109_15_gram29_right : Option (Grid 12) := box12109_15_gram29_rightRows.map Grid.ofRows
private theorem box12109_15_gram29_right_eq : splitChild? row12109Orientation.signs box12109_15_gram29_run0 0 0 2 8 (-131026520157511) true = box12109_15_gram29_right := by decide +kernel

private def box12109_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram29_left.bind (run row12109Orientation.signs 23 0x742142a772b6762172856194648291728452645242717521429792b672b6b2859174728371838692658281528132))).map Grid.toRows)
private def box12109_15_gram30_run0 : Option (Grid 12) := box12109_15_gram30_run0Rows.map Grid.ofRows
private theorem box12109_15_gram30_run0_eq : (box12109_15_gram29_left.bind (run row12109Orientation.signs 23 0x742142a772b6762172856194648291728452645242717521429792b672b6b2859174728371838692658281528132)) = box12109_15_gram30_run0 := by decide +kernel

private theorem box12109_15_gram30_run : box12109_15_gram29_left.bind (run row12109Orientation.signs 23 0x742142a772b6762172856194648291728452645242717521429792b672b6b2859174728371838692658281528132) = box12109_15_gram30_run0 :=
  box12109_15_gram30_run0_eq

def box12109_15_gram30 : Tree 12 := .close 23 0x742142a772b6762172856194648291728452645242717521429792b672b6b2859174728371838692658281528132
private theorem box12109_15_gram30_checked : box12109_15_gram30.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram29_left = true :=
  Tree.checkToFrom_close_eq box12109_15_gram30_run (by decide +kernel)

private def box12109_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram29_right.bind (run row12109Orientation.signs 15 0xb2967285b1a28692b96275217285a1329271752172854285a25365825382))).map Grid.toRows)
private def box12109_15_gram31_run0 : Option (Grid 12) := box12109_15_gram31_run0Rows.map Grid.ofRows
private theorem box12109_15_gram31_run0_eq : (box12109_15_gram29_right.bind (run row12109Orientation.signs 15 0xb2967285b1a28692b96275217285a1329271752172854285a25365825382)) = box12109_15_gram31_run0 := by decide +kernel

private theorem box12109_15_gram31_run : box12109_15_gram29_right.bind (run row12109Orientation.signs 15 0xb2967285b1a28692b96275217285a1329271752172854285a25365825382) = box12109_15_gram31_run0 :=
  box12109_15_gram31_run0_eq

private def box12109_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram31_run0 0 0 2 3 (59968779108557) false).map Grid.toRows)
private def box12109_15_gram31_left : Option (Grid 12) := box12109_15_gram31_leftRows.map Grid.ofRows
private theorem box12109_15_gram31_left_eq : splitChild? row12109Orientation.signs box12109_15_gram31_run0 0 0 2 3 (59968779108557) false = box12109_15_gram31_left := by decide +kernel

private def box12109_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram31_run0 0 0 2 3 (59968779108557) true).map Grid.toRows)
private def box12109_15_gram31_right : Option (Grid 12) := box12109_15_gram31_rightRows.map Grid.ofRows
private theorem box12109_15_gram31_right_eq : splitChild? row12109Orientation.signs box12109_15_gram31_run0 0 0 2 3 (59968779108557) true = box12109_15_gram31_right := by decide +kernel

private def box12109_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram31_left.bind (run row12109Orientation.signs 6 0x21737142427142a772832130))).map Grid.toRows)
private def box12109_15_gram32_run0 : Option (Grid 12) := box12109_15_gram32_run0Rows.map Grid.ofRows
private theorem box12109_15_gram32_run0_eq : (box12109_15_gram31_left.bind (run row12109Orientation.signs 6 0x21737142427142a772832130)) = box12109_15_gram32_run0 := by decide +kernel

private theorem box12109_15_gram32_run : box12109_15_gram31_left.bind (run row12109Orientation.signs 6 0x21737142427142a772832130) = box12109_15_gram32_run0 :=
  box12109_15_gram32_run0_eq

def box12109_15_gram32 : Tree 12 := .close 6 0x21737142427142a772832130
private theorem box12109_15_gram32_checked : box12109_15_gram32.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram31_left = true :=
  Tree.checkToFrom_close_eq box12109_15_gram32_run (by decide +kernel)

private def box12109_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram31_right.bind (run row12109Orientation.signs 31 0xb296b28686b5b985b2859582b962b8629271b261862165217285b1a46194917472837183b4a26482b1829182618284528152615281325132427175212130))).map Grid.toRows)
private def box12109_15_gram33_run0 : Option (Grid 12) := box12109_15_gram33_run0Rows.map Grid.ofRows
private theorem box12109_15_gram33_run0_eq : (box12109_15_gram31_right.bind (run row12109Orientation.signs 31 0xb296b28686b5b985b2859582b962b8629271b261862165217285b1a46194917472837183b4a26482b1829182618284528152615281325132427175212130)) = box12109_15_gram33_run0 := by decide +kernel

private theorem box12109_15_gram33_run : box12109_15_gram31_right.bind (run row12109Orientation.signs 31 0xb296b28686b5b985b2859582b962b8629271b261862165217285b1a46194917472837183b4a26482b1829182618284528152615281325132427175212130) = box12109_15_gram33_run0 :=
  box12109_15_gram33_run0_eq

def box12109_15_gram33 : Tree 12 := .close 31 0xb296b28686b5b985b2859582b962b8629271b261862165217285b1a46194917472837183b4a26482b1829182618284528152615281325132427175212130
private theorem box12109_15_gram33_checked : box12109_15_gram33.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram31_right = true :=
  Tree.checkToFrom_close_eq box12109_15_gram33_run (by decide +kernel)

def box12109_15_gram31 : Tree 12 := .split 15 0xb2967285b1a28692b96275217285a1329271752172854285a25365825382 2 3 (59968779108557) box12109_15_gram32 box12109_15_gram33
private theorem box12109_15_gram31_checked : box12109_15_gram31.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram29_right = true :=
  Tree.checkToFrom_split_eq box12109_15_gram31_run box12109_15_gram31_left_eq box12109_15_gram31_right_eq box12109_15_gram32_checked box12109_15_gram33_checked

def box12109_15_gram29 : Tree 12 := .split 9 0x927172858692927191727521728351322130 2 8 (-131026520157511) box12109_15_gram30 box12109_15_gram31
private theorem box12109_15_gram29_checked : box12109_15_gram29.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram28_left = true :=
  Tree.checkToFrom_split_eq box12109_15_gram29_run box12109_15_gram29_left_eq box12109_15_gram29_right_eq box12109_15_gram30_checked box12109_15_gram31_checked

private def box12109_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram28_right.bind (run row12109Orientation.signs 18 0x72b6762161946482917242717285845386929271752143217283425343a2513242712130))).map Grid.toRows)
private def box12109_15_gram34_run0 : Option (Grid 12) := box12109_15_gram34_run0Rows.map Grid.ofRows
private theorem box12109_15_gram34_run0_eq : (box12109_15_gram28_right.bind (run row12109Orientation.signs 18 0x72b6762161946482917242717285845386929271752143217283425343a2513242712130)) = box12109_15_gram34_run0 := by decide +kernel

private theorem box12109_15_gram34_run : box12109_15_gram28_right.bind (run row12109Orientation.signs 18 0x72b6762161946482917242717285845386929271752143217283425343a2513242712130) = box12109_15_gram34_run0 :=
  box12109_15_gram34_run0_eq

def box12109_15_gram34 : Tree 12 := .close 18 0x72b6762161946482917242717285845386929271752143217283425343a2513242712130
private theorem box12109_15_gram34_checked : box12109_15_gram34.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram28_right = true :=
  Tree.checkToFrom_close_eq box12109_15_gram34_run (by decide +kernel)

def box12109_15_gram28 : Tree 12 := .split 0 0x0 2 3 (65987260539548) box12109_15_gram29 box12109_15_gram34
private theorem box12109_15_gram28_checked : box12109_15_gram28.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box12109_15_gram28_run box12109_15_gram28_left_eq box12109_15_gram28_right_eq box12109_15_gram29_checked box12109_15_gram34_checked

def box12109_15_gram26 : Tree 12 := .split 7 0x4297927151a472834253a1322130 2 8 (-142265425513501) box12109_15_gram27 box12109_15_gram28
private theorem box12109_15_gram26_checked : box12109_15_gram26.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box12109_15_gram26_run box12109_15_gram26_left_eq box12109_15_gram26_right_eq box12109_15_gram27_checked box12109_15_gram28_checked

def box12109_15_gram4 : Tree 12 := .split 2 0x72b6b285 2 3 (53950297677566) box12109_15_gram5 box12109_15_gram26
private theorem box12109_15_gram4_checked : box12109_15_gram4.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box12109_15_gram4_run box12109_15_gram4_left_eq box12109_15_gram4_right_eq box12109_15_gram5_checked box12109_15_gram26_checked

def box12109_15_gram2 : Tree 12 := .split 0 0x0 2 8 (-164743236225480) box12109_15_gram3 box12109_15_gram4
private theorem box12109_15_gram2_checked : box12109_15_gram2.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box12109_15_gram2_run box12109_15_gram2_left_eq box12109_15_gram2_right_eq box12109_15_gram3_checked box12109_15_gram4_checked

private def box12109_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram1_right.bind (run row12109Orientation.signs 32 0x328772b676217285619464829172427175217285728384738453869282317521432121303210728343a2514281325132927142717285823175212130321051424271213032104297b285728381325132927121303210a28572834253823172302130))).map Grid.toRows)
private def box12109_15_gram35_run0 : Option (Grid 12) := box12109_15_gram35_run0Rows.map Grid.ofRows
private theorem box12109_15_gram35_run0_eq : (box12109_15_gram1_right.bind (run row12109Orientation.signs 32 0x328772b676217285619464829172427175217285728384738453869282317521432121303210728343a2514281325132927142717285823175212130321051424271213032104297b285728381325132927121303210a28572834253823172302130)) = box12109_15_gram35_run0 := by decide +kernel

private def box12109_15_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram35_run0.bind (run row12109Orientation.signs 17 0x328772b6762172856194648291724271752172857283847384538692823175214321))).map Grid.toRows)
private def box12109_15_gram35_run32 : Option (Grid 12) := box12109_15_gram35_run32Rows.map Grid.ofRows
private theorem box12109_15_gram35_run32_eq : (box12109_15_gram35_run0.bind (run row12109Orientation.signs 17 0x328772b6762172856194648291724271752172857283847384538692823175214321)) = box12109_15_gram35_run32 := by decide +kernel

private theorem box12109_15_gram35_run : box12109_15_gram1_right.bind (run row12109Orientation.signs 49 0x328772b676217285619464829172427175217285728384738453869282317521432121303210728343a2514281325132927142717285823175212130321051424271213032104297b285728381325132927121303210a28572834253823172302130) = box12109_15_gram35_run32 :=
  run_from_eq row12109Orientation.signs 32 17 0x328772b676217285619464829172427175217285728384738453869282317521432121303210728343a2514281325132927142717285823175212130321051424271213032104297b285728381325132927121303210a28572834253823172302130 box12109_15_gram35_run0_eq (box12109_15_gram35_run32_eq)

def box12109_15_gram35 : Tree 12 := .close 49 0x328772b676217285619464829172427175217285728384738453869282317521432121303210728343a2514281325132927142717285823175212130321051424271213032104297b285728381325132927121303210a28572834253823172302130
private theorem box12109_15_gram35_checked : box12109_15_gram35.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box12109_15_gram35_run (by decide +kernel)

def box12109_15_gram1 : Tree 12 := .split 2 0xa2853280 2 3 (78024223401531) box12109_15_gram2 box12109_15_gram35
theorem box12109_15_gram1_checked : box12109_15_gram1.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box12109_15_gram1_run box12109_15_gram1_left_eq box12109_15_gram1_right_eq box12109_15_gram2_checked box12109_15_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
