module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box09.Bounds

/-! # Gram checks for row 27136 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27136_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram23_left.bind (run row27136Orientation.signs 3 0xa1947194a974))).map Grid.toRows)
private def box27136_9_gram24_run0 : Option (Grid 12) := box27136_9_gram24_run0Rows.map Grid.ofRows
private theorem box27136_9_gram24_run0_eq : (box27136_9_gram23_left.bind (run row27136Orientation.signs 3 0xa1947194a974)) = box27136_9_gram24_run0 := by decide +kernel

private theorem box27136_9_gram24_run : box27136_9_gram23_left.bind (run row27136Orientation.signs 3 0xa1947194a974) = box27136_9_gram24_run0 :=
  box27136_9_gram24_run0_eq

private def box27136_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram24_run0 0 0 3 7 (140016987361936) false).map Grid.toRows)
private def box27136_9_gram24_left : Option (Grid 12) := box27136_9_gram24_leftRows.map Grid.ofRows
private theorem box27136_9_gram24_left_eq : splitChild? row27136Orientation.signs box27136_9_gram24_run0 0 0 3 7 (140016987361936) false = box27136_9_gram24_left := by decide +kernel

private def box27136_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram24_run0 0 0 3 7 (140016987361936) true).map Grid.toRows)
private def box27136_9_gram24_right : Option (Grid 12) := box27136_9_gram24_rightRows.map Grid.ofRows
private theorem box27136_9_gram24_right_eq : splitChild? row27136Orientation.signs box27136_9_gram24_run0 0 0 3 7 (140016987361936) true = box27136_9_gram24_right := by decide +kernel

private def box27136_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram24_left.bind (run row27136Orientation.signs 2 0x80438473))).map Grid.toRows)
private def box27136_9_gram25_run0 : Option (Grid 12) := box27136_9_gram25_run0Rows.map Grid.ofRows
private theorem box27136_9_gram25_run0_eq : (box27136_9_gram24_left.bind (run row27136Orientation.signs 2 0x80438473)) = box27136_9_gram25_run0 := by decide +kernel

private theorem box27136_9_gram25_run : box27136_9_gram24_left.bind (run row27136Orientation.signs 2 0x80438473) = box27136_9_gram25_run0 :=
  box27136_9_gram25_run0_eq

private def box27136_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram25_run0 0 0 4 7 (-67963187489073) false).map Grid.toRows)
private def box27136_9_gram25_left : Option (Grid 12) := box27136_9_gram25_leftRows.map Grid.ofRows
private theorem box27136_9_gram25_left_eq : splitChild? row27136Orientation.signs box27136_9_gram25_run0 0 0 4 7 (-67963187489073) false = box27136_9_gram25_left := by decide +kernel

private def box27136_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram25_run0 0 0 4 7 (-67963187489073) true).map Grid.toRows)
private def box27136_9_gram25_right : Option (Grid 12) := box27136_9_gram25_rightRows.map Grid.ofRows
private theorem box27136_9_gram25_right_eq : splitChild? row27136Orientation.signs box27136_9_gram25_run0 0 0 4 7 (-67963187489073) true = box27136_9_gram25_right := by decide +kernel

private def box27136_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram25_left.bind (run row27136Orientation.signs 13 0xa074a0416394a17490432180649771a47194a974937482737043))).map Grid.toRows)
private def box27136_9_gram26_run0 : Option (Grid 12) := box27136_9_gram26_run0Rows.map Grid.ofRows
private theorem box27136_9_gram26_run0_eq : (box27136_9_gram25_left.bind (run row27136Orientation.signs 13 0xa074a0416394a17490432180649771a47194a974937482737043)) = box27136_9_gram26_run0 := by decide +kernel

private theorem box27136_9_gram26_run : box27136_9_gram25_left.bind (run row27136Orientation.signs 13 0xa074a0416394a17490432180649771a47194a974937482737043) = box27136_9_gram26_run0 :=
  box27136_9_gram26_run0_eq

private def box27136_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram26_run0 0 0 3 7 (128772778220952) false).map Grid.toRows)
private def box27136_9_gram26_left : Option (Grid 12) := box27136_9_gram26_leftRows.map Grid.ofRows
private theorem box27136_9_gram26_left_eq : splitChild? row27136Orientation.signs box27136_9_gram26_run0 0 0 3 7 (128772778220952) false = box27136_9_gram26_left := by decide +kernel

private def box27136_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram26_run0 0 0 3 7 (128772778220952) true).map Grid.toRows)
private def box27136_9_gram26_right : Option (Grid 12) := box27136_9_gram26_rightRows.map Grid.ofRows
private theorem box27136_9_gram26_right_eq : splitChild? row27136Orientation.signs box27136_9_gram26_run0 0 0 3 7 (128772778220952) true = box27136_9_gram26_right := by decide +kernel

private theorem box27136_9_gram27_run : box27136_9_gram26_left.bind (run row27136Orientation.signs 0 0x0) = box27136_9_gram26_left :=
  run_from_zero row27136Orientation.signs 0 box27136_9_gram26_left

private def box27136_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram26_left 0 0 4 7 (-75404150926933) false).map Grid.toRows)
private def box27136_9_gram27_left : Option (Grid 12) := box27136_9_gram27_leftRows.map Grid.ofRows
private theorem box27136_9_gram27_left_eq : splitChild? row27136Orientation.signs box27136_9_gram26_left 0 0 4 7 (-75404150926933) false = box27136_9_gram27_left := by decide +kernel

private def box27136_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram26_left 0 0 4 7 (-75404150926933) true).map Grid.toRows)
private def box27136_9_gram27_right : Option (Grid 12) := box27136_9_gram27_rightRows.map Grid.ofRows
private theorem box27136_9_gram27_right_eq : splitChild? row27136Orientation.signs box27136_9_gram26_left 0 0 4 7 (-75404150926933) true = box27136_9_gram27_right := by decide +kernel

private def box27136_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram27_left.bind (run row27136Orientation.signs 32 0x706276a960a9a697a974a6b376929781927163a0219063a9a6979276a9749174a074a6b39783814390437692607284919271219063a997a471a4719470946094a97493749174907484737043))).map Grid.toRows)
private def box27136_9_gram28_run0 : Option (Grid 12) := box27136_9_gram28_run0Rows.map Grid.ofRows
private theorem box27136_9_gram28_run0_eq : (box27136_9_gram27_left.bind (run row27136Orientation.signs 32 0x706276a960a9a697a974a6b376929781927163a0219063a9a6979276a9749174a074a6b39783814390437692607284919271219063a997a471a4719470946094a97493749174907484737043)) = box27136_9_gram28_run0 := by decide +kernel

private def box27136_9_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram28_run0.bind (run row27136Orientation.signs 6 0x706276a960a9a697a974a6b3))).map Grid.toRows)
private def box27136_9_gram28_run32 : Option (Grid 12) := box27136_9_gram28_run32Rows.map Grid.ofRows
private theorem box27136_9_gram28_run32_eq : (box27136_9_gram28_run0.bind (run row27136Orientation.signs 6 0x706276a960a9a697a974a6b3)) = box27136_9_gram28_run32 := by decide +kernel

private theorem box27136_9_gram28_run : box27136_9_gram27_left.bind (run row27136Orientation.signs 38 0x706276a960a9a697a974a6b376929781927163a0219063a9a6979276a9749174a074a6b39783814390437692607284919271219063a997a471a4719470946094a97493749174907484737043) = box27136_9_gram28_run32 :=
  run_from_eq row27136Orientation.signs 32 6 0x706276a960a9a697a974a6b376929781927163a0219063a9a6979276a9749174a074a6b39783814390437692607284919271219063a997a471a4719470946094a97493749174907484737043 box27136_9_gram28_run0_eq (box27136_9_gram28_run32_eq)

def box27136_9_gram28 : Tree 12 := .close 38 0x706276a960a9a697a974a6b376929781927163a0219063a9a6979276a9749174a074a6b39783814390437692607284919271219063a997a471a4719470946094a97493749174907484737043
private theorem box27136_9_gram28_checked : box27136_9_gram28.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram27_left = true :=
  Tree.checkToFrom_close_eq box27136_9_gram28_run (by decide +kernel)

private def box27136_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram27_right.bind (run row27136Orientation.signs 28 0x42a7a274a2b342a7b296a2b3927121903210927142312190b29692767692927121909276b9a3769292712190a97497819041917471a4a074))).map Grid.toRows)
private def box27136_9_gram29_run0 : Option (Grid 12) := box27136_9_gram29_run0Rows.map Grid.ofRows
private theorem box27136_9_gram29_run0_eq : (box27136_9_gram27_right.bind (run row27136Orientation.signs 28 0x42a7a274a2b342a7b296a2b3927121903210927142312190b29692767692927121909276b9a3769292712190a97497819041917471a4a074)) = box27136_9_gram29_run0 := by decide +kernel

private theorem box27136_9_gram29_run : box27136_9_gram27_right.bind (run row27136Orientation.signs 28 0x42a7a274a2b342a7b296a2b3927121903210927142312190b29692767692927121909276b9a3769292712190a97497819041917471a4a074) = box27136_9_gram29_run0 :=
  box27136_9_gram29_run0_eq

private def box27136_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram29_run0 0 0 3 7 (123150673650460) false).map Grid.toRows)
private def box27136_9_gram29_left : Option (Grid 12) := box27136_9_gram29_leftRows.map Grid.ofRows
private theorem box27136_9_gram29_left_eq : splitChild? row27136Orientation.signs box27136_9_gram29_run0 0 0 3 7 (123150673650460) false = box27136_9_gram29_left := by decide +kernel

private def box27136_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram29_run0 0 0 3 7 (123150673650460) true).map Grid.toRows)
private def box27136_9_gram29_right : Option (Grid 12) := box27136_9_gram29_rightRows.map Grid.ofRows
private theorem box27136_9_gram29_right_eq : splitChild? row27136Orientation.signs box27136_9_gram29_run0 0 0 3 7 (123150673650460) true = box27136_9_gram29_right := by decide +kernel

private def box27136_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram29_left.bind (run row27136Orientation.signs 15 0x87a3a873a8b1ba51a840a340b198b1a5a174a07484738173807371437043))).map Grid.toRows)
private def box27136_9_gram30_run0 : Option (Grid 12) := box27136_9_gram30_run0Rows.map Grid.ofRows
private theorem box27136_9_gram30_run0_eq : (box27136_9_gram29_left.bind (run row27136Orientation.signs 15 0x87a3a873a8b1ba51a840a340b198b1a5a174a07484738173807371437043)) = box27136_9_gram30_run0 := by decide +kernel

private theorem box27136_9_gram30_run : box27136_9_gram29_left.bind (run row27136Orientation.signs 15 0x87a3a873a8b1ba51a840a340b198b1a5a174a07484738173807371437043) = box27136_9_gram30_run0 :=
  box27136_9_gram30_run0_eq

def box27136_9_gram30 : Tree 12 := .close 15 0x87a3a873a8b1ba51a840a340b198b1a5a174a07484738173807371437043
private theorem box27136_9_gram30_checked : box27136_9_gram30.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram29_left = true :=
  Tree.checkToFrom_close_eq box27136_9_gram30_run (by decide +kernel)

private def box27136_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram29_right.bind (run row27136Orientation.signs 32 0xb1a5ba74b473b4a2ba32b7324231b7403240213032bab2a9b198b4a792a742a7b296a2743274a2b3b73242312190b740324032ba92a742a7b2969276a274a2b3b9a376924231b4a021903240b0a9b49892a742a7b296a974a274a2b3b9a39783b0739043927142312190327093749074b7837043))).map Grid.toRows)
private def box27136_9_gram31_run0 : Option (Grid 12) := box27136_9_gram31_run0Rows.map Grid.ofRows
private theorem box27136_9_gram31_run0_eq : (box27136_9_gram29_right.bind (run row27136Orientation.signs 32 0xb1a5ba74b473b4a2ba32b7324231b7403240213032bab2a9b198b4a792a742a7b296a2743274a2b3b73242312190b740324032ba92a742a7b2969276a274a2b3b9a376924231b4a021903240b0a9b49892a742a7b296a974a274a2b3b9a39783b0739043927142312190327093749074b7837043)) = box27136_9_gram31_run0 := by decide +kernel

private def box27136_9_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram31_run0.bind (run row27136Orientation.signs 26 0xb1a5ba74b473b4a2ba32b7324231b7403240213032bab2a9b198b4a792a742a7b296a2743274a2b3b73242312190b740324032ba))).map Grid.toRows)
private def box27136_9_gram31_run32 : Option (Grid 12) := box27136_9_gram31_run32Rows.map Grid.ofRows
private theorem box27136_9_gram31_run32_eq : (box27136_9_gram31_run0.bind (run row27136Orientation.signs 26 0xb1a5ba74b473b4a2ba32b7324231b7403240213032bab2a9b198b4a792a742a7b296a2743274a2b3b73242312190b740324032ba)) = box27136_9_gram31_run32 := by decide +kernel

private theorem box27136_9_gram31_run : box27136_9_gram29_right.bind (run row27136Orientation.signs 58 0xb1a5ba74b473b4a2ba32b7324231b7403240213032bab2a9b198b4a792a742a7b296a2743274a2b3b73242312190b740324032ba92a742a7b2969276a274a2b3b9a376924231b4a021903240b0a9b49892a742a7b296a974a274a2b3b9a39783b0739043927142312190327093749074b7837043) = box27136_9_gram31_run32 :=
  run_from_eq row27136Orientation.signs 32 26 0xb1a5ba74b473b4a2ba32b7324231b7403240213032bab2a9b198b4a792a742a7b296a2743274a2b3b73242312190b740324032ba92a742a7b2969276a274a2b3b9a376924231b4a021903240b0a9b49892a742a7b296a974a274a2b3b9a39783b0739043927142312190327093749074b7837043 box27136_9_gram31_run0_eq (box27136_9_gram31_run32_eq)

def box27136_9_gram31 : Tree 12 := .close 58 0xb1a5ba74b473b4a2ba32b7324231b7403240213032bab2a9b198b4a792a742a7b296a2743274a2b3b73242312190b740324032ba92a742a7b2969276a274a2b3b9a376924231b4a021903240b0a9b49892a742a7b296a974a274a2b3b9a39783b0739043927142312190327093749074b7837043
private theorem box27136_9_gram31_checked : box27136_9_gram31.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram29_right = true :=
  Tree.checkToFrom_close_eq box27136_9_gram31_run (by decide +kernel)

def box27136_9_gram29 : Tree 12 := .split 28 0x42a7a274a2b342a7b296a2b3927121903210927142312190b29692767692927121909276b9a3769292712190a97497819041917471a4a074 3 7 (123150673650460) box27136_9_gram30 box27136_9_gram31
private theorem box27136_9_gram29_checked : box27136_9_gram29.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram27_right = true :=
  Tree.checkToFrom_split_eq box27136_9_gram29_run box27136_9_gram29_left_eq box27136_9_gram29_right_eq box27136_9_gram30_checked box27136_9_gram31_checked

def box27136_9_gram27 : Tree 12 := .split 0 0x0 4 7 (-75404150926933) box27136_9_gram28 box27136_9_gram29
private theorem box27136_9_gram27_checked : box27136_9_gram27.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram26_left = true :=
  Tree.checkToFrom_split_eq box27136_9_gram27_run box27136_9_gram27_left_eq box27136_9_gram27_right_eq box27136_9_gram28_checked box27136_9_gram29_checked

private def box27136_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram26_right.bind (run row27136Orientation.signs 17 0x706276a960a9a69776929271a690a974a6b397836072219063a99374907471437043))).map Grid.toRows)
private def box27136_9_gram32_run0 : Option (Grid 12) := box27136_9_gram32_run0Rows.map Grid.ofRows
private theorem box27136_9_gram32_run0_eq : (box27136_9_gram26_right.bind (run row27136Orientation.signs 17 0x706276a960a9a69776929271a690a974a6b397836072219063a99374907471437043)) = box27136_9_gram32_run0 := by decide +kernel

private theorem box27136_9_gram32_run : box27136_9_gram26_right.bind (run row27136Orientation.signs 17 0x706276a960a9a69776929271a690a974a6b397836072219063a99374907471437043) = box27136_9_gram32_run0 :=
  box27136_9_gram32_run0_eq

def box27136_9_gram32 : Tree 12 := .close 17 0x706276a960a9a69776929271a690a974a6b397836072219063a99374907471437043
private theorem box27136_9_gram32_checked : box27136_9_gram32.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box27136_9_gram32_run (by decide +kernel)

def box27136_9_gram26 : Tree 12 := .split 13 0xa074a0416394a17490432180649771a47194a974937482737043 3 7 (128772778220952) box27136_9_gram27 box27136_9_gram32
private theorem box27136_9_gram26_checked : box27136_9_gram26.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram25_left = true :=
  Tree.checkToFrom_split_eq box27136_9_gram26_run box27136_9_gram26_left_eq box27136_9_gram26_right_eq box27136_9_gram27_checked box27136_9_gram32_checked

private def box27136_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram25_right.bind (run row27136Orientation.signs 3 0x71a4a194a974))).map Grid.toRows)
private def box27136_9_gram33_run0 : Option (Grid 12) := box27136_9_gram33_run0Rows.map Grid.ofRows
private theorem box27136_9_gram33_run0_eq : (box27136_9_gram25_right.bind (run row27136Orientation.signs 3 0x71a4a194a974)) = box27136_9_gram33_run0 := by decide +kernel

private theorem box27136_9_gram33_run : box27136_9_gram25_right.bind (run row27136Orientation.signs 3 0x71a4a194a974) = box27136_9_gram33_run0 :=
  box27136_9_gram33_run0_eq

private def box27136_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram33_run0 0 0 3 7 (128772778220952) false).map Grid.toRows)
private def box27136_9_gram33_left : Option (Grid 12) := box27136_9_gram33_leftRows.map Grid.ofRows
private theorem box27136_9_gram33_left_eq : splitChild? row27136Orientation.signs box27136_9_gram33_run0 0 0 3 7 (128772778220952) false = box27136_9_gram33_left := by decide +kernel

private def box27136_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram33_run0 0 0 3 7 (128772778220952) true).map Grid.toRows)
private def box27136_9_gram33_right : Option (Grid 12) := box27136_9_gram33_rightRows.map Grid.ofRows
private theorem box27136_9_gram33_right_eq : splitChild? row27136Orientation.signs box27136_9_gram33_run0 0 0 3 7 (128772778220952) true = box27136_9_gram33_right := by decide +kernel

private def box27136_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram33_left.bind (run row27136Orientation.signs 16 0xb1a5ba40b1988143b043b498a074b9a38473b0738471a041a174714371407043))).map Grid.toRows)
private def box27136_9_gram34_run0 : Option (Grid 12) := box27136_9_gram34_run0Rows.map Grid.ofRows
private theorem box27136_9_gram34_run0_eq : (box27136_9_gram33_left.bind (run row27136Orientation.signs 16 0xb1a5ba40b1988143b043b498a074b9a38473b0738471a041a174714371407043)) = box27136_9_gram34_run0 := by decide +kernel

private theorem box27136_9_gram34_run : box27136_9_gram33_left.bind (run row27136Orientation.signs 16 0xb1a5ba40b1988143b043b498a074b9a38473b0738471a041a174714371407043) = box27136_9_gram34_run0 :=
  box27136_9_gram34_run0_eq

def box27136_9_gram34 : Tree 12 := .close 16 0xb1a5ba40b1988143b043b498a074b9a38473b0738471a041a174714371407043
private theorem box27136_9_gram34_checked : box27136_9_gram34.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram33_left = true :=
  Tree.checkToFrom_close_eq box27136_9_gram34_run (by decide +kernel)

private def box27136_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram33_right.bind (run row27136Orientation.signs 2 0x8273a041))).map Grid.toRows)
private def box27136_9_gram35_run0 : Option (Grid 12) := box27136_9_gram35_run0Rows.map Grid.ofRows
private theorem box27136_9_gram35_run0_eq : (box27136_9_gram33_right.bind (run row27136Orientation.signs 2 0x8273a041)) = box27136_9_gram35_run0 := by decide +kernel

private theorem box27136_9_gram35_run : box27136_9_gram33_right.bind (run row27136Orientation.signs 2 0x8273a041) = box27136_9_gram35_run0 :=
  box27136_9_gram35_run0_eq

private def box27136_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram35_run0 0 0 4 7 (-60522224051213) false).map Grid.toRows)
private def box27136_9_gram35_left : Option (Grid 12) := box27136_9_gram35_leftRows.map Grid.ofRows
private theorem box27136_9_gram35_left_eq : splitChild? row27136Orientation.signs box27136_9_gram35_run0 0 0 4 7 (-60522224051213) false = box27136_9_gram35_left := by decide +kernel

private def box27136_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram35_run0 0 0 4 7 (-60522224051213) true).map Grid.toRows)
private def box27136_9_gram35_right : Option (Grid 12) := box27136_9_gram35_rightRows.map Grid.ofRows
private theorem box27136_9_gram35_right_eq : splitChild? row27136Orientation.signs box27136_9_gram35_run0 0 0 4 7 (-60522224051213) true = box27136_9_gram35_right := by decide +kernel

private def box27136_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram35_left.bind (run row27136Orientation.signs 16 0x92712190a6b3928163948273904321803270714063a9649771a4937480737043))).map Grid.toRows)
private def box27136_9_gram36_run0 : Option (Grid 12) := box27136_9_gram36_run0Rows.map Grid.ofRows
private theorem box27136_9_gram36_run0_eq : (box27136_9_gram35_left.bind (run row27136Orientation.signs 16 0x92712190a6b3928163948273904321803270714063a9649771a4937480737043)) = box27136_9_gram36_run0 := by decide +kernel

private theorem box27136_9_gram36_run : box27136_9_gram35_left.bind (run row27136Orientation.signs 16 0x92712190a6b3928163948273904321803270714063a9649771a4937480737043) = box27136_9_gram36_run0 :=
  box27136_9_gram36_run0_eq

private def box27136_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram36_run0 0 0 3 7 (134394882791444) false).map Grid.toRows)
private def box27136_9_gram36_left : Option (Grid 12) := box27136_9_gram36_leftRows.map Grid.ofRows
private theorem box27136_9_gram36_left_eq : splitChild? row27136Orientation.signs box27136_9_gram36_run0 0 0 3 7 (134394882791444) false = box27136_9_gram36_left := by decide +kernel

private def box27136_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram36_run0 0 0 3 7 (134394882791444) true).map Grid.toRows)
private def box27136_9_gram36_right : Option (Grid 12) := box27136_9_gram36_rightRows.map Grid.ofRows
private theorem box27136_9_gram36_right_eq : splitChild? row27136Orientation.signs box27136_9_gram36_run0 0 0 3 7 (134394882791444) true = box27136_9_gram36_right := by decide +kernel

private def box27136_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram36_left.bind (run row27136Orientation.signs 14 0xb2969276a2b3769292812190b296b9a39281a9749783847382733270))).map Grid.toRows)
private def box27136_9_gram37_run0 : Option (Grid 12) := box27136_9_gram37_run0Rows.map Grid.ofRows
private theorem box27136_9_gram37_run0_eq : (box27136_9_gram36_left.bind (run row27136Orientation.signs 14 0xb2969276a2b3769292812190b296b9a39281a9749783847382733270)) = box27136_9_gram37_run0 := by decide +kernel

private theorem box27136_9_gram37_run : box27136_9_gram36_left.bind (run row27136Orientation.signs 14 0xb2969276a2b3769292812190b296b9a39281a9749783847382733270) = box27136_9_gram37_run0 :=
  box27136_9_gram37_run0_eq

private def box27136_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram37_run0 0 0 4 7 (-64242705770143) false).map Grid.toRows)
private def box27136_9_gram37_left : Option (Grid 12) := box27136_9_gram37_leftRows.map Grid.ofRows
private theorem box27136_9_gram37_left_eq : splitChild? row27136Orientation.signs box27136_9_gram37_run0 0 0 4 7 (-64242705770143) false = box27136_9_gram37_left := by decide +kernel

private def box27136_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram37_run0 0 0 4 7 (-64242705770143) true).map Grid.toRows)
private def box27136_9_gram37_right : Option (Grid 12) := box27136_9_gram37_rightRows.map Grid.ofRows
private theorem box27136_9_gram37_right_eq : splitChild? row27136Orientation.signs box27136_9_gram37_run0 0 0 4 7 (-64242705770143) true = box27136_9_gram37_right := by decide +kernel

private def box27136_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram37_left.bind (run row27136Orientation.signs 32 0x706276a960a9a697a6b37692906263a0a6b963a960a992a7a6979276a974a274a2b3b9a3978376926072927142312190327042a77194a97493749174a074907471437043))).map Grid.toRows)
private def box27136_9_gram38_run0 : Option (Grid 12) := box27136_9_gram38_run0Rows.map Grid.ofRows
private theorem box27136_9_gram38_run0_eq : (box27136_9_gram37_left.bind (run row27136Orientation.signs 32 0x706276a960a9a697a6b37692906263a0a6b963a960a992a7a6979276a974a274a2b3b9a3978376926072927142312190327042a77194a97493749174a074907471437043)) = box27136_9_gram38_run0 := by decide +kernel

private def box27136_9_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram38_run0.bind (run row27136Orientation.signs 2 0x706276a9))).map Grid.toRows)
private def box27136_9_gram38_run32 : Option (Grid 12) := box27136_9_gram38_run32Rows.map Grid.ofRows
private theorem box27136_9_gram38_run32_eq : (box27136_9_gram38_run0.bind (run row27136Orientation.signs 2 0x706276a9)) = box27136_9_gram38_run32 := by decide +kernel

private theorem box27136_9_gram38_run : box27136_9_gram37_left.bind (run row27136Orientation.signs 34 0x706276a960a9a697a6b37692906263a0a6b963a960a992a7a6979276a974a274a2b3b9a3978376926072927142312190327042a77194a97493749174a074907471437043) = box27136_9_gram38_run32 :=
  run_from_eq row27136Orientation.signs 32 2 0x706276a960a9a697a6b37692906263a0a6b963a960a992a7a6979276a974a274a2b3b9a3978376926072927142312190327042a77194a97493749174a074907471437043 box27136_9_gram38_run0_eq (box27136_9_gram38_run32_eq)

def box27136_9_gram38 : Tree 12 := .close 34 0x706276a960a9a697a6b37692906263a0a6b963a960a992a7a6979276a974a274a2b3b9a3978376926072927142312190327042a77194a97493749174a074907471437043
private theorem box27136_9_gram38_checked : box27136_9_gram38.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram37_left = true :=
  Tree.checkToFrom_close_eq box27136_9_gram38_run (by decide +kernel)

private def box27136_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram37_right.bind (run row27136Orientation.signs 26 0xb2a882a7a297b296a974a874a2b3b9a384739781928184718271ba5121803270a840b198b1a571a4a174a0748173807371437043))).map Grid.toRows)
private def box27136_9_gram39_run0 : Option (Grid 12) := box27136_9_gram39_run0Rows.map Grid.ofRows
private theorem box27136_9_gram39_run0_eq : (box27136_9_gram37_right.bind (run row27136Orientation.signs 26 0xb2a882a7a297b296a974a874a2b3b9a384739781928184718271ba5121803270a840b198b1a571a4a174a0748173807371437043)) = box27136_9_gram39_run0 := by decide +kernel

private theorem box27136_9_gram39_run : box27136_9_gram37_right.bind (run row27136Orientation.signs 26 0xb2a882a7a297b296a974a874a2b3b9a384739781928184718271ba5121803270a840b198b1a571a4a174a0748173807371437043) = box27136_9_gram39_run0 :=
  box27136_9_gram39_run0_eq

def box27136_9_gram39 : Tree 12 := .close 26 0xb2a882a7a297b296a974a874a2b3b9a384739781928184718271ba5121803270a840b198b1a571a4a174a0748173807371437043
private theorem box27136_9_gram39_checked : box27136_9_gram39.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram37_right = true :=
  Tree.checkToFrom_close_eq box27136_9_gram39_run (by decide +kernel)

def box27136_9_gram37 : Tree 12 := .split 14 0xb2969276a2b3769292812190b296b9a39281a9749783847382733270 4 7 (-64242705770143) box27136_9_gram38 box27136_9_gram39
private theorem box27136_9_gram37_checked : box27136_9_gram37.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram36_left = true :=
  Tree.checkToFrom_split_eq box27136_9_gram37_run box27136_9_gram37_left_eq box27136_9_gram37_right_eq box27136_9_gram38_checked box27136_9_gram39_checked

private def box27136_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram36_right.bind (run row27136Orientation.signs 32 0xa27676a4a674a6b3a2b364a063a0a690762063a960a9a6976497b296a974a6b3b9a390437692607297819281827121803270714063a99276a974a37493749174a0748173807371437043769292712190))).map Grid.toRows)
private def box27136_9_gram40_run0 : Option (Grid 12) := box27136_9_gram40_run0Rows.map Grid.ofRows
private theorem box27136_9_gram40_run0_eq : (box27136_9_gram36_right.bind (run row27136Orientation.signs 32 0xa27676a4a674a6b3a2b364a063a0a690762063a960a9a6976497b296a974a6b3b9a390437692607297819281827121803270714063a99276a974a37493749174a0748173807371437043769292712190)) = box27136_9_gram40_run0 := by decide +kernel

private def box27136_9_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram40_run0.bind (run row27136Orientation.signs 8 0xa27676a4a674a6b3a2b364a063a0a690))).map Grid.toRows)
private def box27136_9_gram40_run32 : Option (Grid 12) := box27136_9_gram40_run32Rows.map Grid.ofRows
private theorem box27136_9_gram40_run32_eq : (box27136_9_gram40_run0.bind (run row27136Orientation.signs 8 0xa27676a4a674a6b3a2b364a063a0a690)) = box27136_9_gram40_run32 := by decide +kernel

private theorem box27136_9_gram40_run : box27136_9_gram36_right.bind (run row27136Orientation.signs 40 0xa27676a4a674a6b3a2b364a063a0a690762063a960a9a6976497b296a974a6b3b9a390437692607297819281827121803270714063a99276a974a37493749174a0748173807371437043769292712190) = box27136_9_gram40_run32 :=
  run_from_eq row27136Orientation.signs 32 8 0xa27676a4a674a6b3a2b364a063a0a690762063a960a9a6976497b296a974a6b3b9a390437692607297819281827121803270714063a99276a974a37493749174a0748173807371437043769292712190 box27136_9_gram40_run0_eq (box27136_9_gram40_run32_eq)

def box27136_9_gram40 : Tree 12 := .close 40 0xa27676a4a674a6b3a2b364a063a0a690762063a960a9a6976497b296a974a6b3b9a390437692607297819281827121803270714063a99276a974a37493749174a0748173807371437043769292712190
private theorem box27136_9_gram40_checked : box27136_9_gram40.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram36_right = true :=
  Tree.checkToFrom_close_eq box27136_9_gram40_run (by decide +kernel)

def box27136_9_gram36 : Tree 12 := .split 16 0x92712190a6b3928163948273904321803270714063a9649771a4937480737043 3 7 (134394882791444) box27136_9_gram37 box27136_9_gram40
private theorem box27136_9_gram36_checked : box27136_9_gram36.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram35_left = true :=
  Tree.checkToFrom_split_eq box27136_9_gram36_run box27136_9_gram36_left_eq box27136_9_gram36_right_eq box27136_9_gram37_checked box27136_9_gram40_checked

private def box27136_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram35_right.bind (run row27136Orientation.signs 7 0x9276b9a37692a04171a4a974a174))).map Grid.toRows)
private def box27136_9_gram41_run0 : Option (Grid 12) := box27136_9_gram41_run0Rows.map Grid.ofRows
private theorem box27136_9_gram41_run0_eq : (box27136_9_gram35_right.bind (run row27136Orientation.signs 7 0x9276b9a37692a04171a4a974a174)) = box27136_9_gram41_run0 := by decide +kernel

private theorem box27136_9_gram41_run : box27136_9_gram35_right.bind (run row27136Orientation.signs 7 0x9276b9a37692a04171a4a974a174) = box27136_9_gram41_run0 :=
  box27136_9_gram41_run0_eq

private def box27136_9_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram41_run0 0 0 3 7 (134394882791444) false).map Grid.toRows)
private def box27136_9_gram41_left : Option (Grid 12) := box27136_9_gram41_leftRows.map Grid.ofRows
private theorem box27136_9_gram41_left_eq : splitChild? row27136Orientation.signs box27136_9_gram41_run0 0 0 3 7 (134394882791444) false = box27136_9_gram41_left := by decide +kernel

private def box27136_9_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram41_run0 0 0 3 7 (134394882791444) true).map Grid.toRows)
private def box27136_9_gram41_right : Option (Grid 12) := box27136_9_gram41_rightRows.map Grid.ofRows
private theorem box27136_9_gram41_right_eq : splitChild? row27136Orientation.signs box27136_9_gram41_run0 0 0 3 7 (134394882791444) true = box27136_9_gram41_right := by decide +kernel

private def box27136_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram41_left.bind (run row27136Orientation.signs 23 0xb2a9a297b2969276a974b9a37692978192818271ba5121808270a340b198b1a59374a174a0748173807371437043))).map Grid.toRows)
private def box27136_9_gram42_run0 : Option (Grid 12) := box27136_9_gram42_run0Rows.map Grid.ofRows
private theorem box27136_9_gram42_run0_eq : (box27136_9_gram41_left.bind (run row27136Orientation.signs 23 0xb2a9a297b2969276a974b9a37692978192818271ba5121808270a340b198b1a59374a174a0748173807371437043)) = box27136_9_gram42_run0 := by decide +kernel

private theorem box27136_9_gram42_run : box27136_9_gram41_left.bind (run row27136Orientation.signs 23 0xb2a9a297b2969276a974b9a37692978192818271ba5121808270a340b198b1a59374a174a0748173807371437043) = box27136_9_gram42_run0 :=
  box27136_9_gram42_run0_eq

def box27136_9_gram42 : Tree 12 := .close 23 0xb2a9a297b2969276a974b9a37692978192818271ba5121808270a340b198b1a59374a174a0748173807371437043
private theorem box27136_9_gram42_checked : box27136_9_gram42.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram41_left = true :=
  Tree.checkToFrom_close_eq box27136_9_gram42_run (by decide +kernel)

private def box27136_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram41_right.bind (run row27136Orientation.signs 32 0x42bab49842a7a29792a6ba96b296a296a974a274a6b39781928184718271b9a02180637042ba63a960a9b49842a7a697a2974297b29692766394a974a674a2b3b9a3b073ba5381437692906282919781928184718271a341b721b4a0218060a9b498b198a6976497b2969276b1a5a974a174b9a3b073ba538143714380437692607297819281827121803270a34071408430813093749174a074907484738273807371437043))).map Grid.toRows)
private def box27136_9_gram43_run0 : Option (Grid 12) := box27136_9_gram43_run0Rows.map Grid.ofRows
private theorem box27136_9_gram43_run0_eq : (box27136_9_gram41_right.bind (run row27136Orientation.signs 32 0x42bab49842a7a29792a6ba96b296a296a974a274a6b39781928184718271b9a02180637042ba63a960a9b49842a7a697a2974297b29692766394a974a674a2b3b9a3b073ba5381437692906282919781928184718271a341b721b4a0218060a9b498b198a6976497b2969276b1a5a974a174b9a3b073ba538143714380437692607297819281827121803270a34071408430813093749174a074907484738273807371437043)) = box27136_9_gram43_run0 := by decide +kernel

private def box27136_9_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram43_run0.bind (run row27136Orientation.signs 32 0x42bab49842a7a29792a6ba96b296a296a974a274a6b39781928184718271b9a02180637042ba63a960a9b49842a7a697a2974297b29692766394a974a674a2b3b9a3b073ba5381437692906282919781928184718271a341b721b4a0218060a9b498b198a697))).map Grid.toRows)
private def box27136_9_gram43_run32 : Option (Grid 12) := box27136_9_gram43_run32Rows.map Grid.ofRows
private theorem box27136_9_gram43_run32_eq : (box27136_9_gram43_run0.bind (run row27136Orientation.signs 32 0x42bab49842a7a29792a6ba96b296a296a974a274a6b39781928184718271b9a02180637042ba63a960a9b49842a7a697a2974297b29692766394a974a674a2b3b9a3b073ba5381437692906282919781928184718271a341b721b4a0218060a9b498b198a697)) = box27136_9_gram43_run32 := by decide +kernel

private def box27136_9_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram43_run32.bind (run row27136Orientation.signs 19 0x42bab49842a7a29792a6ba96b296a296a974a274a6b39781928184718271b9a02180637042ba))).map Grid.toRows)
private def box27136_9_gram43_run64 : Option (Grid 12) := box27136_9_gram43_run64Rows.map Grid.ofRows
private theorem box27136_9_gram43_run64_eq : (box27136_9_gram43_run32.bind (run row27136Orientation.signs 19 0x42bab49842a7a29792a6ba96b296a296a974a274a6b39781928184718271b9a02180637042ba)) = box27136_9_gram43_run64 := by decide +kernel

private theorem box27136_9_gram43_run : box27136_9_gram41_right.bind (run row27136Orientation.signs 83 0x42bab49842a7a29792a6ba96b296a296a974a274a6b39781928184718271b9a02180637042ba63a960a9b49842a7a697a2974297b29692766394a974a674a2b3b9a3b073ba5381437692906282919781928184718271a341b721b4a0218060a9b498b198a6976497b2969276b1a5a974a174b9a3b073ba538143714380437692607297819281827121803270a34071408430813093749174a074907484738273807371437043) = box27136_9_gram43_run64 :=
  run_from_eq row27136Orientation.signs 32 51 0x42bab49842a7a29792a6ba96b296a296a974a274a6b39781928184718271b9a02180637042ba63a960a9b49842a7a697a2974297b29692766394a974a674a2b3b9a3b073ba5381437692906282919781928184718271a341b721b4a0218060a9b498b198a6976497b2969276b1a5a974a174b9a3b073ba538143714380437692607297819281827121803270a34071408430813093749174a074907484738273807371437043 box27136_9_gram43_run0_eq (run_from_eq row27136Orientation.signs 32 19 0x42bab49842a7a29792a6ba96b296a296a974a274a6b39781928184718271b9a02180637042ba63a960a9b49842a7a697a2974297b29692766394a974a674a2b3b9a3b073ba5381437692906282919781928184718271a341b721b4a0218060a9b498b198a697 box27136_9_gram43_run32_eq (box27136_9_gram43_run64_eq))

def box27136_9_gram43 : Tree 12 := .close 83 0x42bab49842a7a29792a6ba96b296a296a974a274a6b39781928184718271b9a02180637042ba63a960a9b49842a7a697a2974297b29692766394a974a674a2b3b9a3b073ba5381437692906282919781928184718271a341b721b4a0218060a9b498b198a6976497b2969276b1a5a974a174b9a3b073ba538143714380437692607297819281827121803270a34071408430813093749174a074907484738273807371437043
private theorem box27136_9_gram43_checked : box27136_9_gram43.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram41_right = true :=
  Tree.checkToFrom_close_eq box27136_9_gram43_run (by decide +kernel)

def box27136_9_gram41 : Tree 12 := .split 7 0x9276b9a37692a04171a4a974a174 3 7 (134394882791444) box27136_9_gram42 box27136_9_gram43
private theorem box27136_9_gram41_checked : box27136_9_gram41.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram35_right = true :=
  Tree.checkToFrom_split_eq box27136_9_gram41_run box27136_9_gram41_left_eq box27136_9_gram41_right_eq box27136_9_gram42_checked box27136_9_gram43_checked

def box27136_9_gram35 : Tree 12 := .split 2 0x8273a041 4 7 (-60522224051213) box27136_9_gram36 box27136_9_gram41
private theorem box27136_9_gram35_checked : box27136_9_gram35.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram33_right = true :=
  Tree.checkToFrom_split_eq box27136_9_gram35_run box27136_9_gram35_left_eq box27136_9_gram35_right_eq box27136_9_gram36_checked box27136_9_gram41_checked

def box27136_9_gram33 : Tree 12 := .split 3 0x71a4a194a974 3 7 (128772778220952) box27136_9_gram34 box27136_9_gram35
private theorem box27136_9_gram33_checked : box27136_9_gram33.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram25_right = true :=
  Tree.checkToFrom_split_eq box27136_9_gram33_run box27136_9_gram33_left_eq box27136_9_gram33_right_eq box27136_9_gram34_checked box27136_9_gram35_checked

def box27136_9_gram25 : Tree 12 := .split 2 0x80438473 4 7 (-67963187489073) box27136_9_gram26 box27136_9_gram33
private theorem box27136_9_gram25_checked : box27136_9_gram25.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram24_left = true :=
  Tree.checkToFrom_split_eq box27136_9_gram25_run box27136_9_gram25_left_eq box27136_9_gram25_right_eq box27136_9_gram26_checked box27136_9_gram33_checked

private def box27136_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram24_right.bind (run row27136Orientation.signs 15 0xa672a2b3b29692712190b9a3904321803270714093748273807371437043))).map Grid.toRows)
private def box27136_9_gram44_run0 : Option (Grid 12) := box27136_9_gram44_run0Rows.map Grid.ofRows
private theorem box27136_9_gram44_run0_eq : (box27136_9_gram24_right.bind (run row27136Orientation.signs 15 0xa672a2b3b29692712190b9a3904321803270714093748273807371437043)) = box27136_9_gram44_run0 := by decide +kernel

private theorem box27136_9_gram44_run : box27136_9_gram24_right.bind (run row27136Orientation.signs 15 0xa672a2b3b29692712190b9a3904321803270714093748273807371437043) = box27136_9_gram44_run0 :=
  box27136_9_gram44_run0_eq

private def box27136_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram44_run0 0 0 4 7 (-67963187489073) false).map Grid.toRows)
private def box27136_9_gram44_left : Option (Grid 12) := box27136_9_gram44_leftRows.map Grid.ofRows
private theorem box27136_9_gram44_left_eq : splitChild? row27136Orientation.signs box27136_9_gram44_run0 0 0 4 7 (-67963187489073) false = box27136_9_gram44_left := by decide +kernel

private def box27136_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram44_run0 0 0 4 7 (-67963187489073) true).map Grid.toRows)
private def box27136_9_gram44_right : Option (Grid 12) := box27136_9_gram44_rightRows.map Grid.ofRows
private theorem box27136_9_gram44_right_eq : splitChild? row27136Orientation.signs box27136_9_gram44_run0 0 0 4 7 (-67963187489073) true = box27136_9_gram44_right := by decide +kernel

private def box27136_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram44_left.bind (run row27136Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27136_9_gram45_run0 : Option (Grid 12) := box27136_9_gram45_run0Rows.map Grid.ofRows
private theorem box27136_9_gram45_run0_eq : (box27136_9_gram44_left.bind (run row27136Orientation.signs 1 0x7043)) = box27136_9_gram45_run0 := by decide +kernel

private theorem box27136_9_gram45_run : box27136_9_gram44_left.bind (run row27136Orientation.signs 1 0x7043) = box27136_9_gram45_run0 :=
  box27136_9_gram45_run0_eq

def box27136_9_gram45 : Tree 12 := .close 1 0x7043
private theorem box27136_9_gram45_checked : box27136_9_gram45.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram44_left = true :=
  Tree.checkToFrom_close_eq box27136_9_gram45_run (by decide +kernel)

private def box27136_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram44_right.bind (run row27136Orientation.signs 18 0x649792766394769260729271219064979276a0749781a041a374a1749174714376927140))).map Grid.toRows)
private def box27136_9_gram46_run0 : Option (Grid 12) := box27136_9_gram46_run0Rows.map Grid.ofRows
private theorem box27136_9_gram46_run0_eq : (box27136_9_gram44_right.bind (run row27136Orientation.signs 18 0x649792766394769260729271219064979276a0749781a041a374a1749174714376927140)) = box27136_9_gram46_run0 := by decide +kernel

private theorem box27136_9_gram46_run : box27136_9_gram44_right.bind (run row27136Orientation.signs 18 0x649792766394769260729271219064979276a0749781a041a374a1749174714376927140) = box27136_9_gram46_run0 :=
  box27136_9_gram46_run0_eq

private def box27136_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram46_run0 0 0 3 7 (151261196502920) false).map Grid.toRows)
private def box27136_9_gram46_left : Option (Grid 12) := box27136_9_gram46_leftRows.map Grid.ofRows
private theorem box27136_9_gram46_left_eq : splitChild? row27136Orientation.signs box27136_9_gram46_run0 0 0 3 7 (151261196502920) false = box27136_9_gram46_left := by decide +kernel

private def box27136_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_9_gram46_run0 0 0 3 7 (151261196502920) true).map Grid.toRows)
private def box27136_9_gram46_right : Option (Grid 12) := box27136_9_gram46_rightRows.map Grid.ofRows
private theorem box27136_9_gram46_right_eq : splitChild? row27136Orientation.signs box27136_9_gram46_run0 0 0 3 7 (151261196502920) true = box27136_9_gram46_right := by decide +kernel

private def box27136_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram46_left.bind (run row27136Orientation.signs 32 0x706276a9a6976094906264a0a6907620a69764976094769260729062927164a0a69060a9a69764979276a974a6b3769290629781927121806370813063a960a9a69792766394a974804376929781927121809174a6b38473827380737143))).map Grid.toRows)
private def box27136_9_gram47_run0 : Option (Grid 12) := box27136_9_gram47_run0Rows.map Grid.ofRows
private theorem box27136_9_gram47_run0_eq : (box27136_9_gram46_left.bind (run row27136Orientation.signs 32 0x706276a9a6976094906264a0a6907620a69764976094769260729062927164a0a69060a9a69764979276a974a6b3769290629781927121806370813063a960a9a69792766394a974804376929781927121809174a6b38473827380737143)) = box27136_9_gram47_run0 := by decide +kernel

private def box27136_9_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram47_run0.bind (run row27136Orientation.signs 15 0x706276a9a6976094906264a0a6907620a697649760947692607290629271))).map Grid.toRows)
private def box27136_9_gram47_run32 : Option (Grid 12) := box27136_9_gram47_run32Rows.map Grid.ofRows
private theorem box27136_9_gram47_run32_eq : (box27136_9_gram47_run0.bind (run row27136Orientation.signs 15 0x706276a9a6976094906264a0a6907620a697649760947692607290629271)) = box27136_9_gram47_run32 := by decide +kernel

private theorem box27136_9_gram47_run : box27136_9_gram46_left.bind (run row27136Orientation.signs 47 0x706276a9a6976094906264a0a6907620a69764976094769260729062927164a0a69060a9a69764979276a974a6b3769290629781927121806370813063a960a9a69792766394a974804376929781927121809174a6b38473827380737143) = box27136_9_gram47_run32 :=
  run_from_eq row27136Orientation.signs 32 15 0x706276a9a6976094906264a0a6907620a69764976094769260729062927164a0a69060a9a69764979276a974a6b3769290629781927121806370813063a960a9a69792766394a974804376929781927121809174a6b38473827380737143 box27136_9_gram47_run0_eq (box27136_9_gram47_run32_eq)

def box27136_9_gram47 : Tree 12 := .close 47 0x706276a9a6976094906264a0a6907620a69764976094769260729062927164a0a69060a9a69764979276a974a6b3769290629781927121806370813063a960a9a69792766394a974804376929781927121809174a6b38473827380737143
private theorem box27136_9_gram47_checked : box27136_9_gram47.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram46_left = true :=
  Tree.checkToFrom_close_eq box27136_9_gram47_run (by decide +kernel)

private def box27136_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_9_gram46_right.bind (run row27136Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27136_9_gram48_run0 : Option (Grid 12) := box27136_9_gram48_run0Rows.map Grid.ofRows
private theorem box27136_9_gram48_run0_eq : (box27136_9_gram46_right.bind (run row27136Orientation.signs 1 0x7043)) = box27136_9_gram48_run0 := by decide +kernel

private theorem box27136_9_gram48_run : box27136_9_gram46_right.bind (run row27136Orientation.signs 1 0x7043) = box27136_9_gram48_run0 :=
  box27136_9_gram48_run0_eq

def box27136_9_gram48 : Tree 12 := .close 1 0x7043
private theorem box27136_9_gram48_checked : box27136_9_gram48.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram46_right = true :=
  Tree.checkToFrom_close_eq box27136_9_gram48_run (by decide +kernel)

def box27136_9_gram46 : Tree 12 := .split 18 0x649792766394769260729271219064979276a0749781a041a374a1749174714376927140 3 7 (151261196502920) box27136_9_gram47 box27136_9_gram48
private theorem box27136_9_gram46_checked : box27136_9_gram46.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram44_right = true :=
  Tree.checkToFrom_split_eq box27136_9_gram46_run box27136_9_gram46_left_eq box27136_9_gram46_right_eq box27136_9_gram47_checked box27136_9_gram48_checked

def box27136_9_gram44 : Tree 12 := .split 15 0xa672a2b3b29692712190b9a3904321803270714093748273807371437043 4 7 (-67963187489073) box27136_9_gram45 box27136_9_gram46
private theorem box27136_9_gram44_checked : box27136_9_gram44.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram24_right = true :=
  Tree.checkToFrom_split_eq box27136_9_gram44_run box27136_9_gram44_left_eq box27136_9_gram44_right_eq box27136_9_gram45_checked box27136_9_gram46_checked

def box27136_9_gram24 : Tree 12 := .split 3 0xa1947194a974 3 7 (140016987361936) box27136_9_gram25 box27136_9_gram44
theorem box27136_9_gram24_checked : box27136_9_gram24.checkToFrom row27136Orientation.signs (fun _ => false) box27136_9_gram23_left = true :=
  Tree.checkToFrom_split_eq box27136_9_gram24_run box27136_9_gram24_left_eq box27136_9_gram24_right_eq box27136_9_gram25_checked box27136_9_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
