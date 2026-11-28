module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_23_gram789_run : box27686_23_gram788_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram788_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram788_left

private def box27686_23_gram789_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram788_left 0 0 3 7 (66186997918968) false).map Grid.toRows)
private def box27686_23_gram789_left : Option (Grid 12) := box27686_23_gram789_leftRows.map Grid.ofRows
private theorem box27686_23_gram789_left_eq : splitChild? row27686Orientation.signs box27686_23_gram788_left 0 0 3 7 (66186997918968) false = box27686_23_gram789_left := by decide +kernel

private def box27686_23_gram789_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram788_left 0 0 3 7 (66186997918968) true).map Grid.toRows)
private def box27686_23_gram789_right : Option (Grid 12) := box27686_23_gram789_rightRows.map Grid.ofRows
private theorem box27686_23_gram789_right_eq : splitChild? row27686Orientation.signs box27686_23_gram788_left 0 0 3 7 (66186997918968) true = box27686_23_gram789_right := by decide +kernel

private theorem box27686_23_gram790_run : box27686_23_gram789_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram789_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram789_left

private def box27686_23_gram790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram789_left 0 0 1 10 (71586646132273) false).map Grid.toRows)
private def box27686_23_gram790_left : Option (Grid 12) := box27686_23_gram790_leftRows.map Grid.ofRows
private theorem box27686_23_gram790_left_eq : splitChild? row27686Orientation.signs box27686_23_gram789_left 0 0 1 10 (71586646132273) false = box27686_23_gram790_left := by decide +kernel

private def box27686_23_gram790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram789_left 0 0 1 10 (71586646132273) true).map Grid.toRows)
private def box27686_23_gram790_right : Option (Grid 12) := box27686_23_gram790_rightRows.map Grid.ofRows
private theorem box27686_23_gram790_right_eq : splitChild? row27686Orientation.signs box27686_23_gram789_left 0 0 1 10 (71586646132273) true = box27686_23_gram790_right := by decide +kernel

private theorem box27686_23_gram791_run : box27686_23_gram790_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram790_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram790_left

private def box27686_23_gram791_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram790_left 0 0 1 7 (-150164085663804) false).map Grid.toRows)
private def box27686_23_gram791_left : Option (Grid 12) := box27686_23_gram791_leftRows.map Grid.ofRows
private theorem box27686_23_gram791_left_eq : splitChild? row27686Orientation.signs box27686_23_gram790_left 0 0 1 7 (-150164085663804) false = box27686_23_gram791_left := by decide +kernel

private def box27686_23_gram791_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram790_left 0 0 1 7 (-150164085663804) true).map Grid.toRows)
private def box27686_23_gram791_right : Option (Grid 12) := box27686_23_gram791_rightRows.map Grid.ofRows
private theorem box27686_23_gram791_right_eq : splitChild? row27686Orientation.signs box27686_23_gram790_left 0 0 1 7 (-150164085663804) true = box27686_23_gram791_right := by decide +kernel

private def box27686_23_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram791_left.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_23_gram792_run0 : Option (Grid 12) := box27686_23_gram792_run0Rows.map Grid.ofRows
private theorem box27686_23_gram792_run0_eq : (box27686_23_gram791_left.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_23_gram792_run0 := by decide +kernel

private theorem box27686_23_gram792_run : box27686_23_gram791_left.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_23_gram792_run0 :=
  box27686_23_gram792_run0_eq

def box27686_23_gram792 : Tree 12 := .close 3 0x321021733271
private theorem box27686_23_gram792_checked : box27686_23_gram792.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram791_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram792_run (by decide +kernel)

private def box27686_23_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram791_right.bind (run row27686Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27686_23_gram793_run0 : Option (Grid 12) := box27686_23_gram793_run0Rows.map Grid.ofRows
private theorem box27686_23_gram793_run0_eq : (box27686_23_gram791_right.bind (run row27686Orientation.signs 1 0x9741)) = box27686_23_gram793_run0 := by decide +kernel

private theorem box27686_23_gram793_run : box27686_23_gram791_right.bind (run row27686Orientation.signs 1 0x9741) = box27686_23_gram793_run0 :=
  box27686_23_gram793_run0_eq

private def box27686_23_gram793_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram793_run0 0 0 3 7 (42514645235178) false).map Grid.toRows)
private def box27686_23_gram793_left : Option (Grid 12) := box27686_23_gram793_leftRows.map Grid.ofRows
private theorem box27686_23_gram793_left_eq : splitChild? row27686Orientation.signs box27686_23_gram793_run0 0 0 3 7 (42514645235178) false = box27686_23_gram793_left := by decide +kernel

private def box27686_23_gram793_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram793_run0 0 0 3 7 (42514645235178) true).map Grid.toRows)
private def box27686_23_gram793_right : Option (Grid 12) := box27686_23_gram793_rightRows.map Grid.ofRows
private theorem box27686_23_gram793_right_eq : splitChild? row27686Orientation.signs box27686_23_gram793_run0 0 0 3 7 (42514645235178) true = box27686_23_gram793_right := by decide +kernel

private def box27686_23_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram793_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_23_gram794_run0 : Option (Grid 12) := box27686_23_gram794_run0Rows.map Grid.ofRows
private theorem box27686_23_gram794_run0_eq : (box27686_23_gram793_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_23_gram794_run0 := by decide +kernel

private theorem box27686_23_gram794_run : box27686_23_gram793_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_23_gram794_run0 :=
  box27686_23_gram794_run0_eq

private def box27686_23_gram794_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram794_run0 0 0 1 10 (48814234817367) false).map Grid.toRows)
private def box27686_23_gram794_left : Option (Grid 12) := box27686_23_gram794_leftRows.map Grid.ofRows
private theorem box27686_23_gram794_left_eq : splitChild? row27686Orientation.signs box27686_23_gram794_run0 0 0 1 10 (48814234817367) false = box27686_23_gram794_left := by decide +kernel

private def box27686_23_gram794_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram794_run0 0 0 1 10 (48814234817367) true).map Grid.toRows)
private def box27686_23_gram794_right : Option (Grid 12) := box27686_23_gram794_rightRows.map Grid.ofRows
private theorem box27686_23_gram794_right_eq : splitChild? row27686Orientation.signs box27686_23_gram794_run0 0 0 1 10 (48814234817367) true = box27686_23_gram794_right := by decide +kernel

private def box27686_23_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram794_left.bind (run row27686Orientation.signs 20 0x61735471637061a5a67563757563765360726375756363706375765363206072765275a154a152a1))).map Grid.toRows)
private def box27686_23_gram795_run0 : Option (Grid 12) := box27686_23_gram795_run0Rows.map Grid.ofRows
private theorem box27686_23_gram795_run0_eq : (box27686_23_gram794_left.bind (run row27686Orientation.signs 20 0x61735471637061a5a67563757563765360726375756363706375765363206072765275a154a152a1)) = box27686_23_gram795_run0 := by decide +kernel

private theorem box27686_23_gram795_run : box27686_23_gram794_left.bind (run row27686Orientation.signs 20 0x61735471637061a5a67563757563765360726375756363706375765363206072765275a154a152a1) = box27686_23_gram795_run0 :=
  box27686_23_gram795_run0_eq

private def box27686_23_gram795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram795_run0 0 0 1 7 (-133647777212945) false).map Grid.toRows)
private def box27686_23_gram795_left : Option (Grid 12) := box27686_23_gram795_leftRows.map Grid.ofRows
private theorem box27686_23_gram795_left_eq : splitChild? row27686Orientation.signs box27686_23_gram795_run0 0 0 1 7 (-133647777212945) false = box27686_23_gram795_left := by decide +kernel

private def box27686_23_gram795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram795_run0 0 0 1 7 (-133647777212945) true).map Grid.toRows)
private def box27686_23_gram795_right : Option (Grid 12) := box27686_23_gram795_rightRows.map Grid.ofRows
private theorem box27686_23_gram795_right_eq : splitChild? row27686Orientation.signs box27686_23_gram795_run0 0 0 1 7 (-133647777212945) true = box27686_23_gram795_right := by decide +kernel

private def box27686_23_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram795_left.bind (run row27686Orientation.signs 23 0x987387a2985282a152a1a271a25195419231974082302130321021a79276a27552739173756375a1637132717031))).map Grid.toRows)
private def box27686_23_gram796_run0 : Option (Grid 12) := box27686_23_gram796_run0Rows.map Grid.ofRows
private theorem box27686_23_gram796_run0_eq : (box27686_23_gram795_left.bind (run row27686Orientation.signs 23 0x987387a2985282a152a1a271a25195419231974082302130321021a79276a27552739173756375a1637132717031)) = box27686_23_gram796_run0 := by decide +kernel

private theorem box27686_23_gram796_run : box27686_23_gram795_left.bind (run row27686Orientation.signs 23 0x987387a2985282a152a1a271a25195419231974082302130321021a79276a27552739173756375a1637132717031) = box27686_23_gram796_run0 :=
  box27686_23_gram796_run0_eq

def box27686_23_gram796 : Tree 12 := .close 23 0x987387a2985282a152a1a271a25195419231974082302130321021a79276a27552739173756375a1637132717031
private theorem box27686_23_gram796_checked : box27686_23_gram796.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram795_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram796_run (by decide +kernel)

private def box27686_23_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram795_right.bind (run row27686Orientation.signs 20 0x987387a19870974087a380a3a341a04140314371437664a5a67563757563765375a1a47164517031))).map Grid.toRows)
private def box27686_23_gram797_run0 : Option (Grid 12) := box27686_23_gram797_run0Rows.map Grid.ofRows
private theorem box27686_23_gram797_run0_eq : (box27686_23_gram795_right.bind (run row27686Orientation.signs 20 0x987387a19870974087a380a3a341a04140314371437664a5a67563757563765375a1a47164517031)) = box27686_23_gram797_run0 := by decide +kernel

private theorem box27686_23_gram797_run : box27686_23_gram795_right.bind (run row27686Orientation.signs 20 0x987387a19870974087a380a3a341a04140314371437664a5a67563757563765375a1a47164517031) = box27686_23_gram797_run0 :=
  box27686_23_gram797_run0_eq

def box27686_23_gram797 : Tree 12 := .close 20 0x987387a19870974087a380a3a341a04140314371437664a5a67563757563765375a1a47164517031
private theorem box27686_23_gram797_checked : box27686_23_gram797.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram795_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram797_run (by decide +kernel)

def box27686_23_gram795 : Tree 12 := .split 20 0x61735471637061a5a67563757563765360726375756363706375765363206072765275a154a152a1 1 7 (-133647777212945) box27686_23_gram796 box27686_23_gram797
private theorem box27686_23_gram795_checked : box27686_23_gram795.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram794_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram795_run box27686_23_gram795_left_eq box27686_23_gram795_right_eq box27686_23_gram796_checked box27686_23_gram797_checked

private theorem box27686_23_gram798_run : box27686_23_gram794_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram794_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram794_right

private def box27686_23_gram798_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram794_right 0 0 1 7 (-133647777212945) false).map Grid.toRows)
private def box27686_23_gram798_left : Option (Grid 12) := box27686_23_gram798_leftRows.map Grid.ofRows
private theorem box27686_23_gram798_left_eq : splitChild? row27686Orientation.signs box27686_23_gram794_right 0 0 1 7 (-133647777212945) false = box27686_23_gram798_left := by decide +kernel

private def box27686_23_gram798_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram794_right 0 0 1 7 (-133647777212945) true).map Grid.toRows)
private def box27686_23_gram798_right : Option (Grid 12) := box27686_23_gram798_rightRows.map Grid.ofRows
private theorem box27686_23_gram798_right_eq : splitChild? row27686Orientation.signs box27686_23_gram794_right 0 0 1 7 (-133647777212945) true = box27686_23_gram798_right := by decide +kernel

private def box27686_23_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram798_left.bind (run row27686Orientation.signs 11 0x987387a1987087a38073a341437143709740a4717031))).map Grid.toRows)
private def box27686_23_gram799_run0 : Option (Grid 12) := box27686_23_gram799_run0Rows.map Grid.ofRows
private theorem box27686_23_gram799_run0_eq : (box27686_23_gram798_left.bind (run row27686Orientation.signs 11 0x987387a1987087a38073a341437143709740a4717031)) = box27686_23_gram799_run0 := by decide +kernel

private theorem box27686_23_gram799_run : box27686_23_gram798_left.bind (run row27686Orientation.signs 11 0x987387a1987087a38073a341437143709740a4717031) = box27686_23_gram799_run0 :=
  box27686_23_gram799_run0_eq

def box27686_23_gram799 : Tree 12 := .close 11 0x987387a1987087a38073a341437143709740a4717031
private theorem box27686_23_gram799_checked : box27686_23_gram799.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram798_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram799_run (by decide +kernel)

private def box27686_23_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram798_right.bind (run row27686Orientation.signs 12 0x987387a19870974087a3a34140314371435154a1a4717031))).map Grid.toRows)
private def box27686_23_gram800_run0 : Option (Grid 12) := box27686_23_gram800_run0Rows.map Grid.ofRows
private theorem box27686_23_gram800_run0_eq : (box27686_23_gram798_right.bind (run row27686Orientation.signs 12 0x987387a19870974087a3a34140314371435154a1a4717031)) = box27686_23_gram800_run0 := by decide +kernel

private theorem box27686_23_gram800_run : box27686_23_gram798_right.bind (run row27686Orientation.signs 12 0x987387a19870974087a3a34140314371435154a1a4717031) = box27686_23_gram800_run0 :=
  box27686_23_gram800_run0_eq

def box27686_23_gram800 : Tree 12 := .close 12 0x987387a19870974087a3a34140314371435154a1a4717031
private theorem box27686_23_gram800_checked : box27686_23_gram800.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram798_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram800_run (by decide +kernel)

def box27686_23_gram798 : Tree 12 := .split 0 0x0 1 7 (-133647777212945) box27686_23_gram799 box27686_23_gram800
private theorem box27686_23_gram798_checked : box27686_23_gram798.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram794_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram798_run box27686_23_gram798_left_eq box27686_23_gram798_right_eq box27686_23_gram799_checked box27686_23_gram800_checked

def box27686_23_gram794 : Tree 12 := .split 1 0x7031 1 10 (48814234817367) box27686_23_gram795 box27686_23_gram798
private theorem box27686_23_gram794_checked : box27686_23_gram794.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram793_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram794_run box27686_23_gram794_left_eq box27686_23_gram794_right_eq box27686_23_gram795_checked box27686_23_gram798_checked

private def box27686_23_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram793_right.bind (run row27686Orientation.signs 10 0x9231321082732130321021309273917332718731))).map Grid.toRows)
private def box27686_23_gram801_run0 : Option (Grid 12) := box27686_23_gram801_run0Rows.map Grid.ofRows
private theorem box27686_23_gram801_run0_eq : (box27686_23_gram793_right.bind (run row27686Orientation.signs 10 0x9231321082732130321021309273917332718731)) = box27686_23_gram801_run0 := by decide +kernel

private theorem box27686_23_gram801_run : box27686_23_gram793_right.bind (run row27686Orientation.signs 10 0x9231321082732130321021309273917332718731) = box27686_23_gram801_run0 :=
  box27686_23_gram801_run0_eq

private def box27686_23_gram801_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram801_run0 0 0 1 10 (48814234817367) false).map Grid.toRows)
private def box27686_23_gram801_left : Option (Grid 12) := box27686_23_gram801_leftRows.map Grid.ofRows
private theorem box27686_23_gram801_left_eq : splitChild? row27686Orientation.signs box27686_23_gram801_run0 0 0 1 10 (48814234817367) false = box27686_23_gram801_left := by decide +kernel

private def box27686_23_gram801_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram801_run0 0 0 1 10 (48814234817367) true).map Grid.toRows)
private def box27686_23_gram801_right : Option (Grid 12) := box27686_23_gram801_rightRows.map Grid.ofRows
private theorem box27686_23_gram801_right_eq : splitChild? row27686Orientation.signs box27686_23_gram801_run0 0 0 1 10 (48814234817367) true = box27686_23_gram801_right := by decide +kernel

private def box27686_23_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram801_left.bind (run row27686Orientation.signs 7 0x917497839832873282a1a271a251))).map Grid.toRows)
private def box27686_23_gram802_run0 : Option (Grid 12) := box27686_23_gram802_run0Rows.map Grid.ofRows
private theorem box27686_23_gram802_run0_eq : (box27686_23_gram801_left.bind (run row27686Orientation.signs 7 0x917497839832873282a1a271a251)) = box27686_23_gram802_run0 := by decide +kernel

private theorem box27686_23_gram802_run : box27686_23_gram801_left.bind (run row27686Orientation.signs 7 0x917497839832873282a1a271a251) = box27686_23_gram802_run0 :=
  box27686_23_gram802_run0_eq

def box27686_23_gram802 : Tree 12 := .close 7 0x917497839832873282a1a271a251
private theorem box27686_23_gram802_checked : box27686_23_gram802.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram801_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram802_run (by decide +kernel)

private def box27686_23_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram801_right.bind (run row27686Orientation.signs 3 0x42a1a471a251))).map Grid.toRows)
private def box27686_23_gram803_run0 : Option (Grid 12) := box27686_23_gram803_run0Rows.map Grid.ofRows
private theorem box27686_23_gram803_run0_eq : (box27686_23_gram801_right.bind (run row27686Orientation.signs 3 0x42a1a471a251)) = box27686_23_gram803_run0 := by decide +kernel

private theorem box27686_23_gram803_run : box27686_23_gram801_right.bind (run row27686Orientation.signs 3 0x42a1a471a251) = box27686_23_gram803_run0 :=
  box27686_23_gram803_run0_eq

private def box27686_23_gram803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram803_run0 0 0 1 7 (-133312919516829) false).map Grid.toRows)
private def box27686_23_gram803_left : Option (Grid 12) := box27686_23_gram803_leftRows.map Grid.ofRows
private theorem box27686_23_gram803_left_eq : splitChild? row27686Orientation.signs box27686_23_gram803_run0 0 0 1 7 (-133312919516829) false = box27686_23_gram803_left := by decide +kernel

private def box27686_23_gram803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram803_run0 0 0 1 7 (-133312919516829) true).map Grid.toRows)
private def box27686_23_gram803_right : Option (Grid 12) := box27686_23_gram803_rightRows.map Grid.ofRows
private theorem box27686_23_gram803_right_eq : splitChild? row27686Orientation.signs box27686_23_gram803_run0 0 0 1 7 (-133312919516829) true = box27686_23_gram803_right := by decide +kernel

private def box27686_23_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram803_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_23_gram804_run0 : Option (Grid 12) := box27686_23_gram804_run0Rows.map Grid.ofRows
private theorem box27686_23_gram804_run0_eq : (box27686_23_gram803_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_23_gram804_run0 := by decide +kernel

private theorem box27686_23_gram804_run : box27686_23_gram803_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_23_gram804_run0 :=
  box27686_23_gram804_run0_eq

def box27686_23_gram804 : Tree 12 := .close 1 0x3271
private theorem box27686_23_gram804_checked : box27686_23_gram804.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram803_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram804_run (by decide +kernel)

private def box27686_23_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram803_right.bind (run row27686Orientation.signs 15 0x90839873807387a1974087a3a3414031a3214372a4714371a27142717031))).map Grid.toRows)
private def box27686_23_gram805_run0 : Option (Grid 12) := box27686_23_gram805_run0Rows.map Grid.ofRows
private theorem box27686_23_gram805_run0_eq : (box27686_23_gram803_right.bind (run row27686Orientation.signs 15 0x90839873807387a1974087a3a3414031a3214372a4714371a27142717031)) = box27686_23_gram805_run0 := by decide +kernel

private theorem box27686_23_gram805_run : box27686_23_gram803_right.bind (run row27686Orientation.signs 15 0x90839873807387a1974087a3a3414031a3214372a4714371a27142717031) = box27686_23_gram805_run0 :=
  box27686_23_gram805_run0_eq

def box27686_23_gram805 : Tree 12 := .close 15 0x90839873807387a1974087a3a3414031a3214372a4714371a27142717031
private theorem box27686_23_gram805_checked : box27686_23_gram805.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram803_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram805_run (by decide +kernel)

def box27686_23_gram803 : Tree 12 := .split 3 0x42a1a471a251 1 7 (-133312919516829) box27686_23_gram804 box27686_23_gram805
private theorem box27686_23_gram803_checked : box27686_23_gram803.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram801_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram803_run box27686_23_gram803_left_eq box27686_23_gram803_right_eq box27686_23_gram804_checked box27686_23_gram805_checked

def box27686_23_gram801 : Tree 12 := .split 10 0x9231321082732130321021309273917332718731 1 10 (48814234817367) box27686_23_gram802 box27686_23_gram803
private theorem box27686_23_gram801_checked : box27686_23_gram801.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram793_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram801_run box27686_23_gram801_left_eq box27686_23_gram801_right_eq box27686_23_gram802_checked box27686_23_gram803_checked

def box27686_23_gram793 : Tree 12 := .split 1 0x9741 3 7 (42514645235178) box27686_23_gram794 box27686_23_gram801
private theorem box27686_23_gram793_checked : box27686_23_gram793.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram791_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram793_run box27686_23_gram793_left_eq box27686_23_gram793_right_eq box27686_23_gram794_checked box27686_23_gram801_checked

def box27686_23_gram791 : Tree 12 := .split 0 0x0 1 7 (-150164085663804) box27686_23_gram792 box27686_23_gram793
private theorem box27686_23_gram791_checked : box27686_23_gram791.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram790_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram791_run box27686_23_gram791_left_eq box27686_23_gram791_right_eq box27686_23_gram792_checked box27686_23_gram793_checked

private theorem box27686_23_gram806_run : box27686_23_gram790_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram790_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram790_right

private def box27686_23_gram806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram790_right 0 0 1 7 (-150164085663804) false).map Grid.toRows)
private def box27686_23_gram806_left : Option (Grid 12) := box27686_23_gram806_leftRows.map Grid.ofRows
private theorem box27686_23_gram806_left_eq : splitChild? row27686Orientation.signs box27686_23_gram790_right 0 0 1 7 (-150164085663804) false = box27686_23_gram806_left := by decide +kernel

private def box27686_23_gram806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram790_right 0 0 1 7 (-150164085663804) true).map Grid.toRows)
private def box27686_23_gram806_right : Option (Grid 12) := box27686_23_gram806_rightRows.map Grid.ofRows
private theorem box27686_23_gram806_right_eq : splitChild? row27686Orientation.signs box27686_23_gram790_right 0 0 1 7 (-150164085663804) true = box27686_23_gram806_right := by decide +kernel

private def box27686_23_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram806_left.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_23_gram807_run0 : Option (Grid 12) := box27686_23_gram807_run0Rows.map Grid.ofRows
private theorem box27686_23_gram807_run0_eq : (box27686_23_gram806_left.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_23_gram807_run0 := by decide +kernel

private theorem box27686_23_gram807_run : box27686_23_gram806_left.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_23_gram807_run0 :=
  box27686_23_gram807_run0_eq

def box27686_23_gram807 : Tree 12 := .close 3 0x321021733271
private theorem box27686_23_gram807_checked : box27686_23_gram807.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram806_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram807_run (by decide +kernel)

private def box27686_23_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram806_right.bind (run row27686Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27686_23_gram808_run0 : Option (Grid 12) := box27686_23_gram808_run0Rows.map Grid.ofRows
private theorem box27686_23_gram808_run0_eq : (box27686_23_gram806_right.bind (run row27686Orientation.signs 1 0x9741)) = box27686_23_gram808_run0 := by decide +kernel

private theorem box27686_23_gram808_run : box27686_23_gram806_right.bind (run row27686Orientation.signs 1 0x9741) = box27686_23_gram808_run0 :=
  box27686_23_gram808_run0_eq

private def box27686_23_gram808_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram808_run0 0 0 3 7 (42514645235178) false).map Grid.toRows)
private def box27686_23_gram808_left : Option (Grid 12) := box27686_23_gram808_leftRows.map Grid.ofRows
private theorem box27686_23_gram808_left_eq : splitChild? row27686Orientation.signs box27686_23_gram808_run0 0 0 3 7 (42514645235178) false = box27686_23_gram808_left := by decide +kernel

private def box27686_23_gram808_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram808_run0 0 0 3 7 (42514645235178) true).map Grid.toRows)
private def box27686_23_gram808_right : Option (Grid 12) := box27686_23_gram808_rightRows.map Grid.ofRows
private theorem box27686_23_gram808_right_eq : splitChild? row27686Orientation.signs box27686_23_gram808_run0 0 0 3 7 (42514645235178) true = box27686_23_gram808_right := by decide +kernel

private def box27686_23_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram808_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_23_gram809_run0 : Option (Grid 12) := box27686_23_gram809_run0Rows.map Grid.ofRows
private theorem box27686_23_gram809_run0_eq : (box27686_23_gram808_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_23_gram809_run0 := by decide +kernel

private theorem box27686_23_gram809_run : box27686_23_gram808_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_23_gram809_run0 :=
  box27686_23_gram809_run0_eq

private def box27686_23_gram809_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram809_run0 0 0 1 10 (94359057447178) false).map Grid.toRows)
private def box27686_23_gram809_left : Option (Grid 12) := box27686_23_gram809_leftRows.map Grid.ofRows
private theorem box27686_23_gram809_left_eq : splitChild? row27686Orientation.signs box27686_23_gram809_run0 0 0 1 10 (94359057447178) false = box27686_23_gram809_left := by decide +kernel

private def box27686_23_gram809_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram809_run0 0 0 1 10 (94359057447178) true).map Grid.toRows)
private def box27686_23_gram809_right : Option (Grid 12) := box27686_23_gram809_rightRows.map Grid.ofRows
private theorem box27686_23_gram809_right_eq : splitChild? row27686Orientation.signs box27686_23_gram809_run0 0 0 1 10 (94359057447178) true = box27686_23_gram809_right := by decide +kernel

private def box27686_23_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram809_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_23_gram810_run0 : Option (Grid 12) := box27686_23_gram810_run0Rows.map Grid.ofRows
private theorem box27686_23_gram810_run0_eq : (box27686_23_gram809_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_23_gram810_run0 := by decide +kernel

private theorem box27686_23_gram810_run : box27686_23_gram809_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_23_gram810_run0 :=
  box27686_23_gram810_run0_eq

private def box27686_23_gram810_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram810_run0 0 0 1 7 (-133647777212945) false).map Grid.toRows)
private def box27686_23_gram810_left : Option (Grid 12) := box27686_23_gram810_leftRows.map Grid.ofRows
private theorem box27686_23_gram810_left_eq : splitChild? row27686Orientation.signs box27686_23_gram810_run0 0 0 1 7 (-133647777212945) false = box27686_23_gram810_left := by decide +kernel

private def box27686_23_gram810_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram810_run0 0 0 1 7 (-133647777212945) true).map Grid.toRows)
private def box27686_23_gram810_right : Option (Grid 12) := box27686_23_gram810_rightRows.map Grid.ofRows
private theorem box27686_23_gram810_right_eq : splitChild? row27686Orientation.signs box27686_23_gram810_run0 0 0 1 7 (-133647777212945) true = box27686_23_gram810_right := by decide +kernel

private def box27686_23_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram810_left.bind (run row27686Orientation.signs 29 0xa9839873a32187909870a94097402130321087a380a3a273a0739073a271a051a941a34140319740213032102173507375a1a471437132717031))).map Grid.toRows)
private def box27686_23_gram811_run0 : Option (Grid 12) := box27686_23_gram811_run0Rows.map Grid.ofRows
private theorem box27686_23_gram811_run0_eq : (box27686_23_gram810_left.bind (run row27686Orientation.signs 29 0xa9839873a32187909870a94097402130321087a380a3a273a0739073a271a051a941a34140319740213032102173507375a1a471437132717031)) = box27686_23_gram811_run0 := by decide +kernel

private theorem box27686_23_gram811_run : box27686_23_gram810_left.bind (run row27686Orientation.signs 29 0xa9839873a32187909870a94097402130321087a380a3a273a0739073a271a051a941a34140319740213032102173507375a1a471437132717031) = box27686_23_gram811_run0 :=
  box27686_23_gram811_run0_eq

def box27686_23_gram811 : Tree 12 := .close 29 0xa9839873a32187909870a94097402130321087a380a3a273a0739073a271a051a941a34140319740213032102173507375a1a471437132717031
private theorem box27686_23_gram811_checked : box27686_23_gram811.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram810_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram811_run (by decide +kernel)

private def box27686_23_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram810_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a380a3a073a341403143717031))).map Grid.toRows)
private def box27686_23_gram812_run0 : Option (Grid 12) := box27686_23_gram812_run0Rows.map Grid.ofRows
private theorem box27686_23_gram812_run0_eq : (box27686_23_gram810_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a380a3a073a341403143717031)) = box27686_23_gram812_run0 := by decide +kernel

private theorem box27686_23_gram812_run : box27686_23_gram810_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a380a3a073a341403143717031) = box27686_23_gram812_run0 :=
  box27686_23_gram812_run0_eq

def box27686_23_gram812 : Tree 12 := .close 11 0x987387a19870974087a380a3a073a341403143717031
private theorem box27686_23_gram812_checked : box27686_23_gram812.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram810_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram812_run (by decide +kernel)

def box27686_23_gram810 : Tree 12 := .split 3 0x435154a1a471 1 7 (-133647777212945) box27686_23_gram811 box27686_23_gram812
private theorem box27686_23_gram810_checked : box27686_23_gram810.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram809_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram810_run box27686_23_gram810_left_eq box27686_23_gram810_right_eq box27686_23_gram811_checked box27686_23_gram812_checked

private def box27686_23_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram809_right.bind (run row27686Orientation.signs 4 0x435154a1a471a941))).map Grid.toRows)
private def box27686_23_gram813_run0 : Option (Grid 12) := box27686_23_gram813_run0Rows.map Grid.ofRows
private theorem box27686_23_gram813_run0_eq : (box27686_23_gram809_right.bind (run row27686Orientation.signs 4 0x435154a1a471a941)) = box27686_23_gram813_run0 := by decide +kernel

private theorem box27686_23_gram813_run : box27686_23_gram809_right.bind (run row27686Orientation.signs 4 0x435154a1a471a941) = box27686_23_gram813_run0 :=
  box27686_23_gram813_run0_eq

private def box27686_23_gram813_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram813_run0 0 0 1 7 (-133647777212945) false).map Grid.toRows)
private def box27686_23_gram813_left : Option (Grid 12) := box27686_23_gram813_leftRows.map Grid.ofRows
private theorem box27686_23_gram813_left_eq : splitChild? row27686Orientation.signs box27686_23_gram813_run0 0 0 1 7 (-133647777212945) false = box27686_23_gram813_left := by decide +kernel

private def box27686_23_gram813_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram813_run0 0 0 1 7 (-133647777212945) true).map Grid.toRows)
private def box27686_23_gram813_right : Option (Grid 12) := box27686_23_gram813_rightRows.map Grid.ofRows
private theorem box27686_23_gram813_right_eq : splitChild? row27686Orientation.signs box27686_23_gram813_run0 0 0 1 7 (-133647777212945) true = box27686_23_gram813_right := by decide +kernel

private def box27686_23_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram813_left.bind (run row27686Orientation.signs 30 0xa094a983a3219870a9409740321087a380a3a273a0739073a321974021303210a273a271a051a3414031213032102173507375a1a471437132717031))).map Grid.toRows)
private def box27686_23_gram814_run0 : Option (Grid 12) := box27686_23_gram814_run0Rows.map Grid.ofRows
private theorem box27686_23_gram814_run0_eq : (box27686_23_gram813_left.bind (run row27686Orientation.signs 30 0xa094a983a3219870a9409740321087a380a3a273a0739073a321974021303210a273a271a051a3414031213032102173507375a1a471437132717031)) = box27686_23_gram814_run0 := by decide +kernel

private theorem box27686_23_gram814_run : box27686_23_gram813_left.bind (run row27686Orientation.signs 30 0xa094a983a3219870a9409740321087a380a3a273a0739073a321974021303210a273a271a051a3414031213032102173507375a1a471437132717031) = box27686_23_gram814_run0 :=
  box27686_23_gram814_run0_eq

def box27686_23_gram814 : Tree 12 := .close 30 0xa094a983a3219870a9409740321087a380a3a273a0739073a321974021303210a273a271a051a3414031213032102173507375a1a471437132717031
private theorem box27686_23_gram814_checked : box27686_23_gram814.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram813_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram814_run (by decide +kernel)

private def box27686_23_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram813_right.bind (run row27686Orientation.signs 14 0xa094a9839870974087a380a3a073a051a34150414031a47143717031))).map Grid.toRows)
private def box27686_23_gram815_run0 : Option (Grid 12) := box27686_23_gram815_run0Rows.map Grid.ofRows
private theorem box27686_23_gram815_run0_eq : (box27686_23_gram813_right.bind (run row27686Orientation.signs 14 0xa094a9839870974087a380a3a073a051a34150414031a47143717031)) = box27686_23_gram815_run0 := by decide +kernel

private theorem box27686_23_gram815_run : box27686_23_gram813_right.bind (run row27686Orientation.signs 14 0xa094a9839870974087a380a3a073a051a34150414031a47143717031) = box27686_23_gram815_run0 :=
  box27686_23_gram815_run0_eq

def box27686_23_gram815 : Tree 12 := .close 14 0xa094a9839870974087a380a3a073a051a34150414031a47143717031
private theorem box27686_23_gram815_checked : box27686_23_gram815.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram813_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram815_run (by decide +kernel)

def box27686_23_gram813 : Tree 12 := .split 4 0x435154a1a471a941 1 7 (-133647777212945) box27686_23_gram814 box27686_23_gram815
private theorem box27686_23_gram813_checked : box27686_23_gram813.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram809_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram813_run box27686_23_gram813_left_eq box27686_23_gram813_right_eq box27686_23_gram814_checked box27686_23_gram815_checked

def box27686_23_gram809 : Tree 12 := .split 1 0x9173 1 10 (94359057447178) box27686_23_gram810 box27686_23_gram813
private theorem box27686_23_gram809_checked : box27686_23_gram809.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram808_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram809_run box27686_23_gram809_left_eq box27686_23_gram809_right_eq box27686_23_gram810_checked box27686_23_gram813_checked

private def box27686_23_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram808_right.bind (run row27686Orientation.signs 11 0xa4715021213032102130321021303210217343713271))).map Grid.toRows)
private def box27686_23_gram816_run0 : Option (Grid 12) := box27686_23_gram816_run0Rows.map Grid.ofRows
private theorem box27686_23_gram816_run0_eq : (box27686_23_gram808_right.bind (run row27686Orientation.signs 11 0xa4715021213032102130321021303210217343713271)) = box27686_23_gram816_run0 := by decide +kernel

private theorem box27686_23_gram816_run : box27686_23_gram808_right.bind (run row27686Orientation.signs 11 0xa4715021213032102130321021303210217343713271) = box27686_23_gram816_run0 :=
  box27686_23_gram816_run0_eq

private def box27686_23_gram816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram816_run0 0 0 1 10 (94359057447178) false).map Grid.toRows)
private def box27686_23_gram816_left : Option (Grid 12) := box27686_23_gram816_leftRows.map Grid.ofRows
private theorem box27686_23_gram816_left_eq : splitChild? row27686Orientation.signs box27686_23_gram816_run0 0 0 1 10 (94359057447178) false = box27686_23_gram816_left := by decide +kernel

private def box27686_23_gram816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram816_run0 0 0 1 10 (94359057447178) true).map Grid.toRows)
private def box27686_23_gram816_right : Option (Grid 12) := box27686_23_gram816_rightRows.map Grid.ofRows
private theorem box27686_23_gram816_right_eq : splitChild? row27686Orientation.signs box27686_23_gram816_run0 0 0 1 10 (94359057447178) true = box27686_23_gram816_right := by decide +kernel

private def box27686_23_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram816_left.bind (run row27686Orientation.signs 15 0x87a3a321a27342a1a321a273a341a321a2734351a34154a1a471a271a051))).map Grid.toRows)
private def box27686_23_gram817_run0 : Option (Grid 12) := box27686_23_gram817_run0Rows.map Grid.ofRows
private theorem box27686_23_gram817_run0_eq : (box27686_23_gram816_left.bind (run row27686Orientation.signs 15 0x87a3a321a27342a1a321a273a341a321a2734351a34154a1a471a271a051)) = box27686_23_gram817_run0 := by decide +kernel

private theorem box27686_23_gram817_run : box27686_23_gram816_left.bind (run row27686Orientation.signs 15 0x87a3a321a27342a1a321a273a341a321a2734351a34154a1a471a271a051) = box27686_23_gram817_run0 :=
  box27686_23_gram817_run0_eq

private def box27686_23_gram817_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram817_run0 0 0 1 7 (-133312919516829) false).map Grid.toRows)
private def box27686_23_gram817_left : Option (Grid 12) := box27686_23_gram817_leftRows.map Grid.ofRows
private theorem box27686_23_gram817_left_eq : splitChild? row27686Orientation.signs box27686_23_gram817_run0 0 0 1 7 (-133312919516829) false = box27686_23_gram817_left := by decide +kernel

private def box27686_23_gram817_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram817_run0 0 0 1 7 (-133312919516829) true).map Grid.toRows)
private def box27686_23_gram817_right : Option (Grid 12) := box27686_23_gram817_rightRows.map Grid.ofRows
private theorem box27686_23_gram817_right_eq : splitChild? row27686Orientation.signs box27686_23_gram817_run0 0 0 1 7 (-133312919516829) true = box27686_23_gram817_right := by decide +kernel

private def box27686_23_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram817_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_23_gram818_run0 : Option (Grid 12) := box27686_23_gram818_run0Rows.map Grid.ofRows
private theorem box27686_23_gram818_run0_eq : (box27686_23_gram817_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_23_gram818_run0 := by decide +kernel

private theorem box27686_23_gram818_run : box27686_23_gram817_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_23_gram818_run0 :=
  box27686_23_gram818_run0_eq

def box27686_23_gram818 : Tree 12 := .close 1 0x3271
private theorem box27686_23_gram818_checked : box27686_23_gram818.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram817_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram818_run (by decide +kernel)

private def box27686_23_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram817_right.bind (run row27686Orientation.signs 22 0xa094a983a073a34140319870974087a34351a941a3414031a3218073437254a1a4714371a271427187317031))).map Grid.toRows)
private def box27686_23_gram819_run0 : Option (Grid 12) := box27686_23_gram819_run0Rows.map Grid.ofRows
private theorem box27686_23_gram819_run0_eq : (box27686_23_gram817_right.bind (run row27686Orientation.signs 22 0xa094a983a073a34140319870974087a34351a941a3414031a3218073437254a1a4714371a271427187317031)) = box27686_23_gram819_run0 := by decide +kernel

private theorem box27686_23_gram819_run : box27686_23_gram817_right.bind (run row27686Orientation.signs 22 0xa094a983a073a34140319870974087a34351a941a3414031a3218073437254a1a4714371a271427187317031) = box27686_23_gram819_run0 :=
  box27686_23_gram819_run0_eq

def box27686_23_gram819 : Tree 12 := .close 22 0xa094a983a073a34140319870974087a34351a941a3414031a3218073437254a1a4714371a271427187317031
private theorem box27686_23_gram819_checked : box27686_23_gram819.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram817_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram819_run (by decide +kernel)

def box27686_23_gram817 : Tree 12 := .split 15 0x87a3a321a27342a1a321a273a341a321a2734351a34154a1a471a271a051 1 7 (-133312919516829) box27686_23_gram818 box27686_23_gram819
private theorem box27686_23_gram817_checked : box27686_23_gram817.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram816_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram817_run box27686_23_gram817_left_eq box27686_23_gram817_right_eq box27686_23_gram818_checked box27686_23_gram819_checked

private def box27686_23_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram816_right.bind (run row27686Orientation.signs 7 0xa273a341435154a1a471a051a941))).map Grid.toRows)
private def box27686_23_gram820_run0 : Option (Grid 12) := box27686_23_gram820_run0Rows.map Grid.ofRows
private theorem box27686_23_gram820_run0_eq : (box27686_23_gram816_right.bind (run row27686Orientation.signs 7 0xa273a341435154a1a471a051a941)) = box27686_23_gram820_run0 := by decide +kernel

private theorem box27686_23_gram820_run : box27686_23_gram816_right.bind (run row27686Orientation.signs 7 0xa273a341435154a1a471a051a941) = box27686_23_gram820_run0 :=
  box27686_23_gram820_run0_eq

private def box27686_23_gram820_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram820_run0 0 0 1 7 (-133312919516829) false).map Grid.toRows)
private def box27686_23_gram820_left : Option (Grid 12) := box27686_23_gram820_leftRows.map Grid.ofRows
private theorem box27686_23_gram820_left_eq : splitChild? row27686Orientation.signs box27686_23_gram820_run0 0 0 1 7 (-133312919516829) false = box27686_23_gram820_left := by decide +kernel

private def box27686_23_gram820_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram820_run0 0 0 1 7 (-133312919516829) true).map Grid.toRows)
private def box27686_23_gram820_right : Option (Grid 12) := box27686_23_gram820_rightRows.map Grid.ofRows
private theorem box27686_23_gram820_right_eq : splitChild? row27686Orientation.signs box27686_23_gram820_run0 0 0 1 7 (-133312919516829) true = box27686_23_gram820_right := by decide +kernel

private def box27686_23_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram820_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_23_gram821_run0 : Option (Grid 12) := box27686_23_gram821_run0Rows.map Grid.ofRows
private theorem box27686_23_gram821_run0_eq : (box27686_23_gram820_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_23_gram821_run0 := by decide +kernel

private theorem box27686_23_gram821_run : box27686_23_gram820_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_23_gram821_run0 :=
  box27686_23_gram821_run0_eq

def box27686_23_gram821 : Tree 12 := .close 1 0x3271
private theorem box27686_23_gram821_checked : box27686_23_gram821.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram820_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram821_run (by decide +kernel)

private def box27686_23_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram820_right.bind (run row27686Orientation.signs 28 0xa094a98398a09870a940974087a3a983a0738073a3414031a3219870974087a3a27380734351a3414031a32154a1a4714371a27187317031))).map Grid.toRows)
private def box27686_23_gram822_run0 : Option (Grid 12) := box27686_23_gram822_run0Rows.map Grid.ofRows
private theorem box27686_23_gram822_run0_eq : (box27686_23_gram820_right.bind (run row27686Orientation.signs 28 0xa094a98398a09870a940974087a3a983a0738073a3414031a3219870974087a3a27380734351a3414031a32154a1a4714371a27187317031)) = box27686_23_gram822_run0 := by decide +kernel

private theorem box27686_23_gram822_run : box27686_23_gram820_right.bind (run row27686Orientation.signs 28 0xa094a98398a09870a940974087a3a983a0738073a3414031a3219870974087a3a27380734351a3414031a32154a1a4714371a27187317031) = box27686_23_gram822_run0 :=
  box27686_23_gram822_run0_eq

def box27686_23_gram822 : Tree 12 := .close 28 0xa094a98398a09870a940974087a3a983a0738073a3414031a3219870974087a3a27380734351a3414031a32154a1a4714371a27187317031
private theorem box27686_23_gram822_checked : box27686_23_gram822.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram820_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram822_run (by decide +kernel)

def box27686_23_gram820 : Tree 12 := .split 7 0xa273a341435154a1a471a051a941 1 7 (-133312919516829) box27686_23_gram821 box27686_23_gram822
private theorem box27686_23_gram820_checked : box27686_23_gram820.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram816_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram820_run box27686_23_gram820_left_eq box27686_23_gram820_right_eq box27686_23_gram821_checked box27686_23_gram822_checked

def box27686_23_gram816 : Tree 12 := .split 11 0xa4715021213032102130321021303210217343713271 1 10 (94359057447178) box27686_23_gram817 box27686_23_gram820
private theorem box27686_23_gram816_checked : box27686_23_gram816.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram808_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram816_run box27686_23_gram816_left_eq box27686_23_gram816_right_eq box27686_23_gram817_checked box27686_23_gram820_checked

def box27686_23_gram808 : Tree 12 := .split 1 0x9741 3 7 (42514645235178) box27686_23_gram809 box27686_23_gram816
private theorem box27686_23_gram808_checked : box27686_23_gram808.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram806_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram808_run box27686_23_gram808_left_eq box27686_23_gram808_right_eq box27686_23_gram809_checked box27686_23_gram816_checked

def box27686_23_gram806 : Tree 12 := .split 0 0x0 1 7 (-150164085663804) box27686_23_gram807 box27686_23_gram808
private theorem box27686_23_gram806_checked : box27686_23_gram806.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram790_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram806_run box27686_23_gram806_left_eq box27686_23_gram806_right_eq box27686_23_gram807_checked box27686_23_gram808_checked

def box27686_23_gram790 : Tree 12 := .split 0 0x0 1 10 (71586646132273) box27686_23_gram791 box27686_23_gram806
private theorem box27686_23_gram790_checked : box27686_23_gram790.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram789_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram790_run box27686_23_gram790_left_eq box27686_23_gram790_right_eq box27686_23_gram791_checked box27686_23_gram806_checked

private def box27686_23_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram789_right.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_23_gram823_run0 : Option (Grid 12) := box27686_23_gram823_run0Rows.map Grid.ofRows
private theorem box27686_23_gram823_run0_eq : (box27686_23_gram789_right.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_23_gram823_run0 := by decide +kernel

private theorem box27686_23_gram823_run : box27686_23_gram789_right.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_23_gram823_run0 :=
  box27686_23_gram823_run0_eq

def box27686_23_gram823 : Tree 12 := .close 3 0x321021733271
private theorem box27686_23_gram823_checked : box27686_23_gram823.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram789_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram823_run (by decide +kernel)

def box27686_23_gram789 : Tree 12 := .split 0 0x0 3 7 (66186997918968) box27686_23_gram790 box27686_23_gram823
theorem box27686_23_gram789_checked : box27686_23_gram789.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram788_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram789_run box27686_23_gram789_left_eq box27686_23_gram789_right_eq box27686_23_gram790_checked box27686_23_gram823_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
