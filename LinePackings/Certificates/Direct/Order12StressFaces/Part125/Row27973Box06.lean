module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27973 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27973_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27973Pattern row27973Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box27973_6_start : Option (Grid 12) := box27973_6_startRows.map Grid.ofRows
private theorem box27973_6_start_eq : (some (angleStart row27973Pattern row27973Cuts (206373934487043, 206743370393976))) = box27973_6_start := by decide +kernel

private def box27973_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_6_start.bind (run row27973Orientation.signs 7 0x2130321021303210213052636042))).map Grid.toRows)
private def box27973_6_gram0_run0 : Option (Grid 12) := box27973_6_gram0_run0Rows.map Grid.ofRows
private theorem box27973_6_gram0_run0_eq : (box27973_6_start.bind (run row27973Orientation.signs 7 0x2130321021303210213052636042)) = box27973_6_gram0_run0 := by decide +kernel

private theorem box27973_6_gram0_run : box27973_6_start.bind (run row27973Orientation.signs 7 0x2130321021303210213052636042) = box27973_6_gram0_run0 :=
  box27973_6_gram0_run0_eq

private def box27973_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_6_gram0_run0 0 0 1 9 (115383091528045) false).map Grid.toRows)
private def box27973_6_gram0_left : Option (Grid 12) := box27973_6_gram0_leftRows.map Grid.ofRows
private theorem box27973_6_gram0_left_eq : splitChild? row27973Orientation.signs box27973_6_gram0_run0 0 0 1 9 (115383091528045) false = box27973_6_gram0_left := by decide +kernel

private def box27973_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_6_gram0_run0 0 0 1 9 (115383091528045) true).map Grid.toRows)
private def box27973_6_gram0_right : Option (Grid 12) := box27973_6_gram0_rightRows.map Grid.ofRows
private theorem box27973_6_gram0_right_eq : splitChild? row27973Orientation.signs box27973_6_gram0_run0 0 0 1 9 (115383091528045) true = box27973_6_gram0_right := by decide +kernel

private def box27973_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_6_gram0_left.bind (run row27973Orientation.signs 1 0x9541))).map Grid.toRows)
private def box27973_6_gram1_run0 : Option (Grid 12) := box27973_6_gram1_run0Rows.map Grid.ofRows
private theorem box27973_6_gram1_run0_eq : (box27973_6_gram0_left.bind (run row27973Orientation.signs 1 0x9541)) = box27973_6_gram1_run0 := by decide +kernel

private theorem box27973_6_gram1_run : box27973_6_gram0_left.bind (run row27973Orientation.signs 1 0x9541) = box27973_6_gram1_run0 :=
  box27973_6_gram1_run0_eq

private def box27973_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_6_gram1_run0 0 0 5 9 (-101720316496456) false).map Grid.toRows)
private def box27973_6_gram1_left : Option (Grid 12) := box27973_6_gram1_leftRows.map Grid.ofRows
private theorem box27973_6_gram1_left_eq : splitChild? row27973Orientation.signs box27973_6_gram1_run0 0 0 5 9 (-101720316496456) false = box27973_6_gram1_left := by decide +kernel

private def box27973_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_6_gram1_run0 0 0 5 9 (-101720316496456) true).map Grid.toRows)
private def box27973_6_gram1_right : Option (Grid 12) := box27973_6_gram1_rightRows.map Grid.ofRows
private theorem box27973_6_gram1_right_eq : splitChild? row27973Orientation.signs box27973_6_gram1_run0 0 0 5 9 (-101720316496456) true = box27973_6_gram1_right := by decide +kernel

private def box27973_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_6_gram1_left.bind (run row27973Orientation.signs 19 0x3210325421545263534242515241432121303210215442515241213032102154529692409465))).map Grid.toRows)
private def box27973_6_gram2_run0 : Option (Grid 12) := box27973_6_gram2_run0Rows.map Grid.ofRows
private theorem box27973_6_gram2_run0_eq : (box27973_6_gram1_left.bind (run row27973Orientation.signs 19 0x3210325421545263534242515241432121303210215442515241213032102154529692409465)) = box27973_6_gram2_run0 := by decide +kernel

private theorem box27973_6_gram2_run : box27973_6_gram1_left.bind (run row27973Orientation.signs 19 0x3210325421545263534242515241432121303210215442515241213032102154529692409465) = box27973_6_gram2_run0 :=
  box27973_6_gram2_run0_eq

def box27973_6_gram2 : Tree 12 := .close 19 0x3210325421545263534242515241432121303210215442515241213032102154529692409465
private theorem box27973_6_gram2_checked : box27973_6_gram2.checkToFrom row27973Orientation.signs (fun _ => false) box27973_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box27973_6_gram2_run (by decide +kernel)

private def box27973_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_6_gram1_right.bind (run row27973Orientation.signs 1 0xb695))).map Grid.toRows)
private def box27973_6_gram3_run0 : Option (Grid 12) := box27973_6_gram3_run0Rows.map Grid.ofRows
private theorem box27973_6_gram3_run0_eq : (box27973_6_gram1_right.bind (run row27973Orientation.signs 1 0xb695)) = box27973_6_gram3_run0 := by decide +kernel

private theorem box27973_6_gram3_run : box27973_6_gram1_right.bind (run row27973Orientation.signs 1 0xb695) = box27973_6_gram3_run0 :=
  box27973_6_gram3_run0_eq

private def box27973_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_6_gram3_run0 0 0 1 9 (70459653446028) false).map Grid.toRows)
private def box27973_6_gram3_left : Option (Grid 12) := box27973_6_gram3_leftRows.map Grid.ofRows
private theorem box27973_6_gram3_left_eq : splitChild? row27973Orientation.signs box27973_6_gram3_run0 0 0 1 9 (70459653446028) false = box27973_6_gram3_left := by decide +kernel

private def box27973_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_6_gram3_run0 0 0 1 9 (70459653446028) true).map Grid.toRows)
private def box27973_6_gram3_right : Option (Grid 12) := box27973_6_gram3_rightRows.map Grid.ofRows
private theorem box27973_6_gram3_right_eq : splitChild? row27973Orientation.signs box27973_6_gram3_run0 0 0 1 9 (70459653446028) true = box27973_6_gram3_right := by decide +kernel

private def box27973_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_6_gram3_left.bind (run row27973Orientation.signs 22 0xb096b08390836083865360428591409198319031803186b963b9b39894a78193918398b18091945198319731))).map Grid.toRows)
private def box27973_6_gram4_run0 : Option (Grid 12) := box27973_6_gram4_run0Rows.map Grid.ofRows
private theorem box27973_6_gram4_run0_eq : (box27973_6_gram3_left.bind (run row27973Orientation.signs 22 0xb096b08390836083865360428591409198319031803186b963b9b39894a78193918398b18091945198319731)) = box27973_6_gram4_run0 := by decide +kernel

private theorem box27973_6_gram4_run : box27973_6_gram3_left.bind (run row27973Orientation.signs 22 0xb096b08390836083865360428591409198319031803186b963b9b39894a78193918398b18091945198319731) = box27973_6_gram4_run0 :=
  box27973_6_gram4_run0_eq

def box27973_6_gram4 : Tree 12 := .close 22 0xb096b08390836083865360428591409198319031803186b963b9b39894a78193918398b18091945198319731
private theorem box27973_6_gram4_checked : box27973_6_gram4.checkToFrom row27973Orientation.signs (fun _ => false) box27973_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box27973_6_gram4_run (by decide +kernel)

private theorem box27973_6_gram5_run : box27973_6_gram3_right.bind (run row27973Orientation.signs 0 0x0) = box27973_6_gram3_right :=
  run_from_zero row27973Orientation.signs 0 box27973_6_gram3_right

private def box27973_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_6_gram3_right 0 0 5 9 (-61433458984618) false).map Grid.toRows)
private def box27973_6_gram5_left : Option (Grid 12) := box27973_6_gram5_leftRows.map Grid.ofRows
private theorem box27973_6_gram5_left_eq : splitChild? row27973Orientation.signs box27973_6_gram3_right 0 0 5 9 (-61433458984618) false = box27973_6_gram5_left := by decide +kernel

private def box27973_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_6_gram3_right 0 0 5 9 (-61433458984618) true).map Grid.toRows)
private def box27973_6_gram5_right : Option (Grid 12) := box27973_6_gram5_rightRows.map Grid.ofRows
private theorem box27973_6_gram5_right_eq : splitChild? row27973Orientation.signs box27973_6_gram3_right 0 0 5 9 (-61433458984618) true = box27973_6_gram5_right := by decide +kernel

private def box27973_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_6_gram5_left.bind (run row27973Orientation.signs 1 0xb365))).map Grid.toRows)
private def box27973_6_gram6_run0 : Option (Grid 12) := box27973_6_gram6_run0Rows.map Grid.ofRows
private theorem box27973_6_gram6_run0_eq : (box27973_6_gram5_left.bind (run row27973Orientation.signs 1 0xb365)) = box27973_6_gram6_run0 := by decide +kernel

private theorem box27973_6_gram6_run : box27973_6_gram5_left.bind (run row27973Orientation.signs 1 0xb365) = box27973_6_gram6_run0 :=
  box27973_6_gram6_run0_eq

private def box27973_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_6_gram6_run0 0 0 1 9 (92921372487036) false).map Grid.toRows)
private def box27973_6_gram6_left : Option (Grid 12) := box27973_6_gram6_leftRows.map Grid.ofRows
private theorem box27973_6_gram6_left_eq : splitChild? row27973Orientation.signs box27973_6_gram6_run0 0 0 1 9 (92921372487036) false = box27973_6_gram6_left := by decide +kernel

private def box27973_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_6_gram6_run0 0 0 1 9 (92921372487036) true).map Grid.toRows)
private def box27973_6_gram6_right : Option (Grid 12) := box27973_6_gram6_rightRows.map Grid.ofRows
private theorem box27973_6_gram6_right_eq : splitChild? row27973Orientation.signs box27973_6_gram6_run0 0 0 1 9 (92921372487036) true = box27973_6_gram6_right := by decide +kernel

private def box27973_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_6_gram6_left.bind (run row27973Orientation.signs 32 0xa5909560a54060b940a9a0b8b0a8b0965096a095a0727042604250427091425140314321945043502130321060b9a29652965096a6b597a42154b0836042b391509140915241b690b390946092602130321060b950b95296b09621546042b0919240213060b95296b083809140919460924032408193604298b14391409194519031))).map Grid.toRows)
private def box27973_6_gram7_run0 : Option (Grid 12) := box27973_6_gram7_run0Rows.map Grid.ofRows
private theorem box27973_6_gram7_run0_eq : (box27973_6_gram6_left.bind (run row27973Orientation.signs 32 0xa5909560a54060b940a9a0b8b0a8b0965096a095a0727042604250427091425140314321945043502130321060b9a29652965096a6b597a42154b0836042b391509140915241b690b390946092602130321060b950b95296b09621546042b0919240213060b95296b083809140919460924032408193604298b14391409194519031)) = box27973_6_gram7_run0 := by decide +kernel

private def box27973_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_6_gram7_run0.bind (run row27973Orientation.signs 32 0xa5909560a54060b940a9a0b8b0a8b0965096a095a0727042604250427091425140314321945043502130321060b9a29652965096a6b597a42154b0836042b3915091))).map Grid.toRows)
private def box27973_6_gram7_run32 : Option (Grid 12) := box27973_6_gram7_run32Rows.map Grid.ofRows
private theorem box27973_6_gram7_run32_eq : (box27973_6_gram7_run0.bind (run row27973Orientation.signs 32 0xa5909560a54060b940a9a0b8b0a8b0965096a095a0727042604250427091425140314321945043502130321060b9a29652965096a6b597a42154b0836042b3915091)) = box27973_6_gram7_run32 := by decide +kernel

private def box27973_6_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_6_gram7_run32.bind (run row27973Orientation.signs 1 0xa590))).map Grid.toRows)
private def box27973_6_gram7_run64 : Option (Grid 12) := box27973_6_gram7_run64Rows.map Grid.ofRows
private theorem box27973_6_gram7_run64_eq : (box27973_6_gram7_run32.bind (run row27973Orientation.signs 1 0xa590)) = box27973_6_gram7_run64 := by decide +kernel

private theorem box27973_6_gram7_run : box27973_6_gram6_left.bind (run row27973Orientation.signs 65 0xa5909560a54060b940a9a0b8b0a8b0965096a095a0727042604250427091425140314321945043502130321060b9a29652965096a6b597a42154b0836042b391509140915241b690b390946092602130321060b950b95296b09621546042b0919240213060b95296b083809140919460924032408193604298b14391409194519031) = box27973_6_gram7_run64 :=
  run_from_eq row27973Orientation.signs 32 33 0xa5909560a54060b940a9a0b8b0a8b0965096a095a0727042604250427091425140314321945043502130321060b9a29652965096a6b597a42154b0836042b391509140915241b690b390946092602130321060b950b95296b09621546042b0919240213060b95296b083809140919460924032408193604298b14391409194519031 box27973_6_gram7_run0_eq (run_from_eq row27973Orientation.signs 32 1 0xa5909560a54060b940a9a0b8b0a8b0965096a095a0727042604250427091425140314321945043502130321060b9a29652965096a6b597a42154b0836042b3915091 box27973_6_gram7_run32_eq (box27973_6_gram7_run64_eq))

def box27973_6_gram7 : Tree 12 := .close 65 0xa5909560a54060b940a9a0b8b0a8b0965096a095a0727042604250427091425140314321945043502130321060b9a29652965096a6b597a42154b0836042b391509140915241b690b390946092602130321060b950b95296b09621546042b0919240213060b95296b083809140919460924032408193604298b14391409194519031
private theorem box27973_6_gram7_checked : box27973_6_gram7.checkToFrom row27973Orientation.signs (fun _ => false) box27973_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box27973_6_gram7_run (by decide +kernel)

private def box27973_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_6_gram6_right.bind (run row27973Orientation.signs 28 0x543043105096406260b9b065506260424091946060b95296b0656042409150419460924060b9b065604360424391b0915091409194519031))).map Grid.toRows)
private def box27973_6_gram8_run0 : Option (Grid 12) := box27973_6_gram8_run0Rows.map Grid.ofRows
private theorem box27973_6_gram8_run0_eq : (box27973_6_gram6_right.bind (run row27973Orientation.signs 28 0x543043105096406260b9b065506260424091946060b95296b0656042409150419460924060b9b065604360424391b0915091409194519031)) = box27973_6_gram8_run0 := by decide +kernel

private theorem box27973_6_gram8_run : box27973_6_gram6_right.bind (run row27973Orientation.signs 28 0x543043105096406260b9b065506260424091946060b95296b0656042409150419460924060b9b065604360424391b0915091409194519031) = box27973_6_gram8_run0 :=
  box27973_6_gram8_run0_eq

def box27973_6_gram8 : Tree 12 := .close 28 0x543043105096406260b9b065506260424091946060b95296b0656042409150419460924060b9b065604360424391b0915091409194519031
private theorem box27973_6_gram8_checked : box27973_6_gram8.checkToFrom row27973Orientation.signs (fun _ => false) box27973_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box27973_6_gram8_run (by decide +kernel)

def box27973_6_gram6 : Tree 12 := .split 1 0xb365 1 9 (92921372487036) box27973_6_gram7 box27973_6_gram8
private theorem box27973_6_gram6_checked : box27973_6_gram6.checkToFrom row27973Orientation.signs (fun _ => false) box27973_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box27973_6_gram6_run box27973_6_gram6_left_eq box27973_6_gram6_right_eq box27973_6_gram7_checked box27973_6_gram8_checked

private def box27973_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_6_gram5_right.bind (run row27973Orientation.signs 1 0xb695))).map Grid.toRows)
private def box27973_6_gram9_run0 : Option (Grid 12) := box27973_6_gram9_run0Rows.map Grid.ofRows
private theorem box27973_6_gram9_run0_eq : (box27973_6_gram5_right.bind (run row27973Orientation.signs 1 0xb695)) = box27973_6_gram9_run0 := by decide +kernel

private theorem box27973_6_gram9_run : box27973_6_gram5_right.bind (run row27973Orientation.signs 1 0xb695) = box27973_6_gram9_run0 :=
  box27973_6_gram9_run0_eq

def box27973_6_gram9 : Tree 12 := .close 1 0xb695
private theorem box27973_6_gram9_checked : box27973_6_gram9.checkToFrom row27973Orientation.signs (fun _ => false) box27973_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box27973_6_gram9_run (by decide +kernel)

def box27973_6_gram5 : Tree 12 := .split 0 0x0 5 9 (-61433458984618) box27973_6_gram6 box27973_6_gram9
private theorem box27973_6_gram5_checked : box27973_6_gram5.checkToFrom row27973Orientation.signs (fun _ => false) box27973_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box27973_6_gram5_run box27973_6_gram5_left_eq box27973_6_gram5_right_eq box27973_6_gram6_checked box27973_6_gram9_checked

def box27973_6_gram3 : Tree 12 := .split 1 0xb695 1 9 (70459653446028) box27973_6_gram4 box27973_6_gram5
private theorem box27973_6_gram3_checked : box27973_6_gram3.checkToFrom row27973Orientation.signs (fun _ => false) box27973_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box27973_6_gram3_run box27973_6_gram3_left_eq box27973_6_gram3_right_eq box27973_6_gram4_checked box27973_6_gram5_checked

def box27973_6_gram1 : Tree 12 := .split 1 0x9541 5 9 (-101720316496456) box27973_6_gram2 box27973_6_gram3
private theorem box27973_6_gram1_checked : box27973_6_gram1.checkToFrom row27973Orientation.signs (fun _ => false) box27973_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27973_6_gram1_run box27973_6_gram1_left_eq box27973_6_gram1_right_eq box27973_6_gram2_checked box27973_6_gram3_checked

private def box27973_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_6_gram0_right.bind (run row27973Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box27973_6_gram10_run0 : Option (Grid 12) := box27973_6_gram10_run0Rows.map Grid.ofRows
private theorem box27973_6_gram10_run0_eq : (box27973_6_gram0_right.bind (run row27973Orientation.signs 1 0x98b1)) = box27973_6_gram10_run0 := by decide +kernel

private theorem box27973_6_gram10_run : box27973_6_gram0_right.bind (run row27973Orientation.signs 1 0x98b1) = box27973_6_gram10_run0 :=
  box27973_6_gram10_run0_eq

private def box27973_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_6_gram10_run0 0 0 5 9 (-69464678681171) false).map Grid.toRows)
private def box27973_6_gram10_left : Option (Grid 12) := box27973_6_gram10_leftRows.map Grid.ofRows
private theorem box27973_6_gram10_left_eq : splitChild? row27973Orientation.signs box27973_6_gram10_run0 0 0 5 9 (-69464678681171) false = box27973_6_gram10_left := by decide +kernel

private def box27973_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_6_gram10_run0 0 0 5 9 (-69464678681171) true).map Grid.toRows)
private def box27973_6_gram10_right : Option (Grid 12) := box27973_6_gram10_rightRows.map Grid.ofRows
private theorem box27973_6_gram10_right_eq : splitChild? row27973Orientation.signs box27973_6_gram10_run0 0 0 5 9 (-69464678681171) true = box27973_6_gram10_right := by decide +kernel

private def box27973_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_6_gram10_left.bind (run row27973Orientation.signs 5 0x52969240b69595719451))).map Grid.toRows)
private def box27973_6_gram11_run0 : Option (Grid 12) := box27973_6_gram11_run0Rows.map Grid.ofRows
private theorem box27973_6_gram11_run0_eq : (box27973_6_gram10_left.bind (run row27973Orientation.signs 5 0x52969240b69595719451)) = box27973_6_gram11_run0 := by decide +kernel

private theorem box27973_6_gram11_run : box27973_6_gram10_left.bind (run row27973Orientation.signs 5 0x52969240b69595719451) = box27973_6_gram11_run0 :=
  box27973_6_gram11_run0_eq

private def box27973_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_6_gram11_run0 0 0 1 9 (144147797102007) false).map Grid.toRows)
private def box27973_6_gram11_left : Option (Grid 12) := box27973_6_gram11_leftRows.map Grid.ofRows
private theorem box27973_6_gram11_left_eq : splitChild? row27973Orientation.signs box27973_6_gram11_run0 0 0 1 9 (144147797102007) false = box27973_6_gram11_left := by decide +kernel

private def box27973_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_6_gram11_run0 0 0 1 9 (144147797102007) true).map Grid.toRows)
private def box27973_6_gram11_right : Option (Grid 12) := box27973_6_gram11_rightRows.map Grid.ofRows
private theorem box27973_6_gram11_right_eq : splitChild? row27973Orientation.signs box27973_6_gram11_run0 0 0 1 9 (144147797102007) true = box27973_6_gram11_right := by decide +kernel

private def box27973_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_6_gram11_left.bind (run row27973Orientation.signs 25 0x5142425121b0b2965296926552434391b291b061954194609240324060b9b6956195b06560434391b0915091945195419031))).map Grid.toRows)
private def box27973_6_gram12_run0 : Option (Grid 12) := box27973_6_gram12_run0Rows.map Grid.ofRows
private theorem box27973_6_gram12_run0_eq : (box27973_6_gram11_left.bind (run row27973Orientation.signs 25 0x5142425121b0b2965296926552434391b291b061954194609240324060b9b6956195b06560434391b0915091945195419031)) = box27973_6_gram12_run0 := by decide +kernel

private theorem box27973_6_gram12_run : box27973_6_gram11_left.bind (run row27973Orientation.signs 25 0x5142425121b0b2965296926552434391b291b061954194609240324060b9b6956195b06560434391b0915091945195419031) = box27973_6_gram12_run0 :=
  box27973_6_gram12_run0_eq

def box27973_6_gram12 : Tree 12 := .close 25 0x5142425121b0b2965296926552434391b291b061954194609240324060b9b6956195b06560434391b0915091945195419031
private theorem box27973_6_gram12_checked : box27973_6_gram12.checkToFrom row27973Orientation.signs (fun _ => false) box27973_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box27973_6_gram12_run (by decide +kernel)

private def box27973_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_6_gram11_right.bind (run row27973Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27973_6_gram13_run0 : Option (Grid 12) := box27973_6_gram13_run0Rows.map Grid.ofRows
private theorem box27973_6_gram13_run0_eq : (box27973_6_gram11_right.bind (run row27973Orientation.signs 1 0x9051)) = box27973_6_gram13_run0 := by decide +kernel

private theorem box27973_6_gram13_run : box27973_6_gram11_right.bind (run row27973Orientation.signs 1 0x9051) = box27973_6_gram13_run0 :=
  box27973_6_gram13_run0_eq

def box27973_6_gram13 : Tree 12 := .close 1 0x9051
private theorem box27973_6_gram13_checked : box27973_6_gram13.checkToFrom row27973Orientation.signs (fun _ => false) box27973_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box27973_6_gram13_run (by decide +kernel)

def box27973_6_gram11 : Tree 12 := .split 5 0x52969240b69595719451 1 9 (144147797102007) box27973_6_gram12 box27973_6_gram13
private theorem box27973_6_gram11_checked : box27973_6_gram11.checkToFrom row27973Orientation.signs (fun _ => false) box27973_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box27973_6_gram11_run box27973_6_gram11_left_eq box27973_6_gram11_right_eq box27973_6_gram12_checked box27973_6_gram13_checked

private def box27973_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_6_gram10_right.bind (run row27973Orientation.signs 32 0x604343624062604240616451425160316421432161302130321032642154608352635243604286b1436180614061324061302130631063b964b5b695b495b395619532646083b46143618061943143603240613063b995b6b695b39561959153604386b1436163b995b64386b695b3956195b365846195b6b695619586b186b995b6b6956195))).map Grid.toRows)
private def box27973_6_gram14_run0 : Option (Grid 12) := box27973_6_gram14_run0Rows.map Grid.ofRows
private theorem box27973_6_gram14_run0_eq : (box27973_6_gram10_right.bind (run row27973Orientation.signs 32 0x604343624062604240616451425160316421432161302130321032642154608352635243604286b1436180614061324061302130631063b964b5b695b495b395619532646083b46143618061943143603240613063b995b6b695b39561959153604386b1436163b995b64386b695b3956195b365846195b6b695619586b186b995b6b6956195)) = box27973_6_gram14_run0 := by decide +kernel

private def box27973_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_6_gram14_run0.bind (run row27973Orientation.signs 32 0x604343624062604240616451425160316421432161302130321032642154608352635243604286b1436180614061324061302130631063b964b5b695b495b395619532646083))).map Grid.toRows)
private def box27973_6_gram14_run32 : Option (Grid 12) := box27973_6_gram14_run32Rows.map Grid.ofRows
private theorem box27973_6_gram14_run32_eq : (box27973_6_gram14_run0.bind (run row27973Orientation.signs 32 0x604343624062604240616451425160316421432161302130321032642154608352635243604286b1436180614061324061302130631063b964b5b695b495b395619532646083)) = box27973_6_gram14_run32 := by decide +kernel

private def box27973_6_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_6_gram14_run32.bind (run row27973Orientation.signs 3 0x604343624062))).map Grid.toRows)
private def box27973_6_gram14_run64 : Option (Grid 12) := box27973_6_gram14_run64Rows.map Grid.ofRows
private theorem box27973_6_gram14_run64_eq : (box27973_6_gram14_run32.bind (run row27973Orientation.signs 3 0x604343624062)) = box27973_6_gram14_run64 := by decide +kernel

private theorem box27973_6_gram14_run : box27973_6_gram10_right.bind (run row27973Orientation.signs 67 0x604343624062604240616451425160316421432161302130321032642154608352635243604286b1436180614061324061302130631063b964b5b695b495b395619532646083b46143618061943143603240613063b995b6b695b39561959153604386b1436163b995b64386b695b3956195b365846195b6b695619586b186b995b6b6956195) = box27973_6_gram14_run64 :=
  run_from_eq row27973Orientation.signs 32 35 0x604343624062604240616451425160316421432161302130321032642154608352635243604286b1436180614061324061302130631063b964b5b695b495b395619532646083b46143618061943143603240613063b995b6b695b39561959153604386b1436163b995b64386b695b3956195b365846195b6b695619586b186b995b6b6956195 box27973_6_gram14_run0_eq (run_from_eq row27973Orientation.signs 32 3 0x604343624062604240616451425160316421432161302130321032642154608352635243604286b1436180614061324061302130631063b964b5b695b495b395619532646083 box27973_6_gram14_run32_eq (box27973_6_gram14_run64_eq))

def box27973_6_gram14 : Tree 12 := .close 67 0x604343624062604240616451425160316421432161302130321032642154608352635243604286b1436180614061324061302130631063b964b5b695b495b395619532646083b46143618061943143603240613063b995b6b695b39561959153604386b1436163b995b64386b695b3956195b365846195b6b695619586b186b995b6b6956195
private theorem box27973_6_gram14_checked : box27973_6_gram14.checkToFrom row27973Orientation.signs (fun _ => false) box27973_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box27973_6_gram14_run (by decide +kernel)

def box27973_6_gram10 : Tree 12 := .split 1 0x98b1 5 9 (-69464678681171) box27973_6_gram11 box27973_6_gram14
private theorem box27973_6_gram10_checked : box27973_6_gram10.checkToFrom row27973Orientation.signs (fun _ => false) box27973_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27973_6_gram10_run box27973_6_gram10_left_eq box27973_6_gram10_right_eq box27973_6_gram11_checked box27973_6_gram14_checked

def box27973_6_gram0 : Tree 12 := .split 7 0x2130321021303210213052636042 1 9 (115383091528045) box27973_6_gram1 box27973_6_gram10
private theorem box27973_6_gram0_checked : box27973_6_gram0.checkToFrom row27973Orientation.signs (fun _ => false) box27973_6_start = true :=
  Tree.checkToFrom_split_eq box27973_6_gram0_run box27973_6_gram0_left_eq box27973_6_gram0_right_eq box27973_6_gram1_checked box27973_6_gram10_checked

def box27973_6 : CoherenceTree 12 := .box box27973_6_gram0

theorem box27973_6_checked : box27973_6.withAngles row27973Pattern row27973Orientation.signs row27973Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27973Pattern) (s := row27973Orientation.signs) (cuts := row27973Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27973_6_gram0)
    box27973_6_start_eq box27973_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
