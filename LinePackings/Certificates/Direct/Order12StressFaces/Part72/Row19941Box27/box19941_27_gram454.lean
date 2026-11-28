module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.Bounds

/-! # Gram checks for row 19941 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_27_gram454_run : box19941_27_gram422_right.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram422_right :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram422_right

private def box19941_27_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram422_right 0 0 3 11 (-79992333412914) false).map Grid.toRows)
private def box19941_27_gram454_left : Option (Grid 12) := box19941_27_gram454_leftRows.map Grid.ofRows
private theorem box19941_27_gram454_left_eq : splitChild? row19941Orientation.signs box19941_27_gram422_right 0 0 3 11 (-79992333412914) false = box19941_27_gram454_left := by decide +kernel

private def box19941_27_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram422_right 0 0 3 11 (-79992333412914) true).map Grid.toRows)
private def box19941_27_gram454_right : Option (Grid 12) := box19941_27_gram454_rightRows.map Grid.ofRows
private theorem box19941_27_gram454_right_eq : splitChild? row19941Orientation.signs box19941_27_gram422_right 0 0 3 11 (-79992333412914) true = box19941_27_gram454_right := by decide +kernel

private def box19941_27_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram454_left.bind (run row19941Orientation.signs 4 0xb73174bab153b731))).map Grid.toRows)
private def box19941_27_gram455_run0 : Option (Grid 12) := box19941_27_gram455_run0Rows.map Grid.ofRows
private theorem box19941_27_gram455_run0_eq : (box19941_27_gram454_left.bind (run row19941Orientation.signs 4 0xb73174bab153b731)) = box19941_27_gram455_run0 := by decide +kernel

private theorem box19941_27_gram455_run : box19941_27_gram454_left.bind (run row19941Orientation.signs 4 0xb73174bab153b731) = box19941_27_gram455_run0 :=
  box19941_27_gram455_run0_eq

private def box19941_27_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram455_run0 0 0 4 11 (163777510561230) false).map Grid.toRows)
private def box19941_27_gram455_left : Option (Grid 12) := box19941_27_gram455_leftRows.map Grid.ofRows
private theorem box19941_27_gram455_left_eq : splitChild? row19941Orientation.signs box19941_27_gram455_run0 0 0 4 11 (163777510561230) false = box19941_27_gram455_left := by decide +kernel

private def box19941_27_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram455_run0 0 0 4 11 (163777510561230) true).map Grid.toRows)
private def box19941_27_gram455_right : Option (Grid 12) := box19941_27_gram455_rightRows.map Grid.ofRows
private theorem box19941_27_gram455_right_eq : splitChild? row19941Orientation.signs box19941_27_gram455_run0 0 0 4 11 (163777510561230) true = box19941_27_gram455_right := by decide +kernel

private theorem box19941_27_gram456_run : box19941_27_gram455_left.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram455_left :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram455_left

private def box19941_27_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram455_left 0 0 1 11 (150088876246039) false).map Grid.toRows)
private def box19941_27_gram456_left : Option (Grid 12) := box19941_27_gram456_leftRows.map Grid.ofRows
private theorem box19941_27_gram456_left_eq : splitChild? row19941Orientation.signs box19941_27_gram455_left 0 0 1 11 (150088876246039) false = box19941_27_gram456_left := by decide +kernel

private def box19941_27_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram455_left 0 0 1 11 (150088876246039) true).map Grid.toRows)
private def box19941_27_gram456_right : Option (Grid 12) := box19941_27_gram456_rightRows.map Grid.ofRows
private theorem box19941_27_gram456_right_eq : splitChild? row19941Orientation.signs box19941_27_gram455_left 0 0 1 11 (150088876246039) true = box19941_27_gram456_right := by decide +kernel

private def box19941_27_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram456_left.bind (run row19941Orientation.signs 22 0x8794807370818471874187948471874184b064a78794b974a674b03184b074ba81b343b1b351b251b051b731))).map Grid.toRows)
private def box19941_27_gram457_run0 : Option (Grid 12) := box19941_27_gram457_run0Rows.map Grid.ofRows
private theorem box19941_27_gram457_run0_eq : (box19941_27_gram456_left.bind (run row19941Orientation.signs 22 0x8794807370818471874187948471874184b064a78794b974a674b03184b074ba81b343b1b351b251b051b731)) = box19941_27_gram457_run0 := by decide +kernel

private theorem box19941_27_gram457_run : box19941_27_gram456_left.bind (run row19941Orientation.signs 22 0x8794807370818471874187948471874184b064a78794b974a674b03184b074ba81b343b1b351b251b051b731) = box19941_27_gram457_run0 :=
  box19941_27_gram457_run0_eq

private def box19941_27_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram457_run0 0 0 3 11 (-105838699738443) false).map Grid.toRows)
private def box19941_27_gram457_left : Option (Grid 12) := box19941_27_gram457_leftRows.map Grid.ofRows
private theorem box19941_27_gram457_left_eq : splitChild? row19941Orientation.signs box19941_27_gram457_run0 0 0 3 11 (-105838699738443) false = box19941_27_gram457_left := by decide +kernel

private def box19941_27_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram457_run0 0 0 3 11 (-105838699738443) true).map Grid.toRows)
private def box19941_27_gram457_right : Option (Grid 12) := box19941_27_gram457_rightRows.map Grid.ofRows
private theorem box19941_27_gram457_right_eq : splitChild? row19941Orientation.signs box19941_27_gram457_run0 0 0 3 11 (-105838699738443) true = box19941_27_gram457_right := by decide +kernel

private def box19941_27_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram457_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_27_gram458_run0 : Option (Grid 12) := box19941_27_gram458_run0Rows.map Grid.ofRows
private theorem box19941_27_gram458_run0_eq : (box19941_27_gram457_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_27_gram458_run0 := by decide +kernel

private theorem box19941_27_gram458_run : box19941_27_gram457_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_27_gram458_run0 :=
  box19941_27_gram458_run0_eq

def box19941_27_gram458 : Tree 12 := .close 1 0xb031
private theorem box19941_27_gram458_checked : box19941_27_gram458.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram457_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram458_run (by decide +kernel)

private def box19941_27_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram457_right.bind (run row19941Orientation.signs 32 0x7153719253627532729192617261974021306120321021966184608491749074807390626152653292b18691849163916481608187419731403184b0649787946184917480736152653286918491639143916481408187419041973184b086a7879461949174a8b39783807370818471874184b093b8a3b78794918481b38073b253708184718741b03184b0))).map Grid.toRows)
private def box19941_27_gram459_run0 : Option (Grid 12) := box19941_27_gram459_run0Rows.map Grid.ofRows
private theorem box19941_27_gram459_run0_eq : (box19941_27_gram457_right.bind (run row19941Orientation.signs 32 0x7153719253627532729192617261974021306120321021966184608491749074807390626152653292b18691849163916481608187419731403184b0649787946184917480736152653286918491639143916481408187419041973184b086a7879461949174a8b39783807370818471874184b093b8a3b78794918481b38073b253708184718741b03184b0)) = box19941_27_gram459_run0 := by decide +kernel

private def box19941_27_gram459_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram459_run0.bind (run row19941Orientation.signs 32 0x7153719253627532729192617261974021306120321021966184608491749074807390626152653292b18691849163916481608187419731403184b064978794618491748073615265328691))).map Grid.toRows)
private def box19941_27_gram459_run32 : Option (Grid 12) := box19941_27_gram459_run32Rows.map Grid.ofRows
private theorem box19941_27_gram459_run32_eq : (box19941_27_gram459_run0.bind (run row19941Orientation.signs 32 0x7153719253627532729192617261974021306120321021966184608491749074807390626152653292b18691849163916481608187419731403184b064978794618491748073615265328691)) = box19941_27_gram459_run32 := by decide +kernel

private def box19941_27_gram459_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram459_run32.bind (run row19941Orientation.signs 6 0x715371925362753272919261))).map Grid.toRows)
private def box19941_27_gram459_run64 : Option (Grid 12) := box19941_27_gram459_run64Rows.map Grid.ofRows
private theorem box19941_27_gram459_run64_eq : (box19941_27_gram459_run32.bind (run row19941Orientation.signs 6 0x715371925362753272919261)) = box19941_27_gram459_run64 := by decide +kernel

private theorem box19941_27_gram459_run : box19941_27_gram457_right.bind (run row19941Orientation.signs 70 0x7153719253627532729192617261974021306120321021966184608491749074807390626152653292b18691849163916481608187419731403184b0649787946184917480736152653286918491639143916481408187419041973184b086a7879461949174a8b39783807370818471874184b093b8a3b78794918481b38073b253708184718741b03184b0) = box19941_27_gram459_run64 :=
  run_from_eq row19941Orientation.signs 32 38 0x7153719253627532729192617261974021306120321021966184608491749074807390626152653292b18691849163916481608187419731403184b0649787946184917480736152653286918491639143916481408187419041973184b086a7879461949174a8b39783807370818471874184b093b8a3b78794918481b38073b253708184718741b03184b0 box19941_27_gram459_run0_eq (run_from_eq row19941Orientation.signs 32 6 0x7153719253627532729192617261974021306120321021966184608491749074807390626152653292b18691849163916481608187419731403184b064978794618491748073615265328691 box19941_27_gram459_run32_eq (box19941_27_gram459_run64_eq))

def box19941_27_gram459 : Tree 12 := .close 70 0x7153719253627532729192617261974021306120321021966184608491749074807390626152653292b18691849163916481608187419731403184b0649787946184917480736152653286918491639143916481408187419041973184b086a7879461949174a8b39783807370818471874184b093b8a3b78794918481b38073b253708184718741b03184b0
private theorem box19941_27_gram459_checked : box19941_27_gram459.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram457_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram459_run (by decide +kernel)

def box19941_27_gram457 : Tree 12 := .split 22 0x8794807370818471874187948471874184b064a78794b974a674b03184b074ba81b343b1b351b251b051b731 3 11 (-105838699738443) box19941_27_gram458 box19941_27_gram459
private theorem box19941_27_gram457_checked : box19941_27_gram457.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram456_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram457_run box19941_27_gram457_left_eq box19941_27_gram457_right_eq box19941_27_gram458_checked box19941_27_gram459_checked

private def box19941_27_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram456_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_27_gram460_run0 : Option (Grid 12) := box19941_27_gram460_run0Rows.map Grid.ofRows
private theorem box19941_27_gram460_run0_eq : (box19941_27_gram456_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_27_gram460_run0 := by decide +kernel

private theorem box19941_27_gram460_run : box19941_27_gram456_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_27_gram460_run0 :=
  box19941_27_gram460_run0_eq

def box19941_27_gram460 : Tree 12 := .close 1 0xb031
private theorem box19941_27_gram460_checked : box19941_27_gram460.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram456_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram460_run (by decide +kernel)

def box19941_27_gram456 : Tree 12 := .split 0 0x0 1 11 (150088876246039) box19941_27_gram457 box19941_27_gram460
private theorem box19941_27_gram456_checked : box19941_27_gram456.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram455_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram456_run box19941_27_gram456_left_eq box19941_27_gram456_right_eq box19941_27_gram457_checked box19941_27_gram460_checked

private def box19941_27_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram455_right.bind (run row19941Orientation.signs 1 0x74b9))).map Grid.toRows)
private def box19941_27_gram461_run0 : Option (Grid 12) := box19941_27_gram461_run0Rows.map Grid.ofRows
private theorem box19941_27_gram461_run0_eq : (box19941_27_gram455_right.bind (run row19941Orientation.signs 1 0x74b9)) = box19941_27_gram461_run0 := by decide +kernel

private theorem box19941_27_gram461_run : box19941_27_gram455_right.bind (run row19941Orientation.signs 1 0x74b9) = box19941_27_gram461_run0 :=
  box19941_27_gram461_run0_eq

def box19941_27_gram461 : Tree 12 := .close 1 0x74b9
private theorem box19941_27_gram461_checked : box19941_27_gram461.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram455_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram461_run (by decide +kernel)

def box19941_27_gram455 : Tree 12 := .split 4 0xb73174bab153b731 4 11 (163777510561230) box19941_27_gram456 box19941_27_gram461
private theorem box19941_27_gram455_checked : box19941_27_gram455.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram454_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram455_run box19941_27_gram455_left_eq box19941_27_gram455_right_eq box19941_27_gram456_checked box19941_27_gram461_checked

private def box19941_27_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram454_right.bind (run row19941Orientation.signs 2 0xb083b253))).map Grid.toRows)
private def box19941_27_gram462_run0 : Option (Grid 12) := box19941_27_gram462_run0Rows.map Grid.ofRows
private theorem box19941_27_gram462_run0_eq : (box19941_27_gram454_right.bind (run row19941Orientation.signs 2 0xb083b253)) = box19941_27_gram462_run0 := by decide +kernel

private theorem box19941_27_gram462_run : box19941_27_gram454_right.bind (run row19941Orientation.signs 2 0xb083b253) = box19941_27_gram462_run0 :=
  box19941_27_gram462_run0_eq

private def box19941_27_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram462_run0 0 0 1 11 (163777510561230) false).map Grid.toRows)
private def box19941_27_gram462_left : Option (Grid 12) := box19941_27_gram462_leftRows.map Grid.ofRows
private theorem box19941_27_gram462_left_eq : splitChild? row19941Orientation.signs box19941_27_gram462_run0 0 0 1 11 (163777510561230) false = box19941_27_gram462_left := by decide +kernel

private def box19941_27_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram462_run0 0 0 1 11 (163777510561230) true).map Grid.toRows)
private def box19941_27_gram462_right : Option (Grid 12) := box19941_27_gram462_rightRows.map Grid.ofRows
private theorem box19941_27_gram462_right_eq : splitChild? row19941Orientation.signs box19941_27_gram462_run0 0 0 1 11 (163777510561230) true = box19941_27_gram462_right := by decide +kernel

private def box19941_27_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram462_left.bind (run row19941Orientation.signs 3 0x84b081b0b051))).map Grid.toRows)
private def box19941_27_gram463_run0 : Option (Grid 12) := box19941_27_gram463_run0Rows.map Grid.ofRows
private theorem box19941_27_gram463_run0_eq : (box19941_27_gram462_left.bind (run row19941Orientation.signs 3 0x84b081b0b051)) = box19941_27_gram463_run0 := by decide +kernel

private theorem box19941_27_gram463_run : box19941_27_gram462_left.bind (run row19941Orientation.signs 3 0x84b081b0b051) = box19941_27_gram463_run0 :=
  box19941_27_gram463_run0_eq

private def box19941_27_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram463_run0 0 0 4 11 (163777510561230) false).map Grid.toRows)
private def box19941_27_gram463_left : Option (Grid 12) := box19941_27_gram463_leftRows.map Grid.ofRows
private theorem box19941_27_gram463_left_eq : splitChild? row19941Orientation.signs box19941_27_gram463_run0 0 0 4 11 (163777510561230) false = box19941_27_gram463_left := by decide +kernel

private def box19941_27_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram463_run0 0 0 4 11 (163777510561230) true).map Grid.toRows)
private def box19941_27_gram463_right : Option (Grid 12) := box19941_27_gram463_rightRows.map Grid.ofRows
private theorem box19941_27_gram463_right_eq : splitChild? row19941Orientation.signs box19941_27_gram463_run0 0 0 4 11 (163777510561230) true = box19941_27_gram463_right := by decide +kernel

private theorem box19941_27_gram464_run : box19941_27_gram463_left.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram463_left :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram463_left

private def box19941_27_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram463_left 0 0 3 11 (-54111209075559) false).map Grid.toRows)
private def box19941_27_gram464_left : Option (Grid 12) := box19941_27_gram464_leftRows.map Grid.ofRows
private theorem box19941_27_gram464_left_eq : splitChild? row19941Orientation.signs box19941_27_gram463_left 0 0 3 11 (-54111209075559) false = box19941_27_gram464_left := by decide +kernel

private def box19941_27_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram463_left 0 0 3 11 (-54111209075559) true).map Grid.toRows)
private def box19941_27_gram464_right : Option (Grid 12) := box19941_27_gram464_rightRows.map Grid.ofRows
private theorem box19941_27_gram464_right_eq : splitChild? row19941Orientation.signs box19941_27_gram463_left 0 0 3 11 (-54111209075559) true = box19941_27_gram464_right := by decide +kernel

private def box19941_27_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram464_left.bind (run row19941Orientation.signs 2 0x708181b3))).map Grid.toRows)
private def box19941_27_gram465_run0 : Option (Grid 12) := box19941_27_gram465_run0Rows.map Grid.ofRows
private theorem box19941_27_gram465_run0_eq : (box19941_27_gram464_left.bind (run row19941Orientation.signs 2 0x708181b3)) = box19941_27_gram465_run0 := by decide +kernel

private theorem box19941_27_gram465_run : box19941_27_gram464_left.bind (run row19941Orientation.signs 2 0x708181b3) = box19941_27_gram465_run0 :=
  box19941_27_gram465_run0_eq

private def box19941_27_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram465_run0 0 0 1 11 (141186272924059) false).map Grid.toRows)
private def box19941_27_gram465_left : Option (Grid 12) := box19941_27_gram465_leftRows.map Grid.ofRows
private theorem box19941_27_gram465_left_eq : splitChild? row19941Orientation.signs box19941_27_gram465_run0 0 0 1 11 (141186272924059) false = box19941_27_gram465_left := by decide +kernel

private def box19941_27_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram465_run0 0 0 1 11 (141186272924059) true).map Grid.toRows)
private def box19941_27_gram465_right : Option (Grid 12) := box19941_27_gram465_rightRows.map Grid.ofRows
private theorem box19941_27_gram465_right_eq : splitChild? row19941Orientation.signs box19941_27_gram465_run0 0 0 1 11 (141186272924059) true = box19941_27_gram465_right := by decide +kernel

private def box19941_27_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram465_left.bind (run row19941Orientation.signs 32 0xb3a7a365a6b3b63265326391b74174ba93b87194b9749174a5b397839173615361526532b74174ba63b993b8a3b7b6a7b974a67487b3b74174bab74174baa5b1b730a1b4b051b731))).map Grid.toRows)
private def box19941_27_gram466_run0 : Option (Grid 12) := box19941_27_gram466_run0Rows.map Grid.ofRows
private theorem box19941_27_gram466_run0_eq : (box19941_27_gram465_left.bind (run row19941Orientation.signs 32 0xb3a7a365a6b3b63265326391b74174ba93b87194b9749174a5b397839173615361526532b74174ba63b993b8a3b7b6a7b974a67487b3b74174bab74174baa5b1b730a1b4b051b731)) = box19941_27_gram466_run0 := by decide +kernel

private def box19941_27_gram466_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram466_run0.bind (run row19941Orientation.signs 4 0xb3a7a365a6b3b632))).map Grid.toRows)
private def box19941_27_gram466_run32 : Option (Grid 12) := box19941_27_gram466_run32Rows.map Grid.ofRows
private theorem box19941_27_gram466_run32_eq : (box19941_27_gram466_run0.bind (run row19941Orientation.signs 4 0xb3a7a365a6b3b632)) = box19941_27_gram466_run32 := by decide +kernel

private theorem box19941_27_gram466_run : box19941_27_gram465_left.bind (run row19941Orientation.signs 36 0xb3a7a365a6b3b63265326391b74174ba93b87194b9749174a5b397839173615361526532b74174ba63b993b8a3b7b6a7b974a67487b3b74174bab74174baa5b1b730a1b4b051b731) = box19941_27_gram466_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0xb3a7a365a6b3b63265326391b74174ba93b87194b9749174a5b397839173615361526532b74174ba63b993b8a3b7b6a7b974a67487b3b74174bab74174baa5b1b730a1b4b051b731 box19941_27_gram466_run0_eq (box19941_27_gram466_run32_eq)

def box19941_27_gram466 : Tree 12 := .close 36 0xb3a7a365a6b3b63265326391b74174ba93b87194b9749174a5b397839173615361526532b74174ba63b993b8a3b7b6a7b974a67487b3b74174bab74174baa5b1b730a1b4b051b731
private theorem box19941_27_gram466_checked : box19941_27_gram466.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram465_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram466_run (by decide +kernel)

private def box19941_27_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram465_right.bind (run row19941Orientation.signs 32 0xb165618486b3b6326532849184b0321064b963b8b6a76497219661849174a6536152b632653292b1869184916391973193b891b864a7b974b6749174a5b3618361526532a5b1978164816381b0818671873184b074baa3b7a1b4918481b3b051b731))).map Grid.toRows)
private def box19941_27_gram467_run0 : Option (Grid 12) := box19941_27_gram467_run0Rows.map Grid.ofRows
private theorem box19941_27_gram467_run0_eq : (box19941_27_gram465_right.bind (run row19941Orientation.signs 32 0xb165618486b3b6326532849184b0321064b963b8b6a76497219661849174a6536152b632653292b1869184916391973193b891b864a7b974b6749174a5b3618361526532a5b1978164816381b0818671873184b074baa3b7a1b4918481b3b051b731)) = box19941_27_gram467_run0 := by decide +kernel

private def box19941_27_gram467_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram467_run0.bind (run row19941Orientation.signs 17 0xb165618486b3b6326532849184b0321064b963b8b6a76497219661849174a6536152))).map Grid.toRows)
private def box19941_27_gram467_run32 : Option (Grid 12) := box19941_27_gram467_run32Rows.map Grid.ofRows
private theorem box19941_27_gram467_run32_eq : (box19941_27_gram467_run0.bind (run row19941Orientation.signs 17 0xb165618486b3b6326532849184b0321064b963b8b6a76497219661849174a6536152)) = box19941_27_gram467_run32 := by decide +kernel

private theorem box19941_27_gram467_run : box19941_27_gram465_right.bind (run row19941Orientation.signs 49 0xb165618486b3b6326532849184b0321064b963b8b6a76497219661849174a6536152b632653292b1869184916391973193b891b864a7b974b6749174a5b3618361526532a5b1978164816381b0818671873184b074baa3b7a1b4918481b3b051b731) = box19941_27_gram467_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0xb165618486b3b6326532849184b0321064b963b8b6a76497219661849174a6536152b632653292b1869184916391973193b891b864a7b974b6749174a5b3618361526532a5b1978164816381b0818671873184b074baa3b7a1b4918481b3b051b731 box19941_27_gram467_run0_eq (box19941_27_gram467_run32_eq)

def box19941_27_gram467 : Tree 12 := .close 49 0xb165618486b3b6326532849184b0321064b963b8b6a76497219661849174a6536152b632653292b1869184916391973193b891b864a7b974b6749174a5b3618361526532a5b1978164816381b0818671873184b074baa3b7a1b4918481b3b051b731
private theorem box19941_27_gram467_checked : box19941_27_gram467.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram465_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram467_run (by decide +kernel)

def box19941_27_gram465 : Tree 12 := .split 2 0x708181b3 1 11 (141186272924059) box19941_27_gram466 box19941_27_gram467
private theorem box19941_27_gram465_checked : box19941_27_gram465.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram464_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram465_run box19941_27_gram465_left_eq box19941_27_gram465_right_eq box19941_27_gram466_checked box19941_27_gram467_checked

private def box19941_27_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram464_right.bind (run row19941Orientation.signs 14 0x607363b260b2b671b730b68363b27081b671b72181b3b683b083b253))).map Grid.toRows)
private def box19941_27_gram468_run0 : Option (Grid 12) := box19941_27_gram468_run0Rows.map Grid.ofRows
private theorem box19941_27_gram468_run0_eq : (box19941_27_gram464_right.bind (run row19941Orientation.signs 14 0x607363b260b2b671b730b68363b27081b671b72181b3b683b083b253)) = box19941_27_gram468_run0 := by decide +kernel

private theorem box19941_27_gram468_run : box19941_27_gram464_right.bind (run row19941Orientation.signs 14 0x607363b260b2b671b730b68363b27081b671b72181b3b683b083b253) = box19941_27_gram468_run0 :=
  box19941_27_gram468_run0_eq

def box19941_27_gram468 : Tree 12 := .close 14 0x607363b260b2b671b730b68363b27081b671b72181b3b683b083b253
private theorem box19941_27_gram468_checked : box19941_27_gram468.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram464_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram468_run (by decide +kernel)

def box19941_27_gram464 : Tree 12 := .split 0 0x0 3 11 (-54111209075559) box19941_27_gram465 box19941_27_gram468
private theorem box19941_27_gram464_checked : box19941_27_gram464.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram463_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram464_run box19941_27_gram464_left_eq box19941_27_gram464_right_eq box19941_27_gram465_checked box19941_27_gram468_checked

private def box19941_27_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram463_right.bind (run row19941Orientation.signs 32 0xa1b6a17661b5b165a6b4a1b4b6a46184a6b386b381b3b683b653653264b963b8b386b653653263b8b386b63263b993b8b694b984b6526532b48084b963b993b8b694b98484b9b9844031b48084b9b9844381a3414031b48084b9b984438184b9b984b48084b9b98484b9b984403184b943b8b984438184b0))).map Grid.toRows)
private def box19941_27_gram469_run0 : Option (Grid 12) := box19941_27_gram469_run0Rows.map Grid.ofRows
private theorem box19941_27_gram469_run0_eq : (box19941_27_gram463_right.bind (run row19941Orientation.signs 32 0xa1b6a17661b5b165a6b4a1b4b6a46184a6b386b381b3b683b653653264b963b8b386b653653263b8b386b63263b993b8b694b984b6526532b48084b963b993b8b694b98484b9b9844031b48084b9b9844381a3414031b48084b9b984438184b9b984b48084b9b98484b9b984403184b943b8b984438184b0)) = box19941_27_gram469_run0 := by decide +kernel

private def box19941_27_gram469_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram469_run0.bind (run row19941Orientation.signs 28 0xa1b6a17661b5b165a6b4a1b4b6a46184a6b386b381b3b683b653653264b963b8b386b653653263b8b386b63263b993b8b694b984b6526532))).map Grid.toRows)
private def box19941_27_gram469_run32 : Option (Grid 12) := box19941_27_gram469_run32Rows.map Grid.ofRows
private theorem box19941_27_gram469_run32_eq : (box19941_27_gram469_run0.bind (run row19941Orientation.signs 28 0xa1b6a17661b5b165a6b4a1b4b6a46184a6b386b381b3b683b653653264b963b8b386b653653263b8b386b63263b993b8b694b984b6526532)) = box19941_27_gram469_run32 := by decide +kernel

private theorem box19941_27_gram469_run : box19941_27_gram463_right.bind (run row19941Orientation.signs 60 0xa1b6a17661b5b165a6b4a1b4b6a46184a6b386b381b3b683b653653264b963b8b386b653653263b8b386b63263b993b8b694b984b6526532b48084b963b993b8b694b98484b9b9844031b48084b9b9844381a3414031b48084b9b984438184b9b984b48084b9b98484b9b984403184b943b8b984438184b0) = box19941_27_gram469_run32 :=
  run_from_eq row19941Orientation.signs 32 28 0xa1b6a17661b5b165a6b4a1b4b6a46184a6b386b381b3b683b653653264b963b8b386b653653263b8b386b63263b993b8b694b984b6526532b48084b963b993b8b694b98484b9b9844031b48084b9b9844381a3414031b48084b9b984438184b9b984b48084b9b98484b9b984403184b943b8b984438184b0 box19941_27_gram469_run0_eq (box19941_27_gram469_run32_eq)

def box19941_27_gram469 : Tree 12 := .close 60 0xa1b6a17661b5b165a6b4a1b4b6a46184a6b386b381b3b683b653653264b963b8b386b653653263b8b386b63263b993b8b694b984b6526532b48084b963b993b8b694b98484b9b9844031b48084b9b9844381a3414031b48084b9b984438184b9b984b48084b9b98484b9b984403184b943b8b984438184b0
private theorem box19941_27_gram469_checked : box19941_27_gram469.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram463_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram469_run (by decide +kernel)

def box19941_27_gram463 : Tree 12 := .split 3 0x84b081b0b051 4 11 (163777510561230) box19941_27_gram464 box19941_27_gram469
private theorem box19941_27_gram463_checked : box19941_27_gram463.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram462_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram463_run box19941_27_gram463_left_eq box19941_27_gram463_right_eq box19941_27_gram464_checked box19941_27_gram469_checked

private def box19941_27_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram462_right.bind (run row19941Orientation.signs 1 0xb081))).map Grid.toRows)
private def box19941_27_gram470_run0 : Option (Grid 12) := box19941_27_gram470_run0Rows.map Grid.ofRows
private theorem box19941_27_gram470_run0_eq : (box19941_27_gram462_right.bind (run row19941Orientation.signs 1 0xb081)) = box19941_27_gram470_run0 := by decide +kernel

private theorem box19941_27_gram470_run : box19941_27_gram462_right.bind (run row19941Orientation.signs 1 0xb081) = box19941_27_gram470_run0 :=
  box19941_27_gram470_run0_eq

def box19941_27_gram470 : Tree 12 := .close 1 0xb081
private theorem box19941_27_gram470_checked : box19941_27_gram470.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram462_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram470_run (by decide +kernel)

def box19941_27_gram462 : Tree 12 := .split 2 0xb083b253 1 11 (163777510561230) box19941_27_gram463 box19941_27_gram470
private theorem box19941_27_gram462_checked : box19941_27_gram462.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram454_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram462_run box19941_27_gram462_left_eq box19941_27_gram462_right_eq box19941_27_gram463_checked box19941_27_gram470_checked

def box19941_27_gram454 : Tree 12 := .split 0 0x0 3 11 (-79992333412914) box19941_27_gram455 box19941_27_gram462
theorem box19941_27_gram454_checked : box19941_27_gram454.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram422_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram454_run box19941_27_gram454_left_eq box19941_27_gram454_right_eq box19941_27_gram455_checked box19941_27_gram462_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
