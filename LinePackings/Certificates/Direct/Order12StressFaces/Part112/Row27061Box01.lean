module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27061 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27061_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27061Pattern row27061Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27061_1_start : Option (Grid 12) := box27061_1_startRows.map Grid.ofRows
private theorem box27061_1_start_eq : (some (angleStart row27061Pattern row27061Cuts (204157319045446, 204526754952379))) = box27061_1_start := by decide +kernel

private def box27061_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_1_start.bind (run row27061Orientation.signs 19 0x97a88691a041216092403210b8a9a897b165869465a3a043a89184918091b061904160312160))).map Grid.toRows)
private def box27061_1_gram0_run0 : Option (Grid 12) := box27061_1_gram0_run0Rows.map Grid.ofRows
private theorem box27061_1_gram0_run0_eq : (box27061_1_start.bind (run row27061Orientation.signs 19 0x97a88691a041216092403210b8a9a897b165869465a3a043a89184918091b061904160312160)) = box27061_1_gram0_run0 := by decide +kernel

private theorem box27061_1_gram0_run : box27061_1_start.bind (run row27061Orientation.signs 19 0x97a88691a041216092403210b8a9a897b165869465a3a043a89184918091b061904160312160) = box27061_1_gram0_run0 :=
  box27061_1_gram0_run0_eq

private def box27061_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_1_gram0_run0 0 0 4 11 (-109603744591010) false).map Grid.toRows)
private def box27061_1_gram0_left : Option (Grid 12) := box27061_1_gram0_leftRows.map Grid.ofRows
private theorem box27061_1_gram0_left_eq : splitChild? row27061Orientation.signs box27061_1_gram0_run0 0 0 4 11 (-109603744591010) false = box27061_1_gram0_left := by decide +kernel

private def box27061_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_1_gram0_run0 0 0 4 11 (-109603744591010) true).map Grid.toRows)
private def box27061_1_gram0_right : Option (Grid 12) := box27061_1_gram0_rightRows.map Grid.ofRows
private theorem box27061_1_gram0_right_eq : splitChild? row27061Orientation.signs box27061_1_gram0_run0 0 0 4 11 (-109603744591010) true = box27061_1_gram0_right := by decide +kernel

private def box27061_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_1_gram0_left.bind (run row27061Orientation.signs 31 0xa287a8b3b8638691829192819261b8a0a290ba40213090ba92b632b696b4a0b4b394b094b4a3ba5390438043b26184b9b3a9b1a993b6b3a4b0a4b394ba64))).map Grid.toRows)
private def box27061_1_gram1_run0 : Option (Grid 12) := box27061_1_gram1_run0Rows.map Grid.ofRows
private theorem box27061_1_gram1_run0_eq : (box27061_1_gram0_left.bind (run row27061Orientation.signs 31 0xa287a8b3b8638691829192819261b8a0a290ba40213090ba92b632b696b4a0b4b394b094b4a3ba5390438043b26184b9b3a9b1a993b6b3a4b0a4b394ba64)) = box27061_1_gram1_run0 := by decide +kernel

private theorem box27061_1_gram1_run : box27061_1_gram0_left.bind (run row27061Orientation.signs 31 0xa287a8b3b8638691829192819261b8a0a290ba40213090ba92b632b696b4a0b4b394b094b4a3ba5390438043b26184b9b3a9b1a993b6b3a4b0a4b394ba64) = box27061_1_gram1_run0 :=
  box27061_1_gram1_run0_eq

def box27061_1_gram1 : Tree 12 := .close 31 0xa287a8b3b8638691829192819261b8a0a290ba40213090ba92b632b696b4a0b4b394b094b4a3ba5390438043b26184b9b3a9b1a993b6b3a4b0a4b394ba64
private theorem box27061_1_gram1_checked : box27061_1_gram1.checkToFrom row27061Orientation.signs (fun _ => false) box27061_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box27061_1_gram1_run (by decide +kernel)

private theorem box27061_1_gram2_run : box27061_1_gram0_right.bind (run row27061Orientation.signs 0 0x0) = box27061_1_gram0_right :=
  run_from_zero row27061Orientation.signs 0 box27061_1_gram0_right

private def box27061_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_1_gram0_right 0 0 1 11 (74614941317153) false).map Grid.toRows)
private def box27061_1_gram2_left : Option (Grid 12) := box27061_1_gram2_leftRows.map Grid.ofRows
private theorem box27061_1_gram2_left_eq : splitChild? row27061Orientation.signs box27061_1_gram0_right 0 0 1 11 (74614941317153) false = box27061_1_gram2_left := by decide +kernel

private def box27061_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_1_gram0_right 0 0 1 11 (74614941317153) true).map Grid.toRows)
private def box27061_1_gram2_right : Option (Grid 12) := box27061_1_gram2_rightRows.map Grid.ofRows
private theorem box27061_1_gram2_right_eq : splitChild? row27061Orientation.signs box27061_1_gram0_right 0 0 1 11 (74614941317153) true = box27061_1_gram2_right := by decide +kernel

private def box27061_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_1_gram2_left.bind (run row27061Orientation.signs 1 0x96b1))).map Grid.toRows)
private def box27061_1_gram3_run0 : Option (Grid 12) := box27061_1_gram3_run0Rows.map Grid.ofRows
private theorem box27061_1_gram3_run0_eq : (box27061_1_gram2_left.bind (run row27061Orientation.signs 1 0x96b1)) = box27061_1_gram3_run0 := by decide +kernel

private theorem box27061_1_gram3_run : box27061_1_gram2_left.bind (run row27061Orientation.signs 1 0x96b1) = box27061_1_gram3_run0 :=
  box27061_1_gram3_run0_eq

def box27061_1_gram3 : Tree 12 := .close 1 0x96b1
private theorem box27061_1_gram3_checked : box27061_1_gram3.checkToFrom row27061Orientation.signs (fun _ => false) box27061_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box27061_1_gram3_run (by decide +kernel)

private theorem box27061_1_gram4_run : box27061_1_gram2_right.bind (run row27061Orientation.signs 0 0x0) = box27061_1_gram2_right :=
  run_from_zero row27061Orientation.signs 0 box27061_1_gram2_right

private def box27061_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_1_gram2_right 0 0 4 11 (-62142239410325) false).map Grid.toRows)
private def box27061_1_gram4_left : Option (Grid 12) := box27061_1_gram4_leftRows.map Grid.ofRows
private theorem box27061_1_gram4_left_eq : splitChild? row27061Orientation.signs box27061_1_gram2_right 0 0 4 11 (-62142239410325) false = box27061_1_gram4_left := by decide +kernel

private def box27061_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_1_gram2_right 0 0 4 11 (-62142239410325) true).map Grid.toRows)
private def box27061_1_gram4_right : Option (Grid 12) := box27061_1_gram4_rightRows.map Grid.ofRows
private theorem box27061_1_gram4_right_eq : splitChild? row27061Orientation.signs box27061_1_gram2_right 0 0 4 11 (-62142239410325) true = box27061_1_gram4_right := by decide +kernel

private def box27061_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_1_gram4_left.bind (run row27061Orientation.signs 4 0x526165b3b3a4b394))).map Grid.toRows)
private def box27061_1_gram5_run0 : Option (Grid 12) := box27061_1_gram5_run0Rows.map Grid.ofRows
private theorem box27061_1_gram5_run0_eq : (box27061_1_gram4_left.bind (run row27061Orientation.signs 4 0x526165b3b3a4b394)) = box27061_1_gram5_run0 := by decide +kernel

private theorem box27061_1_gram5_run : box27061_1_gram4_left.bind (run row27061Orientation.signs 4 0x526165b3b3a4b394) = box27061_1_gram5_run0 :=
  box27061_1_gram5_run0_eq

private def box27061_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_1_gram5_run0 0 0 1 11 (103764255835071) false).map Grid.toRows)
private def box27061_1_gram5_left : Option (Grid 12) := box27061_1_gram5_leftRows.map Grid.ofRows
private theorem box27061_1_gram5_left_eq : splitChild? row27061Orientation.signs box27061_1_gram5_run0 0 0 1 11 (103764255835071) false = box27061_1_gram5_left := by decide +kernel

private def box27061_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_1_gram5_run0 0 0 1 11 (103764255835071) true).map Grid.toRows)
private def box27061_1_gram5_right : Option (Grid 12) := box27061_1_gram5_rightRows.map Grid.ofRows
private theorem box27061_1_gram5_right_eq : splitChild? row27061Orientation.signs box27061_1_gram5_run0 0 0 1 11 (103764255835071) true = box27061_1_gram5_right := by decide +kernel

private def box27061_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_1_gram5_left.bind (run row27061Orientation.signs 30 0xa0878043709280727032a891829180919281926132619041213091baa1b984a970a9739892b6326593a490a463946194a96465b3ba5396b1b361b261))).map Grid.toRows)
private def box27061_1_gram6_run0 : Option (Grid 12) := box27061_1_gram6_run0Rows.map Grid.ofRows
private theorem box27061_1_gram6_run0_eq : (box27061_1_gram5_left.bind (run row27061Orientation.signs 30 0xa0878043709280727032a891829180919281926132619041213091baa1b984a970a9739892b6326593a490a463946194a96465b3ba5396b1b361b261)) = box27061_1_gram6_run0 := by decide +kernel

private theorem box27061_1_gram6_run : box27061_1_gram5_left.bind (run row27061Orientation.signs 30 0xa0878043709280727032a891829180919281926132619041213091baa1b984a970a9739892b6326593a490a463946194a96465b3ba5396b1b361b261) = box27061_1_gram6_run0 :=
  box27061_1_gram6_run0_eq

def box27061_1_gram6 : Tree 12 := .close 30 0xa0878043709280727032a891829180919281926132619041213091baa1b984a970a9739892b6326593a490a463946194a96465b3ba5396b1b361b261
private theorem box27061_1_gram6_checked : box27061_1_gram6.checkToFrom row27061Orientation.signs (fun _ => false) box27061_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box27061_1_gram6_run (by decide +kernel)

private def box27061_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_1_gram5_right.bind (run row27061Orientation.signs 27 0x6132326132a02130321032a9a287a062a2919281926182612160612082a7a287a8918691a29182919261a041603192b6a1b561b5b261))).map Grid.toRows)
private def box27061_1_gram7_run0 : Option (Grid 12) := box27061_1_gram7_run0Rows.map Grid.ofRows
private theorem box27061_1_gram7_run0_eq : (box27061_1_gram5_right.bind (run row27061Orientation.signs 27 0x6132326132a02130321032a9a287a062a2919281926182612160612082a7a287a8918691a29182919261a041603192b6a1b561b5b261)) = box27061_1_gram7_run0 := by decide +kernel

private theorem box27061_1_gram7_run : box27061_1_gram5_right.bind (run row27061Orientation.signs 27 0x6132326132a02130321032a9a287a062a2919281926182612160612082a7a287a8918691a29182919261a041603192b6a1b561b5b261) = box27061_1_gram7_run0 :=
  box27061_1_gram7_run0_eq

def box27061_1_gram7 : Tree 12 := .close 27 0x6132326132a02130321032a9a287a062a2919281926182612160612082a7a287a8918691a29182919261a041603192b6a1b561b5b261
private theorem box27061_1_gram7_checked : box27061_1_gram7.checkToFrom row27061Orientation.signs (fun _ => false) box27061_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box27061_1_gram7_run (by decide +kernel)

def box27061_1_gram5 : Tree 12 := .split 4 0x526165b3b3a4b394 1 11 (103764255835071) box27061_1_gram6 box27061_1_gram7
private theorem box27061_1_gram5_checked : box27061_1_gram5.checkToFrom row27061Orientation.signs (fun _ => false) box27061_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box27061_1_gram5_run box27061_1_gram5_left_eq box27061_1_gram5_right_eq box27061_1_gram6_checked box27061_1_gram7_checked

private def box27061_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_1_gram4_right.bind (run row27061Orientation.signs 32 0x20a9a28792b6a0b490b490a4a964b2a3a863ba53b04386918261b341b340b310a287b496b196a6b496b4a863816386918261b031b31086b9b49696b4b364b064))).map Grid.toRows)
private def box27061_1_gram8_run0 : Option (Grid 12) := box27061_1_gram8_run0Rows.map Grid.ofRows
private theorem box27061_1_gram8_run0_eq : (box27061_1_gram4_right.bind (run row27061Orientation.signs 32 0x20a9a28792b6a0b490b490a4a964b2a3a863ba53b04386918261b341b340b310a287b496b196a6b496b4a863816386918261b031b31086b9b49696b4b364b064)) = box27061_1_gram8_run0 := by decide +kernel

private theorem box27061_1_gram8_run : box27061_1_gram4_right.bind (run row27061Orientation.signs 32 0x20a9a28792b6a0b490b490a4a964b2a3a863ba53b04386918261b341b340b310a287b496b196a6b496b4a863816386918261b031b31086b9b49696b4b364b064) = box27061_1_gram8_run0 :=
  box27061_1_gram8_run0_eq

def box27061_1_gram8 : Tree 12 := .close 32 0x20a9a28792b6a0b490b490a4a964b2a3a863ba53b04386918261b341b340b310a287b496b196a6b496b4a863816386918261b031b31086b9b49696b4b364b064
private theorem box27061_1_gram8_checked : box27061_1_gram8.checkToFrom row27061Orientation.signs (fun _ => false) box27061_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box27061_1_gram8_run (by decide +kernel)

def box27061_1_gram4 : Tree 12 := .split 0 0x0 4 11 (-62142239410325) box27061_1_gram5 box27061_1_gram8
private theorem box27061_1_gram4_checked : box27061_1_gram4.checkToFrom row27061Orientation.signs (fun _ => false) box27061_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box27061_1_gram4_run box27061_1_gram4_left_eq box27061_1_gram4_right_eq box27061_1_gram5_checked box27061_1_gram8_checked

def box27061_1_gram2 : Tree 12 := .split 0 0x0 1 11 (74614941317153) box27061_1_gram3 box27061_1_gram4
private theorem box27061_1_gram2_checked : box27061_1_gram2.checkToFrom row27061Orientation.signs (fun _ => false) box27061_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27061_1_gram2_run box27061_1_gram2_left_eq box27061_1_gram2_right_eq box27061_1_gram3_checked box27061_1_gram4_checked

def box27061_1_gram0 : Tree 12 := .split 19 0x97a88691a041216092403210b8a9a897b165869465a3a043a89184918091b061904160312160 4 11 (-109603744591010) box27061_1_gram1 box27061_1_gram2
private theorem box27061_1_gram0_checked : box27061_1_gram0.checkToFrom row27061Orientation.signs (fun _ => false) box27061_1_start = true :=
  Tree.checkToFrom_split_eq box27061_1_gram0_run box27061_1_gram0_left_eq box27061_1_gram0_right_eq box27061_1_gram1_checked box27061_1_gram2_checked

def box27061_1 : CoherenceTree 12 := .box box27061_1_gram0

theorem box27061_1_checked : box27061_1.withAngles row27061Pattern row27061Orientation.signs row27061Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27061Pattern) (s := row27061Orientation.signs) (cuts := row27061Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27061_1_gram0)
    box27061_1_start_eq box27061_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
