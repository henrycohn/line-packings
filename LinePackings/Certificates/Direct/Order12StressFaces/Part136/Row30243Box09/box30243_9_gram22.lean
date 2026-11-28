module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box09.Bounds

/-! # Gram checks for row 30243 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30243_9_gram22_run : box30243_9_gram0_right.bind (run row30243Orientation.signs 0 0x0) = box30243_9_gram0_right :=
  run_from_zero row30243Orientation.signs 0 box30243_9_gram0_right

private def box30243_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_9_gram0_right 0 0 3 4 (135268864366168) false).map Grid.toRows)
private def box30243_9_gram22_left : Option (Grid 12) := box30243_9_gram22_leftRows.map Grid.ofRows
private theorem box30243_9_gram22_left_eq : splitChild? row30243Orientation.signs box30243_9_gram0_right 0 0 3 4 (135268864366168) false = box30243_9_gram22_left := by decide +kernel

private def box30243_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_9_gram0_right 0 0 3 4 (135268864366168) true).map Grid.toRows)
private def box30243_9_gram22_right : Option (Grid 12) := box30243_9_gram22_rightRows.map Grid.ofRows
private theorem box30243_9_gram22_right_eq : splitChild? row30243Orientation.signs box30243_9_gram0_right 0 0 3 4 (135268864366168) true = box30243_9_gram22_right := by decide +kernel

private theorem box30243_9_gram23_run : box30243_9_gram22_left.bind (run row30243Orientation.signs 0 0x0) = box30243_9_gram22_left :=
  run_from_zero row30243Orientation.signs 0 box30243_9_gram22_left

private def box30243_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_9_gram22_left 0 0 1 3 (81926788165730) false).map Grid.toRows)
private def box30243_9_gram23_left : Option (Grid 12) := box30243_9_gram23_leftRows.map Grid.ofRows
private theorem box30243_9_gram23_left_eq : splitChild? row30243Orientation.signs box30243_9_gram22_left 0 0 1 3 (81926788165730) false = box30243_9_gram23_left := by decide +kernel

private def box30243_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_9_gram22_left 0 0 1 3 (81926788165730) true).map Grid.toRows)
private def box30243_9_gram23_right : Option (Grid 12) := box30243_9_gram23_rightRows.map Grid.ofRows
private theorem box30243_9_gram23_right_eq : splitChild? row30243Orientation.signs box30243_9_gram22_left 0 0 1 3 (81926788165730) true = box30243_9_gram23_right := by decide +kernel

private def box30243_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram23_left.bind (run row30243Orientation.signs 1 0x7183))).map Grid.toRows)
private def box30243_9_gram24_run0 : Option (Grid 12) := box30243_9_gram24_run0Rows.map Grid.ofRows
private theorem box30243_9_gram24_run0_eq : (box30243_9_gram23_left.bind (run row30243Orientation.signs 1 0x7183)) = box30243_9_gram24_run0 := by decide +kernel

private theorem box30243_9_gram24_run : box30243_9_gram23_left.bind (run row30243Orientation.signs 1 0x7183) = box30243_9_gram24_run0 :=
  box30243_9_gram24_run0_eq

private def box30243_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_9_gram24_run0 0 0 3 4 (99162175445331) false).map Grid.toRows)
private def box30243_9_gram24_left : Option (Grid 12) := box30243_9_gram24_leftRows.map Grid.ofRows
private theorem box30243_9_gram24_left_eq : splitChild? row30243Orientation.signs box30243_9_gram24_run0 0 0 3 4 (99162175445331) false = box30243_9_gram24_left := by decide +kernel

private def box30243_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_9_gram24_run0 0 0 3 4 (99162175445331) true).map Grid.toRows)
private def box30243_9_gram24_right : Option (Grid 12) := box30243_9_gram24_rightRows.map Grid.ofRows
private theorem box30243_9_gram24_right_eq : splitChild? row30243Orientation.signs box30243_9_gram24_run0 0 0 3 4 (99162175445331) true = box30243_9_gram24_right := by decide +kernel

private def box30243_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram24_left.bind (run row30243Orientation.signs 1 0x5483))).map Grid.toRows)
private def box30243_9_gram25_run0 : Option (Grid 12) := box30243_9_gram25_run0Rows.map Grid.ofRows
private theorem box30243_9_gram25_run0_eq : (box30243_9_gram24_left.bind (run row30243Orientation.signs 1 0x5483)) = box30243_9_gram25_run0 := by decide +kernel

private theorem box30243_9_gram25_run : box30243_9_gram24_left.bind (run row30243Orientation.signs 1 0x5483) = box30243_9_gram25_run0 :=
  box30243_9_gram25_run0_eq

private def box30243_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_9_gram25_run0 0 0 1 3 (52622097513822) false).map Grid.toRows)
private def box30243_9_gram25_left : Option (Grid 12) := box30243_9_gram25_leftRows.map Grid.ofRows
private theorem box30243_9_gram25_left_eq : splitChild? row30243Orientation.signs box30243_9_gram25_run0 0 0 1 3 (52622097513822) false = box30243_9_gram25_left := by decide +kernel

private def box30243_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_9_gram25_run0 0 0 1 3 (52622097513822) true).map Grid.toRows)
private def box30243_9_gram25_right : Option (Grid 12) := box30243_9_gram25_rightRows.map Grid.ofRows
private theorem box30243_9_gram25_right_eq : splitChild? row30243Orientation.signs box30243_9_gram25_run0 0 0 1 3 (52622097513822) true = box30243_9_gram25_right := by decide +kernel

private def box30243_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram25_left.bind (run row30243Orientation.signs 12 0x914393819143938191439381914393818175918471538431))).map Grid.toRows)
private def box30243_9_gram26_run0 : Option (Grid 12) := box30243_9_gram26_run0Rows.map Grid.ofRows
private theorem box30243_9_gram26_run0_eq : (box30243_9_gram25_left.bind (run row30243Orientation.signs 12 0x914393819143938191439381914393818175918471538431)) = box30243_9_gram26_run0 := by decide +kernel

private theorem box30243_9_gram26_run : box30243_9_gram25_left.bind (run row30243Orientation.signs 12 0x914393819143938191439381914393818175918471538431) = box30243_9_gram26_run0 :=
  box30243_9_gram26_run0_eq

private def box30243_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_9_gram26_run0 0 0 3 4 (81108830984913) false).map Grid.toRows)
private def box30243_9_gram26_left : Option (Grid 12) := box30243_9_gram26_leftRows.map Grid.ofRows
private theorem box30243_9_gram26_left_eq : splitChild? row30243Orientation.signs box30243_9_gram26_run0 0 0 3 4 (81108830984913) false = box30243_9_gram26_left := by decide +kernel

private def box30243_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_9_gram26_run0 0 0 3 4 (81108830984913) true).map Grid.toRows)
private def box30243_9_gram26_right : Option (Grid 12) := box30243_9_gram26_rightRows.map Grid.ofRows
private theorem box30243_9_gram26_right_eq : splitChild? row30243Orientation.signs box30243_9_gram26_run0 0 0 3 4 (81108830984913) true = box30243_9_gram26_right := by decide +kernel

private def box30243_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram26_left.bind (run row30243Orientation.signs 8 0x9143a981a17474536053504354314031))).map Grid.toRows)
private def box30243_9_gram27_run0 : Option (Grid 12) := box30243_9_gram27_run0Rows.map Grid.ofRows
private theorem box30243_9_gram27_run0_eq : (box30243_9_gram26_left.bind (run row30243Orientation.signs 8 0x9143a981a17474536053504354314031)) = box30243_9_gram27_run0 := by decide +kernel

private theorem box30243_9_gram27_run : box30243_9_gram26_left.bind (run row30243Orientation.signs 8 0x9143a981a17474536053504354314031) = box30243_9_gram27_run0 :=
  box30243_9_gram27_run0_eq

private def box30243_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_9_gram27_run0 0 0 1 3 (37969752187868) false).map Grid.toRows)
private def box30243_9_gram27_left : Option (Grid 12) := box30243_9_gram27_leftRows.map Grid.ofRows
private theorem box30243_9_gram27_left_eq : splitChild? row30243Orientation.signs box30243_9_gram27_run0 0 0 1 3 (37969752187868) false = box30243_9_gram27_left := by decide +kernel

private def box30243_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_9_gram27_run0 0 0 1 3 (37969752187868) true).map Grid.toRows)
private def box30243_9_gram27_right : Option (Grid 12) := box30243_9_gram27_rightRows.map Grid.ofRows
private theorem box30243_9_gram27_right_eq : splitChild? row30243Orientation.signs box30243_9_gram27_run0 0 0 1 3 (37969752187868) true = box30243_9_gram27_right := by decide +kernel

private def box30243_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram27_left.bind (run row30243Orientation.signs 25 0xa86186316130a6b9a1943194a984a974978374838491a9819381934196318175a17484537453715391439381934154316130))).map Grid.toRows)
private def box30243_9_gram28_run0 : Option (Grid 12) := box30243_9_gram28_run0Rows.map Grid.ofRows
private theorem box30243_9_gram28_run0_eq : (box30243_9_gram27_left.bind (run row30243Orientation.signs 25 0xa86186316130a6b9a1943194a984a974978374838491a9819381934196318175a17484537453715391439381934154316130)) = box30243_9_gram28_run0 := by decide +kernel

private theorem box30243_9_gram28_run : box30243_9_gram27_left.bind (run row30243Orientation.signs 25 0xa86186316130a6b9a1943194a984a974978374838491a9819381934196318175a17484537453715391439381934154316130) = box30243_9_gram28_run0 :=
  box30243_9_gram28_run0_eq

def box30243_9_gram28 : Tree 12 := .close 25 0xa86186316130a6b9a1943194a984a974978374838491a9819381934196318175a17484537453715391439381934154316130
private theorem box30243_9_gram28_checked : box30243_9_gram28.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram27_left = true :=
  Tree.checkToFrom_close_eq box30243_9_gram28_run (by decide +kernel)

private def box30243_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram27_right.bind (run row30243Orientation.signs 32 0xa9b6a9747483967384919781a6819681a970a6b9a9b6a08697858175a174a074967386737063765384537453715360539543914390435043a68176819381a041904165315431803140316130))).map Grid.toRows)
private def box30243_9_gram29_run0 : Option (Grid 12) := box30243_9_gram29_run0Rows.map Grid.ofRows
private theorem box30243_9_gram29_run0_eq : (box30243_9_gram27_right.bind (run row30243Orientation.signs 32 0xa9b6a9747483967384919781a6819681a970a6b9a9b6a08697858175a174a074967386737063765384537453715360539543914390435043a68176819381a041904165315431803140316130)) = box30243_9_gram29_run0 := by decide +kernel

private def box30243_9_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram29_run0.bind (run row30243Orientation.signs 6 0xa9b6a9747483967384919781))).map Grid.toRows)
private def box30243_9_gram29_run32 : Option (Grid 12) := box30243_9_gram29_run32Rows.map Grid.ofRows
private theorem box30243_9_gram29_run32_eq : (box30243_9_gram29_run0.bind (run row30243Orientation.signs 6 0xa9b6a9747483967384919781)) = box30243_9_gram29_run32 := by decide +kernel

private theorem box30243_9_gram29_run : box30243_9_gram27_right.bind (run row30243Orientation.signs 38 0xa9b6a9747483967384919781a6819681a970a6b9a9b6a08697858175a174a074967386737063765384537453715360539543914390435043a68176819381a041904165315431803140316130) = box30243_9_gram29_run32 :=
  run_from_eq row30243Orientation.signs 32 6 0xa9b6a9747483967384919781a6819681a970a6b9a9b6a08697858175a174a074967386737063765384537453715360539543914390435043a68176819381a041904165315431803140316130 box30243_9_gram29_run0_eq (box30243_9_gram29_run32_eq)

def box30243_9_gram29 : Tree 12 := .close 38 0xa9b6a9747483967384919781a6819681a970a6b9a9b6a08697858175a174a074967386737063765384537453715360539543914390435043a68176819381a041904165315431803140316130
private theorem box30243_9_gram29_checked : box30243_9_gram29.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram27_right = true :=
  Tree.checkToFrom_close_eq box30243_9_gram29_run (by decide +kernel)

def box30243_9_gram27 : Tree 12 := .split 8 0x9143a981a17474536053504354314031 1 3 (37969752187868) box30243_9_gram28 box30243_9_gram29
private theorem box30243_9_gram27_checked : box30243_9_gram27.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram26_left = true :=
  Tree.checkToFrom_split_eq box30243_9_gram27_run box30243_9_gram27_left_eq box30243_9_gram27_right_eq box30243_9_gram28_checked box30243_9_gram29_checked

private def box30243_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram26_right.bind (run row30243Orientation.signs 32 0xa097a9b69785a074958374839673706376538453745360539543605284914091a681768193819341a04190418631653154319031503140316130a6b9a9b681753194715361536053914390435043a981a681938196314031613093853194a17497839583745360539543914350439381934154314031))).map Grid.toRows)
private def box30243_9_gram30_run0 : Option (Grid 12) := box30243_9_gram30_run0Rows.map Grid.ofRows
private theorem box30243_9_gram30_run0_eq : (box30243_9_gram26_right.bind (run row30243Orientation.signs 32 0xa097a9b69785a074958374839673706376538453745360539543605284914091a681768193819341a04190418631653154319031503140316130a6b9a9b681753194715361536053914390435043a981a681938196314031613093853194a17497839583745360539543914350439381934154314031)) = box30243_9_gram30_run0 := by decide +kernel

private def box30243_9_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram30_run0.bind (run row30243Orientation.signs 27 0xa097a9b69785a074958374839673706376538453745360539543605284914091a681768193819341a041904186316531543190315031))).map Grid.toRows)
private def box30243_9_gram30_run32 : Option (Grid 12) := box30243_9_gram30_run32Rows.map Grid.ofRows
private theorem box30243_9_gram30_run32_eq : (box30243_9_gram30_run0.bind (run row30243Orientation.signs 27 0xa097a9b69785a074958374839673706376538453745360539543605284914091a681768193819341a041904186316531543190315031)) = box30243_9_gram30_run32 := by decide +kernel

private theorem box30243_9_gram30_run : box30243_9_gram26_right.bind (run row30243Orientation.signs 59 0xa097a9b69785a074958374839673706376538453745360539543605284914091a681768193819341a04190418631653154319031503140316130a6b9a9b681753194715361536053914390435043a981a681938196314031613093853194a17497839583745360539543914350439381934154314031) = box30243_9_gram30_run32 :=
  run_from_eq row30243Orientation.signs 32 27 0xa097a9b69785a074958374839673706376538453745360539543605284914091a681768193819341a04190418631653154319031503140316130a6b9a9b681753194715361536053914390435043a981a681938196314031613093853194a17497839583745360539543914350439381934154314031 box30243_9_gram30_run0_eq (box30243_9_gram30_run32_eq)

def box30243_9_gram30 : Tree 12 := .close 59 0xa097a9b69785a074958374839673706376538453745360539543605284914091a681768193819341a04190418631653154319031503140316130a6b9a9b681753194715361536053914390435043a981a681938196314031613093853194a17497839583745360539543914350439381934154314031
private theorem box30243_9_gram30_checked : box30243_9_gram30.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box30243_9_gram30_run (by decide +kernel)

def box30243_9_gram26 : Tree 12 := .split 12 0x914393819143938191439381914393818175918471538431 3 4 (81108830984913) box30243_9_gram27 box30243_9_gram30
private theorem box30243_9_gram26_checked : box30243_9_gram26.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram25_left = true :=
  Tree.checkToFrom_split_eq box30243_9_gram26_run box30243_9_gram26_left_eq box30243_9_gram26_right_eq box30243_9_gram27_checked box30243_9_gram30_checked

private def box30243_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram25_right.bind (run row30243Orientation.signs 32 0xa8b6b896a681968196baa6b986b9a9b696739143a68196819381b861a970b1a8a186a086b194914390439072a681938192708673765391439043938190816531923160316130706376539143605293816051a041653180315031613032109286a18676858175918484538153715361532153605350436531543140316130))).map Grid.toRows)
private def box30243_9_gram31_run0 : Option (Grid 12) := box30243_9_gram31_run0Rows.map Grid.ofRows
private theorem box30243_9_gram31_run0_eq : (box30243_9_gram25_right.bind (run row30243Orientation.signs 32 0xa8b6b896a681968196baa6b986b9a9b696739143a68196819381b861a970b1a8a186a086b194914390439072a681938192708673765391439043938190816531923160316130706376539143605293816051a041653180315031613032109286a18676858175918484538153715361532153605350436531543140316130)) = box30243_9_gram31_run0 := by decide +kernel

private def box30243_9_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram31_run0.bind (run row30243Orientation.signs 31 0xa8b6b896a681968196baa6b986b9a9b696739143a68196819381b861a970b1a8a186a086b194914390439072a68193819270867376539143904393819081))).map Grid.toRows)
private def box30243_9_gram31_run32 : Option (Grid 12) := box30243_9_gram31_run32Rows.map Grid.ofRows
private theorem box30243_9_gram31_run32_eq : (box30243_9_gram31_run0.bind (run row30243Orientation.signs 31 0xa8b6b896a681968196baa6b986b9a9b696739143a68196819381b861a970b1a8a186a086b194914390439072a68193819270867376539143904393819081)) = box30243_9_gram31_run32 := by decide +kernel

private theorem box30243_9_gram31_run : box30243_9_gram25_right.bind (run row30243Orientation.signs 63 0xa8b6b896a681968196baa6b986b9a9b696739143a68196819381b861a970b1a8a186a086b194914390439072a681938192708673765391439043938190816531923160316130706376539143605293816051a041653180315031613032109286a18676858175918484538153715361532153605350436531543140316130) = box30243_9_gram31_run32 :=
  run_from_eq row30243Orientation.signs 32 31 0xa8b6b896a681968196baa6b986b9a9b696739143a68196819381b861a970b1a8a186a086b194914390439072a681938192708673765391439043938190816531923160316130706376539143605293816051a041653180315031613032109286a18676858175918484538153715361532153605350436531543140316130 box30243_9_gram31_run0_eq (box30243_9_gram31_run32_eq)

def box30243_9_gram31 : Tree 12 := .close 63 0xa8b6b896a681968196baa6b986b9a9b696739143a68196819381b861a970b1a8a186a086b194914390439072a681938192708673765391439043938190816531923160316130706376539143605293816051a041653180315031613032109286a18676858175918484538153715361532153605350436531543140316130
private theorem box30243_9_gram31_checked : box30243_9_gram31.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box30243_9_gram31_run (by decide +kernel)

def box30243_9_gram25 : Tree 12 := .split 1 0x5483 1 3 (52622097513822) box30243_9_gram26 box30243_9_gram31
private theorem box30243_9_gram25_checked : box30243_9_gram25.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram24_left = true :=
  Tree.checkToFrom_split_eq box30243_9_gram25_run box30243_9_gram25_left_eq box30243_9_gram25_right_eq box30243_9_gram26_checked box30243_9_gram31_checked

private def box30243_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram24_right.bind (run row30243Orientation.signs 1 0x6453))).map Grid.toRows)
private def box30243_9_gram32_run0 : Option (Grid 12) := box30243_9_gram32_run0Rows.map Grid.ofRows
private theorem box30243_9_gram32_run0_eq : (box30243_9_gram24_right.bind (run row30243Orientation.signs 1 0x6453)) = box30243_9_gram32_run0 := by decide +kernel

private theorem box30243_9_gram32_run : box30243_9_gram24_right.bind (run row30243Orientation.signs 1 0x6453) = box30243_9_gram32_run0 :=
  box30243_9_gram32_run0_eq

private def box30243_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_9_gram32_run0 0 0 1 3 (52622097513822) false).map Grid.toRows)
private def box30243_9_gram32_left : Option (Grid 12) := box30243_9_gram32_leftRows.map Grid.ofRows
private theorem box30243_9_gram32_left_eq : splitChild? row30243Orientation.signs box30243_9_gram32_run0 0 0 1 3 (52622097513822) false = box30243_9_gram32_left := by decide +kernel

private def box30243_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_9_gram32_run0 0 0 1 3 (52622097513822) true).map Grid.toRows)
private def box30243_9_gram32_right : Option (Grid 12) := box30243_9_gram32_rightRows.map Grid.ofRows
private theorem box30243_9_gram32_right_eq : splitChild? row30243Orientation.signs box30243_9_gram32_run0 0 0 1 3 (52622097513822) true = box30243_9_gram32_right := by decide +kernel

private def box30243_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram32_left.bind (run row30243Orientation.signs 18 0x934191759583938193419143938193419174745391439381543181759184715354818431))).map Grid.toRows)
private def box30243_9_gram33_run0 : Option (Grid 12) := box30243_9_gram33_run0Rows.map Grid.ofRows
private theorem box30243_9_gram33_run0_eq : (box30243_9_gram32_left.bind (run row30243Orientation.signs 18 0x934191759583938193419143938193419174745391439381543181759184715354818431)) = box30243_9_gram33_run0 := by decide +kernel

private theorem box30243_9_gram33_run : box30243_9_gram32_left.bind (run row30243Orientation.signs 18 0x934191759583938193419143938193419174745391439381543181759184715354818431) = box30243_9_gram33_run0 :=
  box30243_9_gram33_run0_eq

def box30243_9_gram33 : Tree 12 := .close 18 0x934191759583938193419143938193419174745391439381543181759184715354818431
private theorem box30243_9_gram33_checked : box30243_9_gram33.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box30243_9_gram33_run (by decide +kernel)

private def box30243_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram32_right.bind (run row30243Orientation.signs 32 0x80a7a087a8b6b896968196baa6b9a9b691a49681a97096baa6b9a9b691a496739072a68196819381a08190819341a9709270a9b6a186a086728582658673765391439072a68196819381a08190819341653160319270827061309210a186a08691749074867370637653745390436052a68176819381908160815461653164318031503164306130508781759184608386537153615365318431803140316130))).map Grid.toRows)
private def box30243_9_gram34_run0 : Option (Grid 12) := box30243_9_gram34_run0Rows.map Grid.ofRows
private theorem box30243_9_gram34_run0_eq : (box30243_9_gram32_right.bind (run row30243Orientation.signs 32 0x80a7a087a8b6b896968196baa6b9a9b691a49681a97096baa6b9a9b691a496739072a68196819381a08190819341a9709270a9b6a186a086728582658673765391439072a68196819381a08190819341653160319270827061309210a186a08691749074867370637653745390436052a68176819381908160815461653164318031503164306130508781759184608386537153615365318431803140316130)) = box30243_9_gram34_run0 := by decide +kernel

private def box30243_9_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram34_run0.bind (run row30243Orientation.signs 32 0x80a7a087a8b6b896968196baa6b9a9b691a49681a97096baa6b9a9b691a496739072a68196819381a08190819341a9709270a9b6a186a086728582658673765391439072a68196819381a08190819341653160319270827061309210a186a086))).map Grid.toRows)
private def box30243_9_gram34_run32 : Option (Grid 12) := box30243_9_gram34_run32Rows.map Grid.ofRows
private theorem box30243_9_gram34_run32_eq : (box30243_9_gram34_run0.bind (run row30243Orientation.signs 32 0x80a7a087a8b6b896968196baa6b9a9b691a49681a97096baa6b9a9b691a496739072a68196819381a08190819341a9709270a9b6a186a086728582658673765391439072a68196819381a08190819341653160319270827061309210a186a086)) = box30243_9_gram34_run32 := by decide +kernel

private def box30243_9_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram34_run32.bind (run row30243Orientation.signs 16 0x80a7a087a8b6b896968196baa6b9a9b691a49681a97096baa6b9a9b691a49673))).map Grid.toRows)
private def box30243_9_gram34_run64 : Option (Grid 12) := box30243_9_gram34_run64Rows.map Grid.ofRows
private theorem box30243_9_gram34_run64_eq : (box30243_9_gram34_run32.bind (run row30243Orientation.signs 16 0x80a7a087a8b6b896968196baa6b9a9b691a49681a97096baa6b9a9b691a49673)) = box30243_9_gram34_run64 := by decide +kernel

private theorem box30243_9_gram34_run : box30243_9_gram32_right.bind (run row30243Orientation.signs 80 0x80a7a087a8b6b896968196baa6b9a9b691a49681a97096baa6b9a9b691a496739072a68196819381a08190819341a9709270a9b6a186a086728582658673765391439072a68196819381a08190819341653160319270827061309210a186a08691749074867370637653745390436052a68176819381908160815461653164318031503164306130508781759184608386537153615365318431803140316130) = box30243_9_gram34_run64 :=
  run_from_eq row30243Orientation.signs 32 48 0x80a7a087a8b6b896968196baa6b9a9b691a49681a97096baa6b9a9b691a496739072a68196819381a08190819341a9709270a9b6a186a086728582658673765391439072a68196819381a08190819341653160319270827061309210a186a08691749074867370637653745390436052a68176819381908160815461653164318031503164306130508781759184608386537153615365318431803140316130 box30243_9_gram34_run0_eq (run_from_eq row30243Orientation.signs 32 16 0x80a7a087a8b6b896968196baa6b9a9b691a49681a97096baa6b9a9b691a496739072a68196819381a08190819341a9709270a9b6a186a086728582658673765391439072a68196819381a08190819341653160319270827061309210a186a086 box30243_9_gram34_run32_eq (box30243_9_gram34_run64_eq))

def box30243_9_gram34 : Tree 12 := .close 80 0x80a7a087a8b6b896968196baa6b9a9b691a49681a97096baa6b9a9b691a496739072a68196819381a08190819341a9709270a9b6a186a086728582658673765391439072a68196819381a08190819341653160319270827061309210a186a08691749074867370637653745390436052a68176819381908160815461653164318031503164306130508781759184608386537153615365318431803140316130
private theorem box30243_9_gram34_checked : box30243_9_gram34.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box30243_9_gram34_run (by decide +kernel)

def box30243_9_gram32 : Tree 12 := .split 1 0x6453 1 3 (52622097513822) box30243_9_gram33 box30243_9_gram34
private theorem box30243_9_gram32_checked : box30243_9_gram32.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram24_right = true :=
  Tree.checkToFrom_split_eq box30243_9_gram32_run box30243_9_gram32_left_eq box30243_9_gram32_right_eq box30243_9_gram33_checked box30243_9_gram34_checked

def box30243_9_gram24 : Tree 12 := .split 1 0x7183 3 4 (99162175445331) box30243_9_gram25 box30243_9_gram32
private theorem box30243_9_gram24_checked : box30243_9_gram24.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram23_left = true :=
  Tree.checkToFrom_split_eq box30243_9_gram24_run box30243_9_gram24_left_eq box30243_9_gram24_right_eq box30243_9_gram25_checked box30243_9_gram32_checked

private def box30243_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram23_right.bind (run row30243Orientation.signs 7 0x6130316561536032653161303210))).map Grid.toRows)
private def box30243_9_gram35_run0 : Option (Grid 12) := box30243_9_gram35_run0Rows.map Grid.ofRows
private theorem box30243_9_gram35_run0_eq : (box30243_9_gram23_right.bind (run row30243Orientation.signs 7 0x6130316561536032653161303210)) = box30243_9_gram35_run0 := by decide +kernel

private theorem box30243_9_gram35_run : box30243_9_gram23_right.bind (run row30243Orientation.signs 7 0x6130316561536032653161303210) = box30243_9_gram35_run0 :=
  box30243_9_gram35_run0_eq

def box30243_9_gram35 : Tree 12 := .close 7 0x6130316561536032653161303210
private theorem box30243_9_gram35_checked : box30243_9_gram35.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box30243_9_gram35_run (by decide +kernel)

def box30243_9_gram23 : Tree 12 := .split 0 0x0 1 3 (81926788165730) box30243_9_gram24 box30243_9_gram35
private theorem box30243_9_gram23_checked : box30243_9_gram23.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box30243_9_gram23_run box30243_9_gram23_left_eq box30243_9_gram23_right_eq box30243_9_gram24_checked box30243_9_gram35_checked

private theorem box30243_9_gram36_run : box30243_9_gram22_right.bind (run row30243Orientation.signs 0 0x0) = box30243_9_gram22_right :=
  run_from_zero row30243Orientation.signs 0 box30243_9_gram22_right

private def box30243_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_9_gram22_right 0 0 1 3 (81926788165730) false).map Grid.toRows)
private def box30243_9_gram36_left : Option (Grid 12) := box30243_9_gram36_leftRows.map Grid.ofRows
private theorem box30243_9_gram36_left_eq : splitChild? row30243Orientation.signs box30243_9_gram22_right 0 0 1 3 (81926788165730) false = box30243_9_gram36_left := by decide +kernel

private def box30243_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_9_gram22_right 0 0 1 3 (81926788165730) true).map Grid.toRows)
private def box30243_9_gram36_right : Option (Grid 12) := box30243_9_gram36_rightRows.map Grid.ofRows
private theorem box30243_9_gram36_right_eq : splitChild? row30243Orientation.signs box30243_9_gram22_right 0 0 1 3 (81926788165730) true = box30243_9_gram36_right := by decide +kernel

private def box30243_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram36_left.bind (run row30243Orientation.signs 1 0x7183))).map Grid.toRows)
private def box30243_9_gram37_run0 : Option (Grid 12) := box30243_9_gram37_run0Rows.map Grid.ofRows
private theorem box30243_9_gram37_run0_eq : (box30243_9_gram36_left.bind (run row30243Orientation.signs 1 0x7183)) = box30243_9_gram37_run0 := by decide +kernel

private theorem box30243_9_gram37_run : box30243_9_gram36_left.bind (run row30243Orientation.signs 1 0x7183) = box30243_9_gram37_run0 :=
  box30243_9_gram37_run0_eq

private def box30243_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_9_gram37_run0 0 0 3 4 (171375553287004) false).map Grid.toRows)
private def box30243_9_gram37_left : Option (Grid 12) := box30243_9_gram37_leftRows.map Grid.ofRows
private theorem box30243_9_gram37_left_eq : splitChild? row30243Orientation.signs box30243_9_gram37_run0 0 0 3 4 (171375553287004) false = box30243_9_gram37_left := by decide +kernel

private def box30243_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_9_gram37_run0 0 0 3 4 (171375553287004) true).map Grid.toRows)
private def box30243_9_gram37_right : Option (Grid 12) := box30243_9_gram37_rightRows.map Grid.ofRows
private theorem box30243_9_gram37_right_eq : splitChild? row30243Orientation.signs box30243_9_gram37_run0 0 0 3 4 (171375553287004) true = box30243_9_gram37_right := by decide +kernel

private def box30243_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram37_left.bind (run row30243Orientation.signs 2 0x91848473))).map Grid.toRows)
private def box30243_9_gram38_run0 : Option (Grid 12) := box30243_9_gram38_run0Rows.map Grid.ofRows
private theorem box30243_9_gram38_run0_eq : (box30243_9_gram37_left.bind (run row30243Orientation.signs 2 0x91848473)) = box30243_9_gram38_run0 := by decide +kernel

private theorem box30243_9_gram38_run : box30243_9_gram37_left.bind (run row30243Orientation.signs 2 0x91848473) = box30243_9_gram38_run0 :=
  box30243_9_gram38_run0_eq

private def box30243_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_9_gram38_run0 0 0 1 3 (52622097513822) false).map Grid.toRows)
private def box30243_9_gram38_left : Option (Grid 12) := box30243_9_gram38_leftRows.map Grid.ofRows
private theorem box30243_9_gram38_left_eq : splitChild? row30243Orientation.signs box30243_9_gram38_run0 0 0 1 3 (52622097513822) false = box30243_9_gram38_left := by decide +kernel

private def box30243_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_9_gram38_run0 0 0 1 3 (52622097513822) true).map Grid.toRows)
private def box30243_9_gram38_right : Option (Grid 12) := box30243_9_gram38_rightRows.map Grid.ofRows
private theorem box30243_9_gram38_right_eq : splitChild? row30243Orientation.signs box30243_9_gram38_run0 0 0 1 3 (52622097513822) true = box30243_9_gram38_right := by decide +kernel

private def box30243_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram38_left.bind (run row30243Orientation.signs 7 0x3194918393418175918471538431))).map Grid.toRows)
private def box30243_9_gram39_run0 : Option (Grid 12) := box30243_9_gram39_run0Rows.map Grid.ofRows
private theorem box30243_9_gram39_run0_eq : (box30243_9_gram38_left.bind (run row30243Orientation.signs 7 0x3194918393418175918471538431)) = box30243_9_gram39_run0 := by decide +kernel

private theorem box30243_9_gram39_run : box30243_9_gram38_left.bind (run row30243Orientation.signs 7 0x3194918393418175918471538431) = box30243_9_gram39_run0 :=
  box30243_9_gram39_run0_eq

def box30243_9_gram39 : Tree 12 := .close 7 0x3194918393418175918471538431
private theorem box30243_9_gram39_checked : box30243_9_gram39.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram38_left = true :=
  Tree.checkToFrom_close_eq box30243_9_gram39_run (by decide +kernel)

private def box30243_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram38_right.bind (run row30243Orientation.signs 9 0x319491839381934181759174748371538431))).map Grid.toRows)
private def box30243_9_gram40_run0 : Option (Grid 12) := box30243_9_gram40_run0Rows.map Grid.ofRows
private theorem box30243_9_gram40_run0_eq : (box30243_9_gram38_right.bind (run row30243Orientation.signs 9 0x319491839381934181759174748371538431)) = box30243_9_gram40_run0 := by decide +kernel

private theorem box30243_9_gram40_run : box30243_9_gram38_right.bind (run row30243Orientation.signs 9 0x319491839381934181759174748371538431) = box30243_9_gram40_run0 :=
  box30243_9_gram40_run0_eq

def box30243_9_gram40 : Tree 12 := .close 9 0x319491839381934181759174748371538431
private theorem box30243_9_gram40_checked : box30243_9_gram40.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram38_right = true :=
  Tree.checkToFrom_close_eq box30243_9_gram40_run (by decide +kernel)

def box30243_9_gram38 : Tree 12 := .split 2 0x91848473 1 3 (52622097513822) box30243_9_gram39 box30243_9_gram40
private theorem box30243_9_gram38_checked : box30243_9_gram38.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram37_left = true :=
  Tree.checkToFrom_split_eq box30243_9_gram38_run box30243_9_gram38_left_eq box30243_9_gram38_right_eq box30243_9_gram39_checked box30243_9_gram40_checked

private def box30243_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram37_right.bind (run row30243Orientation.signs 1 0xa043))).map Grid.toRows)
private def box30243_9_gram41_run0 : Option (Grid 12) := box30243_9_gram41_run0Rows.map Grid.ofRows
private theorem box30243_9_gram41_run0_eq : (box30243_9_gram37_right.bind (run row30243Orientation.signs 1 0xa043)) = box30243_9_gram41_run0 := by decide +kernel

private theorem box30243_9_gram41_run : box30243_9_gram37_right.bind (run row30243Orientation.signs 1 0xa043) = box30243_9_gram41_run0 :=
  box30243_9_gram41_run0_eq

def box30243_9_gram41 : Tree 12 := .close 1 0xa043
private theorem box30243_9_gram41_checked : box30243_9_gram41.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram37_right = true :=
  Tree.checkToFrom_close_eq box30243_9_gram41_run (by decide +kernel)

def box30243_9_gram37 : Tree 12 := .split 1 0x7183 3 4 (171375553287004) box30243_9_gram38 box30243_9_gram41
private theorem box30243_9_gram37_checked : box30243_9_gram37.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram36_left = true :=
  Tree.checkToFrom_split_eq box30243_9_gram37_run box30243_9_gram37_left_eq box30243_9_gram37_right_eq box30243_9_gram38_checked box30243_9_gram41_checked

private def box30243_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_9_gram36_right.bind (run row30243Orientation.signs 7 0x6130316561536032653161303210))).map Grid.toRows)
private def box30243_9_gram42_run0 : Option (Grid 12) := box30243_9_gram42_run0Rows.map Grid.ofRows
private theorem box30243_9_gram42_run0_eq : (box30243_9_gram36_right.bind (run row30243Orientation.signs 7 0x6130316561536032653161303210)) = box30243_9_gram42_run0 := by decide +kernel

private theorem box30243_9_gram42_run : box30243_9_gram36_right.bind (run row30243Orientation.signs 7 0x6130316561536032653161303210) = box30243_9_gram42_run0 :=
  box30243_9_gram42_run0_eq

def box30243_9_gram42 : Tree 12 := .close 7 0x6130316561536032653161303210
private theorem box30243_9_gram42_checked : box30243_9_gram42.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram36_right = true :=
  Tree.checkToFrom_close_eq box30243_9_gram42_run (by decide +kernel)

def box30243_9_gram36 : Tree 12 := .split 0 0x0 1 3 (81926788165730) box30243_9_gram37 box30243_9_gram42
private theorem box30243_9_gram36_checked : box30243_9_gram36.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box30243_9_gram36_run box30243_9_gram36_left_eq box30243_9_gram36_right_eq box30243_9_gram37_checked box30243_9_gram42_checked

def box30243_9_gram22 : Tree 12 := .split 0 0x0 3 4 (135268864366168) box30243_9_gram23 box30243_9_gram36
theorem box30243_9_gram22_checked : box30243_9_gram22.checkToFrom row30243Orientation.signs (fun _ => false) box30243_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box30243_9_gram22_run box30243_9_gram22_left_eq box30243_9_gram22_right_eq box30243_9_gram23_checked box30243_9_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
