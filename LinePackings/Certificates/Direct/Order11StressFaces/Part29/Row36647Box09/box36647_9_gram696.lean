module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

/-! # Gram checks for row 36647 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_9_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram664_right.bind (run row36647Orientation.signs 8 0x215050626152605221505062605295a642a57465a265506276526052))).map Grid.toRows)
private def box36647_9_gram696_run0 : Option (Grid 11) := box36647_9_gram696_run0Rows.map Grid.ofRows
private theorem box36647_9_gram696_run0_eq : (box36647_9_gram664_right.bind (run row36647Orientation.signs 8 0x215050626152605221505062605295a642a57465a265506276526052)) = box36647_9_gram696_run0 := by decide +kernel

private def box36647_9_gram696_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram696_run0.bind (run row36647Orientation.signs 6 0x215050626152605221505062))).map Grid.toRows)
private def box36647_9_gram696_run8 : Option (Grid 11) := box36647_9_gram696_run8Rows.map Grid.ofRows
private theorem box36647_9_gram696_run8_eq : (box36647_9_gram696_run0.bind (run row36647Orientation.signs 6 0x215050626152605221505062)) = box36647_9_gram696_run8 := by decide +kernel

private theorem box36647_9_gram696_run : box36647_9_gram664_right.bind (run row36647Orientation.signs 14 0x215050626152605221505062605295a642a57465a265506276526052) = box36647_9_gram696_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x215050626152605221505062605295a642a57465a265506276526052 box36647_9_gram696_run0_eq (box36647_9_gram696_run8_eq)

private def box36647_9_gram696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram696_run8 0 0 4 6 (-148219712155364) false).map Grid.toRows)
private def box36647_9_gram696_left : Option (Grid 11) := box36647_9_gram696_leftRows.map Grid.ofRows
private theorem box36647_9_gram696_left_eq : splitChild? row36647Orientation.signs box36647_9_gram696_run8 0 0 4 6 (-148219712155364) false = box36647_9_gram696_left := by decide +kernel

private def box36647_9_gram696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram696_run8 0 0 4 6 (-148219712155364) true).map Grid.toRows)
private def box36647_9_gram696_right : Option (Grid 11) := box36647_9_gram696_rightRows.map Grid.ofRows
private theorem box36647_9_gram696_right_eq : splitChild? row36647Orientation.signs box36647_9_gram696_run8 0 0 4 6 (-148219712155364) true = box36647_9_gram696_right := by decide +kernel

private def box36647_9_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram696_left.bind (run row36647Orientation.signs 2 0xa4967465))).map Grid.toRows)
private def box36647_9_gram697_run0 : Option (Grid 11) := box36647_9_gram697_run0Rows.map Grid.ofRows
private theorem box36647_9_gram697_run0_eq : (box36647_9_gram696_left.bind (run row36647Orientation.signs 2 0xa4967465)) = box36647_9_gram697_run0 := by decide +kernel

private theorem box36647_9_gram697_run : box36647_9_gram696_left.bind (run row36647Orientation.signs 2 0xa4967465) = box36647_9_gram697_run0 :=
  box36647_9_gram697_run0_eq

private def box36647_9_gram697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram697_run0 0 0 4 5 (123071375937892) false).map Grid.toRows)
private def box36647_9_gram697_left : Option (Grid 11) := box36647_9_gram697_leftRows.map Grid.ofRows
private theorem box36647_9_gram697_left_eq : splitChild? row36647Orientation.signs box36647_9_gram697_run0 0 0 4 5 (123071375937892) false = box36647_9_gram697_left := by decide +kernel

private def box36647_9_gram697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram697_run0 0 0 4 5 (123071375937892) true).map Grid.toRows)
private def box36647_9_gram697_right : Option (Grid 11) := box36647_9_gram697_rightRows.map Grid.ofRows
private theorem box36647_9_gram697_right_eq : splitChild? row36647Orientation.signs box36647_9_gram697_run0 0 0 4 5 (123071375937892) true = box36647_9_gram697_right := by decide +kernel

private def box36647_9_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram697_left.bind (run row36647Orientation.signs 4 0x9154a26565949564))).map Grid.toRows)
private def box36647_9_gram698_run0 : Option (Grid 11) := box36647_9_gram698_run0Rows.map Grid.ofRows
private theorem box36647_9_gram698_run0_eq : (box36647_9_gram697_left.bind (run row36647Orientation.signs 4 0x9154a26565949564)) = box36647_9_gram698_run0 := by decide +kernel

private theorem box36647_9_gram698_run : box36647_9_gram697_left.bind (run row36647Orientation.signs 4 0x9154a26565949564) = box36647_9_gram698_run0 :=
  box36647_9_gram698_run0_eq

private def box36647_9_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram698_run0 0 0 4 6 (-173368048372835) false).map Grid.toRows)
private def box36647_9_gram698_left : Option (Grid 11) := box36647_9_gram698_leftRows.map Grid.ofRows
private theorem box36647_9_gram698_left_eq : splitChild? row36647Orientation.signs box36647_9_gram698_run0 0 0 4 6 (-173368048372835) false = box36647_9_gram698_left := by decide +kernel

private def box36647_9_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram698_run0 0 0 4 6 (-173368048372835) true).map Grid.toRows)
private def box36647_9_gram698_right : Option (Grid 11) := box36647_9_gram698_rightRows.map Grid.ofRows
private theorem box36647_9_gram698_right_eq : splitChild? row36647Orientation.signs box36647_9_gram698_run0 0 0 4 6 (-173368048372835) true = box36647_9_gram698_right := by decide +kernel

private def box36647_9_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram698_left.bind (run row36647Orientation.signs 1 0x6054))).map Grid.toRows)
private def box36647_9_gram699_run0 : Option (Grid 11) := box36647_9_gram699_run0Rows.map Grid.ofRows
private theorem box36647_9_gram699_run0_eq : (box36647_9_gram698_left.bind (run row36647Orientation.signs 1 0x6054)) = box36647_9_gram699_run0 := by decide +kernel

private theorem box36647_9_gram699_run : box36647_9_gram698_left.bind (run row36647Orientation.signs 1 0x6054) = box36647_9_gram699_run0 :=
  box36647_9_gram699_run0_eq

def box36647_9_gram699 : Tree 11 := .close 1 0x6054
private theorem box36647_9_gram699_checked : box36647_9_gram699.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram698_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram699_run (by decide +kernel)

private def box36647_9_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram698_right.bind (run row36647Orientation.signs 8 0x4251542121a942969276a2656594926491549562a9427642954292a1a96142969276a452615292a1a961425121a97496429661757694a964a25491547154a452615292a1425121a94297749692767694a9649564))).map Grid.toRows)
private def box36647_9_gram700_run0 : Option (Grid 11) := box36647_9_gram700_run0Rows.map Grid.ofRows
private theorem box36647_9_gram700_run0_eq : (box36647_9_gram698_right.bind (run row36647Orientation.signs 8 0x4251542121a942969276a2656594926491549562a9427642954292a1a96142969276a452615292a1a961425121a97496429661757694a964a25491547154a452615292a1425121a94297749692767694a9649564)) = box36647_9_gram700_run0 := by decide +kernel

private def box36647_9_gram700_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram700_run0.bind (run row36647Orientation.signs 8 0x4251542121a942969276a2656594926491549562a9427642954292a1a96142969276a452615292a1a961425121a97496429661757694a964a25491547154a452615292a1))).map Grid.toRows)
private def box36647_9_gram700_run8 : Option (Grid 11) := box36647_9_gram700_run8Rows.map Grid.ofRows
private theorem box36647_9_gram700_run8_eq : (box36647_9_gram700_run0.bind (run row36647Orientation.signs 8 0x4251542121a942969276a2656594926491549562a9427642954292a1a96142969276a452615292a1a961425121a97496429661757694a964a25491547154a452615292a1)) = box36647_9_gram700_run8 := by decide +kernel

private def box36647_9_gram700_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram700_run8.bind (run row36647Orientation.signs 8 0x4251542121a942969276a2656594926491549562a9427642954292a1a96142969276a452615292a1a961425121a9749642966175))).map Grid.toRows)
private def box36647_9_gram700_run16 : Option (Grid 11) := box36647_9_gram700_run16Rows.map Grid.ofRows
private theorem box36647_9_gram700_run16_eq : (box36647_9_gram700_run8.bind (run row36647Orientation.signs 8 0x4251542121a942969276a2656594926491549562a9427642954292a1a96142969276a452615292a1a961425121a9749642966175)) = box36647_9_gram700_run16 := by decide +kernel

private def box36647_9_gram700_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram700_run16.bind (run row36647Orientation.signs 8 0x4251542121a942969276a2656594926491549562a9427642954292a1a96142969276a452))).map Grid.toRows)
private def box36647_9_gram700_run24 : Option (Grid 11) := box36647_9_gram700_run24Rows.map Grid.ofRows
private theorem box36647_9_gram700_run24_eq : (box36647_9_gram700_run16.bind (run row36647Orientation.signs 8 0x4251542121a942969276a2656594926491549562a9427642954292a1a96142969276a452)) = box36647_9_gram700_run24 := by decide +kernel

private def box36647_9_gram700_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram700_run24.bind (run row36647Orientation.signs 8 0x4251542121a942969276a2656594926491549562))).map Grid.toRows)
private def box36647_9_gram700_run32 : Option (Grid 11) := box36647_9_gram700_run32Rows.map Grid.ofRows
private theorem box36647_9_gram700_run32_eq : (box36647_9_gram700_run24.bind (run row36647Orientation.signs 8 0x4251542121a942969276a2656594926491549562)) = box36647_9_gram700_run32 := by decide +kernel

private def box36647_9_gram700_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram700_run32.bind (run row36647Orientation.signs 2 0x42515421))).map Grid.toRows)
private def box36647_9_gram700_run40 : Option (Grid 11) := box36647_9_gram700_run40Rows.map Grid.ofRows
private theorem box36647_9_gram700_run40_eq : (box36647_9_gram700_run32.bind (run row36647Orientation.signs 2 0x42515421)) = box36647_9_gram700_run40 := by decide +kernel

private theorem box36647_9_gram700_run : box36647_9_gram698_right.bind (run row36647Orientation.signs 42 0x4251542121a942969276a2656594926491549562a9427642954292a1a96142969276a452615292a1a961425121a97496429661757694a964a25491547154a452615292a1425121a94297749692767694a9649564) = box36647_9_gram700_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x4251542121a942969276a2656594926491549562a9427642954292a1a96142969276a452615292a1a961425121a97496429661757694a964a25491547154a452615292a1425121a94297749692767694a9649564 box36647_9_gram700_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x4251542121a942969276a2656594926491549562a9427642954292a1a96142969276a452615292a1a961425121a97496429661757694a964a25491547154a452615292a1 box36647_9_gram700_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x4251542121a942969276a2656594926491549562a9427642954292a1a96142969276a452615292a1a961425121a9749642966175 box36647_9_gram700_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x4251542121a942969276a2656594926491549562a9427642954292a1a96142969276a452 box36647_9_gram700_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x4251542121a942969276a2656594926491549562 box36647_9_gram700_run32_eq (box36647_9_gram700_run40_eq)))))

def box36647_9_gram700 : Tree 11 := .close 42 0x4251542121a942969276a2656594926491549562a9427642954292a1a96142969276a452615292a1a961425121a97496429661757694a964a25491547154a452615292a1425121a94297749692767694a9649564
private theorem box36647_9_gram700_checked : box36647_9_gram700.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram698_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram700_run (by decide +kernel)

def box36647_9_gram698 : Tree 11 := .split 4 0x9154a26565949564 4 6 (-173368048372835) box36647_9_gram699 box36647_9_gram700
private theorem box36647_9_gram698_checked : box36647_9_gram698.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram697_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram698_run box36647_9_gram698_left_eq box36647_9_gram698_right_eq box36647_9_gram699_checked box36647_9_gram700_checked

private def box36647_9_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram697_right.bind (run row36647Orientation.signs 8 0x219521757165729491749564715421546152425165a86497429785a67496927621766175746565948654765471546154))).map Grid.toRows)
private def box36647_9_gram701_run0 : Option (Grid 11) := box36647_9_gram701_run0Rows.map Grid.ofRows
private theorem box36647_9_gram701_run0_eq : (box36647_9_gram697_right.bind (run row36647Orientation.signs 8 0x219521757165729491749564715421546152425165a86497429785a67496927621766175746565948654765471546154)) = box36647_9_gram701_run0 := by decide +kernel

private def box36647_9_gram701_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram701_run0.bind (run row36647Orientation.signs 8 0x219521757165729491749564715421546152425165a86497429785a674969276))).map Grid.toRows)
private def box36647_9_gram701_run8 : Option (Grid 11) := box36647_9_gram701_run8Rows.map Grid.ofRows
private theorem box36647_9_gram701_run8_eq : (box36647_9_gram701_run0.bind (run row36647Orientation.signs 8 0x219521757165729491749564715421546152425165a86497429785a674969276)) = box36647_9_gram701_run8 := by decide +kernel

private def box36647_9_gram701_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram701_run8.bind (run row36647Orientation.signs 8 0x21952175716572949174956471542154))).map Grid.toRows)
private def box36647_9_gram701_run16 : Option (Grid 11) := box36647_9_gram701_run16Rows.map Grid.ofRows
private theorem box36647_9_gram701_run16_eq : (box36647_9_gram701_run8.bind (run row36647Orientation.signs 8 0x21952175716572949174956471542154)) = box36647_9_gram701_run16 := by decide +kernel

private theorem box36647_9_gram701_run : box36647_9_gram697_right.bind (run row36647Orientation.signs 24 0x219521757165729491749564715421546152425165a86497429785a67496927621766175746565948654765471546154) = box36647_9_gram701_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x219521757165729491749564715421546152425165a86497429785a67496927621766175746565948654765471546154 box36647_9_gram701_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x219521757165729491749564715421546152425165a86497429785a674969276 box36647_9_gram701_run8_eq (box36647_9_gram701_run16_eq))

def box36647_9_gram701 : Tree 11 := .close 24 0x219521757165729491749564715421546152425165a86497429785a67496927621766175746565948654765471546154
private theorem box36647_9_gram701_checked : box36647_9_gram701.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram697_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram701_run (by decide +kernel)

def box36647_9_gram697 : Tree 11 := .split 2 0xa4967465 4 5 (123071375937892) box36647_9_gram698 box36647_9_gram701
private theorem box36647_9_gram697_checked : box36647_9_gram697.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram696_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram697_run box36647_9_gram697_left_eq box36647_9_gram697_right_eq box36647_9_gram698_checked box36647_9_gram701_checked

private theorem box36647_9_gram702_run : box36647_9_gram696_right.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram696_right :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram696_right

private def box36647_9_gram702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram696_right 0 0 4 5 (123071375937892) false).map Grid.toRows)
private def box36647_9_gram702_left : Option (Grid 11) := box36647_9_gram702_leftRows.map Grid.ofRows
private theorem box36647_9_gram702_left_eq : splitChild? row36647Orientation.signs box36647_9_gram696_right 0 0 4 5 (123071375937892) false = box36647_9_gram702_left := by decide +kernel

private def box36647_9_gram702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram696_right 0 0 4 5 (123071375937892) true).map Grid.toRows)
private def box36647_9_gram702_right : Option (Grid 11) := box36647_9_gram702_rightRows.map Grid.ofRows
private theorem box36647_9_gram702_right_eq : splitChild? row36647Orientation.signs box36647_9_gram696_right 0 0 4 5 (123071375937892) true = box36647_9_gram702_right := by decide +kernel

private def box36647_9_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram702_left.bind (run row36647Orientation.signs 2 0x91544251))).map Grid.toRows)
private def box36647_9_gram703_run0 : Option (Grid 11) := box36647_9_gram703_run0Rows.map Grid.ofRows
private theorem box36647_9_gram703_run0_eq : (box36647_9_gram702_left.bind (run row36647Orientation.signs 2 0x91544251)) = box36647_9_gram703_run0 := by decide +kernel

private theorem box36647_9_gram703_run : box36647_9_gram702_left.bind (run row36647Orientation.signs 2 0x91544251) = box36647_9_gram703_run0 :=
  box36647_9_gram703_run0_eq

private def box36647_9_gram703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram703_run0 0 0 4 6 (-123071375937893) false).map Grid.toRows)
private def box36647_9_gram703_left : Option (Grid 11) := box36647_9_gram703_leftRows.map Grid.ofRows
private theorem box36647_9_gram703_left_eq : splitChild? row36647Orientation.signs box36647_9_gram703_run0 0 0 4 6 (-123071375937893) false = box36647_9_gram703_left := by decide +kernel

private def box36647_9_gram703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram703_run0 0 0 4 6 (-123071375937893) true).map Grid.toRows)
private def box36647_9_gram703_right : Option (Grid 11) := box36647_9_gram703_rightRows.map Grid.ofRows
private theorem box36647_9_gram703_right_eq : splitChild? row36647Orientation.signs box36647_9_gram703_run0 0 0 4 6 (-123071375937893) true = box36647_9_gram703_right := by decide +kernel

private def box36647_9_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram703_left.bind (run row36647Orientation.signs 8 0x629492649254425121a94296a964a45292a14296915492a1a9649564))).map Grid.toRows)
private def box36647_9_gram704_run0 : Option (Grid 11) := box36647_9_gram704_run0Rows.map Grid.ofRows
private theorem box36647_9_gram704_run0_eq : (box36647_9_gram703_left.bind (run row36647Orientation.signs 8 0x629492649254425121a94296a964a45292a14296915492a1a9649564)) = box36647_9_gram704_run0 := by decide +kernel

private def box36647_9_gram704_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram704_run0.bind (run row36647Orientation.signs 6 0x629492649254425121a94296))).map Grid.toRows)
private def box36647_9_gram704_run8 : Option (Grid 11) := box36647_9_gram704_run8Rows.map Grid.ofRows
private theorem box36647_9_gram704_run8_eq : (box36647_9_gram704_run0.bind (run row36647Orientation.signs 6 0x629492649254425121a94296)) = box36647_9_gram704_run8 := by decide +kernel

private theorem box36647_9_gram704_run : box36647_9_gram703_left.bind (run row36647Orientation.signs 14 0x629492649254425121a94296a964a45292a14296915492a1a9649564) = box36647_9_gram704_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x629492649254425121a94296a964a45292a14296915492a1a9649564 box36647_9_gram704_run0_eq (box36647_9_gram704_run8_eq)

def box36647_9_gram704 : Tree 11 := .close 14 0x629492649254425121a94296a964a45292a14296915492a1a9649564
private theorem box36647_9_gram704_checked : box36647_9_gram704.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram703_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram704_run (by decide +kernel)

private def box36647_9_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram703_right.bind (run row36647Orientation.signs 8 0x7642425142762176769461949154715474624297769495647462))).map Grid.toRows)
private def box36647_9_gram705_run0 : Option (Grid 11) := box36647_9_gram705_run0Rows.map Grid.ofRows
private theorem box36647_9_gram705_run0_eq : (box36647_9_gram703_right.bind (run row36647Orientation.signs 8 0x7642425142762176769461949154715474624297769495647462)) = box36647_9_gram705_run0 := by decide +kernel

private def box36647_9_gram705_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram705_run0.bind (run row36647Orientation.signs 5 0x76424251427621767694))).map Grid.toRows)
private def box36647_9_gram705_run8 : Option (Grid 11) := box36647_9_gram705_run8Rows.map Grid.ofRows
private theorem box36647_9_gram705_run8_eq : (box36647_9_gram705_run0.bind (run row36647Orientation.signs 5 0x76424251427621767694)) = box36647_9_gram705_run8 := by decide +kernel

private theorem box36647_9_gram705_run : box36647_9_gram703_right.bind (run row36647Orientation.signs 13 0x7642425142762176769461949154715474624297769495647462) = box36647_9_gram705_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x7642425142762176769461949154715474624297769495647462 box36647_9_gram705_run0_eq (box36647_9_gram705_run8_eq)

def box36647_9_gram705 : Tree 11 := .close 13 0x7642425142762176769461949154715474624297769495647462
private theorem box36647_9_gram705_checked : box36647_9_gram705.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram703_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram705_run (by decide +kernel)

def box36647_9_gram703 : Tree 11 := .split 2 0x91544251 4 6 (-123071375937893) box36647_9_gram704 box36647_9_gram705
private theorem box36647_9_gram703_checked : box36647_9_gram703.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram702_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram703_run box36647_9_gram703_left_eq box36647_9_gram703_right_eq box36647_9_gram704_checked box36647_9_gram705_checked

private def box36647_9_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram702_right.bind (run row36647Orientation.signs 8 0x429692a4a264a492a45292a1a961425142969276a254915421549562a452615292a14251429621a4a964a254a45292a1425121a942969154956292a16194a9649154a451))).map Grid.toRows)
private def box36647_9_gram706_run0 : Option (Grid 11) := box36647_9_gram706_run0Rows.map Grid.ofRows
private theorem box36647_9_gram706_run0_eq : (box36647_9_gram702_right.bind (run row36647Orientation.signs 8 0x429692a4a264a492a45292a1a961425142969276a254915421549562a452615292a14251429621a4a964a254a45292a1425121a942969154956292a16194a9649154a451)) = box36647_9_gram706_run0 := by decide +kernel

private def box36647_9_gram706_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram706_run0.bind (run row36647Orientation.signs 8 0x429692a4a264a492a45292a1a961425142969276a254915421549562a452615292a14251429621a4a964a254a45292a1425121a9))).map Grid.toRows)
private def box36647_9_gram706_run8 : Option (Grid 11) := box36647_9_gram706_run8Rows.map Grid.ofRows
private theorem box36647_9_gram706_run8_eq : (box36647_9_gram706_run0.bind (run row36647Orientation.signs 8 0x429692a4a264a492a45292a1a961425142969276a254915421549562a452615292a14251429621a4a964a254a45292a1425121a9)) = box36647_9_gram706_run8 := by decide +kernel

private def box36647_9_gram706_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram706_run8.bind (run row36647Orientation.signs 8 0x429692a4a264a492a45292a1a961425142969276a254915421549562a452615292a14251))).map Grid.toRows)
private def box36647_9_gram706_run16 : Option (Grid 11) := box36647_9_gram706_run16Rows.map Grid.ofRows
private theorem box36647_9_gram706_run16_eq : (box36647_9_gram706_run8.bind (run row36647Orientation.signs 8 0x429692a4a264a492a45292a1a961425142969276a254915421549562a452615292a14251)) = box36647_9_gram706_run16 := by decide +kernel

private def box36647_9_gram706_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram706_run16.bind (run row36647Orientation.signs 8 0x429692a4a264a492a45292a1a961425142969276))).map Grid.toRows)
private def box36647_9_gram706_run24 : Option (Grid 11) := box36647_9_gram706_run24Rows.map Grid.ofRows
private theorem box36647_9_gram706_run24_eq : (box36647_9_gram706_run16.bind (run row36647Orientation.signs 8 0x429692a4a264a492a45292a1a961425142969276)) = box36647_9_gram706_run24 := by decide +kernel

private def box36647_9_gram706_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram706_run24.bind (run row36647Orientation.signs 2 0x429692a4))).map Grid.toRows)
private def box36647_9_gram706_run32 : Option (Grid 11) := box36647_9_gram706_run32Rows.map Grid.ofRows
private theorem box36647_9_gram706_run32_eq : (box36647_9_gram706_run24.bind (run row36647Orientation.signs 2 0x429692a4)) = box36647_9_gram706_run32 := by decide +kernel

private theorem box36647_9_gram706_run : box36647_9_gram702_right.bind (run row36647Orientation.signs 34 0x429692a4a264a492a45292a1a961425142969276a254915421549562a452615292a14251429621a4a964a254a45292a1425121a942969154956292a16194a9649154a451) = box36647_9_gram706_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x429692a4a264a492a45292a1a961425142969276a254915421549562a452615292a14251429621a4a964a254a45292a1425121a942969154956292a16194a9649154a451 box36647_9_gram706_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x429692a4a264a492a45292a1a961425142969276a254915421549562a452615292a14251429621a4a964a254a45292a1425121a9 box36647_9_gram706_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x429692a4a264a492a45292a1a961425142969276a254915421549562a452615292a14251 box36647_9_gram706_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x429692a4a264a492a45292a1a961425142969276 box36647_9_gram706_run24_eq (box36647_9_gram706_run32_eq))))

def box36647_9_gram706 : Tree 11 := .close 34 0x429692a4a264a492a45292a1a961425142969276a254915421549562a452615292a14251429621a4a964a254a45292a1425121a942969154956292a16194a9649154a451
private theorem box36647_9_gram706_checked : box36647_9_gram706.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram702_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram706_run (by decide +kernel)

def box36647_9_gram702 : Tree 11 := .split 0 0x0 4 5 (123071375937892) box36647_9_gram703 box36647_9_gram706
private theorem box36647_9_gram702_checked : box36647_9_gram702.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram696_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram702_run box36647_9_gram702_left_eq box36647_9_gram702_right_eq box36647_9_gram703_checked box36647_9_gram706_checked

def box36647_9_gram696 : Tree 11 := .split 14 0x215050626152605221505062605295a642a57465a265506276526052 4 6 (-148219712155364) box36647_9_gram697 box36647_9_gram702
theorem box36647_9_gram696_checked : box36647_9_gram696.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram664_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram696_run box36647_9_gram696_left_eq box36647_9_gram696_right_eq box36647_9_gram697_checked box36647_9_gram702_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
