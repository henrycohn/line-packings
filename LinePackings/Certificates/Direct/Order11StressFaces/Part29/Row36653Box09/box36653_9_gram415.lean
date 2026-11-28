module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.Bounds

/-! # Gram checks for row 36653 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_9_gram415_run : box36653_9_gram414_left.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram414_left :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram414_left

private def box36653_9_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram414_left 0 0 0 8 (148219712155363) false).map Grid.toRows)
private def box36653_9_gram415_left : Option (Grid 11) := box36653_9_gram415_leftRows.map Grid.ofRows
private theorem box36653_9_gram415_left_eq : splitChild? row36653Orientation.signs box36653_9_gram414_left 0 0 0 8 (148219712155363) false = box36653_9_gram415_left := by decide +kernel

private def box36653_9_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram414_left 0 0 0 8 (148219712155363) true).map Grid.toRows)
private def box36653_9_gram415_right : Option (Grid 11) := box36653_9_gram415_rightRows.map Grid.ofRows
private theorem box36653_9_gram415_right_eq : splitChild? row36653Orientation.signs box36653_9_gram414_left 0 0 0 8 (148219712155363) true = box36653_9_gram415_right := by decide +kernel

private theorem box36653_9_gram416_run : box36653_9_gram415_left.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram415_left :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram415_left

private def box36653_9_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram415_left 0 0 5 8 (-47626367285480) false).map Grid.toRows)
private def box36653_9_gram416_left : Option (Grid 11) := box36653_9_gram416_leftRows.map Grid.ofRows
private theorem box36653_9_gram416_left_eq : splitChild? row36653Orientation.signs box36653_9_gram415_left 0 0 5 8 (-47626367285480) false = box36653_9_gram416_left := by decide +kernel

private def box36653_9_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram415_left 0 0 5 8 (-47626367285480) true).map Grid.toRows)
private def box36653_9_gram416_right : Option (Grid 11) := box36653_9_gram416_rightRows.map Grid.ofRows
private theorem box36653_9_gram416_right_eq : splitChild? row36653Orientation.signs box36653_9_gram415_left 0 0 5 8 (-47626367285480) true = box36653_9_gram416_right := by decide +kernel

private theorem box36653_9_gram417_run : box36653_9_gram416_left.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram416_left :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram416_left

private def box36653_9_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram416_left 0 0 0 5 (123071375937892) false).map Grid.toRows)
private def box36653_9_gram417_left : Option (Grid 11) := box36653_9_gram417_leftRows.map Grid.ofRows
private theorem box36653_9_gram417_left_eq : splitChild? row36653Orientation.signs box36653_9_gram416_left 0 0 0 5 (123071375937892) false = box36653_9_gram417_left := by decide +kernel

private def box36653_9_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram416_left 0 0 0 5 (123071375937892) true).map Grid.toRows)
private def box36653_9_gram417_right : Option (Grid 11) := box36653_9_gram417_rightRows.map Grid.ofRows
private theorem box36653_9_gram417_right_eq : splitChild? row36653Orientation.signs box36653_9_gram416_left 0 0 0 5 (123071375937892) true = box36653_9_gram417_right := by decide +kernel

private def box36653_9_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram417_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_9_gram418_run0 : Option (Grid 11) := box36653_9_gram418_run0Rows.map Grid.ofRows
private theorem box36653_9_gram418_run0_eq : (box36653_9_gram417_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_9_gram418_run0 := by decide +kernel

private theorem box36653_9_gram418_run : box36653_9_gram417_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_9_gram418_run0 :=
  box36653_9_gram418_run0_eq

private def box36653_9_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram418_run0 0 0 0 8 (123071375937892) false).map Grid.toRows)
private def box36653_9_gram418_left : Option (Grid 11) := box36653_9_gram418_leftRows.map Grid.ofRows
private theorem box36653_9_gram418_left_eq : splitChild? row36653Orientation.signs box36653_9_gram418_run0 0 0 0 8 (123071375937892) false = box36653_9_gram418_left := by decide +kernel

private def box36653_9_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram418_run0 0 0 0 8 (123071375937892) true).map Grid.toRows)
private def box36653_9_gram418_right : Option (Grid 11) := box36653_9_gram418_rightRows.map Grid.ofRows
private theorem box36653_9_gram418_right_eq : splitChild? row36653Orientation.signs box36653_9_gram418_run0 0 0 0 8 (123071375937892) true = box36653_9_gram418_right := by decide +kernel

private def box36653_9_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram418_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_9_gram419_run0 : Option (Grid 11) := box36653_9_gram419_run0Rows.map Grid.ofRows
private theorem box36653_9_gram419_run0_eq : (box36653_9_gram418_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_9_gram419_run0 := by decide +kernel

private theorem box36653_9_gram419_run : box36653_9_gram418_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_9_gram419_run0 :=
  box36653_9_gram419_run0_eq

private def box36653_9_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram419_run0 0 0 5 8 (-72774703502951) false).map Grid.toRows)
private def box36653_9_gram419_left : Option (Grid 11) := box36653_9_gram419_leftRows.map Grid.ofRows
private theorem box36653_9_gram419_left_eq : splitChild? row36653Orientation.signs box36653_9_gram419_run0 0 0 5 8 (-72774703502951) false = box36653_9_gram419_left := by decide +kernel

private def box36653_9_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram419_run0 0 0 5 8 (-72774703502951) true).map Grid.toRows)
private def box36653_9_gram419_right : Option (Grid 11) := box36653_9_gram419_rightRows.map Grid.ofRows
private theorem box36653_9_gram419_right_eq : splitChild? row36653Orientation.signs box36653_9_gram419_run0 0 0 5 8 (-72774703502951) true = box36653_9_gram419_right := by decide +kernel

private def box36653_9_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram419_left.bind (run row36653Orientation.signs 7 0xa083a350a085a052a28553808250))).map Grid.toRows)
private def box36653_9_gram420_run0 : Option (Grid 11) := box36653_9_gram420_run0Rows.map Grid.ofRows
private theorem box36653_9_gram420_run0_eq : (box36653_9_gram419_left.bind (run row36653Orientation.signs 7 0xa083a350a085a052a28553808250)) = box36653_9_gram420_run0 := by decide +kernel

private theorem box36653_9_gram420_run : box36653_9_gram419_left.bind (run row36653Orientation.signs 7 0xa083a350a085a052a28553808250) = box36653_9_gram420_run0 :=
  box36653_9_gram420_run0_eq

def box36653_9_gram420 : Tree 11 := .close 7 0xa083a350a085a052a28553808250
private theorem box36653_9_gram420_checked : box36653_9_gram420.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram419_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram420_run (by decide +kernel)

private def box36653_9_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram419_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_9_gram421_run0 : Option (Grid 11) := box36653_9_gram421_run0Rows.map Grid.ofRows
private theorem box36653_9_gram421_run0_eq : (box36653_9_gram419_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_9_gram421_run0 := by decide +kernel

private theorem box36653_9_gram421_run : box36653_9_gram419_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_9_gram421_run0 :=
  box36653_9_gram421_run0_eq

def box36653_9_gram421 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_9_gram421_checked : box36653_9_gram421.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram419_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram421_run (by decide +kernel)

def box36653_9_gram419 : Tree 11 := .split 3 0x531031808150 5 8 (-72774703502951) box36653_9_gram420 box36653_9_gram421
private theorem box36653_9_gram419_checked : box36653_9_gram419.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram418_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram419_run box36653_9_gram419_left_eq box36653_9_gram419_right_eq box36653_9_gram420_checked box36653_9_gram421_checked

private def box36653_9_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram418_right.bind (run row36653Orientation.signs 3 0x531040833180))).map Grid.toRows)
private def box36653_9_gram422_run0 : Option (Grid 11) := box36653_9_gram422_run0Rows.map Grid.ofRows
private theorem box36653_9_gram422_run0_eq : (box36653_9_gram418_right.bind (run row36653Orientation.signs 3 0x531040833180)) = box36653_9_gram422_run0 := by decide +kernel

private theorem box36653_9_gram422_run : box36653_9_gram418_right.bind (run row36653Orientation.signs 3 0x531040833180) = box36653_9_gram422_run0 :=
  box36653_9_gram422_run0_eq

private def box36653_9_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram422_run0 0 0 5 8 (-72774703502951) false).map Grid.toRows)
private def box36653_9_gram422_left : Option (Grid 11) := box36653_9_gram422_leftRows.map Grid.ofRows
private theorem box36653_9_gram422_left_eq : splitChild? row36653Orientation.signs box36653_9_gram422_run0 0 0 5 8 (-72774703502951) false = box36653_9_gram422_left := by decide +kernel

private def box36653_9_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram422_run0 0 0 5 8 (-72774703502951) true).map Grid.toRows)
private def box36653_9_gram422_right : Option (Grid 11) := box36653_9_gram422_rightRows.map Grid.ofRows
private theorem box36653_9_gram422_right_eq : splitChild? row36653Orientation.signs box36653_9_gram422_run0 0 0 5 8 (-72774703502951) true = box36653_9_gram422_right := by decide +kernel

private def box36653_9_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram422_left.bind (run row36653Orientation.signs 8 0x853053a85083a34253a84286a2856483a321438082104210a18540513180825081502150a285508353805310821053a831808150))).map Grid.toRows)
private def box36653_9_gram423_run0 : Option (Grid 11) := box36653_9_gram423_run0Rows.map Grid.ofRows
private theorem box36653_9_gram423_run0_eq : (box36653_9_gram422_left.bind (run row36653Orientation.signs 8 0x853053a85083a34253a84286a2856483a321438082104210a18540513180825081502150a285508353805310821053a831808150)) = box36653_9_gram423_run0 := by decide +kernel

private def box36653_9_gram423_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram423_run0.bind (run row36653Orientation.signs 8 0x853053a85083a34253a84286a2856483a321438082104210a18540513180825081502150))).map Grid.toRows)
private def box36653_9_gram423_run8 : Option (Grid 11) := box36653_9_gram423_run8Rows.map Grid.ofRows
private theorem box36653_9_gram423_run8_eq : (box36653_9_gram423_run0.bind (run row36653Orientation.signs 8 0x853053a85083a34253a84286a2856483a321438082104210a18540513180825081502150)) = box36653_9_gram423_run8 := by decide +kernel

private def box36653_9_gram423_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram423_run8.bind (run row36653Orientation.signs 8 0x853053a85083a34253a84286a2856483a3214380))).map Grid.toRows)
private def box36653_9_gram423_run16 : Option (Grid 11) := box36653_9_gram423_run16Rows.map Grid.ofRows
private theorem box36653_9_gram423_run16_eq : (box36653_9_gram423_run8.bind (run row36653Orientation.signs 8 0x853053a85083a34253a84286a2856483a3214380)) = box36653_9_gram423_run16 := by decide +kernel

private def box36653_9_gram423_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram423_run16.bind (run row36653Orientation.signs 2 0x853053a8))).map Grid.toRows)
private def box36653_9_gram423_run24 : Option (Grid 11) := box36653_9_gram423_run24Rows.map Grid.ofRows
private theorem box36653_9_gram423_run24_eq : (box36653_9_gram423_run16.bind (run row36653Orientation.signs 2 0x853053a8)) = box36653_9_gram423_run24 := by decide +kernel

private theorem box36653_9_gram423_run : box36653_9_gram422_left.bind (run row36653Orientation.signs 26 0x853053a85083a34253a84286a2856483a321438082104210a18540513180825081502150a285508353805310821053a831808150) = box36653_9_gram423_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x853053a85083a34253a84286a2856483a321438082104210a18540513180825081502150a285508353805310821053a831808150 box36653_9_gram423_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x853053a85083a34253a84286a2856483a321438082104210a18540513180825081502150 box36653_9_gram423_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x853053a85083a34253a84286a2856483a3214380 box36653_9_gram423_run16_eq (box36653_9_gram423_run24_eq)))

def box36653_9_gram423 : Tree 11 := .close 26 0x853053a85083a34253a84286a2856483a321438082104210a18540513180825081502150a285508353805310821053a831808150
private theorem box36653_9_gram423_checked : box36653_9_gram423.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram422_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram423_run (by decide +kernel)

private def box36653_9_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram422_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_9_gram424_run0 : Option (Grid 11) := box36653_9_gram424_run0Rows.map Grid.ofRows
private theorem box36653_9_gram424_run0_eq : (box36653_9_gram422_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_9_gram424_run0 := by decide +kernel

private theorem box36653_9_gram424_run : box36653_9_gram422_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_9_gram424_run0 :=
  box36653_9_gram424_run0_eq

def box36653_9_gram424 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_9_gram424_checked : box36653_9_gram424.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram422_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram424_run (by decide +kernel)

def box36653_9_gram422 : Tree 11 := .split 3 0x531040833180 5 8 (-72774703502951) box36653_9_gram423 box36653_9_gram424
private theorem box36653_9_gram422_checked : box36653_9_gram422.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram418_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram422_run box36653_9_gram422_left_eq box36653_9_gram422_right_eq box36653_9_gram423_checked box36653_9_gram424_checked

def box36653_9_gram418 : Tree 11 := .split 1 0x2150 0 8 (123071375937892) box36653_9_gram419 box36653_9_gram422
private theorem box36653_9_gram418_checked : box36653_9_gram418.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram417_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram418_run box36653_9_gram418_left_eq box36653_9_gram418_right_eq box36653_9_gram419_checked box36653_9_gram422_checked

private def box36653_9_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram417_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_9_gram425_run0 : Option (Grid 11) := box36653_9_gram425_run0Rows.map Grid.ofRows
private theorem box36653_9_gram425_run0_eq : (box36653_9_gram417_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_9_gram425_run0 := by decide +kernel

private theorem box36653_9_gram425_run : box36653_9_gram417_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_9_gram425_run0 :=
  box36653_9_gram425_run0_eq

private def box36653_9_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram425_run0 0 0 0 8 (123071375937892) false).map Grid.toRows)
private def box36653_9_gram425_left : Option (Grid 11) := box36653_9_gram425_leftRows.map Grid.ofRows
private theorem box36653_9_gram425_left_eq : splitChild? row36653Orientation.signs box36653_9_gram425_run0 0 0 0 8 (123071375937892) false = box36653_9_gram425_left := by decide +kernel

private def box36653_9_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram425_run0 0 0 0 8 (123071375937892) true).map Grid.toRows)
private def box36653_9_gram425_right : Option (Grid 11) := box36653_9_gram425_rightRows.map Grid.ofRows
private theorem box36653_9_gram425_right_eq : splitChild? row36653Orientation.signs box36653_9_gram425_run0 0 0 0 8 (123071375937892) true = box36653_9_gram425_right := by decide +kernel

private def box36653_9_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram425_left.bind (run row36653Orientation.signs 3 0xa083a3844380))).map Grid.toRows)
private def box36653_9_gram426_run0 : Option (Grid 11) := box36653_9_gram426_run0Rows.map Grid.ofRows
private theorem box36653_9_gram426_run0_eq : (box36653_9_gram425_left.bind (run row36653Orientation.signs 3 0xa083a3844380)) = box36653_9_gram426_run0 := by decide +kernel

private theorem box36653_9_gram426_run : box36653_9_gram425_left.bind (run row36653Orientation.signs 3 0xa083a3844380) = box36653_9_gram426_run0 :=
  box36653_9_gram426_run0_eq

private def box36653_9_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram426_run0 0 0 5 8 (-72774703502951) false).map Grid.toRows)
private def box36653_9_gram426_left : Option (Grid 11) := box36653_9_gram426_leftRows.map Grid.ofRows
private theorem box36653_9_gram426_left_eq : splitChild? row36653Orientation.signs box36653_9_gram426_run0 0 0 5 8 (-72774703502951) false = box36653_9_gram426_left := by decide +kernel

private def box36653_9_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram426_run0 0 0 5 8 (-72774703502951) true).map Grid.toRows)
private def box36653_9_gram426_right : Option (Grid 11) := box36653_9_gram426_rightRows.map Grid.ofRows
private theorem box36653_9_gram426_right_eq : splitChild? row36653Orientation.signs box36653_9_gram426_run0 0 0 5 8 (-72774703502951) true = box36653_9_gram426_right := by decide +kernel

private def box36653_9_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram426_left.bind (run row36653Orientation.signs 2 0xa2858250))).map Grid.toRows)
private def box36653_9_gram427_run0 : Option (Grid 11) := box36653_9_gram427_run0Rows.map Grid.ofRows
private theorem box36653_9_gram427_run0_eq : (box36653_9_gram426_left.bind (run row36653Orientation.signs 2 0xa2858250)) = box36653_9_gram427_run0 := by decide +kernel

private theorem box36653_9_gram427_run : box36653_9_gram426_left.bind (run row36653Orientation.signs 2 0xa2858250) = box36653_9_gram427_run0 :=
  box36653_9_gram427_run0_eq

private def box36653_9_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram427_run0 0 0 0 5 (135645544046627) false).map Grid.toRows)
private def box36653_9_gram427_left : Option (Grid 11) := box36653_9_gram427_leftRows.map Grid.ofRows
private theorem box36653_9_gram427_left_eq : splitChild? row36653Orientation.signs box36653_9_gram427_run0 0 0 0 5 (135645544046627) false = box36653_9_gram427_left := by decide +kernel

private def box36653_9_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram427_run0 0 0 0 5 (135645544046627) true).map Grid.toRows)
private def box36653_9_gram427_right : Option (Grid 11) := box36653_9_gram427_rightRows.map Grid.ofRows
private theorem box36653_9_gram427_right_eq : splitChild? row36653Orientation.signs box36653_9_gram427_run0 0 0 0 5 (135645544046627) true = box36653_9_gram427_right := by decide +kernel

private def box36653_9_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram427_left.bind (run row36653Orientation.signs 6 0xa083a340a085a05240818150))).map Grid.toRows)
private def box36653_9_gram428_run0 : Option (Grid 11) := box36653_9_gram428_run0Rows.map Grid.ofRows
private theorem box36653_9_gram428_run0_eq : (box36653_9_gram427_left.bind (run row36653Orientation.signs 6 0xa083a340a085a05240818150)) = box36653_9_gram428_run0 := by decide +kernel

private theorem box36653_9_gram428_run : box36653_9_gram427_left.bind (run row36653Orientation.signs 6 0xa083a340a085a05240818150) = box36653_9_gram428_run0 :=
  box36653_9_gram428_run0_eq

def box36653_9_gram428 : Tree 11 := .close 6 0xa083a340a085a05240818150
private theorem box36653_9_gram428_checked : box36653_9_gram428.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram427_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram428_run (by decide +kernel)

private def box36653_9_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram427_right.bind (run row36653Orientation.signs 8 0xa083a340a085a0524380a28540518250))).map Grid.toRows)
private def box36653_9_gram429_run0 : Option (Grid 11) := box36653_9_gram429_run0Rows.map Grid.ofRows
private theorem box36653_9_gram429_run0_eq : (box36653_9_gram427_right.bind (run row36653Orientation.signs 8 0xa083a340a085a0524380a28540518250)) = box36653_9_gram429_run0 := by decide +kernel

private theorem box36653_9_gram429_run : box36653_9_gram427_right.bind (run row36653Orientation.signs 8 0xa083a340a085a0524380a28540518250) = box36653_9_gram429_run0 :=
  box36653_9_gram429_run0_eq

def box36653_9_gram429 : Tree 11 := .close 8 0xa083a340a085a0524380a28540518250
private theorem box36653_9_gram429_checked : box36653_9_gram429.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram427_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram429_run (by decide +kernel)

def box36653_9_gram427 : Tree 11 := .split 2 0xa2858250 0 5 (135645544046627) box36653_9_gram428 box36653_9_gram429
private theorem box36653_9_gram427_checked : box36653_9_gram427.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram426_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram427_run box36653_9_gram427_left_eq box36653_9_gram427_right_eq box36653_9_gram428_checked box36653_9_gram429_checked

private def box36653_9_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram426_right.bind (run row36653Orientation.signs 8 0xa083a340a085a0524380a285408182508150))).map Grid.toRows)
private def box36653_9_gram430_run0 : Option (Grid 11) := box36653_9_gram430_run0Rows.map Grid.ofRows
private theorem box36653_9_gram430_run0_eq : (box36653_9_gram426_right.bind (run row36653Orientation.signs 8 0xa083a340a085a0524380a285408182508150)) = box36653_9_gram430_run0 := by decide +kernel

private def box36653_9_gram430_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram430_run0.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_9_gram430_run8 : Option (Grid 11) := box36653_9_gram430_run8Rows.map Grid.ofRows
private theorem box36653_9_gram430_run8_eq : (box36653_9_gram430_run0.bind (run row36653Orientation.signs 1 0xa083)) = box36653_9_gram430_run8 := by decide +kernel

private theorem box36653_9_gram430_run : box36653_9_gram426_right.bind (run row36653Orientation.signs 9 0xa083a340a085a0524380a285408182508150) = box36653_9_gram430_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa083a340a085a0524380a285408182508150 box36653_9_gram430_run0_eq (box36653_9_gram430_run8_eq)

def box36653_9_gram430 : Tree 11 := .close 9 0xa083a340a085a0524380a285408182508150
private theorem box36653_9_gram430_checked : box36653_9_gram430.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram426_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram430_run (by decide +kernel)

def box36653_9_gram426 : Tree 11 := .split 3 0xa083a3844380 5 8 (-72774703502951) box36653_9_gram427 box36653_9_gram430
private theorem box36653_9_gram426_checked : box36653_9_gram426.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram425_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram426_run box36653_9_gram426_left_eq box36653_9_gram426_right_eq box36653_9_gram427_checked box36653_9_gram430_checked

private def box36653_9_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram425_right.bind (run row36653Orientation.signs 8 0xa0835320a38464834380321040833180))).map Grid.toRows)
private def box36653_9_gram431_run0 : Option (Grid 11) := box36653_9_gram431_run0Rows.map Grid.ofRows
private theorem box36653_9_gram431_run0_eq : (box36653_9_gram425_right.bind (run row36653Orientation.signs 8 0xa0835320a38464834380321040833180)) = box36653_9_gram431_run0 := by decide +kernel

private theorem box36653_9_gram431_run : box36653_9_gram425_right.bind (run row36653Orientation.signs 8 0xa0835320a38464834380321040833180) = box36653_9_gram431_run0 :=
  box36653_9_gram431_run0_eq

private def box36653_9_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram431_run0 0 0 5 8 (-72774703502951) false).map Grid.toRows)
private def box36653_9_gram431_left : Option (Grid 11) := box36653_9_gram431_leftRows.map Grid.ofRows
private theorem box36653_9_gram431_left_eq : splitChild? row36653Orientation.signs box36653_9_gram431_run0 0 0 5 8 (-72774703502951) false = box36653_9_gram431_left := by decide +kernel

private def box36653_9_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram431_run0 0 0 5 8 (-72774703502951) true).map Grid.toRows)
private def box36653_9_gram431_right : Option (Grid 11) := box36653_9_gram431_rightRows.map Grid.ofRows
private theorem box36653_9_gram431_right_eq : splitChild? row36653Orientation.signs box36653_9_gram431_run0 0 0 5 8 (-72774703502951) true = box36653_9_gram431_right := by decide +kernel

private def box36653_9_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram431_left.bind (run row36653Orientation.signs 4 0x321053a831808150))).map Grid.toRows)
private def box36653_9_gram432_run0 : Option (Grid 11) := box36653_9_gram432_run0Rows.map Grid.ofRows
private theorem box36653_9_gram432_run0_eq : (box36653_9_gram431_left.bind (run row36653Orientation.signs 4 0x321053a831808150)) = box36653_9_gram432_run0 := by decide +kernel

private theorem box36653_9_gram432_run : box36653_9_gram431_left.bind (run row36653Orientation.signs 4 0x321053a831808150) = box36653_9_gram432_run0 :=
  box36653_9_gram432_run0_eq

private def box36653_9_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram432_run0 0 0 0 5 (135645544046627) false).map Grid.toRows)
private def box36653_9_gram432_left : Option (Grid 11) := box36653_9_gram432_leftRows.map Grid.ofRows
private theorem box36653_9_gram432_left_eq : splitChild? row36653Orientation.signs box36653_9_gram432_run0 0 0 0 5 (135645544046627) false = box36653_9_gram432_left := by decide +kernel

private def box36653_9_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram432_run0 0 0 0 5 (135645544046627) true).map Grid.toRows)
private def box36653_9_gram432_right : Option (Grid 11) := box36653_9_gram432_rightRows.map Grid.ofRows
private theorem box36653_9_gram432_right_eq : splitChild? row36653Orientation.signs box36653_9_gram432_run0 0 0 0 5 (135645544046627) true = box36653_9_gram432_right := by decide +kernel

private def box36653_9_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram432_left.bind (run row36653Orientation.signs 8 0x80a5a085a054a083a052a342543143803180815042104286a2858053538082505320))).map Grid.toRows)
private def box36653_9_gram433_run0 : Option (Grid 11) := box36653_9_gram433_run0Rows.map Grid.ofRows
private theorem box36653_9_gram433_run0_eq : (box36653_9_gram432_left.bind (run row36653Orientation.signs 8 0x80a5a085a054a083a052a342543143803180815042104286a2858053538082505320)) = box36653_9_gram433_run0 := by decide +kernel

private def box36653_9_gram433_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram433_run0.bind (run row36653Orientation.signs 8 0x80a5a085a054a083a052a342543143803180))).map Grid.toRows)
private def box36653_9_gram433_run8 : Option (Grid 11) := box36653_9_gram433_run8Rows.map Grid.ofRows
private theorem box36653_9_gram433_run8_eq : (box36653_9_gram433_run0.bind (run row36653Orientation.signs 8 0x80a5a085a054a083a052a342543143803180)) = box36653_9_gram433_run8 := by decide +kernel

private def box36653_9_gram433_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram433_run8.bind (run row36653Orientation.signs 1 0x80a5))).map Grid.toRows)
private def box36653_9_gram433_run16 : Option (Grid 11) := box36653_9_gram433_run16Rows.map Grid.ofRows
private theorem box36653_9_gram433_run16_eq : (box36653_9_gram433_run8.bind (run row36653Orientation.signs 1 0x80a5)) = box36653_9_gram433_run16 := by decide +kernel

private theorem box36653_9_gram433_run : box36653_9_gram432_left.bind (run row36653Orientation.signs 17 0x80a5a085a054a083a052a342543143803180815042104286a2858053538082505320) = box36653_9_gram433_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x80a5a085a054a083a052a342543143803180815042104286a2858053538082505320 box36653_9_gram433_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x80a5a085a054a083a052a342543143803180 box36653_9_gram433_run8_eq (box36653_9_gram433_run16_eq))

def box36653_9_gram433 : Tree 11 := .close 17 0x80a5a085a054a083a052a342543143803180815042104286a2858053538082505320
private theorem box36653_9_gram433_checked : box36653_9_gram433.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram432_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram433_run (by decide +kernel)

private def box36653_9_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram432_right.bind (run row36653Orientation.signs 8 0x80a5a085a054a083508380535431a3213150a12053a8a285a083a052a3425380438053208210421032104286a285a1854051825081502150))).map Grid.toRows)
private def box36653_9_gram434_run0 : Option (Grid 11) := box36653_9_gram434_run0Rows.map Grid.ofRows
private theorem box36653_9_gram434_run0_eq : (box36653_9_gram432_right.bind (run row36653Orientation.signs 8 0x80a5a085a054a083508380535431a3213150a12053a8a285a083a052a3425380438053208210421032104286a285a1854051825081502150)) = box36653_9_gram434_run0 := by decide +kernel

private def box36653_9_gram434_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram434_run0.bind (run row36653Orientation.signs 8 0x80a5a085a054a083508380535431a3213150a12053a8a285a083a052a34253804380532082104210))).map Grid.toRows)
private def box36653_9_gram434_run8 : Option (Grid 11) := box36653_9_gram434_run8Rows.map Grid.ofRows
private theorem box36653_9_gram434_run8_eq : (box36653_9_gram434_run0.bind (run row36653Orientation.signs 8 0x80a5a085a054a083508380535431a3213150a12053a8a285a083a052a34253804380532082104210)) = box36653_9_gram434_run8 := by decide +kernel

private def box36653_9_gram434_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram434_run8.bind (run row36653Orientation.signs 8 0x80a5a085a054a083508380535431a3213150a12053a8a285))).map Grid.toRows)
private def box36653_9_gram434_run16 : Option (Grid 11) := box36653_9_gram434_run16Rows.map Grid.ofRows
private theorem box36653_9_gram434_run16_eq : (box36653_9_gram434_run8.bind (run row36653Orientation.signs 8 0x80a5a085a054a083508380535431a3213150a12053a8a285)) = box36653_9_gram434_run16 := by decide +kernel

private def box36653_9_gram434_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram434_run16.bind (run row36653Orientation.signs 4 0x80a5a085a054a083))).map Grid.toRows)
private def box36653_9_gram434_run24 : Option (Grid 11) := box36653_9_gram434_run24Rows.map Grid.ofRows
private theorem box36653_9_gram434_run24_eq : (box36653_9_gram434_run16.bind (run row36653Orientation.signs 4 0x80a5a085a054a083)) = box36653_9_gram434_run24 := by decide +kernel

private theorem box36653_9_gram434_run : box36653_9_gram432_right.bind (run row36653Orientation.signs 28 0x80a5a085a054a083508380535431a3213150a12053a8a285a083a052a3425380438053208210421032104286a285a1854051825081502150) = box36653_9_gram434_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x80a5a085a054a083508380535431a3213150a12053a8a285a083a052a3425380438053208210421032104286a285a1854051825081502150 box36653_9_gram434_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x80a5a085a054a083508380535431a3213150a12053a8a285a083a052a34253804380532082104210 box36653_9_gram434_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x80a5a085a054a083508380535431a3213150a12053a8a285 box36653_9_gram434_run16_eq (box36653_9_gram434_run24_eq)))

def box36653_9_gram434 : Tree 11 := .close 28 0x80a5a085a054a083508380535431a3213150a12053a8a285a083a052a3425380438053208210421032104286a285a1854051825081502150
private theorem box36653_9_gram434_checked : box36653_9_gram434.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram432_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram434_run (by decide +kernel)

def box36653_9_gram432 : Tree 11 := .split 4 0x321053a831808150 0 5 (135645544046627) box36653_9_gram433 box36653_9_gram434
private theorem box36653_9_gram432_checked : box36653_9_gram432.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram431_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram432_run box36653_9_gram432_left_eq box36653_9_gram432_right_eq box36653_9_gram433_checked box36653_9_gram434_checked

private def box36653_9_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram431_right.bind (run row36653Orientation.signs 8 0x80a5a085a08350838053a0525380a34053a8a285a08340518250a3405083a05253a8a28553808250))).map Grid.toRows)
private def box36653_9_gram435_run0 : Option (Grid 11) := box36653_9_gram435_run0Rows.map Grid.ofRows
private theorem box36653_9_gram435_run0_eq : (box36653_9_gram431_right.bind (run row36653Orientation.signs 8 0x80a5a085a08350838053a0525380a34053a8a285a08340518250a3405083a05253a8a28553808250)) = box36653_9_gram435_run0 := by decide +kernel

private def box36653_9_gram435_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram435_run0.bind (run row36653Orientation.signs 8 0x80a5a085a08350838053a0525380a34053a8a285a0834051))).map Grid.toRows)
private def box36653_9_gram435_run8 : Option (Grid 11) := box36653_9_gram435_run8Rows.map Grid.ofRows
private theorem box36653_9_gram435_run8_eq : (box36653_9_gram435_run0.bind (run row36653Orientation.signs 8 0x80a5a085a08350838053a0525380a34053a8a285a0834051)) = box36653_9_gram435_run8 := by decide +kernel

private def box36653_9_gram435_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram435_run8.bind (run row36653Orientation.signs 4 0x80a5a085a0835083))).map Grid.toRows)
private def box36653_9_gram435_run16 : Option (Grid 11) := box36653_9_gram435_run16Rows.map Grid.ofRows
private theorem box36653_9_gram435_run16_eq : (box36653_9_gram435_run8.bind (run row36653Orientation.signs 4 0x80a5a085a0835083)) = box36653_9_gram435_run16 := by decide +kernel

private theorem box36653_9_gram435_run : box36653_9_gram431_right.bind (run row36653Orientation.signs 20 0x80a5a085a08350838053a0525380a34053a8a285a08340518250a3405083a05253a8a28553808250) = box36653_9_gram435_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x80a5a085a08350838053a0525380a34053a8a285a08340518250a3405083a05253a8a28553808250 box36653_9_gram435_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x80a5a085a08350838053a0525380a34053a8a285a0834051 box36653_9_gram435_run8_eq (box36653_9_gram435_run16_eq))

def box36653_9_gram435 : Tree 11 := .close 20 0x80a5a085a08350838053a0525380a34053a8a285a08340518250a3405083a05253a8a28553808250
private theorem box36653_9_gram435_checked : box36653_9_gram435.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram431_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram435_run (by decide +kernel)

def box36653_9_gram431 : Tree 11 := .split 8 0xa0835320a38464834380321040833180 5 8 (-72774703502951) box36653_9_gram432 box36653_9_gram435
private theorem box36653_9_gram431_checked : box36653_9_gram431.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram425_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram431_run box36653_9_gram431_left_eq box36653_9_gram431_right_eq box36653_9_gram432_checked box36653_9_gram435_checked

def box36653_9_gram425 : Tree 11 := .split 2 0x40512150 0 8 (123071375937892) box36653_9_gram426 box36653_9_gram431
private theorem box36653_9_gram425_checked : box36653_9_gram425.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram417_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram425_run box36653_9_gram425_left_eq box36653_9_gram425_right_eq box36653_9_gram426_checked box36653_9_gram431_checked

def box36653_9_gram417 : Tree 11 := .split 0 0x0 0 5 (123071375937892) box36653_9_gram418 box36653_9_gram425
private theorem box36653_9_gram417_checked : box36653_9_gram417.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram416_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram417_run box36653_9_gram417_left_eq box36653_9_gram417_right_eq box36653_9_gram418_checked box36653_9_gram425_checked

private theorem box36653_9_gram436_run : box36653_9_gram416_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram416_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram416_right

private def box36653_9_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram416_right 0 0 0 5 (123071375937892) false).map Grid.toRows)
private def box36653_9_gram436_left : Option (Grid 11) := box36653_9_gram436_leftRows.map Grid.ofRows
private theorem box36653_9_gram436_left_eq : splitChild? row36653Orientation.signs box36653_9_gram416_right 0 0 0 5 (123071375937892) false = box36653_9_gram436_left := by decide +kernel

private def box36653_9_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram416_right 0 0 0 5 (123071375937892) true).map Grid.toRows)
private def box36653_9_gram436_right : Option (Grid 11) := box36653_9_gram436_rightRows.map Grid.ofRows
private theorem box36653_9_gram436_right_eq : splitChild? row36653Orientation.signs box36653_9_gram416_right 0 0 0 5 (123071375937892) true = box36653_9_gram436_right := by decide +kernel

private def box36653_9_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram436_left.bind (run row36653Orientation.signs 7 0xa05240515480a285405154802150))).map Grid.toRows)
private def box36653_9_gram437_run0 : Option (Grid 11) := box36653_9_gram437_run0Rows.map Grid.ofRows
private theorem box36653_9_gram437_run0_eq : (box36653_9_gram436_left.bind (run row36653Orientation.signs 7 0xa05240515480a285405154802150)) = box36653_9_gram437_run0 := by decide +kernel

private theorem box36653_9_gram437_run : box36653_9_gram436_left.bind (run row36653Orientation.signs 7 0xa05240515480a285405154802150) = box36653_9_gram437_run0 :=
  box36653_9_gram437_run0_eq

private def box36653_9_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram437_run0 0 0 0 8 (123071375937892) false).map Grid.toRows)
private def box36653_9_gram437_left : Option (Grid 11) := box36653_9_gram437_leftRows.map Grid.ofRows
private theorem box36653_9_gram437_left_eq : splitChild? row36653Orientation.signs box36653_9_gram437_run0 0 0 0 8 (123071375937892) false = box36653_9_gram437_left := by decide +kernel

private def box36653_9_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram437_run0 0 0 0 8 (123071375937892) true).map Grid.toRows)
private def box36653_9_gram437_right : Option (Grid 11) := box36653_9_gram437_rightRows.map Grid.ofRows
private theorem box36653_9_gram437_right_eq : splitChild? row36653Orientation.signs box36653_9_gram437_run0 0 0 0 8 (123071375937892) true = box36653_9_gram437_right := by decide +kernel

private def box36653_9_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram437_left.bind (run row36653Orientation.signs 8 0x20a4a254a4834263a0434362a0524251405154a0a2503240a0834263a052643254a142514380a34032104286a285a1846483a083405154804380318082508150))).map Grid.toRows)
private def box36653_9_gram438_run0 : Option (Grid 11) := box36653_9_gram438_run0Rows.map Grid.ofRows
private theorem box36653_9_gram438_run0_eq : (box36653_9_gram437_left.bind (run row36653Orientation.signs 8 0x20a4a254a4834263a0434362a0524251405154a0a2503240a0834263a052643254a142514380a34032104286a285a1846483a083405154804380318082508150)) = box36653_9_gram438_run0 := by decide +kernel

private def box36653_9_gram438_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram438_run0.bind (run row36653Orientation.signs 8 0x20a4a254a4834263a0434362a0524251405154a0a2503240a0834263a052643254a142514380a34032104286a285a184))).map Grid.toRows)
private def box36653_9_gram438_run8 : Option (Grid 11) := box36653_9_gram438_run8Rows.map Grid.ofRows
private theorem box36653_9_gram438_run8_eq : (box36653_9_gram438_run0.bind (run row36653Orientation.signs 8 0x20a4a254a4834263a0434362a0524251405154a0a2503240a0834263a052643254a142514380a34032104286a285a184)) = box36653_9_gram438_run8 := by decide +kernel

private def box36653_9_gram438_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram438_run8.bind (run row36653Orientation.signs 8 0x20a4a254a4834263a0434362a0524251405154a0a2503240a0834263a0526432))).map Grid.toRows)
private def box36653_9_gram438_run16 : Option (Grid 11) := box36653_9_gram438_run16Rows.map Grid.ofRows
private theorem box36653_9_gram438_run16_eq : (box36653_9_gram438_run8.bind (run row36653Orientation.signs 8 0x20a4a254a4834263a0434362a0524251405154a0a2503240a0834263a0526432)) = box36653_9_gram438_run16 := by decide +kernel

private def box36653_9_gram438_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram438_run16.bind (run row36653Orientation.signs 8 0x20a4a254a4834263a0434362a0524251))).map Grid.toRows)
private def box36653_9_gram438_run24 : Option (Grid 11) := box36653_9_gram438_run24Rows.map Grid.ofRows
private theorem box36653_9_gram438_run24_eq : (box36653_9_gram438_run16.bind (run row36653Orientation.signs 8 0x20a4a254a4834263a0434362a0524251)) = box36653_9_gram438_run24 := by decide +kernel

private theorem box36653_9_gram438_run : box36653_9_gram437_left.bind (run row36653Orientation.signs 32 0x20a4a254a4834263a0434362a0524251405154a0a2503240a0834263a052643254a142514380a34032104286a285a1846483a083405154804380318082508150) = box36653_9_gram438_run24 :=
  run_from_eq row36653Orientation.signs 8 24 0x20a4a254a4834263a0434362a0524251405154a0a2503240a0834263a052643254a142514380a34032104286a285a1846483a083405154804380318082508150 box36653_9_gram438_run0_eq (run_from_eq row36653Orientation.signs 8 16 0x20a4a254a4834263a0434362a0524251405154a0a2503240a0834263a052643254a142514380a34032104286a285a184 box36653_9_gram438_run8_eq (run_from_eq row36653Orientation.signs 8 8 0x20a4a254a4834263a0434362a0524251405154a0a2503240a0834263a0526432 box36653_9_gram438_run16_eq (box36653_9_gram438_run24_eq)))

def box36653_9_gram438 : Tree 11 := .close 32 0x20a4a254a4834263a0434362a0524251405154a0a2503240a0834263a052643254a142514380a34032104286a285a1846483a083405154804380318082508150
private theorem box36653_9_gram438_checked : box36653_9_gram438.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram437_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram438_run (by decide +kernel)

private def box36653_9_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram437_right.bind (run row36653Orientation.signs 8 0xa051a150a140a084a083405154a0a340a08340515480a340a0834083408143808150))).map Grid.toRows)
private def box36653_9_gram439_run0 : Option (Grid 11) := box36653_9_gram439_run0Rows.map Grid.ofRows
private theorem box36653_9_gram439_run0_eq : (box36653_9_gram437_right.bind (run row36653Orientation.signs 8 0xa051a150a140a084a083405154a0a340a08340515480a340a0834083408143808150)) = box36653_9_gram439_run0 := by decide +kernel

private def box36653_9_gram439_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram439_run0.bind (run row36653Orientation.signs 8 0xa051a150a140a084a083405154a0a340a083))).map Grid.toRows)
private def box36653_9_gram439_run8 : Option (Grid 11) := box36653_9_gram439_run8Rows.map Grid.ofRows
private theorem box36653_9_gram439_run8_eq : (box36653_9_gram439_run0.bind (run row36653Orientation.signs 8 0xa051a150a140a084a083405154a0a340a083)) = box36653_9_gram439_run8 := by decide +kernel

private def box36653_9_gram439_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram439_run8.bind (run row36653Orientation.signs 1 0xa051))).map Grid.toRows)
private def box36653_9_gram439_run16 : Option (Grid 11) := box36653_9_gram439_run16Rows.map Grid.ofRows
private theorem box36653_9_gram439_run16_eq : (box36653_9_gram439_run8.bind (run row36653Orientation.signs 1 0xa051)) = box36653_9_gram439_run16 := by decide +kernel

private theorem box36653_9_gram439_run : box36653_9_gram437_right.bind (run row36653Orientation.signs 17 0xa051a150a140a084a083405154a0a340a08340515480a340a0834083408143808150) = box36653_9_gram439_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0xa051a150a140a084a083405154a0a340a08340515480a340a0834083408143808150 box36653_9_gram439_run0_eq (run_from_eq row36653Orientation.signs 8 1 0xa051a150a140a084a083405154a0a340a083 box36653_9_gram439_run8_eq (box36653_9_gram439_run16_eq))

def box36653_9_gram439 : Tree 11 := .close 17 0xa051a150a140a084a083405154a0a340a08340515480a340a0834083408143808150
private theorem box36653_9_gram439_checked : box36653_9_gram439.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram437_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram439_run (by decide +kernel)

def box36653_9_gram437 : Tree 11 := .split 7 0xa05240515480a285405154802150 0 8 (123071375937892) box36653_9_gram438 box36653_9_gram439
private theorem box36653_9_gram437_checked : box36653_9_gram437.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram436_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram437_run box36653_9_gram437_left_eq box36653_9_gram437_right_eq box36653_9_gram438_checked box36653_9_gram439_checked

private def box36653_9_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram436_right.bind (run row36653Orientation.signs 5 0xa052a285405121505320))).map Grid.toRows)
private def box36653_9_gram440_run0 : Option (Grid 11) := box36653_9_gram440_run0Rows.map Grid.ofRows
private theorem box36653_9_gram440_run0_eq : (box36653_9_gram436_right.bind (run row36653Orientation.signs 5 0xa052a285405121505320)) = box36653_9_gram440_run0 := by decide +kernel

private theorem box36653_9_gram440_run : box36653_9_gram436_right.bind (run row36653Orientation.signs 5 0xa052a285405121505320) = box36653_9_gram440_run0 :=
  box36653_9_gram440_run0_eq

private def box36653_9_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram440_run0 0 0 0 8 (123071375937892) false).map Grid.toRows)
private def box36653_9_gram440_left : Option (Grid 11) := box36653_9_gram440_leftRows.map Grid.ofRows
private theorem box36653_9_gram440_left_eq : splitChild? row36653Orientation.signs box36653_9_gram440_run0 0 0 0 8 (123071375937892) false = box36653_9_gram440_left := by decide +kernel

private def box36653_9_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram440_run0 0 0 0 8 (123071375937892) true).map Grid.toRows)
private def box36653_9_gram440_right : Option (Grid 11) := box36653_9_gram440_rightRows.map Grid.ofRows
private theorem box36653_9_gram440_right_eq : splitChild? row36653Orientation.signs box36653_9_gram440_run0 0 0 0 8 (123071375937892) true = box36653_9_gram440_right := by decide +kernel

private def box36653_9_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram440_left.bind (run row36653Orientation.signs 8 0x6432326142516321438032403140542061844263643261324251405154a03240612042866483a083a05254a14380a340a285a0834251405154804380a180318082508150))).map Grid.toRows)
private def box36653_9_gram441_run0 : Option (Grid 11) := box36653_9_gram441_run0Rows.map Grid.ofRows
private theorem box36653_9_gram441_run0_eq : (box36653_9_gram440_left.bind (run row36653Orientation.signs 8 0x6432326142516321438032403140542061844263643261324251405154a03240612042866483a083a05254a14380a340a285a0834251405154804380a180318082508150)) = box36653_9_gram441_run0 := by decide +kernel

private def box36653_9_gram441_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram441_run0.bind (run row36653Orientation.signs 8 0x6432326142516321438032403140542061844263643261324251405154a03240612042866483a083a05254a14380a340a285a083))).map Grid.toRows)
private def box36653_9_gram441_run8 : Option (Grid 11) := box36653_9_gram441_run8Rows.map Grid.ofRows
private theorem box36653_9_gram441_run8_eq : (box36653_9_gram441_run0.bind (run row36653Orientation.signs 8 0x6432326142516321438032403140542061844263643261324251405154a03240612042866483a083a05254a14380a340a285a083)) = box36653_9_gram441_run8 := by decide +kernel

private def box36653_9_gram441_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram441_run8.bind (run row36653Orientation.signs 8 0x6432326142516321438032403140542061844263643261324251405154a0324061204286))).map Grid.toRows)
private def box36653_9_gram441_run16 : Option (Grid 11) := box36653_9_gram441_run16Rows.map Grid.ofRows
private theorem box36653_9_gram441_run16_eq : (box36653_9_gram441_run8.bind (run row36653Orientation.signs 8 0x6432326142516321438032403140542061844263643261324251405154a0324061204286)) = box36653_9_gram441_run16 := by decide +kernel

private def box36653_9_gram441_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram441_run16.bind (run row36653Orientation.signs 8 0x6432326142516321438032403140542061844263))).map Grid.toRows)
private def box36653_9_gram441_run24 : Option (Grid 11) := box36653_9_gram441_run24Rows.map Grid.ofRows
private theorem box36653_9_gram441_run24_eq : (box36653_9_gram441_run16.bind (run row36653Orientation.signs 8 0x6432326142516321438032403140542061844263)) = box36653_9_gram441_run24 := by decide +kernel

private def box36653_9_gram441_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram441_run24.bind (run row36653Orientation.signs 2 0x64323261))).map Grid.toRows)
private def box36653_9_gram441_run32 : Option (Grid 11) := box36653_9_gram441_run32Rows.map Grid.ofRows
private theorem box36653_9_gram441_run32_eq : (box36653_9_gram441_run24.bind (run row36653Orientation.signs 2 0x64323261)) = box36653_9_gram441_run32 := by decide +kernel

private theorem box36653_9_gram441_run : box36653_9_gram440_left.bind (run row36653Orientation.signs 34 0x6432326142516321438032403140542061844263643261324251405154a03240612042866483a083a05254a14380a340a285a0834251405154804380a180318082508150) = box36653_9_gram441_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x6432326142516321438032403140542061844263643261324251405154a03240612042866483a083a05254a14380a340a285a0834251405154804380a180318082508150 box36653_9_gram441_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x6432326142516321438032403140542061844263643261324251405154a03240612042866483a083a05254a14380a340a285a083 box36653_9_gram441_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x6432326142516321438032403140542061844263643261324251405154a0324061204286 box36653_9_gram441_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x6432326142516321438032403140542061844263 box36653_9_gram441_run24_eq (box36653_9_gram441_run32_eq))))

def box36653_9_gram441 : Tree 11 := .close 34 0x6432326142516321438032403140542061844263643261324251405154a03240612042866483a083a05254a14380a340a285a0834251405154804380a180318082508150
private theorem box36653_9_gram441_checked : box36653_9_gram441.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram440_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram441_run (by decide +kernel)

private def box36653_9_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram440_right.bind (run row36653Orientation.signs 8 0x20a4a254a0544263a0436432405154a04380324054104210a084a083405154a0a34042866483a0834380a340a083a0524051548043803210a385a285408340815380318082508150))).map Grid.toRows)
private def box36653_9_gram442_run0 : Option (Grid 11) := box36653_9_gram442_run0Rows.map Grid.ofRows
private theorem box36653_9_gram442_run0_eq : (box36653_9_gram440_right.bind (run row36653Orientation.signs 8 0x20a4a254a0544263a0436432405154a04380324054104210a084a083405154a0a34042866483a0834380a340a083a0524051548043803210a385a285408340815380318082508150)) = box36653_9_gram442_run0 := by decide +kernel

private def box36653_9_gram442_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram442_run0.bind (run row36653Orientation.signs 8 0x20a4a254a0544263a0436432405154a04380324054104210a084a083405154a0a34042866483a0834380a340a083a0524051548043803210))).map Grid.toRows)
private def box36653_9_gram442_run8 : Option (Grid 11) := box36653_9_gram442_run8Rows.map Grid.ofRows
private theorem box36653_9_gram442_run8_eq : (box36653_9_gram442_run0.bind (run row36653Orientation.signs 8 0x20a4a254a0544263a0436432405154a04380324054104210a084a083405154a0a34042866483a0834380a340a083a0524051548043803210)) = box36653_9_gram442_run8 := by decide +kernel

private def box36653_9_gram442_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram442_run8.bind (run row36653Orientation.signs 8 0x20a4a254a0544263a0436432405154a04380324054104210a084a083405154a0a34042866483a083))).map Grid.toRows)
private def box36653_9_gram442_run16 : Option (Grid 11) := box36653_9_gram442_run16Rows.map Grid.ofRows
private theorem box36653_9_gram442_run16_eq : (box36653_9_gram442_run8.bind (run row36653Orientation.signs 8 0x20a4a254a0544263a0436432405154a04380324054104210a084a083405154a0a34042866483a083)) = box36653_9_gram442_run16 := by decide +kernel

private def box36653_9_gram442_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram442_run16.bind (run row36653Orientation.signs 8 0x20a4a254a0544263a0436432405154a04380324054104210))).map Grid.toRows)
private def box36653_9_gram442_run24 : Option (Grid 11) := box36653_9_gram442_run24Rows.map Grid.ofRows
private theorem box36653_9_gram442_run24_eq : (box36653_9_gram442_run16.bind (run row36653Orientation.signs 8 0x20a4a254a0544263a0436432405154a04380324054104210)) = box36653_9_gram442_run24 := by decide +kernel

private def box36653_9_gram442_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram442_run24.bind (run row36653Orientation.signs 4 0x20a4a254a0544263))).map Grid.toRows)
private def box36653_9_gram442_run32 : Option (Grid 11) := box36653_9_gram442_run32Rows.map Grid.ofRows
private theorem box36653_9_gram442_run32_eq : (box36653_9_gram442_run24.bind (run row36653Orientation.signs 4 0x20a4a254a0544263)) = box36653_9_gram442_run32 := by decide +kernel

private theorem box36653_9_gram442_run : box36653_9_gram440_right.bind (run row36653Orientation.signs 36 0x20a4a254a0544263a0436432405154a04380324054104210a084a083405154a0a34042866483a0834380a340a083a0524051548043803210a385a285408340815380318082508150) = box36653_9_gram442_run32 :=
  run_from_eq row36653Orientation.signs 8 28 0x20a4a254a0544263a0436432405154a04380324054104210a084a083405154a0a34042866483a0834380a340a083a0524051548043803210a385a285408340815380318082508150 box36653_9_gram442_run0_eq (run_from_eq row36653Orientation.signs 8 20 0x20a4a254a0544263a0436432405154a04380324054104210a084a083405154a0a34042866483a0834380a340a083a0524051548043803210 box36653_9_gram442_run8_eq (run_from_eq row36653Orientation.signs 8 12 0x20a4a254a0544263a0436432405154a04380324054104210a084a083405154a0a34042866483a083 box36653_9_gram442_run16_eq (run_from_eq row36653Orientation.signs 8 4 0x20a4a254a0544263a0436432405154a04380324054104210 box36653_9_gram442_run24_eq (box36653_9_gram442_run32_eq))))

def box36653_9_gram442 : Tree 11 := .close 36 0x20a4a254a0544263a0436432405154a04380324054104210a084a083405154a0a34042866483a0834380a340a083a0524051548043803210a385a285408340815380318082508150
private theorem box36653_9_gram442_checked : box36653_9_gram442.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram440_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram442_run (by decide +kernel)

def box36653_9_gram440 : Tree 11 := .split 5 0xa052a285405121505320 0 8 (123071375937892) box36653_9_gram441 box36653_9_gram442
private theorem box36653_9_gram440_checked : box36653_9_gram440.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram436_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram440_run box36653_9_gram440_left_eq box36653_9_gram440_right_eq box36653_9_gram441_checked box36653_9_gram442_checked

def box36653_9_gram436 : Tree 11 := .split 0 0x0 0 5 (123071375937892) box36653_9_gram437 box36653_9_gram440
private theorem box36653_9_gram436_checked : box36653_9_gram436.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram416_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram436_run box36653_9_gram436_left_eq box36653_9_gram436_right_eq box36653_9_gram437_checked box36653_9_gram440_checked

def box36653_9_gram416 : Tree 11 := .split 0 0x0 5 8 (-47626367285480) box36653_9_gram417 box36653_9_gram436
private theorem box36653_9_gram416_checked : box36653_9_gram416.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram415_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram416_run box36653_9_gram416_left_eq box36653_9_gram416_right_eq box36653_9_gram417_checked box36653_9_gram436_checked

private def box36653_9_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram415_right.bind (run row36653Orientation.signs 4 0x4083438060834083))).map Grid.toRows)
private def box36653_9_gram443_run0 : Option (Grid 11) := box36653_9_gram443_run0Rows.map Grid.ofRows
private theorem box36653_9_gram443_run0_eq : (box36653_9_gram415_right.bind (run row36653Orientation.signs 4 0x4083438060834083)) = box36653_9_gram443_run0 := by decide +kernel

private theorem box36653_9_gram443_run : box36653_9_gram415_right.bind (run row36653Orientation.signs 4 0x4083438060834083) = box36653_9_gram443_run0 :=
  box36653_9_gram443_run0_eq

private def box36653_9_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram443_run0 0 0 5 8 (-47626367285480) false).map Grid.toRows)
private def box36653_9_gram443_left : Option (Grid 11) := box36653_9_gram443_leftRows.map Grid.ofRows
private theorem box36653_9_gram443_left_eq : splitChild? row36653Orientation.signs box36653_9_gram443_run0 0 0 5 8 (-47626367285480) false = box36653_9_gram443_left := by decide +kernel

private def box36653_9_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram443_run0 0 0 5 8 (-47626367285480) true).map Grid.toRows)
private def box36653_9_gram443_right : Option (Grid 11) := box36653_9_gram443_rightRows.map Grid.ofRows
private theorem box36653_9_gram443_right_eq : splitChild? row36653Orientation.signs box36653_9_gram443_run0 0 0 5 8 (-47626367285480) true = box36653_9_gram443_right := by decide +kernel

private theorem box36653_9_gram444_run : box36653_9_gram443_left.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram443_left :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram443_left

private def box36653_9_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram443_left 0 0 0 5 (123071375937892) false).map Grid.toRows)
private def box36653_9_gram444_left : Option (Grid 11) := box36653_9_gram444_leftRows.map Grid.ofRows
private theorem box36653_9_gram444_left_eq : splitChild? row36653Orientation.signs box36653_9_gram443_left 0 0 0 5 (123071375937892) false = box36653_9_gram444_left := by decide +kernel

private def box36653_9_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram443_left 0 0 0 5 (123071375937892) true).map Grid.toRows)
private def box36653_9_gram444_right : Option (Grid 11) := box36653_9_gram444_rightRows.map Grid.ofRows
private theorem box36653_9_gram444_right_eq : splitChild? row36653Orientation.signs box36653_9_gram443_left 0 0 0 5 (123071375937892) true = box36653_9_gram444_right := by decide +kernel

private def box36653_9_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram444_left.bind (run row36653Orientation.signs 3 0x815282102150))).map Grid.toRows)
private def box36653_9_gram445_run0 : Option (Grid 11) := box36653_9_gram445_run0Rows.map Grid.ofRows
private theorem box36653_9_gram445_run0_eq : (box36653_9_gram444_left.bind (run row36653Orientation.signs 3 0x815282102150)) = box36653_9_gram445_run0 := by decide +kernel

private theorem box36653_9_gram445_run : box36653_9_gram444_left.bind (run row36653Orientation.signs 3 0x815282102150) = box36653_9_gram445_run0 :=
  box36653_9_gram445_run0_eq

private def box36653_9_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram445_run0 0 0 0 8 (173368048372834) false).map Grid.toRows)
private def box36653_9_gram445_left : Option (Grid 11) := box36653_9_gram445_leftRows.map Grid.ofRows
private theorem box36653_9_gram445_left_eq : splitChild? row36653Orientation.signs box36653_9_gram445_run0 0 0 0 8 (173368048372834) false = box36653_9_gram445_left := by decide +kernel

private def box36653_9_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram445_run0 0 0 0 8 (173368048372834) true).map Grid.toRows)
private def box36653_9_gram445_right : Option (Grid 11) := box36653_9_gram445_rightRows.map Grid.ofRows
private theorem box36653_9_gram445_right_eq : splitChild? row36653Orientation.signs box36653_9_gram445_run0 0 0 0 8 (173368048372834) true = box36653_9_gram445_right := by decide +kernel

private def box36653_9_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram445_left.bind (run row36653Orientation.signs 6 0x53a85410a384531043803180))).map Grid.toRows)
private def box36653_9_gram446_run0 : Option (Grid 11) := box36653_9_gram446_run0Rows.map Grid.ofRows
private theorem box36653_9_gram446_run0_eq : (box36653_9_gram445_left.bind (run row36653Orientation.signs 6 0x53a85410a384531043803180)) = box36653_9_gram446_run0 := by decide +kernel

private theorem box36653_9_gram446_run : box36653_9_gram445_left.bind (run row36653Orientation.signs 6 0x53a85410a384531043803180) = box36653_9_gram446_run0 :=
  box36653_9_gram446_run0_eq

private def box36653_9_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram446_run0 0 0 5 8 (-72774703502951) false).map Grid.toRows)
private def box36653_9_gram446_left : Option (Grid 11) := box36653_9_gram446_leftRows.map Grid.ofRows
private theorem box36653_9_gram446_left_eq : splitChild? row36653Orientation.signs box36653_9_gram446_run0 0 0 5 8 (-72774703502951) false = box36653_9_gram446_left := by decide +kernel

private def box36653_9_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram446_run0 0 0 5 8 (-72774703502951) true).map Grid.toRows)
private def box36653_9_gram446_right : Option (Grid 11) := box36653_9_gram446_rightRows.map Grid.ofRows
private theorem box36653_9_gram446_right_eq : splitChild? row36653Orientation.signs box36653_9_gram446_run0 0 0 5 8 (-72774703502951) true = box36653_9_gram446_right := by decide +kernel

private def box36653_9_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram446_left.bind (run row36653Orientation.signs 8 0x53a8a3545431538053603150531053a831808150))).map Grid.toRows)
private def box36653_9_gram447_run0 : Option (Grid 11) := box36653_9_gram447_run0Rows.map Grid.ofRows
private theorem box36653_9_gram447_run0_eq : (box36653_9_gram446_left.bind (run row36653Orientation.signs 8 0x53a8a3545431538053603150531053a831808150)) = box36653_9_gram447_run0 := by decide +kernel

private def box36653_9_gram447_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram447_run0.bind (run row36653Orientation.signs 2 0x53a8a354))).map Grid.toRows)
private def box36653_9_gram447_run8 : Option (Grid 11) := box36653_9_gram447_run8Rows.map Grid.ofRows
private theorem box36653_9_gram447_run8_eq : (box36653_9_gram447_run0.bind (run row36653Orientation.signs 2 0x53a8a354)) = box36653_9_gram447_run8 := by decide +kernel

private theorem box36653_9_gram447_run : box36653_9_gram446_left.bind (run row36653Orientation.signs 10 0x53a8a3545431538053603150531053a831808150) = box36653_9_gram447_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x53a8a3545431538053603150531053a831808150 box36653_9_gram447_run0_eq (box36653_9_gram447_run8_eq)

def box36653_9_gram447 : Tree 11 := .close 10 0x53a8a3545431538053603150531053a831808150
private theorem box36653_9_gram447_checked : box36653_9_gram447.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram446_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram447_run (by decide +kernel)

private def box36653_9_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram446_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_9_gram448_run0 : Option (Grid 11) := box36653_9_gram448_run0Rows.map Grid.ofRows
private theorem box36653_9_gram448_run0_eq : (box36653_9_gram446_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_9_gram448_run0 := by decide +kernel

private theorem box36653_9_gram448_run : box36653_9_gram446_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_9_gram448_run0 :=
  box36653_9_gram448_run0_eq

def box36653_9_gram448 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_9_gram448_checked : box36653_9_gram448.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram446_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram448_run (by decide +kernel)

def box36653_9_gram446 : Tree 11 := .split 6 0x53a85410a384531043803180 5 8 (-72774703502951) box36653_9_gram447 box36653_9_gram448
private theorem box36653_9_gram446_checked : box36653_9_gram446.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram445_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram446_run box36653_9_gram446_left_eq box36653_9_gram446_right_eq box36653_9_gram447_checked box36653_9_gram448_checked

private def box36653_9_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram445_right.bind (run row36653Orientation.signs 8 0x5032325053a832a8a3545431536053a8a34243805410531042104286a285408365826082318081308210))).map Grid.toRows)
private def box36653_9_gram449_run0 : Option (Grid 11) := box36653_9_gram449_run0Rows.map Grid.ofRows
private theorem box36653_9_gram449_run0_eq : (box36653_9_gram445_right.bind (run row36653Orientation.signs 8 0x5032325053a832a8a3545431536053a8a34243805410531042104286a285408365826082318081308210)) = box36653_9_gram449_run0 := by decide +kernel

private def box36653_9_gram449_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram449_run0.bind (run row36653Orientation.signs 8 0x5032325053a832a8a3545431536053a8a3424380541053104210))).map Grid.toRows)
private def box36653_9_gram449_run8 : Option (Grid 11) := box36653_9_gram449_run8Rows.map Grid.ofRows
private theorem box36653_9_gram449_run8_eq : (box36653_9_gram449_run0.bind (run row36653Orientation.signs 8 0x5032325053a832a8a3545431536053a8a3424380541053104210)) = box36653_9_gram449_run8 := by decide +kernel

private def box36653_9_gram449_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram449_run8.bind (run row36653Orientation.signs 5 0x5032325053a832a8a354))).map Grid.toRows)
private def box36653_9_gram449_run16 : Option (Grid 11) := box36653_9_gram449_run16Rows.map Grid.ofRows
private theorem box36653_9_gram449_run16_eq : (box36653_9_gram449_run8.bind (run row36653Orientation.signs 5 0x5032325053a832a8a354)) = box36653_9_gram449_run16 := by decide +kernel

private theorem box36653_9_gram449_run : box36653_9_gram445_right.bind (run row36653Orientation.signs 21 0x5032325053a832a8a3545431536053a8a34243805410531042104286a285408365826082318081308210) = box36653_9_gram449_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x5032325053a832a8a3545431536053a8a34243805410531042104286a285408365826082318081308210 box36653_9_gram449_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x5032325053a832a8a3545431536053a8a3424380541053104210 box36653_9_gram449_run8_eq (box36653_9_gram449_run16_eq))

def box36653_9_gram449 : Tree 11 := .close 21 0x5032325053a832a8a3545431536053a8a34243805410531042104286a285408365826082318081308210
private theorem box36653_9_gram449_checked : box36653_9_gram449.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram445_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram449_run (by decide +kernel)

def box36653_9_gram445 : Tree 11 := .split 3 0x815282102150 0 8 (173368048372834) box36653_9_gram446 box36653_9_gram449
private theorem box36653_9_gram445_checked : box36653_9_gram445.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram444_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram445_run box36653_9_gram445_left_eq box36653_9_gram445_right_eq box36653_9_gram446_checked box36653_9_gram449_checked

private def box36653_9_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram444_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_9_gram450_run0 : Option (Grid 11) := box36653_9_gram450_run0Rows.map Grid.ofRows
private theorem box36653_9_gram450_run0_eq : (box36653_9_gram444_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_9_gram450_run0 := by decide +kernel

private theorem box36653_9_gram450_run : box36653_9_gram444_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_9_gram450_run0 :=
  box36653_9_gram450_run0_eq

private def box36653_9_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram450_run0 0 0 0 8 (173368048372834) false).map Grid.toRows)
private def box36653_9_gram450_left : Option (Grid 11) := box36653_9_gram450_leftRows.map Grid.ofRows
private theorem box36653_9_gram450_left_eq : splitChild? row36653Orientation.signs box36653_9_gram450_run0 0 0 0 8 (173368048372834) false = box36653_9_gram450_left := by decide +kernel

private def box36653_9_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram450_run0 0 0 0 8 (173368048372834) true).map Grid.toRows)
private def box36653_9_gram450_right : Option (Grid 11) := box36653_9_gram450_rightRows.map Grid.ofRows
private theorem box36653_9_gram450_right_eq : splitChild? row36653Orientation.signs box36653_9_gram450_run0 0 0 0 8 (173368048372834) true = box36653_9_gram450_right := by decide +kernel

private def box36653_9_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram450_left.bind (run row36653Orientation.signs 8 0xa6506520a6106510a685a154a054a0835463654361436052643154315360436031606150653065206120a3544063605253606530652053a8a35460525360652065436052536053a8a3546543605253a8a3546543438053405320541053a8a38440834380))).map Grid.toRows)
private def box36653_9_gram451_run0 : Option (Grid 11) := box36653_9_gram451_run0Rows.map Grid.ofRows
private theorem box36653_9_gram451_run0_eq : (box36653_9_gram450_left.bind (run row36653Orientation.signs 8 0xa6506520a6106510a685a154a054a0835463654361436052643154315360436031606150653065206120a3544063605253606530652053a8a35460525360652065436052536053a8a3546543605253a8a3546543438053405320541053a8a38440834380)) = box36653_9_gram451_run0 := by decide +kernel

private def box36653_9_gram451_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram451_run0.bind (run row36653Orientation.signs 8 0xa6506520a6106510a685a154a054a0835463654361436052643154315360436031606150653065206120a3544063605253606530652053a8a35460525360652065436052536053a8a3546543605253a8a3546543))).map Grid.toRows)
private def box36653_9_gram451_run8 : Option (Grid 11) := box36653_9_gram451_run8Rows.map Grid.ofRows
private theorem box36653_9_gram451_run8_eq : (box36653_9_gram451_run0.bind (run row36653Orientation.signs 8 0xa6506520a6106510a685a154a054a0835463654361436052643154315360436031606150653065206120a3544063605253606530652053a8a35460525360652065436052536053a8a3546543605253a8a3546543)) = box36653_9_gram451_run8 := by decide +kernel

private def box36653_9_gram451_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram451_run8.bind (run row36653Orientation.signs 8 0xa6506520a6106510a685a154a054a0835463654361436052643154315360436031606150653065206120a3544063605253606530652053a8a35460525360652065436052))).map Grid.toRows)
private def box36653_9_gram451_run16 : Option (Grid 11) := box36653_9_gram451_run16Rows.map Grid.ofRows
private theorem box36653_9_gram451_run16_eq : (box36653_9_gram451_run8.bind (run row36653Orientation.signs 8 0xa6506520a6106510a685a154a054a0835463654361436052643154315360436031606150653065206120a3544063605253606530652053a8a35460525360652065436052)) = box36653_9_gram451_run16 := by decide +kernel

private def box36653_9_gram451_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram451_run16.bind (run row36653Orientation.signs 8 0xa6506520a6106510a685a154a054a0835463654361436052643154315360436031606150653065206120a3544063605253606530))).map Grid.toRows)
private def box36653_9_gram451_run24 : Option (Grid 11) := box36653_9_gram451_run24Rows.map Grid.ofRows
private theorem box36653_9_gram451_run24_eq : (box36653_9_gram451_run16.bind (run row36653Orientation.signs 8 0xa6506520a6106510a685a154a054a0835463654361436052643154315360436031606150653065206120a3544063605253606530)) = box36653_9_gram451_run24 := by decide +kernel

private def box36653_9_gram451_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram451_run24.bind (run row36653Orientation.signs 8 0xa6506520a6106510a685a154a054a0835463654361436052643154315360436031606150))).map Grid.toRows)
private def box36653_9_gram451_run32 : Option (Grid 11) := box36653_9_gram451_run32Rows.map Grid.ofRows
private theorem box36653_9_gram451_run32_eq : (box36653_9_gram451_run24.bind (run row36653Orientation.signs 8 0xa6506520a6106510a685a154a054a0835463654361436052643154315360436031606150)) = box36653_9_gram451_run32 := by decide +kernel

private def box36653_9_gram451_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram451_run32.bind (run row36653Orientation.signs 8 0xa6506520a6106510a685a154a054a08354636543))).map Grid.toRows)
private def box36653_9_gram451_run40 : Option (Grid 11) := box36653_9_gram451_run40Rows.map Grid.ofRows
private theorem box36653_9_gram451_run40_eq : (box36653_9_gram451_run32.bind (run row36653Orientation.signs 8 0xa6506520a6106510a685a154a054a08354636543)) = box36653_9_gram451_run40 := by decide +kernel

private def box36653_9_gram451_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram451_run40.bind (run row36653Orientation.signs 2 0xa6506520))).map Grid.toRows)
private def box36653_9_gram451_run48 : Option (Grid 11) := box36653_9_gram451_run48Rows.map Grid.ofRows
private theorem box36653_9_gram451_run48_eq : (box36653_9_gram451_run40.bind (run row36653Orientation.signs 2 0xa6506520)) = box36653_9_gram451_run48 := by decide +kernel

private theorem box36653_9_gram451_run : box36653_9_gram450_left.bind (run row36653Orientation.signs 50 0xa6506520a6106510a685a154a054a0835463654361436052643154315360436031606150653065206120a3544063605253606530652053a8a35460525360652065436052536053a8a3546543605253a8a3546543438053405320541053a8a38440834380) = box36653_9_gram451_run48 :=
  run_from_eq row36653Orientation.signs 8 42 0xa6506520a6106510a685a154a054a0835463654361436052643154315360436031606150653065206120a3544063605253606530652053a8a35460525360652065436052536053a8a3546543605253a8a3546543438053405320541053a8a38440834380 box36653_9_gram451_run0_eq (run_from_eq row36653Orientation.signs 8 34 0xa6506520a6106510a685a154a054a0835463654361436052643154315360436031606150653065206120a3544063605253606530652053a8a35460525360652065436052536053a8a3546543605253a8a3546543 box36653_9_gram451_run8_eq (run_from_eq row36653Orientation.signs 8 26 0xa6506520a6106510a685a154a054a0835463654361436052643154315360436031606150653065206120a3544063605253606530652053a8a35460525360652065436052 box36653_9_gram451_run16_eq (run_from_eq row36653Orientation.signs 8 18 0xa6506520a6106510a685a154a054a0835463654361436052643154315360436031606150653065206120a3544063605253606530 box36653_9_gram451_run24_eq (run_from_eq row36653Orientation.signs 8 10 0xa6506520a6106510a685a154a054a0835463654361436052643154315360436031606150 box36653_9_gram451_run32_eq (run_from_eq row36653Orientation.signs 8 2 0xa6506520a6106510a685a154a054a08354636543 box36653_9_gram451_run40_eq (box36653_9_gram451_run48_eq))))))

def box36653_9_gram451 : Tree 11 := .close 50 0xa6506520a6106510a685a154a054a0835463654361436052643154315360436031606150653065206120a3544063605253606530652053a8a35460525360652065436052536053a8a3546543605253a8a3546543438053405320541053a8a38440834380
private theorem box36653_9_gram451_checked : box36653_9_gram451.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram450_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram451_run (by decide +kernel)

private def box36653_9_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram450_right.bind (run row36653Orientation.signs 8 0x6043635260526532436163416531326031603250612032a8438553a461436052543143803150653082305320312053a832a86184a354408343805360643065205320541053a8a285a384408360526580438081208210))).map Grid.toRows)
private def box36653_9_gram452_run0 : Option (Grid 11) := box36653_9_gram452_run0Rows.map Grid.ofRows
private theorem box36653_9_gram452_run0_eq : (box36653_9_gram450_right.bind (run row36653Orientation.signs 8 0x6043635260526532436163416531326031603250612032a8438553a461436052543143803150653082305320312053a832a86184a354408343805360643065205320541053a8a285a384408360526580438081208210)) = box36653_9_gram452_run0 := by decide +kernel

private def box36653_9_gram452_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram452_run0.bind (run row36653Orientation.signs 8 0x6043635260526532436163416531326031603250612032a8438553a461436052543143803150653082305320312053a832a86184a354408343805360643065205320541053a8))).map Grid.toRows)
private def box36653_9_gram452_run8 : Option (Grid 11) := box36653_9_gram452_run8Rows.map Grid.ofRows
private theorem box36653_9_gram452_run8_eq : (box36653_9_gram452_run0.bind (run row36653Orientation.signs 8 0x6043635260526532436163416531326031603250612032a8438553a461436052543143803150653082305320312053a832a86184a354408343805360643065205320541053a8)) = box36653_9_gram452_run8 := by decide +kernel

private def box36653_9_gram452_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram452_run8.bind (run row36653Orientation.signs 8 0x6043635260526532436163416531326031603250612032a8438553a461436052543143803150653082305320312053a832a86184a354))).map Grid.toRows)
private def box36653_9_gram452_run16 : Option (Grid 11) := box36653_9_gram452_run16Rows.map Grid.ofRows
private theorem box36653_9_gram452_run16_eq : (box36653_9_gram452_run8.bind (run row36653Orientation.signs 8 0x6043635260526532436163416531326031603250612032a8438553a461436052543143803150653082305320312053a832a86184a354)) = box36653_9_gram452_run16 := by decide +kernel

private def box36653_9_gram452_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram452_run16.bind (run row36653Orientation.signs 8 0x6043635260526532436163416531326031603250612032a8438553a461436052543143803150))).map Grid.toRows)
private def box36653_9_gram452_run24 : Option (Grid 11) := box36653_9_gram452_run24Rows.map Grid.ofRows
private theorem box36653_9_gram452_run24_eq : (box36653_9_gram452_run16.bind (run row36653Orientation.signs 8 0x6043635260526532436163416531326031603250612032a8438553a461436052543143803150)) = box36653_9_gram452_run24 := by decide +kernel

private def box36653_9_gram452_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram452_run24.bind (run row36653Orientation.signs 8 0x60436352605265324361634165313260316032506120))).map Grid.toRows)
private def box36653_9_gram452_run32 : Option (Grid 11) := box36653_9_gram452_run32Rows.map Grid.ofRows
private theorem box36653_9_gram452_run32_eq : (box36653_9_gram452_run24.bind (run row36653Orientation.signs 8 0x60436352605265324361634165313260316032506120)) = box36653_9_gram452_run32 := by decide +kernel

private def box36653_9_gram452_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram452_run32.bind (run row36653Orientation.signs 3 0x604363526052))).map Grid.toRows)
private def box36653_9_gram452_run40 : Option (Grid 11) := box36653_9_gram452_run40Rows.map Grid.ofRows
private theorem box36653_9_gram452_run40_eq : (box36653_9_gram452_run32.bind (run row36653Orientation.signs 3 0x604363526052)) = box36653_9_gram452_run40 := by decide +kernel

private theorem box36653_9_gram452_run : box36653_9_gram450_right.bind (run row36653Orientation.signs 43 0x6043635260526532436163416531326031603250612032a8438553a461436052543143803150653082305320312053a832a86184a354408343805360643065205320541053a8a285a384408360526580438081208210) = box36653_9_gram452_run40 :=
  run_from_eq row36653Orientation.signs 8 35 0x6043635260526532436163416531326031603250612032a8438553a461436052543143803150653082305320312053a832a86184a354408343805360643065205320541053a8a285a384408360526580438081208210 box36653_9_gram452_run0_eq (run_from_eq row36653Orientation.signs 8 27 0x6043635260526532436163416531326031603250612032a8438553a461436052543143803150653082305320312053a832a86184a354408343805360643065205320541053a8 box36653_9_gram452_run8_eq (run_from_eq row36653Orientation.signs 8 19 0x6043635260526532436163416531326031603250612032a8438553a461436052543143803150653082305320312053a832a86184a354 box36653_9_gram452_run16_eq (run_from_eq row36653Orientation.signs 8 11 0x6043635260526532436163416531326031603250612032a8438553a461436052543143803150 box36653_9_gram452_run24_eq (run_from_eq row36653Orientation.signs 8 3 0x60436352605265324361634165313260316032506120 box36653_9_gram452_run32_eq (box36653_9_gram452_run40_eq)))))

def box36653_9_gram452 : Tree 11 := .close 43 0x6043635260526532436163416531326031603250612032a8438553a461436052543143803150653082305320312053a832a86184a354408343805360643065205320541053a8a285a384408360526580438081208210
private theorem box36653_9_gram452_checked : box36653_9_gram452.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram450_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram452_run (by decide +kernel)

def box36653_9_gram450 : Tree 11 := .split 2 0x40512150 0 8 (173368048372834) box36653_9_gram451 box36653_9_gram452
private theorem box36653_9_gram450_checked : box36653_9_gram450.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram444_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram450_run box36653_9_gram450_left_eq box36653_9_gram450_right_eq box36653_9_gram451_checked box36653_9_gram452_checked

def box36653_9_gram444 : Tree 11 := .split 0 0x0 0 5 (123071375937892) box36653_9_gram445 box36653_9_gram450
private theorem box36653_9_gram444_checked : box36653_9_gram444.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram443_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram444_run box36653_9_gram444_left_eq box36653_9_gram444_right_eq box36653_9_gram445_checked box36653_9_gram450_checked

private def box36653_9_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram443_right.bind (run row36653Orientation.signs 2 0x53a8a285))).map Grid.toRows)
private def box36653_9_gram453_run0 : Option (Grid 11) := box36653_9_gram453_run0Rows.map Grid.ofRows
private theorem box36653_9_gram453_run0_eq : (box36653_9_gram443_right.bind (run row36653Orientation.signs 2 0x53a8a285)) = box36653_9_gram453_run0 := by decide +kernel

private theorem box36653_9_gram453_run : box36653_9_gram443_right.bind (run row36653Orientation.signs 2 0x53a8a285) = box36653_9_gram453_run0 :=
  box36653_9_gram453_run0_eq

private def box36653_9_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram453_run0 0 0 0 5 (123071375937892) false).map Grid.toRows)
private def box36653_9_gram453_left : Option (Grid 11) := box36653_9_gram453_leftRows.map Grid.ofRows
private theorem box36653_9_gram453_left_eq : splitChild? row36653Orientation.signs box36653_9_gram453_run0 0 0 0 5 (123071375937892) false = box36653_9_gram453_left := by decide +kernel

private def box36653_9_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram453_run0 0 0 0 5 (123071375937892) true).map Grid.toRows)
private def box36653_9_gram453_right : Option (Grid 11) := box36653_9_gram453_rightRows.map Grid.ofRows
private theorem box36653_9_gram453_right_eq : splitChild? row36653Orientation.signs box36653_9_gram453_run0 0 0 0 5 (123071375937892) true = box36653_9_gram453_right := by decide +kernel

private def box36653_9_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram453_left.bind (run row36653Orientation.signs 6 0x531031808152a05282502150))).map Grid.toRows)
private def box36653_9_gram454_run0 : Option (Grid 11) := box36653_9_gram454_run0Rows.map Grid.ofRows
private theorem box36653_9_gram454_run0_eq : (box36653_9_gram453_left.bind (run row36653Orientation.signs 6 0x531031808152a05282502150)) = box36653_9_gram454_run0 := by decide +kernel

private theorem box36653_9_gram454_run : box36653_9_gram453_left.bind (run row36653Orientation.signs 6 0x531031808152a05282502150) = box36653_9_gram454_run0 :=
  box36653_9_gram454_run0_eq

private def box36653_9_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram454_run0 0 0 0 8 (173368048372834) false).map Grid.toRows)
private def box36653_9_gram454_left : Option (Grid 11) := box36653_9_gram454_leftRows.map Grid.ofRows
private theorem box36653_9_gram454_left_eq : splitChild? row36653Orientation.signs box36653_9_gram454_run0 0 0 0 8 (173368048372834) false = box36653_9_gram454_left := by decide +kernel

private def box36653_9_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram454_run0 0 0 0 8 (173368048372834) true).map Grid.toRows)
private def box36653_9_gram454_right : Option (Grid 11) := box36653_9_gram454_rightRows.map Grid.ofRows
private theorem box36653_9_gram454_right_eq : splitChild? row36653Orientation.signs box36653_9_gram454_run0 0 0 0 8 (173368048372834) true = box36653_9_gram454_right := by decide +kernel

private def box36653_9_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram454_left.bind (run row36653Orientation.signs 8 0x853053a4a3544380a3405410a385a08340834051548053804380))).map Grid.toRows)
private def box36653_9_gram455_run0 : Option (Grid 11) := box36653_9_gram455_run0Rows.map Grid.ofRows
private theorem box36653_9_gram455_run0_eq : (box36653_9_gram454_left.bind (run row36653Orientation.signs 8 0x853053a4a3544380a3405410a385a08340834051548053804380)) = box36653_9_gram455_run0 := by decide +kernel

private def box36653_9_gram455_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram455_run0.bind (run row36653Orientation.signs 5 0x853053a4a3544380a340))).map Grid.toRows)
private def box36653_9_gram455_run8 : Option (Grid 11) := box36653_9_gram455_run8Rows.map Grid.ofRows
private theorem box36653_9_gram455_run8_eq : (box36653_9_gram455_run0.bind (run row36653Orientation.signs 5 0x853053a4a3544380a340)) = box36653_9_gram455_run8 := by decide +kernel

private theorem box36653_9_gram455_run : box36653_9_gram454_left.bind (run row36653Orientation.signs 13 0x853053a4a3544380a3405410a385a08340834051548053804380) = box36653_9_gram455_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x853053a4a3544380a3405410a385a08340834051548053804380 box36653_9_gram455_run0_eq (box36653_9_gram455_run8_eq)

def box36653_9_gram455 : Tree 11 := .close 13 0x853053a4a3544380a3405410a385a08340834051548053804380
private theorem box36653_9_gram455_checked : box36653_9_gram455.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram454_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram455_run (by decide +kernel)

private def box36653_9_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram454_right.bind (run row36653Orientation.signs 8 0x8350853053a4a3545410a384408343855410408353804380))).map Grid.toRows)
private def box36653_9_gram456_run0 : Option (Grid 11) := box36653_9_gram456_run0Rows.map Grid.ofRows
private theorem box36653_9_gram456_run0_eq : (box36653_9_gram454_right.bind (run row36653Orientation.signs 8 0x8350853053a4a3545410a384408343855410408353804380)) = box36653_9_gram456_run0 := by decide +kernel

private def box36653_9_gram456_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram456_run0.bind (run row36653Orientation.signs 4 0x8350853053a4a354))).map Grid.toRows)
private def box36653_9_gram456_run8 : Option (Grid 11) := box36653_9_gram456_run8Rows.map Grid.ofRows
private theorem box36653_9_gram456_run8_eq : (box36653_9_gram456_run0.bind (run row36653Orientation.signs 4 0x8350853053a4a354)) = box36653_9_gram456_run8 := by decide +kernel

private theorem box36653_9_gram456_run : box36653_9_gram454_right.bind (run row36653Orientation.signs 12 0x8350853053a4a3545410a384408343855410408353804380) = box36653_9_gram456_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x8350853053a4a3545410a384408343855410408353804380 box36653_9_gram456_run0_eq (box36653_9_gram456_run8_eq)

def box36653_9_gram456 : Tree 11 := .close 12 0x8350853053a4a3545410a384408343855410408353804380
private theorem box36653_9_gram456_checked : box36653_9_gram456.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram454_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram456_run (by decide +kernel)

def box36653_9_gram454 : Tree 11 := .split 6 0x531031808152a05282502150 0 8 (173368048372834) box36653_9_gram455 box36653_9_gram456
private theorem box36653_9_gram454_checked : box36653_9_gram454.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram453_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram454_run box36653_9_gram454_left_eq box36653_9_gram454_right_eq box36653_9_gram455_checked box36653_9_gram456_checked

private def box36653_9_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram453_right.bind (run row36653Orientation.signs 8 0x5340541040838152438061208210405121505320))).map Grid.toRows)
private def box36653_9_gram457_run0 : Option (Grid 11) := box36653_9_gram457_run0Rows.map Grid.ofRows
private theorem box36653_9_gram457_run0_eq : (box36653_9_gram453_right.bind (run row36653Orientation.signs 8 0x5340541040838152438061208210405121505320)) = box36653_9_gram457_run0 := by decide +kernel

private def box36653_9_gram457_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram457_run0.bind (run row36653Orientation.signs 2 0x53405410))).map Grid.toRows)
private def box36653_9_gram457_run8 : Option (Grid 11) := box36653_9_gram457_run8Rows.map Grid.ofRows
private theorem box36653_9_gram457_run8_eq : (box36653_9_gram457_run0.bind (run row36653Orientation.signs 2 0x53405410)) = box36653_9_gram457_run8 := by decide +kernel

private theorem box36653_9_gram457_run : box36653_9_gram453_right.bind (run row36653Orientation.signs 10 0x5340541040838152438061208210405121505320) = box36653_9_gram457_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x5340541040838152438061208210405121505320 box36653_9_gram457_run0_eq (box36653_9_gram457_run8_eq)

private def box36653_9_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram457_run8 0 0 0 8 (173368048372834) false).map Grid.toRows)
private def box36653_9_gram457_left : Option (Grid 11) := box36653_9_gram457_leftRows.map Grid.ofRows
private theorem box36653_9_gram457_left_eq : splitChild? row36653Orientation.signs box36653_9_gram457_run8 0 0 0 8 (173368048372834) false = box36653_9_gram457_left := by decide +kernel

private def box36653_9_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram457_run8 0 0 0 8 (173368048372834) true).map Grid.toRows)
private def box36653_9_gram457_right : Option (Grid 11) := box36653_9_gram457_rightRows.map Grid.ofRows
private theorem box36653_9_gram457_right_eq : splitChild? row36653Orientation.signs box36653_9_gram457_run8 0 0 0 8 (173368048372834) true = box36653_9_gram457_right := by decide +kernel

private def box36653_9_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram457_left.bind (run row36653Orientation.signs 8 0x6043605240515480652065104085406360526510614360526510438561436431541043856184648340835380438031808150))).map Grid.toRows)
private def box36653_9_gram458_run0 : Option (Grid 11) := box36653_9_gram458_run0Rows.map Grid.ofRows
private theorem box36653_9_gram458_run0_eq : (box36653_9_gram457_left.bind (run row36653Orientation.signs 8 0x6043605240515480652065104085406360526510614360526510438561436431541043856184648340835380438031808150)) = box36653_9_gram458_run0 := by decide +kernel

private def box36653_9_gram458_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram458_run0.bind (run row36653Orientation.signs 8 0x60436052405154806520651040854063605265106143605265104385614364315410))).map Grid.toRows)
private def box36653_9_gram458_run8 : Option (Grid 11) := box36653_9_gram458_run8Rows.map Grid.ofRows
private theorem box36653_9_gram458_run8_eq : (box36653_9_gram458_run0.bind (run row36653Orientation.signs 8 0x60436052405154806520651040854063605265106143605265104385614364315410)) = box36653_9_gram458_run8 := by decide +kernel

private def box36653_9_gram458_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram458_run8.bind (run row36653Orientation.signs 8 0x604360524051548065206510408540636052))).map Grid.toRows)
private def box36653_9_gram458_run16 : Option (Grid 11) := box36653_9_gram458_run16Rows.map Grid.ofRows
private theorem box36653_9_gram458_run16_eq : (box36653_9_gram458_run8.bind (run row36653Orientation.signs 8 0x604360524051548065206510408540636052)) = box36653_9_gram458_run16 := by decide +kernel

private def box36653_9_gram458_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram458_run16.bind (run row36653Orientation.signs 1 0x6043))).map Grid.toRows)
private def box36653_9_gram458_run24 : Option (Grid 11) := box36653_9_gram458_run24Rows.map Grid.ofRows
private theorem box36653_9_gram458_run24_eq : (box36653_9_gram458_run16.bind (run row36653Orientation.signs 1 0x6043)) = box36653_9_gram458_run24 := by decide +kernel

private theorem box36653_9_gram458_run : box36653_9_gram457_left.bind (run row36653Orientation.signs 25 0x6043605240515480652065104085406360526510614360526510438561436431541043856184648340835380438031808150) = box36653_9_gram458_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x6043605240515480652065104085406360526510614360526510438561436431541043856184648340835380438031808150 box36653_9_gram458_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x60436052405154806520651040854063605265106143605265104385614364315410 box36653_9_gram458_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x604360524051548065206510408540636052 box36653_9_gram458_run16_eq (box36653_9_gram458_run24_eq)))

def box36653_9_gram458 : Tree 11 := .close 25 0x6043605240515480652065104085406360526510614360526510438561436431541043856184648340835380438031808150
private theorem box36653_9_gram458_checked : box36653_9_gram458.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram457_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram458_run (by decide +kernel)

private def box36653_9_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram457_right.bind (run row36653Orientation.signs 8 0x60545463654350626052653164315431536031606520438553a4a3544063614360525360541043856584408364314380318053606120541061846483608340836582815243808210))).map Grid.toRows)
private def box36653_9_gram459_run0 : Option (Grid 11) := box36653_9_gram459_run0Rows.map Grid.ofRows
private theorem box36653_9_gram459_run0_eq : (box36653_9_gram457_right.bind (run row36653Orientation.signs 8 0x60545463654350626052653164315431536031606520438553a4a3544063614360525360541043856584408364314380318053606120541061846483608340836582815243808210)) = box36653_9_gram459_run0 := by decide +kernel

private def box36653_9_gram459_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram459_run0.bind (run row36653Orientation.signs 8 0x60545463654350626052653164315431536031606520438553a4a35440636143605253605410438565844083643143803180536061205410))).map Grid.toRows)
private def box36653_9_gram459_run8 : Option (Grid 11) := box36653_9_gram459_run8Rows.map Grid.ofRows
private theorem box36653_9_gram459_run8_eq : (box36653_9_gram459_run0.bind (run row36653Orientation.signs 8 0x60545463654350626052653164315431536031606520438553a4a35440636143605253605410438565844083643143803180536061205410)) = box36653_9_gram459_run8 := by decide +kernel

private def box36653_9_gram459_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram459_run8.bind (run row36653Orientation.signs 8 0x60545463654350626052653164315431536031606520438553a4a354406361436052536054104385))).map Grid.toRows)
private def box36653_9_gram459_run16 : Option (Grid 11) := box36653_9_gram459_run16Rows.map Grid.ofRows
private theorem box36653_9_gram459_run16_eq : (box36653_9_gram459_run8.bind (run row36653Orientation.signs 8 0x60545463654350626052653164315431536031606520438553a4a354406361436052536054104385)) = box36653_9_gram459_run16 := by decide +kernel

private def box36653_9_gram459_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram459_run16.bind (run row36653Orientation.signs 8 0x605454636543506260526531643154315360316065204385))).map Grid.toRows)
private def box36653_9_gram459_run24 : Option (Grid 11) := box36653_9_gram459_run24Rows.map Grid.ofRows
private theorem box36653_9_gram459_run24_eq : (box36653_9_gram459_run16.bind (run row36653Orientation.signs 8 0x605454636543506260526531643154315360316065204385)) = box36653_9_gram459_run24 := by decide +kernel

private def box36653_9_gram459_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram459_run24.bind (run row36653Orientation.signs 4 0x6054546365435062))).map Grid.toRows)
private def box36653_9_gram459_run32 : Option (Grid 11) := box36653_9_gram459_run32Rows.map Grid.ofRows
private theorem box36653_9_gram459_run32_eq : (box36653_9_gram459_run24.bind (run row36653Orientation.signs 4 0x6054546365435062)) = box36653_9_gram459_run32 := by decide +kernel

private theorem box36653_9_gram459_run : box36653_9_gram457_right.bind (run row36653Orientation.signs 36 0x60545463654350626052653164315431536031606520438553a4a3544063614360525360541043856584408364314380318053606120541061846483608340836582815243808210) = box36653_9_gram459_run32 :=
  run_from_eq row36653Orientation.signs 8 28 0x60545463654350626052653164315431536031606520438553a4a3544063614360525360541043856584408364314380318053606120541061846483608340836582815243808210 box36653_9_gram459_run0_eq (run_from_eq row36653Orientation.signs 8 20 0x60545463654350626052653164315431536031606520438553a4a35440636143605253605410438565844083643143803180536061205410 box36653_9_gram459_run8_eq (run_from_eq row36653Orientation.signs 8 12 0x60545463654350626052653164315431536031606520438553a4a354406361436052536054104385 box36653_9_gram459_run16_eq (run_from_eq row36653Orientation.signs 8 4 0x605454636543506260526531643154315360316065204385 box36653_9_gram459_run24_eq (box36653_9_gram459_run32_eq))))

def box36653_9_gram459 : Tree 11 := .close 36 0x60545463654350626052653164315431536031606520438553a4a3544063614360525360541043856584408364314380318053606120541061846483608340836582815243808210
private theorem box36653_9_gram459_checked : box36653_9_gram459.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram457_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram459_run (by decide +kernel)

def box36653_9_gram457 : Tree 11 := .split 10 0x5340541040838152438061208210405121505320 0 8 (173368048372834) box36653_9_gram458 box36653_9_gram459
private theorem box36653_9_gram457_checked : box36653_9_gram457.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram453_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram457_run box36653_9_gram457_left_eq box36653_9_gram457_right_eq box36653_9_gram458_checked box36653_9_gram459_checked

def box36653_9_gram453 : Tree 11 := .split 2 0x53a8a285 0 5 (123071375937892) box36653_9_gram454 box36653_9_gram457
private theorem box36653_9_gram453_checked : box36653_9_gram453.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram443_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram453_run box36653_9_gram453_left_eq box36653_9_gram453_right_eq box36653_9_gram454_checked box36653_9_gram457_checked

def box36653_9_gram443 : Tree 11 := .split 4 0x4083438060834083 5 8 (-47626367285480) box36653_9_gram444 box36653_9_gram453
private theorem box36653_9_gram443_checked : box36653_9_gram443.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram415_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram443_run box36653_9_gram443_left_eq box36653_9_gram443_right_eq box36653_9_gram444_checked box36653_9_gram453_checked

def box36653_9_gram415 : Tree 11 := .split 0 0x0 0 8 (148219712155363) box36653_9_gram416 box36653_9_gram443
theorem box36653_9_gram415_checked : box36653_9_gram415.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram414_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram415_run box36653_9_gram415_left_eq box36653_9_gram415_right_eq box36653_9_gram416_checked box36653_9_gram443_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
