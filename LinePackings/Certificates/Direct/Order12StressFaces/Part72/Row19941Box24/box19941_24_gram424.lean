module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.Bounds

/-! # Gram checks for row 19941 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_24_gram424_run : box19941_24_gram390_right.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram390_right :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram390_right

private def box19941_24_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram390_right 0 0 3 11 (-80196647494750) false).map Grid.toRows)
private def box19941_24_gram424_left : Option (Grid 12) := box19941_24_gram424_leftRows.map Grid.ofRows
private theorem box19941_24_gram424_left_eq : splitChild? row19941Orientation.signs box19941_24_gram390_right 0 0 3 11 (-80196647494750) false = box19941_24_gram424_left := by decide +kernel

private def box19941_24_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram390_right 0 0 3 11 (-80196647494750) true).map Grid.toRows)
private def box19941_24_gram424_right : Option (Grid 12) := box19941_24_gram424_rightRows.map Grid.ofRows
private theorem box19941_24_gram424_right_eq : splitChild? row19941Orientation.signs box19941_24_gram390_right 0 0 3 11 (-80196647494750) true = box19941_24_gram424_right := by decide +kernel

private def box19941_24_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram424_left.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_24_gram425_run0 : Option (Grid 12) := box19941_24_gram425_run0Rows.map Grid.ofRows
private theorem box19941_24_gram425_run0_eq : (box19941_24_gram424_left.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_24_gram425_run0 := by decide +kernel

private theorem box19941_24_gram425_run : box19941_24_gram424_left.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_24_gram425_run0 :=
  box19941_24_gram425_run0_eq

private def box19941_24_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram425_run0 0 0 4 11 (162951414352494) false).map Grid.toRows)
private def box19941_24_gram425_left : Option (Grid 12) := box19941_24_gram425_leftRows.map Grid.ofRows
private theorem box19941_24_gram425_left_eq : splitChild? row19941Orientation.signs box19941_24_gram425_run0 0 0 4 11 (162951414352494) false = box19941_24_gram425_left := by decide +kernel

private def box19941_24_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram425_run0 0 0 4 11 (162951414352494) true).map Grid.toRows)
private def box19941_24_gram425_right : Option (Grid 12) := box19941_24_gram425_rightRows.map Grid.ofRows
private theorem box19941_24_gram425_right_eq : splitChild? row19941Orientation.signs box19941_24_gram425_run0 0 0 4 11 (162951414352494) true = box19941_24_gram425_right := by decide +kernel

private theorem box19941_24_gram426_run : box19941_24_gram425_left.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram425_left :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram425_left

private def box19941_24_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram425_left 0 0 1 11 (149653185089663) false).map Grid.toRows)
private def box19941_24_gram426_left : Option (Grid 12) := box19941_24_gram426_leftRows.map Grid.ofRows
private theorem box19941_24_gram426_left_eq : splitChild? row19941Orientation.signs box19941_24_gram425_left 0 0 1 11 (149653185089663) false = box19941_24_gram426_left := by decide +kernel

private def box19941_24_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram425_left 0 0 1 11 (149653185089663) true).map Grid.toRows)
private def box19941_24_gram426_right : Option (Grid 12) := box19941_24_gram426_rightRows.map Grid.ofRows
private theorem box19941_24_gram426_right_eq : splitChild? row19941Orientation.signs box19941_24_gram425_left 0 0 1 11 (149653185089663) true = box19941_24_gram426_right := by decide +kernel

private def box19941_24_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram426_left.bind (run row19941Orientation.signs 12 0x8471879484b064a7b97474ba81b343b1b351b251b051b731))).map Grid.toRows)
private def box19941_24_gram427_run0 : Option (Grid 12) := box19941_24_gram427_run0Rows.map Grid.ofRows
private theorem box19941_24_gram427_run0_eq : (box19941_24_gram426_left.bind (run row19941Orientation.signs 12 0x8471879484b064a7b97474ba81b343b1b351b251b051b731)) = box19941_24_gram427_run0 := by decide +kernel

private theorem box19941_24_gram427_run : box19941_24_gram426_left.bind (run row19941Orientation.signs 12 0x8471879484b064a7b97474ba81b343b1b351b251b051b731) = box19941_24_gram427_run0 :=
  box19941_24_gram427_run0_eq

private def box19941_24_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram427_run0 0 0 3 11 (-106971753912709) false).map Grid.toRows)
private def box19941_24_gram427_left : Option (Grid 12) := box19941_24_gram427_leftRows.map Grid.ofRows
private theorem box19941_24_gram427_left_eq : splitChild? row19941Orientation.signs box19941_24_gram427_run0 0 0 3 11 (-106971753912709) false = box19941_24_gram427_left := by decide +kernel

private def box19941_24_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram427_run0 0 0 3 11 (-106971753912709) true).map Grid.toRows)
private def box19941_24_gram427_right : Option (Grid 12) := box19941_24_gram427_rightRows.map Grid.ofRows
private theorem box19941_24_gram427_right_eq : splitChild? row19941Orientation.signs box19941_24_gram427_run0 0 0 3 11 (-106971753912709) true = box19941_24_gram427_right := by decide +kernel

private def box19941_24_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram427_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_24_gram428_run0 : Option (Grid 12) := box19941_24_gram428_run0Rows.map Grid.ofRows
private theorem box19941_24_gram428_run0_eq : (box19941_24_gram427_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_24_gram428_run0 := by decide +kernel

private theorem box19941_24_gram428_run : box19941_24_gram427_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_24_gram428_run0 :=
  box19941_24_gram428_run0_eq

def box19941_24_gram428 : Tree 12 := .close 1 0xb031
private theorem box19941_24_gram428_checked : box19941_24_gram428.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram427_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram428_run (by decide +kernel)

private def box19941_24_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram427_right.bind (run row19941Orientation.signs 32 0x21732153719253627291923197407240723021303210429621967094618491749074906261526052653292b1869184916391648160819371976142314031502184b02130321021966184917480736152653292b1869184916391439164819731403184b0879461949174807361526532869184916391439187419041973184b0879461949174978380738471874184b0879491848073708186718471874184b093b881b3b253b031))).map Grid.toRows)
private def box19941_24_gram429_run0 : Option (Grid 12) := box19941_24_gram429_run0Rows.map Grid.ofRows
private theorem box19941_24_gram429_run0_eq : (box19941_24_gram427_right.bind (run row19941Orientation.signs 32 0x21732153719253627291923197407240723021303210429621967094618491749074906261526052653292b1869184916391648160819371976142314031502184b02130321021966184917480736152653292b1869184916391439164819731403184b0879461949174807361526532869184916391439187419041973184b0879461949174978380738471874184b0879491848073708186718471874184b093b881b3b253b031)) = box19941_24_gram429_run0 := by decide +kernel

private def box19941_24_gram429_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram429_run0.bind (run row19941Orientation.signs 32 0x21732153719253627291923197407240723021303210429621967094618491749074906261526052653292b1869184916391648160819371976142314031502184b02130321021966184917480736152653292b1869184916391439164819731403184b087946194))).map Grid.toRows)
private def box19941_24_gram429_run32 : Option (Grid 12) := box19941_24_gram429_run32Rows.map Grid.ofRows
private theorem box19941_24_gram429_run32_eq : (box19941_24_gram429_run0.bind (run row19941Orientation.signs 32 0x21732153719253627291923197407240723021303210429621967094618491749074906261526052653292b1869184916391648160819371976142314031502184b02130321021966184917480736152653292b1869184916391439164819731403184b087946194)) = box19941_24_gram429_run32 := by decide +kernel

private def box19941_24_gram429_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram429_run32.bind (run row19941Orientation.signs 20 0x21732153719253627291923197407240723021303210429621967094618491749074906261526052))).map Grid.toRows)
private def box19941_24_gram429_run64 : Option (Grid 12) := box19941_24_gram429_run64Rows.map Grid.ofRows
private theorem box19941_24_gram429_run64_eq : (box19941_24_gram429_run32.bind (run row19941Orientation.signs 20 0x21732153719253627291923197407240723021303210429621967094618491749074906261526052)) = box19941_24_gram429_run64 := by decide +kernel

private theorem box19941_24_gram429_run : box19941_24_gram427_right.bind (run row19941Orientation.signs 84 0x21732153719253627291923197407240723021303210429621967094618491749074906261526052653292b1869184916391648160819371976142314031502184b02130321021966184917480736152653292b1869184916391439164819731403184b0879461949174807361526532869184916391439187419041973184b0879461949174978380738471874184b0879491848073708186718471874184b093b881b3b253b031) = box19941_24_gram429_run64 :=
  run_from_eq row19941Orientation.signs 32 52 0x21732153719253627291923197407240723021303210429621967094618491749074906261526052653292b1869184916391648160819371976142314031502184b02130321021966184917480736152653292b1869184916391439164819731403184b0879461949174807361526532869184916391439187419041973184b0879461949174978380738471874184b0879491848073708186718471874184b093b881b3b253b031 box19941_24_gram429_run0_eq (run_from_eq row19941Orientation.signs 32 20 0x21732153719253627291923197407240723021303210429621967094618491749074906261526052653292b1869184916391648160819371976142314031502184b02130321021966184917480736152653292b1869184916391439164819731403184b087946194 box19941_24_gram429_run32_eq (box19941_24_gram429_run64_eq))

def box19941_24_gram429 : Tree 12 := .close 84 0x21732153719253627291923197407240723021303210429621967094618491749074906261526052653292b1869184916391648160819371976142314031502184b02130321021966184917480736152653292b1869184916391439164819731403184b0879461949174807361526532869184916391439187419041973184b0879461949174978380738471874184b0879491848073708186718471874184b093b881b3b253b031
private theorem box19941_24_gram429_checked : box19941_24_gram429.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram427_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram429_run (by decide +kernel)

def box19941_24_gram427 : Tree 12 := .split 12 0x8471879484b064a7b97474ba81b343b1b351b251b051b731 3 11 (-106971753912709) box19941_24_gram428 box19941_24_gram429
private theorem box19941_24_gram427_checked : box19941_24_gram427.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram426_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram427_run box19941_24_gram427_left_eq box19941_24_gram427_right_eq box19941_24_gram428_checked box19941_24_gram429_checked

private def box19941_24_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram426_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_24_gram430_run0 : Option (Grid 12) := box19941_24_gram430_run0Rows.map Grid.ofRows
private theorem box19941_24_gram430_run0_eq : (box19941_24_gram426_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_24_gram430_run0 := by decide +kernel

private theorem box19941_24_gram430_run : box19941_24_gram426_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_24_gram430_run0 :=
  box19941_24_gram430_run0_eq

def box19941_24_gram430 : Tree 12 := .close 1 0xb031
private theorem box19941_24_gram430_checked : box19941_24_gram430.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram426_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram430_run (by decide +kernel)

def box19941_24_gram426 : Tree 12 := .split 0 0x0 1 11 (149653185089663) box19941_24_gram427 box19941_24_gram430
private theorem box19941_24_gram426_checked : box19941_24_gram426.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram425_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram426_run box19941_24_gram426_left_eq box19941_24_gram426_right_eq box19941_24_gram427_checked box19941_24_gram430_checked

private def box19941_24_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram425_right.bind (run row19941Orientation.signs 4 0x74ba74b9b794b974))).map Grid.toRows)
private def box19941_24_gram431_run0 : Option (Grid 12) := box19941_24_gram431_run0Rows.map Grid.ofRows
private theorem box19941_24_gram431_run0_eq : (box19941_24_gram425_right.bind (run row19941Orientation.signs 4 0x74ba74b9b794b974)) = box19941_24_gram431_run0 := by decide +kernel

private theorem box19941_24_gram431_run : box19941_24_gram425_right.bind (run row19941Orientation.signs 4 0x74ba74b9b794b974) = box19941_24_gram431_run0 :=
  box19941_24_gram431_run0_eq

def box19941_24_gram431 : Tree 12 := .close 4 0x74ba74b9b794b974
private theorem box19941_24_gram431_checked : box19941_24_gram431.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram425_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram431_run (by decide +kernel)

def box19941_24_gram425 : Tree 12 := .split 2 0x74bab731 4 11 (162951414352494) box19941_24_gram426 box19941_24_gram431
private theorem box19941_24_gram425_checked : box19941_24_gram425.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram424_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram425_run box19941_24_gram425_left_eq box19941_24_gram425_right_eq box19941_24_gram426_checked box19941_24_gram431_checked

private def box19941_24_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram424_right.bind (run row19941Orientation.signs 2 0xb083b253))).map Grid.toRows)
private def box19941_24_gram432_run0 : Option (Grid 12) := box19941_24_gram432_run0Rows.map Grid.ofRows
private theorem box19941_24_gram432_run0_eq : (box19941_24_gram424_right.bind (run row19941Orientation.signs 2 0xb083b253)) = box19941_24_gram432_run0 := by decide +kernel

private theorem box19941_24_gram432_run : box19941_24_gram424_right.bind (run row19941Orientation.signs 2 0xb083b253) = box19941_24_gram432_run0 :=
  box19941_24_gram432_run0_eq

private def box19941_24_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram432_run0 0 0 1 11 (162951414352494) false).map Grid.toRows)
private def box19941_24_gram432_left : Option (Grid 12) := box19941_24_gram432_leftRows.map Grid.ofRows
private theorem box19941_24_gram432_left_eq : splitChild? row19941Orientation.signs box19941_24_gram432_run0 0 0 1 11 (162951414352494) false = box19941_24_gram432_left := by decide +kernel

private def box19941_24_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram432_run0 0 0 1 11 (162951414352494) true).map Grid.toRows)
private def box19941_24_gram432_right : Option (Grid 12) := box19941_24_gram432_rightRows.map Grid.ofRows
private theorem box19941_24_gram432_right_eq : splitChild? row19941Orientation.signs box19941_24_gram432_run0 0 0 1 11 (162951414352494) true = box19941_24_gram432_right := by decide +kernel

private def box19941_24_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram432_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_24_gram433_run0 : Option (Grid 12) := box19941_24_gram433_run0Rows.map Grid.ofRows
private theorem box19941_24_gram433_run0_eq : (box19941_24_gram432_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_24_gram433_run0 := by decide +kernel

private theorem box19941_24_gram433_run : box19941_24_gram432_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_24_gram433_run0 :=
  box19941_24_gram433_run0_eq

private def box19941_24_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram433_run0 0 0 4 11 (162951414352494) false).map Grid.toRows)
private def box19941_24_gram433_left : Option (Grid 12) := box19941_24_gram433_leftRows.map Grid.ofRows
private theorem box19941_24_gram433_left_eq : splitChild? row19941Orientation.signs box19941_24_gram433_run0 0 0 4 11 (162951414352494) false = box19941_24_gram433_left := by decide +kernel

private def box19941_24_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram433_run0 0 0 4 11 (162951414352494) true).map Grid.toRows)
private def box19941_24_gram433_right : Option (Grid 12) := box19941_24_gram433_rightRows.map Grid.ofRows
private theorem box19941_24_gram433_right_eq : splitChild? row19941Orientation.signs box19941_24_gram433_run0 0 0 4 11 (162951414352494) true = box19941_24_gram433_right := by decide +kernel

private theorem box19941_24_gram434_run : box19941_24_gram433_left.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram433_left :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram433_left

private def box19941_24_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram433_left 0 0 3 11 (-53392404489604) false).map Grid.toRows)
private def box19941_24_gram434_left : Option (Grid 12) := box19941_24_gram434_leftRows.map Grid.ofRows
private theorem box19941_24_gram434_left_eq : splitChild? row19941Orientation.signs box19941_24_gram433_left 0 0 3 11 (-53392404489604) false = box19941_24_gram434_left := by decide +kernel

private def box19941_24_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram433_left 0 0 3 11 (-53392404489604) true).map Grid.toRows)
private def box19941_24_gram434_right : Option (Grid 12) := box19941_24_gram434_rightRows.map Grid.ofRows
private theorem box19941_24_gram434_right_eq : splitChild? row19941Orientation.signs box19941_24_gram433_left 0 0 3 11 (-53392404489604) true = box19941_24_gram434_right := by decide +kernel

private def box19941_24_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram434_left.bind (run row19941Orientation.signs 5 0x708187b381b3b253b731))).map Grid.toRows)
private def box19941_24_gram435_run0 : Option (Grid 12) := box19941_24_gram435_run0Rows.map Grid.ofRows
private theorem box19941_24_gram435_run0_eq : (box19941_24_gram434_left.bind (run row19941Orientation.signs 5 0x708187b381b3b253b731)) = box19941_24_gram435_run0 := by decide +kernel

private theorem box19941_24_gram435_run : box19941_24_gram434_left.bind (run row19941Orientation.signs 5 0x708187b381b3b253b731) = box19941_24_gram435_run0 :=
  box19941_24_gram435_run0_eq

private def box19941_24_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram435_run0 0 0 1 11 (140224205541154) false).map Grid.toRows)
private def box19941_24_gram435_left : Option (Grid 12) := box19941_24_gram435_leftRows.map Grid.ofRows
private theorem box19941_24_gram435_left_eq : splitChild? row19941Orientation.signs box19941_24_gram435_run0 0 0 1 11 (140224205541154) false = box19941_24_gram435_left := by decide +kernel

private def box19941_24_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram435_run0 0 0 1 11 (140224205541154) true).map Grid.toRows)
private def box19941_24_gram435_right : Option (Grid 12) := box19941_24_gram435_rightRows.map Grid.ofRows
private theorem box19941_24_gram435_right_eq : splitChild? row19941Orientation.signs box19941_24_gram435_run0 0 0 1 11 (140224205541154) true = box19941_24_gram435_right := by decide +kernel

private def box19941_24_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram435_left.bind (run row19941Orientation.signs 32 0x63a5a365a394a974a5b3b3625362b632653263914391b29193712130321074ba21b993b8a3b7b6a7a6977194b974a974917492b39783917361526532b74174ba63b993b8b6a7b974a67487b3b74174bab74174baa5b1b730a1b4b051b731))).map Grid.toRows)
private def box19941_24_gram436_run0 : Option (Grid 12) := box19941_24_gram436_run0Rows.map Grid.ofRows
private theorem box19941_24_gram436_run0_eq : (box19941_24_gram435_left.bind (run row19941Orientation.signs 32 0x63a5a365a394a974a5b3b3625362b632653263914391b29193712130321074ba21b993b8a3b7b6a7a6977194b974a974917492b39783917361526532b74174ba63b993b8b6a7b974a67487b3b74174bab74174baa5b1b730a1b4b051b731)) = box19941_24_gram436_run0 := by decide +kernel

private def box19941_24_gram436_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram436_run0.bind (run row19941Orientation.signs 15 0x63a5a365a394a974a5b3b3625362b632653263914391b291937121303210))).map Grid.toRows)
private def box19941_24_gram436_run32 : Option (Grid 12) := box19941_24_gram436_run32Rows.map Grid.ofRows
private theorem box19941_24_gram436_run32_eq : (box19941_24_gram436_run0.bind (run row19941Orientation.signs 15 0x63a5a365a394a974a5b3b3625362b632653263914391b291937121303210)) = box19941_24_gram436_run32 := by decide +kernel

private theorem box19941_24_gram436_run : box19941_24_gram435_left.bind (run row19941Orientation.signs 47 0x63a5a365a394a974a5b3b3625362b632653263914391b29193712130321074ba21b993b8a3b7b6a7a6977194b974a974917492b39783917361526532b74174ba63b993b8b6a7b974a67487b3b74174bab74174baa5b1b730a1b4b051b731) = box19941_24_gram436_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0x63a5a365a394a974a5b3b3625362b632653263914391b29193712130321074ba21b993b8a3b7b6a7a6977194b974a974917492b39783917361526532b74174ba63b993b8b6a7b974a67487b3b74174bab74174baa5b1b730a1b4b051b731 box19941_24_gram436_run0_eq (box19941_24_gram436_run32_eq)

def box19941_24_gram436 : Tree 12 := .close 47 0x63a5a365a394a974a5b3b3625362b632653263914391b29193712130321074ba21b993b8a3b7b6a7a6977194b974a974917492b39783917361526532b74174ba63b993b8b6a7b974a67487b3b74174bab74174baa5b1b730a1b4b051b731
private theorem box19941_24_gram436_checked : box19941_24_gram436.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram435_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram436_run (by decide +kernel)

private def box19941_24_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram435_right.bind (run row19941Orientation.signs 32 0xa043a3b2a3624391321063b8a29621966184a9749174a9b3a6b386b3a2b392b36152b632653284916391b98164819371973193b8a3b7b6a76497b974a674917497836152653264816381b6718671b74174ba93b89184b9746183615265326381b741873184b074baa2b581b3a5b1b731))).map Grid.toRows)
private def box19941_24_gram437_run0 : Option (Grid 12) := box19941_24_gram437_run0Rows.map Grid.ofRows
private theorem box19941_24_gram437_run0_eq : (box19941_24_gram435_right.bind (run row19941Orientation.signs 32 0xa043a3b2a3624391321063b8a29621966184a9749174a9b3a6b386b3a2b392b36152b632653284916391b98164819371973193b8a3b7b6a76497b974a674917497836152653264816381b6718671b74174ba93b89184b9746183615265326381b741873184b074baa2b581b3a5b1b731)) = box19941_24_gram437_run0 := by decide +kernel

private def box19941_24_gram437_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram437_run0.bind (run row19941Orientation.signs 24 0xa043a3b2a3624391321063b8a29621966184a9749174a9b3a6b386b3a2b392b36152b632653284916391b98164819371))).map Grid.toRows)
private def box19941_24_gram437_run32 : Option (Grid 12) := box19941_24_gram437_run32Rows.map Grid.ofRows
private theorem box19941_24_gram437_run32_eq : (box19941_24_gram437_run0.bind (run row19941Orientation.signs 24 0xa043a3b2a3624391321063b8a29621966184a9749174a9b3a6b386b3a2b392b36152b632653284916391b98164819371)) = box19941_24_gram437_run32 := by decide +kernel

private theorem box19941_24_gram437_run : box19941_24_gram435_right.bind (run row19941Orientation.signs 56 0xa043a3b2a3624391321063b8a29621966184a9749174a9b3a6b386b3a2b392b36152b632653284916391b98164819371973193b8a3b7b6a76497b974a674917497836152653264816381b6718671b74174ba93b89184b9746183615265326381b741873184b074baa2b581b3a5b1b731) = box19941_24_gram437_run32 :=
  run_from_eq row19941Orientation.signs 32 24 0xa043a3b2a3624391321063b8a29621966184a9749174a9b3a6b386b3a2b392b36152b632653284916391b98164819371973193b8a3b7b6a76497b974a674917497836152653264816381b6718671b74174ba93b89184b9746183615265326381b741873184b074baa2b581b3a5b1b731 box19941_24_gram437_run0_eq (box19941_24_gram437_run32_eq)

def box19941_24_gram437 : Tree 12 := .close 56 0xa043a3b2a3624391321063b8a29621966184a9749174a9b3a6b386b3a2b392b36152b632653284916391b98164819371973193b8a3b7b6a76497b974a674917497836152653264816381b6718671b74174ba93b89184b9746183615265326381b741873184b074baa2b581b3a5b1b731
private theorem box19941_24_gram437_checked : box19941_24_gram437.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram435_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram437_run (by decide +kernel)

def box19941_24_gram435 : Tree 12 := .split 5 0x708187b381b3b253b731 1 11 (140224205541154) box19941_24_gram436 box19941_24_gram437
private theorem box19941_24_gram435_checked : box19941_24_gram435.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram434_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram435_run box19941_24_gram435_left_eq box19941_24_gram435_right_eq box19941_24_gram436_checked box19941_24_gram437_checked

private def box19941_24_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram434_right.bind (run row19941Orientation.signs 13 0xb63163b0b6306130632060b2605250b1b671b721b683b083b253))).map Grid.toRows)
private def box19941_24_gram438_run0 : Option (Grid 12) := box19941_24_gram438_run0Rows.map Grid.ofRows
private theorem box19941_24_gram438_run0_eq : (box19941_24_gram434_right.bind (run row19941Orientation.signs 13 0xb63163b0b6306130632060b2605250b1b671b721b683b083b253)) = box19941_24_gram438_run0 := by decide +kernel

private theorem box19941_24_gram438_run : box19941_24_gram434_right.bind (run row19941Orientation.signs 13 0xb63163b0b6306130632060b2605250b1b671b721b683b083b253) = box19941_24_gram438_run0 :=
  box19941_24_gram438_run0_eq

def box19941_24_gram438 : Tree 12 := .close 13 0xb63163b0b6306130632060b2605250b1b671b721b683b083b253
private theorem box19941_24_gram438_checked : box19941_24_gram438.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram434_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram438_run (by decide +kernel)

def box19941_24_gram434 : Tree 12 := .split 0 0x0 3 11 (-53392404489604) box19941_24_gram435 box19941_24_gram438
private theorem box19941_24_gram434_checked : box19941_24_gram434.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram433_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram434_run box19941_24_gram434_left_eq box19941_24_gram434_right_eq box19941_24_gram435_checked box19941_24_gram438_checked

private def box19941_24_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram433_right.bind (run row19941Orientation.signs 7 0xb652653263b993b8b694b98484b0))).map Grid.toRows)
private def box19941_24_gram439_run0 : Option (Grid 12) := box19941_24_gram439_run0Rows.map Grid.ofRows
private theorem box19941_24_gram439_run0_eq : (box19941_24_gram433_right.bind (run row19941Orientation.signs 7 0xb652653263b993b8b694b98484b0)) = box19941_24_gram439_run0 := by decide +kernel

private theorem box19941_24_gram439_run : box19941_24_gram433_right.bind (run row19941Orientation.signs 7 0xb652653263b993b8b694b98484b0) = box19941_24_gram439_run0 :=
  box19941_24_gram439_run0_eq

private def box19941_24_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram439_run0 0 0 3 11 (-53392404489604) false).map Grid.toRows)
private def box19941_24_gram439_left : Option (Grid 12) := box19941_24_gram439_leftRows.map Grid.ofRows
private theorem box19941_24_gram439_left_eq : splitChild? row19941Orientation.signs box19941_24_gram439_run0 0 0 3 11 (-53392404489604) false = box19941_24_gram439_left := by decide +kernel

private def box19941_24_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram439_run0 0 0 3 11 (-53392404489604) true).map Grid.toRows)
private def box19941_24_gram439_right : Option (Grid 12) := box19941_24_gram439_rightRows.map Grid.ofRows
private theorem box19941_24_gram439_right_eq : splitChild? row19941Orientation.signs box19941_24_gram439_run0 0 0 3 11 (-53392404489604) true = box19941_24_gram439_right := by decide +kernel

private def box19941_24_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram439_left.bind (run row19941Orientation.signs 3 0x708187b381b3))).map Grid.toRows)
private def box19941_24_gram440_run0 : Option (Grid 12) := box19941_24_gram440_run0Rows.map Grid.ofRows
private theorem box19941_24_gram440_run0_eq : (box19941_24_gram439_left.bind (run row19941Orientation.signs 3 0x708187b381b3)) = box19941_24_gram440_run0 := by decide +kernel

private theorem box19941_24_gram440_run : box19941_24_gram439_left.bind (run row19941Orientation.signs 3 0x708187b381b3) = box19941_24_gram440_run0 :=
  box19941_24_gram440_run0_eq

private def box19941_24_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram440_run0 0 0 1 11 (140224205541154) false).map Grid.toRows)
private def box19941_24_gram440_left : Option (Grid 12) := box19941_24_gram440_leftRows.map Grid.ofRows
private theorem box19941_24_gram440_left_eq : splitChild? row19941Orientation.signs box19941_24_gram440_run0 0 0 1 11 (140224205541154) false = box19941_24_gram440_left := by decide +kernel

private def box19941_24_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram440_run0 0 0 1 11 (140224205541154) true).map Grid.toRows)
private def box19941_24_gram440_right : Option (Grid 12) := box19941_24_gram440_rightRows.map Grid.ofRows
private theorem box19941_24_gram440_right_eq : splitChild? row19941Orientation.signs box19941_24_gram440_run0 0 0 1 11 (140224205541154) true = box19941_24_gram440_right := by decide +kernel

private def box19941_24_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram440_left.bind (run row19941Orientation.signs 15 0xb19491749783874174ba74b993b8b7a4b98484b0b480b73074bab051b731))).map Grid.toRows)
private def box19941_24_gram441_run0 : Option (Grid 12) := box19941_24_gram441_run0Rows.map Grid.ofRows
private theorem box19941_24_gram441_run0_eq : (box19941_24_gram440_left.bind (run row19941Orientation.signs 15 0xb19491749783874174ba74b993b8b7a4b98484b0b480b73074bab051b731)) = box19941_24_gram441_run0 := by decide +kernel

private theorem box19941_24_gram441_run : box19941_24_gram440_left.bind (run row19941Orientation.signs 15 0xb19491749783874174ba74b993b8b7a4b98484b0b480b73074bab051b731) = box19941_24_gram441_run0 :=
  box19941_24_gram441_run0_eq

def box19941_24_gram441 : Tree 12 := .close 15 0xb19491749783874174ba74b993b8b7a4b98484b0b480b73074bab051b731
private theorem box19941_24_gram441_checked : box19941_24_gram441.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram440_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram441_run (by decide +kernel)

private def box19941_24_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram440_right.bind (run row19941Orientation.signs 12 0x819491749783874184b074ba74b94081b051b731b03181b0))).map Grid.toRows)
private def box19941_24_gram442_run0 : Option (Grid 12) := box19941_24_gram442_run0Rows.map Grid.ofRows
private theorem box19941_24_gram442_run0_eq : (box19941_24_gram440_right.bind (run row19941Orientation.signs 12 0x819491749783874184b074ba74b94081b051b731b03181b0)) = box19941_24_gram442_run0 := by decide +kernel

private theorem box19941_24_gram442_run : box19941_24_gram440_right.bind (run row19941Orientation.signs 12 0x819491749783874184b074ba74b94081b051b731b03181b0) = box19941_24_gram442_run0 :=
  box19941_24_gram442_run0_eq

def box19941_24_gram442 : Tree 12 := .close 12 0x819491749783874184b074ba74b94081b051b731b03181b0
private theorem box19941_24_gram442_checked : box19941_24_gram442.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram440_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram442_run (by decide +kernel)

def box19941_24_gram440 : Tree 12 := .split 3 0x708187b381b3 1 11 (140224205541154) box19941_24_gram441 box19941_24_gram442
private theorem box19941_24_gram440_checked : box19941_24_gram440.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram439_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram440_run box19941_24_gram440_left_eq box19941_24_gram440_right_eq box19941_24_gram441_checked box19941_24_gram442_checked

private def box19941_24_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram439_right.bind (run row19941Orientation.signs 7 0xb63232b063b993b8b683b083b253))).map Grid.toRows)
private def box19941_24_gram443_run0 : Option (Grid 12) := box19941_24_gram443_run0Rows.map Grid.ofRows
private theorem box19941_24_gram443_run0_eq : (box19941_24_gram439_right.bind (run row19941Orientation.signs 7 0xb63232b063b993b8b683b083b253)) = box19941_24_gram443_run0 := by decide +kernel

private theorem box19941_24_gram443_run : box19941_24_gram439_right.bind (run row19941Orientation.signs 7 0xb63232b063b993b8b683b083b253) = box19941_24_gram443_run0 :=
  box19941_24_gram443_run0_eq

def box19941_24_gram443 : Tree 12 := .close 7 0xb63232b063b993b8b683b083b253
private theorem box19941_24_gram443_checked : box19941_24_gram443.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram439_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram443_run (by decide +kernel)

def box19941_24_gram439 : Tree 12 := .split 7 0xb652653263b993b8b694b98484b0 3 11 (-53392404489604) box19941_24_gram440 box19941_24_gram443
private theorem box19941_24_gram439_checked : box19941_24_gram439.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram433_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram439_run box19941_24_gram439_left_eq box19941_24_gram439_right_eq box19941_24_gram440_checked box19941_24_gram443_checked

def box19941_24_gram433 : Tree 12 := .split 1 0xb051 4 11 (162951414352494) box19941_24_gram434 box19941_24_gram439
private theorem box19941_24_gram433_checked : box19941_24_gram433.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram432_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram433_run box19941_24_gram433_left_eq box19941_24_gram433_right_eq box19941_24_gram434_checked box19941_24_gram439_checked

private def box19941_24_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram432_right.bind (run row19941Orientation.signs 15 0xb362b632b6816381b1306183b652615265326381b08181b3b253b351b051))).map Grid.toRows)
private def box19941_24_gram444_run0 : Option (Grid 12) := box19941_24_gram444_run0Rows.map Grid.ofRows
private theorem box19941_24_gram444_run0_eq : (box19941_24_gram432_right.bind (run row19941Orientation.signs 15 0xb362b632b6816381b1306183b652615265326381b08181b3b253b351b051)) = box19941_24_gram444_run0 := by decide +kernel

private theorem box19941_24_gram444_run : box19941_24_gram432_right.bind (run row19941Orientation.signs 15 0xb362b632b6816381b1306183b652615265326381b08181b3b253b351b051) = box19941_24_gram444_run0 :=
  box19941_24_gram444_run0_eq

def box19941_24_gram444 : Tree 12 := .close 15 0xb362b632b6816381b1306183b652615265326381b08181b3b253b351b051
private theorem box19941_24_gram444_checked : box19941_24_gram444.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram432_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram444_run (by decide +kernel)

def box19941_24_gram432 : Tree 12 := .split 2 0xb083b253 1 11 (162951414352494) box19941_24_gram433 box19941_24_gram444
private theorem box19941_24_gram432_checked : box19941_24_gram432.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram424_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram432_run box19941_24_gram432_left_eq box19941_24_gram432_right_eq box19941_24_gram433_checked box19941_24_gram444_checked

def box19941_24_gram424 : Tree 12 := .split 0 0x0 3 11 (-80196647494750) box19941_24_gram425 box19941_24_gram432
theorem box19941_24_gram424_checked : box19941_24_gram424.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram390_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram424_run box19941_24_gram424_left_eq box19941_24_gram424_right_eq box19941_24_gram425_checked box19941_24_gram432_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
