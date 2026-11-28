module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part126.Row28022Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part126.Row28022Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28022 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28022_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28022Pattern row28022Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box28022_8_start : Option (Grid 12) := box28022_8_startRows.map Grid.ofRows
private theorem box28022_8_start_eq : (some (angleStart row28022Pattern row28022Cuts (206743370393976, 207112806300908))) = box28022_8_start := by decide +kernel

private def box28022_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_8_start.bind (run row28022Orientation.signs 6 0x634054a3a153a053a0436091))).map Grid.toRows)
private def box28022_8_gram0_run0 : Option (Grid 12) := box28022_8_gram0_run0Rows.map Grid.ofRows
private theorem box28022_8_gram0_run0_eq : (box28022_8_start.bind (run row28022Orientation.signs 6 0x634054a3a153a053a0436091)) = box28022_8_gram0_run0 := by decide +kernel

private theorem box28022_8_gram0_run : box28022_8_start.bind (run row28022Orientation.signs 6 0x634054a3a153a053a0436091) = box28022_8_gram0_run0 :=
  box28022_8_gram0_run0_eq

private def box28022_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_8_gram0_run0 0 0 3 11 (-114671920349500) false).map Grid.toRows)
private def box28022_8_gram0_left : Option (Grid 12) := box28022_8_gram0_leftRows.map Grid.ofRows
private theorem box28022_8_gram0_left_eq : splitChild? row28022Orientation.signs box28022_8_gram0_run0 0 0 3 11 (-114671920349500) false = box28022_8_gram0_left := by decide +kernel

private def box28022_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_8_gram0_run0 0 0 3 11 (-114671920349500) true).map Grid.toRows)
private def box28022_8_gram0_right : Option (Grid 12) := box28022_8_gram0_rightRows.map Grid.ofRows
private theorem box28022_8_gram0_right_eq : splitChild? row28022Orientation.signs box28022_8_gram0_run0 0 0 3 11 (-114671920349500) true = box28022_8_gram0_right := by decide +kernel

private def box28022_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_8_gram0_left.bind (run row28022Orientation.signs 1 0xb493))).map Grid.toRows)
private def box28022_8_gram1_run0 : Option (Grid 12) := box28022_8_gram1_run0Rows.map Grid.ofRows
private theorem box28022_8_gram1_run0_eq : (box28022_8_gram0_left.bind (run row28022Orientation.signs 1 0xb493)) = box28022_8_gram1_run0 := by decide +kernel

private theorem box28022_8_gram1_run : box28022_8_gram0_left.bind (run row28022Orientation.signs 1 0xb493) = box28022_8_gram1_run0 :=
  box28022_8_gram1_run0_eq

private def box28022_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_8_gram1_run0 0 0 1 11 (79249830721370) false).map Grid.toRows)
private def box28022_8_gram1_left : Option (Grid 12) := box28022_8_gram1_leftRows.map Grid.ofRows
private theorem box28022_8_gram1_left_eq : splitChild? row28022Orientation.signs box28022_8_gram1_run0 0 0 1 11 (79249830721370) false = box28022_8_gram1_left := by decide +kernel

private def box28022_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_8_gram1_run0 0 0 1 11 (79249830721370) true).map Grid.toRows)
private def box28022_8_gram1_right : Option (Grid 12) := box28022_8_gram1_rightRows.map Grid.ofRows
private theorem box28022_8_gram1_right_eq : splitChild? row28022Orientation.signs box28022_8_gram1_run0 0 0 1 11 (79249830721370) true = box28022_8_gram1_right := by decide +kernel

private def box28022_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_8_gram1_left.bind (run row28022Orientation.signs 16 0x906292812190926060b4b084b691b481b490b084849381939183908398b1b091))).map Grid.toRows)
private def box28022_8_gram2_run0 : Option (Grid 12) := box28022_8_gram2_run0Rows.map Grid.ofRows
private theorem box28022_8_gram2_run0_eq : (box28022_8_gram1_left.bind (run row28022Orientation.signs 16 0x906292812190926060b4b084b691b481b490b084849381939183908398b1b091)) = box28022_8_gram2_run0 := by decide +kernel

private theorem box28022_8_gram2_run : box28022_8_gram1_left.bind (run row28022Orientation.signs 16 0x906292812190926060b4b084b691b481b490b084849381939183908398b1b091) = box28022_8_gram2_run0 :=
  box28022_8_gram2_run0_eq

def box28022_8_gram2 : Tree 12 := .close 16 0x906292812190926060b4b084b691b481b490b084849381939183908398b1b091
private theorem box28022_8_gram2_checked : box28022_8_gram2.checkToFrom row28022Orientation.signs (fun _ => false) box28022_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box28022_8_gram2_run (by decide +kernel)

private theorem box28022_8_gram3_run : box28022_8_gram1_right.bind (run row28022Orientation.signs 0 0x0) = box28022_8_gram1_right :=
  run_from_zero row28022Orientation.signs 0 box28022_8_gram1_right

private def box28022_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_8_gram1_right 0 0 3 11 (-147425919733939) false).map Grid.toRows)
private def box28022_8_gram3_left : Option (Grid 12) := box28022_8_gram3_leftRows.map Grid.ofRows
private theorem box28022_8_gram3_left_eq : splitChild? row28022Orientation.signs box28022_8_gram1_right 0 0 3 11 (-147425919733939) false = box28022_8_gram3_left := by decide +kernel

private def box28022_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_8_gram1_right 0 0 3 11 (-147425919733939) true).map Grid.toRows)
private def box28022_8_gram3_right : Option (Grid 12) := box28022_8_gram3_rightRows.map Grid.ofRows
private theorem box28022_8_gram3_right_eq : splitChild? row28022Orientation.signs box28022_8_gram1_right 0 0 3 11 (-147425919733939) true = box28022_8_gram3_right := by decide +kernel

private def box28022_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_8_gram3_left.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_8_gram4_run0 : Option (Grid 12) := box28022_8_gram4_run0Rows.map Grid.ofRows
private theorem box28022_8_gram4_run0_eq : (box28022_8_gram3_left.bind (run row28022Orientation.signs 1 0xb031)) = box28022_8_gram4_run0 := by decide +kernel

private theorem box28022_8_gram4_run : box28022_8_gram3_left.bind (run row28022Orientation.signs 1 0xb031) = box28022_8_gram4_run0 :=
  box28022_8_gram4_run0_eq

def box28022_8_gram4 : Tree 12 := .close 1 0xb031
private theorem box28022_8_gram4_checked : box28022_8_gram4.checkToFrom row28022Orientation.signs (fun _ => false) box28022_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box28022_8_gram4_run (by decide +kernel)

private def box28022_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_8_gram3_right.bind (run row28022Orientation.signs 32 0xa352a2915291926195b02190321052a7a287a893509192618261526195b02190a9406184a9648193a653a05391438691659182915091926195b0216063946184819394839143609250b186916091926121609430618460848493b193819391839083b043869198b3b493b083))).map Grid.toRows)
private def box28022_8_gram5_run0 : Option (Grid 12) := box28022_8_gram5_run0Rows.map Grid.ofRows
private theorem box28022_8_gram5_run0_eq : (box28022_8_gram3_right.bind (run row28022Orientation.signs 32 0xa352a2915291926195b02190321052a7a287a893509192618261526195b02190a9406184a9648193a653a05391438691659182915091926195b0216063946184819394839143609250b186916091926121609430618460848493b193819391839083b043869198b3b493b083)) = box28022_8_gram5_run0 := by decide +kernel

private def box28022_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_8_gram5_run0.bind (run row28022Orientation.signs 22 0xa352a2915291926195b02190321052a7a287a893509192618261526195b02190a9406184a9648193a653a053))).map Grid.toRows)
private def box28022_8_gram5_run32 : Option (Grid 12) := box28022_8_gram5_run32Rows.map Grid.ofRows
private theorem box28022_8_gram5_run32_eq : (box28022_8_gram5_run0.bind (run row28022Orientation.signs 22 0xa352a2915291926195b02190321052a7a287a893509192618261526195b02190a9406184a9648193a653a053)) = box28022_8_gram5_run32 := by decide +kernel

private theorem box28022_8_gram5_run : box28022_8_gram3_right.bind (run row28022Orientation.signs 54 0xa352a2915291926195b02190321052a7a287a893509192618261526195b02190a9406184a9648193a653a05391438691659182915091926195b0216063946184819394839143609250b186916091926121609430618460848493b193819391839083b043869198b3b493b083) = box28022_8_gram5_run32 :=
  run_from_eq row28022Orientation.signs 32 22 0xa352a2915291926195b02190321052a7a287a893509192618261526195b02190a9406184a9648193a653a05391438691659182915091926195b0216063946184819394839143609250b186916091926121609430618460848493b193819391839083b043869198b3b493b083 box28022_8_gram5_run0_eq (box28022_8_gram5_run32_eq)

def box28022_8_gram5 : Tree 12 := .close 54 0xa352a2915291926195b02190321052a7a287a893509192618261526195b02190a9406184a9648193a653a05391438691659182915091926195b0216063946184819394839143609250b186916091926121609430618460848493b193819391839083b043869198b3b493b083
private theorem box28022_8_gram5_checked : box28022_8_gram5.checkToFrom row28022Orientation.signs (fun _ => false) box28022_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box28022_8_gram5_run (by decide +kernel)

def box28022_8_gram3 : Tree 12 := .split 0 0x0 3 11 (-147425919733939) box28022_8_gram4 box28022_8_gram5
private theorem box28022_8_gram3_checked : box28022_8_gram3.checkToFrom row28022Orientation.signs (fun _ => false) box28022_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box28022_8_gram3_run box28022_8_gram3_left_eq box28022_8_gram3_right_eq box28022_8_gram4_checked box28022_8_gram5_checked

def box28022_8_gram1 : Tree 12 := .split 1 0xb493 1 11 (79249830721370) box28022_8_gram2 box28022_8_gram3
private theorem box28022_8_gram1_checked : box28022_8_gram1.checkToFrom row28022Orientation.signs (fun _ => false) box28022_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box28022_8_gram1_run box28022_8_gram1_left_eq box28022_8_gram1_right_eq box28022_8_gram2_checked box28022_8_gram3_checked

private theorem box28022_8_gram6_run : box28022_8_gram0_right.bind (run row28022Orientation.signs 0 0x0) = box28022_8_gram0_right :=
  run_from_zero row28022Orientation.signs 0 box28022_8_gram0_right

private def box28022_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_8_gram0_right 0 0 1 11 (82906197983937) false).map Grid.toRows)
private def box28022_8_gram6_left : Option (Grid 12) := box28022_8_gram6_leftRows.map Grid.ofRows
private theorem box28022_8_gram6_left_eq : splitChild? row28022Orientation.signs box28022_8_gram0_right 0 0 1 11 (82906197983937) false = box28022_8_gram6_left := by decide +kernel

private def box28022_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_8_gram0_right 0 0 1 11 (82906197983937) true).map Grid.toRows)
private def box28022_8_gram6_right : Option (Grid 12) := box28022_8_gram6_rightRows.map Grid.ofRows
private theorem box28022_8_gram6_right_eq : splitChild? row28022Orientation.signs box28022_8_gram0_right 0 0 1 11 (82906197983937) true = box28022_8_gram6_right := by decide +kernel

private def box28022_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_8_gram6_left.bind (run row28022Orientation.signs 11 0xb841b431b430b130b410b498b398b093908398b1b091))).map Grid.toRows)
private def box28022_8_gram7_run0 : Option (Grid 12) := box28022_8_gram7_run0Rows.map Grid.ofRows
private theorem box28022_8_gram7_run0_eq : (box28022_8_gram6_left.bind (run row28022Orientation.signs 11 0xb841b431b430b130b410b498b398b093908398b1b091)) = box28022_8_gram7_run0 := by decide +kernel

private theorem box28022_8_gram7_run : box28022_8_gram6_left.bind (run row28022Orientation.signs 11 0xb841b431b430b130b410b498b398b093908398b1b091) = box28022_8_gram7_run0 :=
  box28022_8_gram7_run0_eq

def box28022_8_gram7 : Tree 12 := .close 11 0xb841b431b430b130b410b498b398b093908398b1b091
private theorem box28022_8_gram7_checked : box28022_8_gram7.checkToFrom row28022Orientation.signs (fun _ => false) box28022_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box28022_8_gram7_run (by decide +kernel)

private def box28022_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_8_gram6_right.bind (run row28022Orientation.signs 6 0xb451b19595b1b19595b1b195))).map Grid.toRows)
private def box28022_8_gram8_run0 : Option (Grid 12) := box28022_8_gram8_run0Rows.map Grid.ofRows
private theorem box28022_8_gram8_run0_eq : (box28022_8_gram6_right.bind (run row28022Orientation.signs 6 0xb451b19595b1b19595b1b195)) = box28022_8_gram8_run0 := by decide +kernel

private theorem box28022_8_gram8_run : box28022_8_gram6_right.bind (run row28022Orientation.signs 6 0xb451b19595b1b19595b1b195) = box28022_8_gram8_run0 :=
  box28022_8_gram8_run0_eq

private def box28022_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_8_gram8_run0 0 0 3 11 (-68451477373796) false).map Grid.toRows)
private def box28022_8_gram8_left : Option (Grid 12) := box28022_8_gram8_leftRows.map Grid.ofRows
private theorem box28022_8_gram8_left_eq : splitChild? row28022Orientation.signs box28022_8_gram8_run0 0 0 3 11 (-68451477373796) false = box28022_8_gram8_left := by decide +kernel

private def box28022_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_8_gram8_run0 0 0 3 11 (-68451477373796) true).map Grid.toRows)
private def box28022_8_gram8_right : Option (Grid 12) := box28022_8_gram8_rightRows.map Grid.ofRows
private theorem box28022_8_gram8_right_eq : splitChild? row28022Orientation.signs box28022_8_gram8_run0 0 0 3 11 (-68451477373796) true = box28022_8_gram8_right := by decide +kernel

private theorem box28022_8_gram9_run : box28022_8_gram8_left.bind (run row28022Orientation.signs 0 0x0) = box28022_8_gram8_left :=
  run_from_zero row28022Orientation.signs 0 box28022_8_gram8_left

private def box28022_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_8_gram8_left 0 0 1 11 (109958926351526) false).map Grid.toRows)
private def box28022_8_gram9_left : Option (Grid 12) := box28022_8_gram9_leftRows.map Grid.ofRows
private theorem box28022_8_gram9_left_eq : splitChild? row28022Orientation.signs box28022_8_gram8_left 0 0 1 11 (109958926351526) false = box28022_8_gram9_left := by decide +kernel

private def box28022_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_8_gram8_left 0 0 1 11 (109958926351526) true).map Grid.toRows)
private def box28022_8_gram9_right : Option (Grid 12) := box28022_8_gram9_rightRows.map Grid.ofRows
private theorem box28022_8_gram9_right_eq : splitChild? row28022Orientation.signs box28022_8_gram8_left 0 0 1 11 (109958926351526) true = box28022_8_gram9_right := by decide +kernel

private def box28022_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_8_gram9_left.bind (run row28022Orientation.signs 11 0xa640a05365b165915091b481b451549395b1b691b091))).map Grid.toRows)
private def box28022_8_gram10_run0 : Option (Grid 12) := box28022_8_gram10_run0Rows.map Grid.ofRows
private theorem box28022_8_gram10_run0_eq : (box28022_8_gram9_left.bind (run row28022Orientation.signs 11 0xa640a05365b165915091b481b451549395b1b691b091)) = box28022_8_gram10_run0 := by decide +kernel

private theorem box28022_8_gram10_run : box28022_8_gram9_left.bind (run row28022Orientation.signs 11 0xa640a05365b165915091b481b451549395b1b691b091) = box28022_8_gram10_run0 :=
  box28022_8_gram10_run0_eq

private def box28022_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_8_gram10_run0 0 0 3 11 (-91561698861648) false).map Grid.toRows)
private def box28022_8_gram10_left : Option (Grid 12) := box28022_8_gram10_leftRows.map Grid.ofRows
private theorem box28022_8_gram10_left_eq : splitChild? row28022Orientation.signs box28022_8_gram10_run0 0 0 3 11 (-91561698861648) false = box28022_8_gram10_left := by decide +kernel

private def box28022_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_8_gram10_run0 0 0 3 11 (-91561698861648) true).map Grid.toRows)
private def box28022_8_gram10_right : Option (Grid 12) := box28022_8_gram10_rightRows.map Grid.ofRows
private theorem box28022_8_gram10_right_eq : splitChild? row28022Orientation.signs box28022_8_gram10_run0 0 0 3 11 (-91561698861648) true = box28022_8_gram10_right := by decide +kernel

private def box28022_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_8_gram10_left.bind (run row28022Orientation.signs 8 0x65a4908354b154b063b498b3b493b083))).map Grid.toRows)
private def box28022_8_gram11_run0 : Option (Grid 12) := box28022_8_gram11_run0Rows.map Grid.ofRows
private theorem box28022_8_gram11_run0_eq : (box28022_8_gram10_left.bind (run row28022Orientation.signs 8 0x65a4908354b154b063b498b3b493b083)) = box28022_8_gram11_run0 := by decide +kernel

private theorem box28022_8_gram11_run : box28022_8_gram10_left.bind (run row28022Orientation.signs 8 0x65a4908354b154b063b498b3b493b083) = box28022_8_gram11_run0 :=
  box28022_8_gram11_run0_eq

private def box28022_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_8_gram11_run0 0 0 1 11 (96432562167731) false).map Grid.toRows)
private def box28022_8_gram11_left : Option (Grid 12) := box28022_8_gram11_leftRows.map Grid.ofRows
private theorem box28022_8_gram11_left_eq : splitChild? row28022Orientation.signs box28022_8_gram11_run0 0 0 1 11 (96432562167731) false = box28022_8_gram11_left := by decide +kernel

private def box28022_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_8_gram11_run0 0 0 1 11 (96432562167731) true).map Grid.toRows)
private def box28022_8_gram11_right : Option (Grid 12) := box28022_8_gram11_rightRows.map Grid.ofRows
private theorem box28022_8_gram11_right_eq : splitChild? row28022Orientation.signs box28022_8_gram11_run0 0 0 1 11 (96432562167731) true = box28022_8_gram11_right := by decide +kernel

private def box28022_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_8_gram11_left.bind (run row28022Orientation.signs 31 0x321032b8219882a7a264a893a953a653b2619261b651534195b042b0b2902190926063b963b460b465a4a96494b39083a65398b165b154b1b691b091b481))).map Grid.toRows)
private def box28022_8_gram12_run0 : Option (Grid 12) := box28022_8_gram12_run0Rows.map Grid.ofRows
private theorem box28022_8_gram12_run0_eq : (box28022_8_gram11_left.bind (run row28022Orientation.signs 31 0x321032b8219882a7a264a893a953a653b2619261b651534195b042b0b2902190926063b963b460b465a4a96494b39083a65398b165b154b1b691b091b481)) = box28022_8_gram12_run0 := by decide +kernel

private theorem box28022_8_gram12_run : box28022_8_gram11_left.bind (run row28022Orientation.signs 31 0x321032b8219882a7a264a893a953a653b2619261b651534195b042b0b2902190926063b963b460b465a4a96494b39083a65398b165b154b1b691b091b481) = box28022_8_gram12_run0 :=
  box28022_8_gram12_run0_eq

def box28022_8_gram12 : Tree 12 := .close 31 0x321032b8219882a7a264a893a953a653b2619261b651534195b042b0b2902190926063b963b460b465a4a96494b39083a65398b165b154b1b691b091b481
private theorem box28022_8_gram12_checked : box28022_8_gram12.checkToFrom row28022Orientation.signs (fun _ => false) box28022_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box28022_8_gram12_run (by decide +kernel)

private def box28022_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_8_gram11_right.bind (run row28022Orientation.signs 32 0x6120218661b560b465a4b45154a082a7a893a953a053a062b6918691a2915091926195b02160a1b560b4ba93a953a653914365b1b69163916091509195b063b9a9649483b0915091b651534191b565a494b3a65395b165b154b1b691b451b051))).map Grid.toRows)
private def box28022_8_gram13_run0 : Option (Grid 12) := box28022_8_gram13_run0Rows.map Grid.ofRows
private theorem box28022_8_gram13_run0_eq : (box28022_8_gram11_right.bind (run row28022Orientation.signs 32 0x6120218661b560b465a4b45154a082a7a893a953a053a062b6918691a2915091926195b02160a1b560b4ba93a953a653914365b1b69163916091509195b063b9a9649483b0915091b651534191b565a494b3a65395b165b154b1b691b451b051)) = box28022_8_gram13_run0 := by decide +kernel

private def box28022_8_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_8_gram13_run0.bind (run row28022Orientation.signs 16 0x6120218661b560b465a4b45154a082a7a893a953a053a062b6918691a2915091))).map Grid.toRows)
private def box28022_8_gram13_run32 : Option (Grid 12) := box28022_8_gram13_run32Rows.map Grid.ofRows
private theorem box28022_8_gram13_run32_eq : (box28022_8_gram13_run0.bind (run row28022Orientation.signs 16 0x6120218661b560b465a4b45154a082a7a893a953a053a062b6918691a2915091)) = box28022_8_gram13_run32 := by decide +kernel

private theorem box28022_8_gram13_run : box28022_8_gram11_right.bind (run row28022Orientation.signs 48 0x6120218661b560b465a4b45154a082a7a893a953a053a062b6918691a2915091926195b02160a1b560b4ba93a953a653914365b1b69163916091509195b063b9a9649483b0915091b651534191b565a494b3a65395b165b154b1b691b451b051) = box28022_8_gram13_run32 :=
  run_from_eq row28022Orientation.signs 32 16 0x6120218661b560b465a4b45154a082a7a893a953a053a062b6918691a2915091926195b02160a1b560b4ba93a953a653914365b1b69163916091509195b063b9a9649483b0915091b651534191b565a494b3a65395b165b154b1b691b451b051 box28022_8_gram13_run0_eq (box28022_8_gram13_run32_eq)

def box28022_8_gram13 : Tree 12 := .close 48 0x6120218661b560b465a4b45154a082a7a893a953a053a062b6918691a2915091926195b02160a1b560b4ba93a953a653914365b1b69163916091509195b063b9a9649483b0915091b651534191b565a494b3a65395b165b154b1b691b451b051
private theorem box28022_8_gram13_checked : box28022_8_gram13.checkToFrom row28022Orientation.signs (fun _ => false) box28022_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box28022_8_gram13_run (by decide +kernel)

def box28022_8_gram11 : Tree 12 := .split 8 0x65a4908354b154b063b498b3b493b083 1 11 (96432562167731) box28022_8_gram12 box28022_8_gram13
private theorem box28022_8_gram11_checked : box28022_8_gram11.checkToFrom row28022Orientation.signs (fun _ => false) box28022_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box28022_8_gram11_run box28022_8_gram11_left_eq box28022_8_gram11_right_eq box28022_8_gram12_checked box28022_8_gram13_checked

private def box28022_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_8_gram10_right.bind (run row28022Orientation.signs 24 0xba90a953a964a6536591509195b065a46184a653b053a05354b18691509195b054b063b963b498b394b3b493b053b043))).map Grid.toRows)
private def box28022_8_gram14_run0 : Option (Grid 12) := box28022_8_gram14_run0Rows.map Grid.ofRows
private theorem box28022_8_gram14_run0_eq : (box28022_8_gram10_right.bind (run row28022Orientation.signs 24 0xba90a953a964a6536591509195b065a46184a653b053a05354b18691509195b054b063b963b498b394b3b493b053b043)) = box28022_8_gram14_run0 := by decide +kernel

private theorem box28022_8_gram14_run : box28022_8_gram10_right.bind (run row28022Orientation.signs 24 0xba90a953a964a6536591509195b065a46184a653b053a05354b18691509195b054b063b963b498b394b3b493b053b043) = box28022_8_gram14_run0 :=
  box28022_8_gram14_run0_eq

private def box28022_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_8_gram14_run0 0 0 1 11 (96432562167731) false).map Grid.toRows)
private def box28022_8_gram14_left : Option (Grid 12) := box28022_8_gram14_leftRows.map Grid.ofRows
private theorem box28022_8_gram14_left_eq : splitChild? row28022Orientation.signs box28022_8_gram14_run0 0 0 1 11 (96432562167731) false = box28022_8_gram14_left := by decide +kernel

private def box28022_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_8_gram14_run0 0 0 1 11 (96432562167731) true).map Grid.toRows)
private def box28022_8_gram14_right : Option (Grid 12) := box28022_8_gram14_rightRows.map Grid.ofRows
private theorem box28022_8_gram14_right_eq : splitChild? row28022Orientation.signs box28022_8_gram14_run0 0 0 1 11 (96432562167731) true = box28022_8_gram14_right := by decide +kernel

private def box28022_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_8_gram14_left.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_8_gram15_run0 : Option (Grid 12) := box28022_8_gram15_run0Rows.map Grid.ofRows
private theorem box28022_8_gram15_run0_eq : (box28022_8_gram14_left.bind (run row28022Orientation.signs 1 0xb031)) = box28022_8_gram15_run0 := by decide +kernel

private theorem box28022_8_gram15_run : box28022_8_gram14_left.bind (run row28022Orientation.signs 1 0xb031) = box28022_8_gram15_run0 :=
  box28022_8_gram15_run0_eq

def box28022_8_gram15 : Tree 12 := .close 1 0xb031
private theorem box28022_8_gram15_checked : box28022_8_gram15.checkToFrom row28022Orientation.signs (fun _ => false) box28022_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box28022_8_gram15_run (by decide +kernel)

private def box28022_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_8_gram14_right.bind (run row28022Orientation.signs 32 0xba64ba53b6915341b431b4a054a0a340b430a0b46184ba53b0539143a0628691a291b09150919261534195b0216091b5a195a6b460b4a964a9b394b3ba53b05354b1b6915091b45195b0))).map Grid.toRows)
private def box28022_8_gram16_run0 : Option (Grid 12) := box28022_8_gram16_run0Rows.map Grid.ofRows
private theorem box28022_8_gram16_run0_eq : (box28022_8_gram14_right.bind (run row28022Orientation.signs 32 0xba64ba53b6915341b431b4a054a0a340b430a0b46184ba53b0539143a0628691a291b09150919261534195b0216091b5a195a6b460b4a964a9b394b3ba53b05354b1b6915091b45195b0)) = box28022_8_gram16_run0 := by decide +kernel

private def box28022_8_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_8_gram16_run0.bind (run row28022Orientation.signs 5 0xba64ba53b6915341b431))).map Grid.toRows)
private def box28022_8_gram16_run32 : Option (Grid 12) := box28022_8_gram16_run32Rows.map Grid.ofRows
private theorem box28022_8_gram16_run32_eq : (box28022_8_gram16_run0.bind (run row28022Orientation.signs 5 0xba64ba53b6915341b431)) = box28022_8_gram16_run32 := by decide +kernel

private theorem box28022_8_gram16_run : box28022_8_gram14_right.bind (run row28022Orientation.signs 37 0xba64ba53b6915341b431b4a054a0a340b430a0b46184ba53b0539143a0628691a291b09150919261534195b0216091b5a195a6b460b4a964a9b394b3ba53b05354b1b6915091b45195b0) = box28022_8_gram16_run32 :=
  run_from_eq row28022Orientation.signs 32 5 0xba64ba53b6915341b431b4a054a0a340b430a0b46184ba53b0539143a0628691a291b09150919261534195b0216091b5a195a6b460b4a964a9b394b3ba53b05354b1b6915091b45195b0 box28022_8_gram16_run0_eq (box28022_8_gram16_run32_eq)

def box28022_8_gram16 : Tree 12 := .close 37 0xba64ba53b6915341b431b4a054a0a340b430a0b46184ba53b0539143a0628691a291b09150919261534195b0216091b5a195a6b460b4a964a9b394b3ba53b05354b1b6915091b45195b0
private theorem box28022_8_gram16_checked : box28022_8_gram16.checkToFrom row28022Orientation.signs (fun _ => false) box28022_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box28022_8_gram16_run (by decide +kernel)

def box28022_8_gram14 : Tree 12 := .split 24 0xba90a953a964a6536591509195b065a46184a653b053a05354b18691509195b054b063b963b498b394b3b493b053b043 1 11 (96432562167731) box28022_8_gram15 box28022_8_gram16
private theorem box28022_8_gram14_checked : box28022_8_gram14.checkToFrom row28022Orientation.signs (fun _ => false) box28022_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box28022_8_gram14_run box28022_8_gram14_left_eq box28022_8_gram14_right_eq box28022_8_gram15_checked box28022_8_gram16_checked

def box28022_8_gram10 : Tree 12 := .split 11 0xa640a05365b165915091b481b451549395b1b691b091 3 11 (-91561698861648) box28022_8_gram11 box28022_8_gram14
private theorem box28022_8_gram10_checked : box28022_8_gram10.checkToFrom row28022Orientation.signs (fun _ => false) box28022_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box28022_8_gram10_run box28022_8_gram10_left_eq box28022_8_gram10_right_eq box28022_8_gram11_checked box28022_8_gram14_checked

private def box28022_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_8_gram9_right.bind (run row28022Orientation.signs 32 0xa062a691a291a091a9612160a695a19560b465a4a964a953a653905395b165b154b1b69163915391b09160915091a951a651b451b1956394b4935493904395b165b1b6916591943191b5b19595b1b051))).map Grid.toRows)
private def box28022_8_gram17_run0 : Option (Grid 12) := box28022_8_gram17_run0Rows.map Grid.ofRows
private theorem box28022_8_gram17_run0_eq : (box28022_8_gram9_right.bind (run row28022Orientation.signs 32 0xa062a691a291a091a9612160a695a19560b465a4a964a953a653905395b165b154b1b69163915391b09160915091a951a651b451b1956394b4935493904395b165b1b6916591943191b5b19595b1b051)) = box28022_8_gram17_run0 := by decide +kernel

private def box28022_8_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_8_gram17_run0.bind (run row28022Orientation.signs 8 0xa062a691a291a091a9612160a695a195))).map Grid.toRows)
private def box28022_8_gram17_run32 : Option (Grid 12) := box28022_8_gram17_run32Rows.map Grid.ofRows
private theorem box28022_8_gram17_run32_eq : (box28022_8_gram17_run0.bind (run row28022Orientation.signs 8 0xa062a691a291a091a9612160a695a195)) = box28022_8_gram17_run32 := by decide +kernel

private theorem box28022_8_gram17_run : box28022_8_gram9_right.bind (run row28022Orientation.signs 40 0xa062a691a291a091a9612160a695a19560b465a4a964a953a653905395b165b154b1b69163915391b09160915091a951a651b451b1956394b4935493904395b165b1b6916591943191b5b19595b1b051) = box28022_8_gram17_run32 :=
  run_from_eq row28022Orientation.signs 32 8 0xa062a691a291a091a9612160a695a19560b465a4a964a953a653905395b165b154b1b69163915391b09160915091a951a651b451b1956394b4935493904395b165b1b6916591943191b5b19595b1b051 box28022_8_gram17_run0_eq (box28022_8_gram17_run32_eq)

def box28022_8_gram17 : Tree 12 := .close 40 0xa062a691a291a091a9612160a695a19560b465a4a964a953a653905395b165b154b1b69163915391b09160915091a951a651b451b1956394b4935493904395b165b1b6916591943191b5b19595b1b051
private theorem box28022_8_gram17_checked : box28022_8_gram17.checkToFrom row28022Orientation.signs (fun _ => false) box28022_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box28022_8_gram17_run (by decide +kernel)

def box28022_8_gram9 : Tree 12 := .split 0 0x0 1 11 (109958926351526) box28022_8_gram10 box28022_8_gram17
private theorem box28022_8_gram9_checked : box28022_8_gram9.checkToFrom row28022Orientation.signs (fun _ => false) box28022_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box28022_8_gram9_run box28022_8_gram9_left_eq box28022_8_gram9_right_eq box28022_8_gram10_checked box28022_8_gram17_checked

private def box28022_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_8_gram8_right.bind (run row28022Orientation.signs 32 0xb0a4b083a0727062a2916091768192612190712071ba70bab7a8b398a28771a5a1b4a0b46184a964a864a9b3a8b398b3b083ba53a691869192618261b45154a02160a14075baa9b8b398a1b5a0b461846084a964a8b398b3b493b083ba538691a640b398a0b498b3b093b483b083ba53))).map Grid.toRows)
private def box28022_8_gram18_run0 : Option (Grid 12) := box28022_8_gram18_run0Rows.map Grid.ofRows
private theorem box28022_8_gram18_run0_eq : (box28022_8_gram8_right.bind (run row28022Orientation.signs 32 0xb0a4b083a0727062a2916091768192612190712071ba70bab7a8b398a28771a5a1b4a0b46184a964a864a9b3a8b398b3b083ba53a691869192618261b45154a02160a14075baa9b8b398a1b5a0b461846084a964a8b398b3b493b083ba538691a640b398a0b498b3b093b483b083ba53)) = box28022_8_gram18_run0 := by decide +kernel

private def box28022_8_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_8_gram18_run0.bind (run row28022Orientation.signs 24 0xb0a4b083a0727062a2916091768192612190712071ba70bab7a8b398a28771a5a1b4a0b46184a964a864a9b3a8b398b3))).map Grid.toRows)
private def box28022_8_gram18_run32 : Option (Grid 12) := box28022_8_gram18_run32Rows.map Grid.ofRows
private theorem box28022_8_gram18_run32_eq : (box28022_8_gram18_run0.bind (run row28022Orientation.signs 24 0xb0a4b083a0727062a2916091768192612190712071ba70bab7a8b398a28771a5a1b4a0b46184a964a864a9b3a8b398b3)) = box28022_8_gram18_run32 := by decide +kernel

private theorem box28022_8_gram18_run : box28022_8_gram8_right.bind (run row28022Orientation.signs 56 0xb0a4b083a0727062a2916091768192612190712071ba70bab7a8b398a28771a5a1b4a0b46184a964a864a9b3a8b398b3b083ba53a691869192618261b45154a02160a14075baa9b8b398a1b5a0b461846084a964a8b398b3b493b083ba538691a640b398a0b498b3b093b483b083ba53) = box28022_8_gram18_run32 :=
  run_from_eq row28022Orientation.signs 32 24 0xb0a4b083a0727062a2916091768192612190712071ba70bab7a8b398a28771a5a1b4a0b46184a964a864a9b3a8b398b3b083ba53a691869192618261b45154a02160a14075baa9b8b398a1b5a0b461846084a964a8b398b3b493b083ba538691a640b398a0b498b3b093b483b083ba53 box28022_8_gram18_run0_eq (box28022_8_gram18_run32_eq)

def box28022_8_gram18 : Tree 12 := .close 56 0xb0a4b083a0727062a2916091768192612190712071ba70bab7a8b398a28771a5a1b4a0b46184a964a864a9b3a8b398b3b083ba53a691869192618261b45154a02160a14075baa9b8b398a1b5a0b461846084a964a8b398b3b493b083ba538691a640b398a0b498b3b093b483b083ba53
private theorem box28022_8_gram18_checked : box28022_8_gram18.checkToFrom row28022Orientation.signs (fun _ => false) box28022_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box28022_8_gram18_run (by decide +kernel)

def box28022_8_gram8 : Tree 12 := .split 6 0xb451b19595b1b19595b1b195 3 11 (-68451477373796) box28022_8_gram9 box28022_8_gram18
private theorem box28022_8_gram8_checked : box28022_8_gram8.checkToFrom row28022Orientation.signs (fun _ => false) box28022_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box28022_8_gram8_run box28022_8_gram8_left_eq box28022_8_gram8_right_eq box28022_8_gram9_checked box28022_8_gram18_checked

def box28022_8_gram6 : Tree 12 := .split 0 0x0 1 11 (82906197983937) box28022_8_gram7 box28022_8_gram8
private theorem box28022_8_gram6_checked : box28022_8_gram6.checkToFrom row28022Orientation.signs (fun _ => false) box28022_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box28022_8_gram6_run box28022_8_gram6_left_eq box28022_8_gram6_right_eq box28022_8_gram7_checked box28022_8_gram8_checked

def box28022_8_gram0 : Tree 12 := .split 6 0x634054a3a153a053a0436091 3 11 (-114671920349500) box28022_8_gram1 box28022_8_gram6
private theorem box28022_8_gram0_checked : box28022_8_gram0.checkToFrom row28022Orientation.signs (fun _ => false) box28022_8_start = true :=
  Tree.checkToFrom_split_eq box28022_8_gram0_run box28022_8_gram0_left_eq box28022_8_gram0_right_eq box28022_8_gram1_checked box28022_8_gram6_checked

def box28022_8 : CoherenceTree 12 := .box box28022_8_gram0

theorem box28022_8_checked : box28022_8.withAngles row28022Pattern row28022Orientation.signs row28022Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28022Pattern) (s := row28022Orientation.signs) (cuts := row28022Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box28022_8_gram0)
    box28022_8_start_eq box28022_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
