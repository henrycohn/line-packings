module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part126.Row28022Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part126.Row28022Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28022 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28022_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28022Pattern row28022Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box28022_10_start : Option (Grid 12) := box28022_10_startRows.map Grid.ofRows
private theorem box28022_10_start_eq : (some (angleStart row28022Pattern row28022Cuts (207482242207841, 207851678114774))) = box28022_10_start := by decide +kernel

private def box28022_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_10_start.bind (run row28022Orientation.signs 7 0x6340a153a053a043869160918640))).map Grid.toRows)
private def box28022_10_gram0_run0 : Option (Grid 12) := box28022_10_gram0_run0Rows.map Grid.ofRows
private theorem box28022_10_gram0_run0_eq : (box28022_10_start.bind (run row28022Orientation.signs 7 0x6340a153a053a043869160918640)) = box28022_10_gram0_run0 := by decide +kernel

private theorem box28022_10_gram0_run : box28022_10_start.bind (run row28022Orientation.signs 7 0x6340a153a053a043869160918640) = box28022_10_gram0_run0 :=
  box28022_10_gram0_run0_eq

private def box28022_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_10_gram0_run0 0 0 3 11 (-116128698489512) false).map Grid.toRows)
private def box28022_10_gram0_left : Option (Grid 12) := box28022_10_gram0_leftRows.map Grid.ofRows
private theorem box28022_10_gram0_left_eq : splitChild? row28022Orientation.signs box28022_10_gram0_run0 0 0 3 11 (-116128698489512) false = box28022_10_gram0_left := by decide +kernel

private def box28022_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_10_gram0_run0 0 0 3 11 (-116128698489512) true).map Grid.toRows)
private def box28022_10_gram0_right : Option (Grid 12) := box28022_10_gram0_rightRows.map Grid.ofRows
private theorem box28022_10_gram0_right_eq : splitChild? row28022Orientation.signs box28022_10_gram0_run0 0 0 3 11 (-116128698489512) true = box28022_10_gram0_right := by decide +kernel

private theorem box28022_10_gram1_run : box28022_10_gram0_left.bind (run row28022Orientation.signs 0 0x0) = box28022_10_gram0_left :=
  run_from_zero row28022Orientation.signs 0 box28022_10_gram0_left

private def box28022_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_10_gram0_left 0 0 1 11 (79053157013112) false).map Grid.toRows)
private def box28022_10_gram1_left : Option (Grid 12) := box28022_10_gram1_leftRows.map Grid.ofRows
private theorem box28022_10_gram1_left_eq : splitChild? row28022Orientation.signs box28022_10_gram0_left 0 0 1 11 (79053157013112) false = box28022_10_gram1_left := by decide +kernel

private def box28022_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_10_gram0_left 0 0 1 11 (79053157013112) true).map Grid.toRows)
private def box28022_10_gram1_right : Option (Grid 12) := box28022_10_gram1_rightRows.map Grid.ofRows
private theorem box28022_10_gram1_right_eq : splitChild? row28022Orientation.signs box28022_10_gram0_left 0 0 1 11 (79053157013112) true = box28022_10_gram1_right := by decide +kernel

private def box28022_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_10_gram1_left.bind (run row28022Orientation.signs 31 0x82a7a893a95395b1a29182919261b19021909260a94060b46184b084a964b4936091b4819481a640b498b3986084849381939183908398b186b1b691b091))).map Grid.toRows)
private def box28022_10_gram2_run0 : Option (Grid 12) := box28022_10_gram2_run0Rows.map Grid.ofRows
private theorem box28022_10_gram2_run0_eq : (box28022_10_gram1_left.bind (run row28022Orientation.signs 31 0x82a7a893a95395b1a29182919261b19021909260a94060b46184b084a964b4936091b4819481a640b498b3986084849381939183908398b186b1b691b091)) = box28022_10_gram2_run0 := by decide +kernel

private theorem box28022_10_gram2_run : box28022_10_gram1_left.bind (run row28022Orientation.signs 31 0x82a7a893a95395b1a29182919261b19021909260a94060b46184b084a964b4936091b4819481a640b498b3986084849381939183908398b186b1b691b091) = box28022_10_gram2_run0 :=
  box28022_10_gram2_run0_eq

def box28022_10_gram2 : Tree 12 := .close 31 0x82a7a893a95395b1a29182919261b19021909260a94060b46184b084a964b4936091b4819481a640b498b3986084849381939183908398b186b1b691b091
private theorem box28022_10_gram2_checked : box28022_10_gram2.checkToFrom row28022Orientation.signs (fun _ => false) box28022_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box28022_10_gram2_run (by decide +kernel)

private theorem box28022_10_gram3_run : box28022_10_gram1_right.bind (run row28022Orientation.signs 0 0x0) = box28022_10_gram1_right :=
  run_from_zero row28022Orientation.signs 0 box28022_10_gram1_right

private def box28022_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_10_gram1_right 0 0 3 11 (-148049138381603) false).map Grid.toRows)
private def box28022_10_gram3_left : Option (Grid 12) := box28022_10_gram3_leftRows.map Grid.ofRows
private theorem box28022_10_gram3_left_eq : splitChild? row28022Orientation.signs box28022_10_gram1_right 0 0 3 11 (-148049138381603) false = box28022_10_gram3_left := by decide +kernel

private def box28022_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_10_gram1_right 0 0 3 11 (-148049138381603) true).map Grid.toRows)
private def box28022_10_gram3_right : Option (Grid 12) := box28022_10_gram3_rightRows.map Grid.ofRows
private theorem box28022_10_gram3_right_eq : splitChild? row28022Orientation.signs box28022_10_gram1_right 0 0 3 11 (-148049138381603) true = box28022_10_gram3_right := by decide +kernel

private def box28022_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_10_gram3_left.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_10_gram4_run0 : Option (Grid 12) := box28022_10_gram4_run0Rows.map Grid.ofRows
private theorem box28022_10_gram4_run0_eq : (box28022_10_gram3_left.bind (run row28022Orientation.signs 1 0xb031)) = box28022_10_gram4_run0 := by decide +kernel

private theorem box28022_10_gram4_run : box28022_10_gram3_left.bind (run row28022Orientation.signs 1 0xb031) = box28022_10_gram4_run0 :=
  box28022_10_gram4_run0_eq

def box28022_10_gram4 : Tree 12 := .close 1 0xb031
private theorem box28022_10_gram4_checked : box28022_10_gram4.checkToFrom row28022Orientation.signs (fun _ => false) box28022_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box28022_10_gram4_run (by decide +kernel)

private def box28022_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_10_gram3_right.bind (run row28022Orientation.signs 32 0xa352529192612190321021a952a7a287a1b5a964a893a653659192618261526195b0ba90219065a4a964a653869165915091926195b02190541065a4a65365915091926195b054b021606184869163916091509195b06184819391438691509195b0639461849483914350b18691b43094308493b193819391839083b04398b3b493b083))).map Grid.toRows)
private def box28022_10_gram5_run0 : Option (Grid 12) := box28022_10_gram5_run0Rows.map Grid.ofRows
private theorem box28022_10_gram5_run0_eq : (box28022_10_gram3_right.bind (run row28022Orientation.signs 32 0xa352529192612190321021a952a7a287a1b5a964a893a653659192618261526195b0ba90219065a4a964a653869165915091926195b02190541065a4a65365915091926195b054b021606184869163916091509195b06184819391438691509195b0639461849483914350b18691b43094308493b193819391839083b04398b3b493b083)) = box28022_10_gram5_run0 := by decide +kernel

private def box28022_10_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_10_gram5_run0.bind (run row28022Orientation.signs 32 0xa352529192612190321021a952a7a287a1b5a964a893a653659192618261526195b0ba90219065a4a964a653869165915091926195b02190541065a4a653659150919261))).map Grid.toRows)
private def box28022_10_gram5_run32 : Option (Grid 12) := box28022_10_gram5_run32Rows.map Grid.ofRows
private theorem box28022_10_gram5_run32_eq : (box28022_10_gram5_run0.bind (run row28022Orientation.signs 32 0xa352529192612190321021a952a7a287a1b5a964a893a653659192618261526195b0ba90219065a4a964a653869165915091926195b02190541065a4a653659150919261)) = box28022_10_gram5_run32 := by decide +kernel

private def box28022_10_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_10_gram5_run32.bind (run row28022Orientation.signs 2 0xa3525291))).map Grid.toRows)
private def box28022_10_gram5_run64 : Option (Grid 12) := box28022_10_gram5_run64Rows.map Grid.ofRows
private theorem box28022_10_gram5_run64_eq : (box28022_10_gram5_run32.bind (run row28022Orientation.signs 2 0xa3525291)) = box28022_10_gram5_run64 := by decide +kernel

private theorem box28022_10_gram5_run : box28022_10_gram3_right.bind (run row28022Orientation.signs 66 0xa352529192612190321021a952a7a287a1b5a964a893a653659192618261526195b0ba90219065a4a964a653869165915091926195b02190541065a4a65365915091926195b054b021606184869163916091509195b06184819391438691509195b0639461849483914350b18691b43094308493b193819391839083b04398b3b493b083) = box28022_10_gram5_run64 :=
  run_from_eq row28022Orientation.signs 32 34 0xa352529192612190321021a952a7a287a1b5a964a893a653659192618261526195b0ba90219065a4a964a653869165915091926195b02190541065a4a65365915091926195b054b021606184869163916091509195b06184819391438691509195b0639461849483914350b18691b43094308493b193819391839083b04398b3b493b083 box28022_10_gram5_run0_eq (run_from_eq row28022Orientation.signs 32 2 0xa352529192612190321021a952a7a287a1b5a964a893a653659192618261526195b0ba90219065a4a964a653869165915091926195b02190541065a4a653659150919261 box28022_10_gram5_run32_eq (box28022_10_gram5_run64_eq))

def box28022_10_gram5 : Tree 12 := .close 66 0xa352529192612190321021a952a7a287a1b5a964a893a653659192618261526195b0ba90219065a4a964a653869165915091926195b02190541065a4a65365915091926195b054b021606184869163916091509195b06184819391438691509195b0639461849483914350b18691b43094308493b193819391839083b04398b3b493b083
private theorem box28022_10_gram5_checked : box28022_10_gram5.checkToFrom row28022Orientation.signs (fun _ => false) box28022_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box28022_10_gram5_run (by decide +kernel)

def box28022_10_gram3 : Tree 12 := .split 0 0x0 3 11 (-148049138381603) box28022_10_gram4 box28022_10_gram5
private theorem box28022_10_gram3_checked : box28022_10_gram3.checkToFrom row28022Orientation.signs (fun _ => false) box28022_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box28022_10_gram3_run box28022_10_gram3_left_eq box28022_10_gram3_right_eq box28022_10_gram4_checked box28022_10_gram5_checked

def box28022_10_gram1 : Tree 12 := .split 0 0x0 1 11 (79053157013112) box28022_10_gram2 box28022_10_gram3
private theorem box28022_10_gram1_checked : box28022_10_gram1.checkToFrom row28022Orientation.signs (fun _ => false) box28022_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box28022_10_gram1_run box28022_10_gram1_left_eq box28022_10_gram1_right_eq box28022_10_gram2_checked box28022_10_gram3_checked

private theorem box28022_10_gram6_run : box28022_10_gram0_right.bind (run row28022Orientation.signs 0 0x0) = box28022_10_gram0_right :=
  run_from_zero row28022Orientation.signs 0 box28022_10_gram0_right

private def box28022_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_10_gram0_right 0 0 1 11 (84083465432441) false).map Grid.toRows)
private def box28022_10_gram6_left : Option (Grid 12) := box28022_10_gram6_leftRows.map Grid.ofRows
private theorem box28022_10_gram6_left_eq : splitChild? row28022Orientation.signs box28022_10_gram0_right 0 0 1 11 (84083465432441) false = box28022_10_gram6_left := by decide +kernel

private def box28022_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_10_gram0_right 0 0 1 11 (84083465432441) true).map Grid.toRows)
private def box28022_10_gram6_right : Option (Grid 12) := box28022_10_gram6_rightRows.map Grid.ofRows
private theorem box28022_10_gram6_right_eq : splitChild? row28022Orientation.signs box28022_10_gram0_right 0 0 1 11 (84083465432441) true = box28022_10_gram6_right := by decide +kernel

private def box28022_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_10_gram6_left.bind (run row28022Orientation.signs 31 0xa287a864a264a65365b1b6916591829195b091b0b6906590429021909260b13063b460b4b04350b1b691b091b481b490943084938193b093908398b1b091))).map Grid.toRows)
private def box28022_10_gram7_run0 : Option (Grid 12) := box28022_10_gram7_run0Rows.map Grid.ofRows
private theorem box28022_10_gram7_run0_eq : (box28022_10_gram6_left.bind (run row28022Orientation.signs 31 0xa287a864a264a65365b1b6916591829195b091b0b6906590429021909260b13063b460b4b04350b1b691b091b481b490943084938193b093908398b1b091)) = box28022_10_gram7_run0 := by decide +kernel

private theorem box28022_10_gram7_run : box28022_10_gram6_left.bind (run row28022Orientation.signs 31 0xa287a864a264a65365b1b6916591829195b091b0b6906590429021909260b13063b460b4b04350b1b691b091b481b490943084938193b093908398b1b091) = box28022_10_gram7_run0 :=
  box28022_10_gram7_run0_eq

def box28022_10_gram7 : Tree 12 := .close 31 0xa287a864a264a65365b1b6916591829195b091b0b6906590429021909260b13063b460b4b04350b1b691b091b481b490943084938193b093908398b1b091
private theorem box28022_10_gram7_checked : box28022_10_gram7.checkToFrom row28022Orientation.signs (fun _ => false) box28022_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box28022_10_gram7_run (by decide +kernel)

private def box28022_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_10_gram6_right.bind (run row28022Orientation.signs 1 0xb195))).map Grid.toRows)
private def box28022_10_gram8_run0 : Option (Grid 12) := box28022_10_gram8_run0Rows.map Grid.ofRows
private theorem box28022_10_gram8_run0_eq : (box28022_10_gram6_right.bind (run row28022Orientation.signs 1 0xb195)) = box28022_10_gram8_run0 := by decide +kernel

private theorem box28022_10_gram8_run : box28022_10_gram6_right.bind (run row28022Orientation.signs 1 0xb195) = box28022_10_gram8_run0 :=
  box28022_10_gram8_run0_eq

private def box28022_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_10_gram8_run0 0 0 3 11 (-70267208676881) false).map Grid.toRows)
private def box28022_10_gram8_left : Option (Grid 12) := box28022_10_gram8_leftRows.map Grid.ofRows
private theorem box28022_10_gram8_left_eq : splitChild? row28022Orientation.signs box28022_10_gram8_run0 0 0 3 11 (-70267208676881) false = box28022_10_gram8_left := by decide +kernel

private def box28022_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_10_gram8_run0 0 0 3 11 (-70267208676881) true).map Grid.toRows)
private def box28022_10_gram8_right : Option (Grid 12) := box28022_10_gram8_rightRows.map Grid.ofRows
private theorem box28022_10_gram8_right_eq : splitChild? row28022Orientation.signs box28022_10_gram8_run0 0 0 3 11 (-70267208676881) true = box28022_10_gram8_right := by decide +kernel

private theorem box28022_10_gram9_run : box28022_10_gram8_left.bind (run row28022Orientation.signs 0 0x0) = box28022_10_gram8_left :=
  run_from_zero row28022Orientation.signs 0 box28022_10_gram8_left

private def box28022_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_10_gram8_left 0 0 1 11 (110310108990419) false).map Grid.toRows)
private def box28022_10_gram9_left : Option (Grid 12) := box28022_10_gram9_leftRows.map Grid.ofRows
private theorem box28022_10_gram9_left_eq : splitChild? row28022Orientation.signs box28022_10_gram8_left 0 0 1 11 (110310108990419) false = box28022_10_gram9_left := by decide +kernel

private def box28022_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_10_gram8_left 0 0 1 11 (110310108990419) true).map Grid.toRows)
private def box28022_10_gram9_right : Option (Grid 12) := box28022_10_gram9_rightRows.map Grid.ofRows
private theorem box28022_10_gram9_right_eq : splitChild? row28022Orientation.signs box28022_10_gram8_left 0 0 1 11 (110310108990419) true = box28022_10_gram9_right := by decide +kernel

private def box28022_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_10_gram9_left.bind (run row28022Orientation.signs 11 0xa640a05365b165915091b481b451549395b1b691b091))).map Grid.toRows)
private def box28022_10_gram10_run0 : Option (Grid 12) := box28022_10_gram10_run0Rows.map Grid.ofRows
private theorem box28022_10_gram10_run0_eq : (box28022_10_gram9_left.bind (run row28022Orientation.signs 11 0xa640a05365b165915091b481b451549395b1b691b091)) = box28022_10_gram10_run0 := by decide +kernel

private theorem box28022_10_gram10_run : box28022_10_gram9_left.bind (run row28022Orientation.signs 11 0xa640a05365b165915091b481b451549395b1b691b091) = box28022_10_gram10_run0 :=
  box28022_10_gram10_run0_eq

private def box28022_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_10_gram10_run0 0 0 3 11 (-93197953583197) false).map Grid.toRows)
private def box28022_10_gram10_left : Option (Grid 12) := box28022_10_gram10_leftRows.map Grid.ofRows
private theorem box28022_10_gram10_left_eq : splitChild? row28022Orientation.signs box28022_10_gram10_run0 0 0 3 11 (-93197953583197) false = box28022_10_gram10_left := by decide +kernel

private def box28022_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_10_gram10_run0 0 0 3 11 (-93197953583197) true).map Grid.toRows)
private def box28022_10_gram10_right : Option (Grid 12) := box28022_10_gram10_rightRows.map Grid.ofRows
private theorem box28022_10_gram10_right_eq : splitChild? row28022Orientation.signs box28022_10_gram10_run0 0 0 3 11 (-93197953583197) true = box28022_10_gram10_right := by decide +kernel

private def box28022_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_10_gram10_left.bind (run row28022Orientation.signs 13 0x65a4a65365a4a6406340609194308493908354b098b3b493b083))).map Grid.toRows)
private def box28022_10_gram11_run0 : Option (Grid 12) := box28022_10_gram11_run0Rows.map Grid.ofRows
private theorem box28022_10_gram11_run0_eq : (box28022_10_gram10_left.bind (run row28022Orientation.signs 13 0x65a4a65365a4a6406340609194308493908354b098b3b493b083)) = box28022_10_gram11_run0 := by decide +kernel

private theorem box28022_10_gram11_run : box28022_10_gram10_left.bind (run row28022Orientation.signs 13 0x65a4a65365a4a6406340609194308493908354b098b3b493b083) = box28022_10_gram11_run0 :=
  box28022_10_gram11_run0_eq

private def box28022_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_10_gram11_run0 0 0 1 11 (97196787211430) false).map Grid.toRows)
private def box28022_10_gram11_left : Option (Grid 12) := box28022_10_gram11_leftRows.map Grid.ofRows
private theorem box28022_10_gram11_left_eq : splitChild? row28022Orientation.signs box28022_10_gram11_run0 0 0 1 11 (97196787211430) false = box28022_10_gram11_left := by decide +kernel

private def box28022_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_10_gram11_run0 0 0 1 11 (97196787211430) true).map Grid.toRows)
private def box28022_10_gram11_right : Option (Grid 12) := box28022_10_gram11_rightRows.map Grid.ofRows
private theorem box28022_10_gram11_right_eq : splitChild? row28022Orientation.signs box28022_10_gram11_run0 0 0 1 11 (97196787211430) true = box28022_10_gram11_right := by decide +kernel

private def box28022_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_10_gram11_left.bind (run row28022Orientation.signs 13 0xa95395b1b69191435341a96494b3a65365b154b1b691b091b481))).map Grid.toRows)
private def box28022_10_gram12_run0 : Option (Grid 12) := box28022_10_gram12_run0Rows.map Grid.ofRows
private theorem box28022_10_gram12_run0_eq : (box28022_10_gram11_left.bind (run row28022Orientation.signs 13 0xa95395b1b69191435341a96494b3a65365b154b1b691b091b481)) = box28022_10_gram12_run0 := by decide +kernel

private theorem box28022_10_gram12_run : box28022_10_gram11_left.bind (run row28022Orientation.signs 13 0xa95395b1b69191435341a96494b3a65365b154b1b691b091b481) = box28022_10_gram12_run0 :=
  box28022_10_gram12_run0_eq

private def box28022_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_10_gram12_run0 0 0 3 11 (-104663326036355) false).map Grid.toRows)
private def box28022_10_gram12_left : Option (Grid 12) := box28022_10_gram12_leftRows.map Grid.ofRows
private theorem box28022_10_gram12_left_eq : splitChild? row28022Orientation.signs box28022_10_gram12_run0 0 0 3 11 (-104663326036355) false = box28022_10_gram12_left := by decide +kernel

private def box28022_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_10_gram12_run0 0 0 3 11 (-104663326036355) true).map Grid.toRows)
private def box28022_10_gram12_right : Option (Grid 12) := box28022_10_gram12_rightRows.map Grid.ofRows
private theorem box28022_10_gram12_right_eq : splitChild? row28022Orientation.signs box28022_10_gram12_run0 0 0 3 11 (-104663326036355) true = box28022_10_gram12_right := by decide +kernel

private def box28022_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_10_gram12_left.bind (run row28022Orientation.signs 22 0x86212190926082a76184a89384938193908391438691a29192602160a1b560b4ba64a96498b394b3b493b083))).map Grid.toRows)
private def box28022_10_gram13_run0 : Option (Grid 12) := box28022_10_gram13_run0Rows.map Grid.ofRows
private theorem box28022_10_gram13_run0_eq : (box28022_10_gram12_left.bind (run row28022Orientation.signs 22 0x86212190926082a76184a89384938193908391438691a29192602160a1b560b4ba64a96498b394b3b493b083)) = box28022_10_gram13_run0 := by decide +kernel

private theorem box28022_10_gram13_run : box28022_10_gram12_left.bind (run row28022Orientation.signs 22 0x86212190926082a76184a89384938193908391438691a29192602160a1b560b4ba64a96498b394b3b493b083) = box28022_10_gram13_run0 :=
  box28022_10_gram13_run0_eq

def box28022_10_gram13 : Tree 12 := .close 22 0x86212190926082a76184a89384938193908391438691a29192602160a1b560b4ba64a96498b394b3b493b083
private theorem box28022_10_gram13_checked : box28022_10_gram13.checkToFrom row28022Orientation.signs (fun _ => false) box28022_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box28022_10_gram13_run (by decide +kernel)

private def box28022_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_10_gram12_right.bind (run row28022Orientation.signs 21 0x906292818261216082a76184a893849391438691a29192602160a1b560b4ba64a96498b394b3b493b043))).map Grid.toRows)
private def box28022_10_gram14_run0 : Option (Grid 12) := box28022_10_gram14_run0Rows.map Grid.ofRows
private theorem box28022_10_gram14_run0_eq : (box28022_10_gram12_right.bind (run row28022Orientation.signs 21 0x906292818261216082a76184a893849391438691a29192602160a1b560b4ba64a96498b394b3b493b043)) = box28022_10_gram14_run0 := by decide +kernel

private theorem box28022_10_gram14_run : box28022_10_gram12_right.bind (run row28022Orientation.signs 21 0x906292818261216082a76184a893849391438691a29192602160a1b560b4ba64a96498b394b3b493b043) = box28022_10_gram14_run0 :=
  box28022_10_gram14_run0_eq

def box28022_10_gram14 : Tree 12 := .close 21 0x906292818261216082a76184a893849391438691a29192602160a1b560b4ba64a96498b394b3b493b043
private theorem box28022_10_gram14_checked : box28022_10_gram14.checkToFrom row28022Orientation.signs (fun _ => false) box28022_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box28022_10_gram14_run (by decide +kernel)

def box28022_10_gram12 : Tree 12 := .split 13 0xa95395b1b69191435341a96494b3a65365b154b1b691b091b481 3 11 (-104663326036355) box28022_10_gram13 box28022_10_gram14
private theorem box28022_10_gram12_checked : box28022_10_gram12.checkToFrom row28022Orientation.signs (fun _ => false) box28022_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box28022_10_gram12_run box28022_10_gram12_left_eq box28022_10_gram12_right_eq box28022_10_gram13_checked box28022_10_gram14_checked

private def box28022_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_10_gram11_right.bind (run row28022Orientation.signs 16 0xa195a953a964a65395b165b1b69163916091b451534191b565a4a65365b154b1))).map Grid.toRows)
private def box28022_10_gram15_run0 : Option (Grid 12) := box28022_10_gram15_run0Rows.map Grid.ofRows
private theorem box28022_10_gram15_run0_eq : (box28022_10_gram11_right.bind (run row28022Orientation.signs 16 0xa195a953a964a65395b165b1b69163916091b451534191b565a4a65365b154b1)) = box28022_10_gram15_run0 := by decide +kernel

private theorem box28022_10_gram15_run : box28022_10_gram11_right.bind (run row28022Orientation.signs 16 0xa195a953a964a65395b165b1b69163916091b451534191b565a4a65365b154b1) = box28022_10_gram15_run0 :=
  box28022_10_gram15_run0_eq

private def box28022_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_10_gram15_run0 0 0 3 11 (-104663326036355) false).map Grid.toRows)
private def box28022_10_gram15_left : Option (Grid 12) := box28022_10_gram15_leftRows.map Grid.ofRows
private theorem box28022_10_gram15_left_eq : splitChild? row28022Orientation.signs box28022_10_gram15_run0 0 0 3 11 (-104663326036355) false = box28022_10_gram15_left := by decide +kernel

private def box28022_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_10_gram15_run0 0 0 3 11 (-104663326036355) true).map Grid.toRows)
private def box28022_10_gram15_right : Option (Grid 12) := box28022_10_gram15_rightRows.map Grid.ofRows
private theorem box28022_10_gram15_right_eq : splitChild? row28022Orientation.signs box28022_10_gram15_run0 0 0 3 11 (-104663326036355) true = box28022_10_gram15_right := by decide +kernel

private def box28022_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_10_gram15_left.bind (run row28022Orientation.signs 30 0x906260919281823082a76184a89384938193809391839083a9538691a29195b092602160a1b560b4a96498b394b380b3ba93b493b083b0435091b431))).map Grid.toRows)
private def box28022_10_gram16_run0 : Option (Grid 12) := box28022_10_gram16_run0Rows.map Grid.ofRows
private theorem box28022_10_gram16_run0_eq : (box28022_10_gram15_left.bind (run row28022Orientation.signs 30 0x906260919281823082a76184a89384938193809391839083a9538691a29195b092602160a1b560b4a96498b394b380b3ba93b493b083b0435091b431)) = box28022_10_gram16_run0 := by decide +kernel

private theorem box28022_10_gram16_run : box28022_10_gram15_left.bind (run row28022Orientation.signs 30 0x906260919281823082a76184a89384938193809391839083a9538691a29195b092602160a1b560b4a96498b394b380b3ba93b493b083b0435091b431) = box28022_10_gram16_run0 :=
  box28022_10_gram16_run0_eq

def box28022_10_gram16 : Tree 12 := .close 30 0x906260919281823082a76184a89384938193809391839083a9538691a29195b092602160a1b560b4a96498b394b380b3ba93b493b083b0435091b431
private theorem box28022_10_gram16_checked : box28022_10_gram16.checkToFrom row28022Orientation.signs (fun _ => false) box28022_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box28022_10_gram16_run (by decide +kernel)

private def box28022_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_10_gram15_right.bind (run row28022Orientation.signs 23 0x8621219082a78691a2919261a1b56184ba93a8938493908391438691216060b4a964a9b398b394b3b083ba53ba51))).map Grid.toRows)
private def box28022_10_gram17_run0 : Option (Grid 12) := box28022_10_gram17_run0Rows.map Grid.ofRows
private theorem box28022_10_gram17_run0_eq : (box28022_10_gram15_right.bind (run row28022Orientation.signs 23 0x8621219082a78691a2919261a1b56184ba93a8938493908391438691216060b4a964a9b398b394b3b083ba53ba51)) = box28022_10_gram17_run0 := by decide +kernel

private theorem box28022_10_gram17_run : box28022_10_gram15_right.bind (run row28022Orientation.signs 23 0x8621219082a78691a2919261a1b56184ba93a8938493908391438691216060b4a964a9b398b394b3b083ba53ba51) = box28022_10_gram17_run0 :=
  box28022_10_gram17_run0_eq

def box28022_10_gram17 : Tree 12 := .close 23 0x8621219082a78691a2919261a1b56184ba93a8938493908391438691216060b4a964a9b398b394b3b083ba53ba51
private theorem box28022_10_gram17_checked : box28022_10_gram17.checkToFrom row28022Orientation.signs (fun _ => false) box28022_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box28022_10_gram17_run (by decide +kernel)

def box28022_10_gram15 : Tree 12 := .split 16 0xa195a953a964a65395b165b1b69163916091b451534191b565a4a65365b154b1 3 11 (-104663326036355) box28022_10_gram16 box28022_10_gram17
private theorem box28022_10_gram15_checked : box28022_10_gram15.checkToFrom row28022Orientation.signs (fun _ => false) box28022_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box28022_10_gram15_run box28022_10_gram15_left_eq box28022_10_gram15_right_eq box28022_10_gram16_checked box28022_10_gram17_checked

def box28022_10_gram11 : Tree 12 := .split 13 0x65a4a65365a4a6406340609194308493908354b098b3b493b083 1 11 (97196787211430) box28022_10_gram12 box28022_10_gram15
private theorem box28022_10_gram11_checked : box28022_10_gram11.checkToFrom row28022Orientation.signs (fun _ => false) box28022_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box28022_10_gram11_run box28022_10_gram11_left_eq box28022_10_gram11_right_eq box28022_10_gram12_checked box28022_10_gram15_checked

private def box28022_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_10_gram10_right.bind (run row28022Orientation.signs 15 0x63b465a4a65365b165a461848691b45154b063b963b498b3b493b053b043))).map Grid.toRows)
private def box28022_10_gram18_run0 : Option (Grid 12) := box28022_10_gram18_run0Rows.map Grid.ofRows
private theorem box28022_10_gram18_run0_eq : (box28022_10_gram10_right.bind (run row28022Orientation.signs 15 0x63b465a4a65365b165a461848691b45154b063b963b498b3b493b053b043)) = box28022_10_gram18_run0 := by decide +kernel

private theorem box28022_10_gram18_run : box28022_10_gram10_right.bind (run row28022Orientation.signs 15 0x63b465a4a65365b165a461848691b45154b063b963b498b3b493b053b043) = box28022_10_gram18_run0 :=
  box28022_10_gram18_run0_eq

private def box28022_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_10_gram18_run0 0 0 1 11 (97196787211430) false).map Grid.toRows)
private def box28022_10_gram18_left : Option (Grid 12) := box28022_10_gram18_leftRows.map Grid.ofRows
private theorem box28022_10_gram18_left_eq : splitChild? row28022Orientation.signs box28022_10_gram18_run0 0 0 1 11 (97196787211430) false = box28022_10_gram18_left := by decide +kernel

private def box28022_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_10_gram18_run0 0 0 1 11 (97196787211430) true).map Grid.toRows)
private def box28022_10_gram18_right : Option (Grid 12) := box28022_10_gram18_rightRows.map Grid.ofRows
private theorem box28022_10_gram18_right_eq : splitChild? row28022Orientation.signs box28022_10_gram18_run0 0 0 1 11 (97196787211430) true = box28022_10_gram18_right := by decide +kernel

private def box28022_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_10_gram18_left.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_10_gram19_run0 : Option (Grid 12) := box28022_10_gram19_run0Rows.map Grid.ofRows
private theorem box28022_10_gram19_run0_eq : (box28022_10_gram18_left.bind (run row28022Orientation.signs 1 0xb031)) = box28022_10_gram19_run0 := by decide +kernel

private theorem box28022_10_gram19_run : box28022_10_gram18_left.bind (run row28022Orientation.signs 1 0xb031) = box28022_10_gram19_run0 :=
  box28022_10_gram19_run0_eq

def box28022_10_gram19 : Tree 12 := .close 1 0xb031
private theorem box28022_10_gram19_checked : box28022_10_gram19.checkToFrom row28022Orientation.signs (fun _ => false) box28022_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box28022_10_gram19_run (by decide +kernel)

private def box28022_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_10_gram18_right.bind (run row28022Orientation.signs 32 0x50a4a06254b1a291509195b0a140b43060baa6b4a0b460b4ba53a953b0539053a062b451534154a0ba40a340a6b4ba53a062a29150919261534195b02160b430a6b4a0b460b4ba53b05354b1b6915091ba5195b0b430a1956184a953b053914395b150b18691b0916091534191b5a96494b3a653b05365b154b150b1b691b451))).map Grid.toRows)
private def box28022_10_gram20_run0 : Option (Grid 12) := box28022_10_gram20_run0Rows.map Grid.ofRows
private theorem box28022_10_gram20_run0_eq : (box28022_10_gram18_right.bind (run row28022Orientation.signs 32 0x50a4a06254b1a291509195b0a140b43060baa6b4a0b460b4ba53a953b0539053a062b451534154a0ba40a340a6b4ba53a062a29150919261534195b02160b430a6b4a0b460b4ba53b05354b1b6915091ba5195b0b430a1956184a953b053914395b150b18691b0916091534191b5a96494b3a653b05365b154b150b1b691b451)) = box28022_10_gram20_run0 := by decide +kernel

private def box28022_10_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_10_gram20_run0.bind (run row28022Orientation.signs 32 0x50a4a06254b1a291509195b0a140b43060baa6b4a0b460b4ba53a953b0539053a062b451534154a0ba40a340a6b4ba53a062a29150919261534195b02160b430))).map Grid.toRows)
private def box28022_10_gram20_run32 : Option (Grid 12) := box28022_10_gram20_run32Rows.map Grid.ofRows
private theorem box28022_10_gram20_run32_eq : (box28022_10_gram20_run0.bind (run row28022Orientation.signs 32 0x50a4a06254b1a291509195b0a140b43060baa6b4a0b460b4ba53a953b0539053a062b451534154a0ba40a340a6b4ba53a062a29150919261534195b02160b430)) = box28022_10_gram20_run32 := by decide +kernel

private theorem box28022_10_gram20_run : box28022_10_gram18_right.bind (run row28022Orientation.signs 64 0x50a4a06254b1a291509195b0a140b43060baa6b4a0b460b4ba53a953b0539053a062b451534154a0ba40a340a6b4ba53a062a29150919261534195b02160b430a6b4a0b460b4ba53b05354b1b6915091ba5195b0b430a1956184a953b053914395b150b18691b0916091534191b5a96494b3a653b05365b154b150b1b691b451) = box28022_10_gram20_run32 :=
  run_from_eq row28022Orientation.signs 32 32 0x50a4a06254b1a291509195b0a140b43060baa6b4a0b460b4ba53a953b0539053a062b451534154a0ba40a340a6b4ba53a062a29150919261534195b02160b430a6b4a0b460b4ba53b05354b1b6915091ba5195b0b430a1956184a953b053914395b150b18691b0916091534191b5a96494b3a653b05365b154b150b1b691b451 box28022_10_gram20_run0_eq (box28022_10_gram20_run32_eq)

def box28022_10_gram20 : Tree 12 := .close 64 0x50a4a06254b1a291509195b0a140b43060baa6b4a0b460b4ba53a953b0539053a062b451534154a0ba40a340a6b4ba53a062a29150919261534195b02160b430a6b4a0b460b4ba53b05354b1b6915091ba5195b0b430a1956184a953b053914395b150b18691b0916091534191b5a96494b3a653b05365b154b150b1b691b451
private theorem box28022_10_gram20_checked : box28022_10_gram20.checkToFrom row28022Orientation.signs (fun _ => false) box28022_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box28022_10_gram20_run (by decide +kernel)

def box28022_10_gram18 : Tree 12 := .split 15 0x63b465a4a65365b165a461848691b45154b063b963b498b3b493b053b043 1 11 (97196787211430) box28022_10_gram19 box28022_10_gram20
private theorem box28022_10_gram18_checked : box28022_10_gram18.checkToFrom row28022Orientation.signs (fun _ => false) box28022_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box28022_10_gram18_run box28022_10_gram18_left_eq box28022_10_gram18_right_eq box28022_10_gram19_checked box28022_10_gram20_checked

def box28022_10_gram10 : Tree 12 := .split 11 0xa640a05365b165915091b481b451549395b1b691b091 3 11 (-93197953583197) box28022_10_gram11 box28022_10_gram18
private theorem box28022_10_gram10_checked : box28022_10_gram10.checkToFrom row28022Orientation.signs (fun _ => false) box28022_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box28022_10_gram10_run box28022_10_gram10_left_eq box28022_10_gram10_right_eq box28022_10_gram11_checked box28022_10_gram18_checked

private def box28022_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_10_gram9_right.bind (run row28022Orientation.signs 32 0xa062a691a291a091a96192612160a695a19560b465a46184a964b493a953a65395b165b1b691869165915491b391b091a951b451a640b195639484935493a05395b1609150919831943191b5b19595b1b051))).map Grid.toRows)
private def box28022_10_gram21_run0 : Option (Grid 12) := box28022_10_gram21_run0Rows.map Grid.ofRows
private theorem box28022_10_gram21_run0_eq : (box28022_10_gram9_right.bind (run row28022Orientation.signs 32 0xa062a691a291a091a96192612160a695a19560b465a46184a964b493a953a65395b165b1b691869165915491b391b091a951b451a640b195639484935493a05395b1609150919831943191b5b19595b1b051)) = box28022_10_gram21_run0 := by decide +kernel

private def box28022_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_10_gram21_run0.bind (run row28022Orientation.signs 9 0xa062a691a291a091a96192612160a695a195))).map Grid.toRows)
private def box28022_10_gram21_run32 : Option (Grid 12) := box28022_10_gram21_run32Rows.map Grid.ofRows
private theorem box28022_10_gram21_run32_eq : (box28022_10_gram21_run0.bind (run row28022Orientation.signs 9 0xa062a691a291a091a96192612160a695a195)) = box28022_10_gram21_run32 := by decide +kernel

private theorem box28022_10_gram21_run : box28022_10_gram9_right.bind (run row28022Orientation.signs 41 0xa062a691a291a091a96192612160a695a19560b465a46184a964b493a953a65395b165b1b691869165915491b391b091a951b451a640b195639484935493a05395b1609150919831943191b5b19595b1b051) = box28022_10_gram21_run32 :=
  run_from_eq row28022Orientation.signs 32 9 0xa062a691a291a091a96192612160a695a19560b465a46184a964b493a953a65395b165b1b691869165915491b391b091a951b451a640b195639484935493a05395b1609150919831943191b5b19595b1b051 box28022_10_gram21_run0_eq (box28022_10_gram21_run32_eq)

def box28022_10_gram21 : Tree 12 := .close 41 0xa062a691a291a091a96192612160a695a19560b465a46184a964b493a953a65395b165b1b691869165915491b391b091a951b451a640b195639484935493a05395b1609150919831943191b5b19595b1b051
private theorem box28022_10_gram21_checked : box28022_10_gram21.checkToFrom row28022Orientation.signs (fun _ => false) box28022_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box28022_10_gram21_run (by decide +kernel)

def box28022_10_gram9 : Tree 12 := .split 0 0x0 1 11 (110310108990419) box28022_10_gram10 box28022_10_gram21
private theorem box28022_10_gram9_checked : box28022_10_gram9.checkToFrom row28022Orientation.signs (fun _ => false) box28022_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box28022_10_gram9_run box28022_10_gram9_left_eq box28022_10_gram9_right_eq box28022_10_gram10_checked box28022_10_gram21_checked

private def box28022_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_10_gram8_right.bind (run row28022Orientation.signs 32 0xa0727062a2917681926171902190a140712071ba70ba97b871b8b7a8a287a087b19561846084a964a864a9b3a8b380b395a3ba53b053a691869192618261504154a02160b398a1b5a0b46184a964a9b398b3b493b083ba5386916091a640a140a9b8b398a0b46184a8b398b3b493b083ba5350b18691b39898b3b093b483b083))).map Grid.toRows)
private def box28022_10_gram22_run0 : Option (Grid 12) := box28022_10_gram22_run0Rows.map Grid.ofRows
private theorem box28022_10_gram22_run0_eq : (box28022_10_gram8_right.bind (run row28022Orientation.signs 32 0xa0727062a2917681926171902190a140712071ba70ba97b871b8b7a8a287a087b19561846084a964a864a9b3a8b380b395a3ba53b053a691869192618261504154a02160b398a1b5a0b46184a964a9b398b3b493b083ba5386916091a640a140a9b8b398a0b46184a8b398b3b493b083ba5350b18691b39898b3b093b483b083)) = box28022_10_gram22_run0 := by decide +kernel

private def box28022_10_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_10_gram22_run0.bind (run row28022Orientation.signs 32 0xa0727062a2917681926171902190a140712071ba70ba97b871b8b7a8a287a087b19561846084a964a864a9b3a8b380b395a3ba53b053a6918691926182615041))).map Grid.toRows)
private def box28022_10_gram22_run32 : Option (Grid 12) := box28022_10_gram22_run32Rows.map Grid.ofRows
private theorem box28022_10_gram22_run32_eq : (box28022_10_gram22_run0.bind (run row28022Orientation.signs 32 0xa0727062a2917681926171902190a140712071ba70ba97b871b8b7a8a287a087b19561846084a964a864a9b3a8b380b395a3ba53b053a6918691926182615041)) = box28022_10_gram22_run32 := by decide +kernel

private theorem box28022_10_gram22_run : box28022_10_gram8_right.bind (run row28022Orientation.signs 64 0xa0727062a2917681926171902190a140712071ba70ba97b871b8b7a8a287a087b19561846084a964a864a9b3a8b380b395a3ba53b053a691869192618261504154a02160b398a1b5a0b46184a964a9b398b3b493b083ba5386916091a640a140a9b8b398a0b46184a8b398b3b493b083ba5350b18691b39898b3b093b483b083) = box28022_10_gram22_run32 :=
  run_from_eq row28022Orientation.signs 32 32 0xa0727062a2917681926171902190a140712071ba70ba97b871b8b7a8a287a087b19561846084a964a864a9b3a8b380b395a3ba53b053a691869192618261504154a02160b398a1b5a0b46184a964a9b398b3b493b083ba5386916091a640a140a9b8b398a0b46184a8b398b3b493b083ba5350b18691b39898b3b093b483b083 box28022_10_gram22_run0_eq (box28022_10_gram22_run32_eq)

def box28022_10_gram22 : Tree 12 := .close 64 0xa0727062a2917681926171902190a140712071ba70ba97b871b8b7a8a287a087b19561846084a964a864a9b3a8b380b395a3ba53b053a691869192618261504154a02160b398a1b5a0b46184a964a9b398b3b493b083ba5386916091a640a140a9b8b398a0b46184a8b398b3b493b083ba5350b18691b39898b3b093b483b083
private theorem box28022_10_gram22_checked : box28022_10_gram22.checkToFrom row28022Orientation.signs (fun _ => false) box28022_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box28022_10_gram22_run (by decide +kernel)

def box28022_10_gram8 : Tree 12 := .split 1 0xb195 3 11 (-70267208676881) box28022_10_gram9 box28022_10_gram22
private theorem box28022_10_gram8_checked : box28022_10_gram8.checkToFrom row28022Orientation.signs (fun _ => false) box28022_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box28022_10_gram8_run box28022_10_gram8_left_eq box28022_10_gram8_right_eq box28022_10_gram9_checked box28022_10_gram22_checked

def box28022_10_gram6 : Tree 12 := .split 0 0x0 1 11 (84083465432441) box28022_10_gram7 box28022_10_gram8
private theorem box28022_10_gram6_checked : box28022_10_gram6.checkToFrom row28022Orientation.signs (fun _ => false) box28022_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box28022_10_gram6_run box28022_10_gram6_left_eq box28022_10_gram6_right_eq box28022_10_gram7_checked box28022_10_gram8_checked

def box28022_10_gram0 : Tree 12 := .split 7 0x6340a153a053a043869160918640 3 11 (-116128698489512) box28022_10_gram1 box28022_10_gram6
private theorem box28022_10_gram0_checked : box28022_10_gram0.checkToFrom row28022Orientation.signs (fun _ => false) box28022_10_start = true :=
  Tree.checkToFrom_split_eq box28022_10_gram0_run box28022_10_gram0_left_eq box28022_10_gram0_right_eq box28022_10_gram1_checked box28022_10_gram6_checked

def box28022_10 : CoherenceTree 12 := .box box28022_10_gram0

theorem box28022_10_checked : box28022_10.withAngles row28022Pattern row28022Orientation.signs row28022Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28022Pattern) (s := row28022Orientation.signs) (cuts := row28022Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box28022_10_gram0)
    box28022_10_start_eq box28022_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
