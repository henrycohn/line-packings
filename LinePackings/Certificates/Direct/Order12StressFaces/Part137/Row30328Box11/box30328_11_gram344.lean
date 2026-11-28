module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.Bounds

/-! # Gram checks for row 30328 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_11_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram280_right.bind (run row30328Orientation.signs 6 0x72a6a6b7ba7575a665b765a7))).map Grid.toRows)
private def box30328_11_gram344_run0 : Option (Grid 12) := box30328_11_gram344_run0Rows.map Grid.ofRows
private theorem box30328_11_gram344_run0_eq : (box30328_11_gram280_right.bind (run row30328Orientation.signs 6 0x72a6a6b7ba7575a665b765a7)) = box30328_11_gram344_run0 := by decide +kernel

private theorem box30328_11_gram344_run : box30328_11_gram280_right.bind (run row30328Orientation.signs 6 0x72a6a6b7ba7575a665b765a7) = box30328_11_gram344_run0 :=
  box30328_11_gram344_run0_eq

private def box30328_11_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram344_run0 0 0 0 5 (159384271114961) false).map Grid.toRows)
private def box30328_11_gram344_left : Option (Grid 12) := box30328_11_gram344_leftRows.map Grid.ofRows
private theorem box30328_11_gram344_left_eq : splitChild? row30328Orientation.signs box30328_11_gram344_run0 0 0 0 5 (159384271114961) false = box30328_11_gram344_left := by decide +kernel

private def box30328_11_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram344_run0 0 0 0 5 (159384271114961) true).map Grid.toRows)
private def box30328_11_gram344_right : Option (Grid 12) := box30328_11_gram344_rightRows.map Grid.ofRows
private theorem box30328_11_gram344_right_eq : splitChild? row30328Orientation.signs box30328_11_gram344_run0 0 0 0 5 (159384271114961) true = box30328_11_gram344_right := by decide +kernel

private theorem box30328_11_gram345_run : box30328_11_gram344_left.bind (run row30328Orientation.signs 0 0x0) = box30328_11_gram344_left :=
  run_from_zero row30328Orientation.signs 0 box30328_11_gram344_left

private def box30328_11_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram344_left 0 0 0 7 (159384271114961) false).map Grid.toRows)
private def box30328_11_gram345_left : Option (Grid 12) := box30328_11_gram345_leftRows.map Grid.ofRows
private theorem box30328_11_gram345_left_eq : splitChild? row30328Orientation.signs box30328_11_gram344_left 0 0 0 7 (159384271114961) false = box30328_11_gram345_left := by decide +kernel

private def box30328_11_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram344_left 0 0 0 7 (159384271114961) true).map Grid.toRows)
private def box30328_11_gram345_right : Option (Grid 12) := box30328_11_gram345_rightRows.map Grid.ofRows
private theorem box30328_11_gram345_right_eq : splitChild? row30328Orientation.signs box30328_11_gram344_left 0 0 0 7 (159384271114961) true = box30328_11_gram345_right := by decide +kernel

private theorem box30328_11_gram346_run : box30328_11_gram345_left.bind (run row30328Orientation.signs 0 0x0) = box30328_11_gram345_left :=
  run_from_zero row30328Orientation.signs 0 box30328_11_gram345_left

private def box30328_11_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram345_left 0 0 5 7 (-76888298426220) false).map Grid.toRows)
private def box30328_11_gram346_left : Option (Grid 12) := box30328_11_gram346_leftRows.map Grid.ofRows
private theorem box30328_11_gram346_left_eq : splitChild? row30328Orientation.signs box30328_11_gram345_left 0 0 5 7 (-76888298426220) false = box30328_11_gram346_left := by decide +kernel

private def box30328_11_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram345_left 0 0 5 7 (-76888298426220) true).map Grid.toRows)
private def box30328_11_gram346_right : Option (Grid 12) := box30328_11_gram346_rightRows.map Grid.ofRows
private theorem box30328_11_gram346_right_eq : splitChild? row30328Orientation.signs box30328_11_gram345_left 0 0 5 7 (-76888298426220) true = box30328_11_gram346_right := by decide +kernel

private def box30328_11_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram346_left.bind (run row30328Orientation.signs 9 0xb2a672a680736052a6b765b7b3a787b5ba75))).map Grid.toRows)
private def box30328_11_gram347_run0 : Option (Grid 12) := box30328_11_gram347_run0Rows.map Grid.ofRows
private theorem box30328_11_gram347_run0_eq : (box30328_11_gram346_left.bind (run row30328Orientation.signs 9 0xb2a672a680736052a6b765b7b3a787b5ba75)) = box30328_11_gram347_run0 := by decide +kernel

private theorem box30328_11_gram347_run : box30328_11_gram346_left.bind (run row30328Orientation.signs 9 0xb2a672a680736052a6b765b7b3a787b5ba75) = box30328_11_gram347_run0 :=
  box30328_11_gram347_run0_eq

private def box30328_11_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram347_run0 0 0 0 5 (136074157382387) false).map Grid.toRows)
private def box30328_11_gram347_left : Option (Grid 12) := box30328_11_gram347_leftRows.map Grid.ofRows
private theorem box30328_11_gram347_left_eq : splitChild? row30328Orientation.signs box30328_11_gram347_run0 0 0 0 5 (136074157382387) false = box30328_11_gram347_left := by decide +kernel

private def box30328_11_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram347_run0 0 0 0 5 (136074157382387) true).map Grid.toRows)
private def box30328_11_gram347_right : Option (Grid 12) := box30328_11_gram347_rightRows.map Grid.ofRows
private theorem box30328_11_gram347_right_eq : splitChild? row30328Orientation.signs box30328_11_gram347_run0 0 0 0 5 (136074157382387) true = box30328_11_gram347_right := by decide +kernel

private def box30328_11_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram347_left.bind (run row30328Orientation.signs 23 0x60756073706363726052321063b86587b38772858675318081508730821080528230321082b63180865081502150))).map Grid.toRows)
private def box30328_11_gram348_run0 : Option (Grid 12) := box30328_11_gram348_run0Rows.map Grid.ofRows
private theorem box30328_11_gram348_run0_eq : (box30328_11_gram347_left.bind (run row30328Orientation.signs 23 0x60756073706363726052321063b86587b38772858675318081508730821080528230321082b63180865081502150)) = box30328_11_gram348_run0 := by decide +kernel

private theorem box30328_11_gram348_run : box30328_11_gram347_left.bind (run row30328Orientation.signs 23 0x60756073706363726052321063b86587b38772858675318081508730821080528230321082b63180865081502150) = box30328_11_gram348_run0 :=
  box30328_11_gram348_run0_eq

def box30328_11_gram348 : Tree 12 := .close 23 0x60756073706363726052321063b86587b38772858675318081508730821080528230321082b63180865081502150
private theorem box30328_11_gram348_checked : box30328_11_gram348.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram347_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram348_run (by decide +kernel)

private def box30328_11_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram347_right.bind (run row30328Orientation.signs 15 0xb8738760873080528250821082b680528650821082b66052865081502150))).map Grid.toRows)
private def box30328_11_gram349_run0 : Option (Grid 12) := box30328_11_gram349_run0Rows.map Grid.ofRows
private theorem box30328_11_gram349_run0_eq : (box30328_11_gram347_right.bind (run row30328Orientation.signs 15 0xb8738760873080528250821082b680528650821082b66052865081502150)) = box30328_11_gram349_run0 := by decide +kernel

private theorem box30328_11_gram349_run : box30328_11_gram347_right.bind (run row30328Orientation.signs 15 0xb8738760873080528250821082b680528650821082b66052865081502150) = box30328_11_gram349_run0 :=
  box30328_11_gram349_run0_eq

def box30328_11_gram349 : Tree 12 := .close 15 0xb8738760873080528250821082b680528650821082b66052865081502150
private theorem box30328_11_gram349_checked : box30328_11_gram349.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram347_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram349_run (by decide +kernel)

def box30328_11_gram347 : Tree 12 := .split 9 0xb2a672a680736052a6b765b7b3a787b5ba75 0 5 (136074157382387) box30328_11_gram348 box30328_11_gram349
private theorem box30328_11_gram347_checked : box30328_11_gram347.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram346_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram347_run box30328_11_gram347_left_eq box30328_11_gram347_right_eq box30328_11_gram348_checked box30328_11_gram349_checked

private def box30328_11_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram346_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_11_gram350_run0 : Option (Grid 12) := box30328_11_gram350_run0Rows.map Grid.ofRows
private theorem box30328_11_gram350_run0_eq : (box30328_11_gram346_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_11_gram350_run0 := by decide +kernel

private theorem box30328_11_gram350_run : box30328_11_gram346_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_11_gram350_run0 :=
  box30328_11_gram350_run0_eq

def box30328_11_gram350 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_11_gram350_checked : box30328_11_gram350.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram346_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram350_run (by decide +kernel)

def box30328_11_gram346 : Tree 12 := .split 0 0x0 5 7 (-76888298426220) box30328_11_gram347 box30328_11_gram350
private theorem box30328_11_gram346_checked : box30328_11_gram346.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram345_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram346_run box30328_11_gram346_left_eq box30328_11_gram346_right_eq box30328_11_gram347_checked box30328_11_gram350_checked

private def box30328_11_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram345_right.bind (run row30328Orientation.signs 16 0xa07370a2a072a2307230a32032a7a073a372a32072a6a073a672a37232707230))).map Grid.toRows)
private def box30328_11_gram351_run0 : Option (Grid 12) := box30328_11_gram351_run0Rows.map Grid.ofRows
private theorem box30328_11_gram351_run0_eq : (box30328_11_gram345_right.bind (run row30328Orientation.signs 16 0xa07370a2a072a2307230a32032a7a073a372a32072a6a073a672a37232707230)) = box30328_11_gram351_run0 := by decide +kernel

private theorem box30328_11_gram351_run : box30328_11_gram345_right.bind (run row30328Orientation.signs 16 0xa07370a2a072a2307230a32032a7a073a372a32072a6a073a672a37232707230) = box30328_11_gram351_run0 :=
  box30328_11_gram351_run0_eq

def box30328_11_gram351 : Tree 12 := .close 16 0xa07370a2a072a2307230a32032a7a073a372a32072a6a073a672a37232707230
private theorem box30328_11_gram351_checked : box30328_11_gram351.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram345_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram351_run (by decide +kernel)

def box30328_11_gram345 : Tree 12 := .split 0 0x0 0 7 (159384271114961) box30328_11_gram346 box30328_11_gram351
private theorem box30328_11_gram345_checked : box30328_11_gram345.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram344_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram345_run box30328_11_gram345_left_eq box30328_11_gram345_right_eq box30328_11_gram346_checked box30328_11_gram351_checked

private def box30328_11_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram344_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_11_gram352_run0 : Option (Grid 12) := box30328_11_gram352_run0Rows.map Grid.ofRows
private theorem box30328_11_gram352_run0_eq : (box30328_11_gram344_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_11_gram352_run0 := by decide +kernel

private theorem box30328_11_gram352_run : box30328_11_gram344_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_11_gram352_run0 :=
  box30328_11_gram352_run0_eq

private def box30328_11_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram352_run0 0 0 0 7 (159384271114961) false).map Grid.toRows)
private def box30328_11_gram352_left : Option (Grid 12) := box30328_11_gram352_leftRows.map Grid.ofRows
private theorem box30328_11_gram352_left_eq : splitChild? row30328Orientation.signs box30328_11_gram352_run0 0 0 0 7 (159384271114961) false = box30328_11_gram352_left := by decide +kernel

private def box30328_11_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram352_run0 0 0 0 7 (159384271114961) true).map Grid.toRows)
private def box30328_11_gram352_right : Option (Grid 12) := box30328_11_gram352_rightRows.map Grid.ofRows
private theorem box30328_11_gram352_right_eq : splitChild? row30328Orientation.signs box30328_11_gram352_run0 0 0 0 7 (159384271114961) true = box30328_11_gram352_right := by decide +kernel

private theorem box30328_11_gram353_run : box30328_11_gram352_left.bind (run row30328Orientation.signs 0 0x0) = box30328_11_gram352_left :=
  run_from_zero row30328Orientation.signs 0 box30328_11_gram352_left

private def box30328_11_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram352_left 0 0 5 7 (-76888298426220) false).map Grid.toRows)
private def box30328_11_gram353_left : Option (Grid 12) := box30328_11_gram353_leftRows.map Grid.ofRows
private theorem box30328_11_gram353_left_eq : splitChild? row30328Orientation.signs box30328_11_gram352_left 0 0 5 7 (-76888298426220) false = box30328_11_gram353_left := by decide +kernel

private def box30328_11_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram352_left 0 0 5 7 (-76888298426220) true).map Grid.toRows)
private def box30328_11_gram353_right : Option (Grid 12) := box30328_11_gram353_rightRows.map Grid.ofRows
private theorem box30328_11_gram353_right_eq : splitChild? row30328Orientation.signs box30328_11_gram352_left 0 0 5 7 (-76888298426220) true = box30328_11_gram353_right := by decide +kernel

private def box30328_11_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram353_left.bind (run row30328Orientation.signs 9 0xb2a680736052a6b765b7a3b7b3a787b5ba75))).map Grid.toRows)
private def box30328_11_gram354_run0 : Option (Grid 12) := box30328_11_gram354_run0Rows.map Grid.ofRows
private theorem box30328_11_gram354_run0_eq : (box30328_11_gram353_left.bind (run row30328Orientation.signs 9 0xb2a680736052a6b765b7a3b7b3a787b5ba75)) = box30328_11_gram354_run0 := by decide +kernel

private theorem box30328_11_gram354_run : box30328_11_gram353_left.bind (run row30328Orientation.signs 9 0xb2a680736052a6b765b7a3b7b3a787b5ba75) = box30328_11_gram354_run0 :=
  box30328_11_gram354_run0_eq

private def box30328_11_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram354_run0 0 0 0 5 (182694384847535) false).map Grid.toRows)
private def box30328_11_gram354_left : Option (Grid 12) := box30328_11_gram354_leftRows.map Grid.ofRows
private theorem box30328_11_gram354_left_eq : splitChild? row30328Orientation.signs box30328_11_gram354_run0 0 0 0 5 (182694384847535) false = box30328_11_gram354_left := by decide +kernel

private def box30328_11_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram354_run0 0 0 0 5 (182694384847535) true).map Grid.toRows)
private def box30328_11_gram354_right : Option (Grid 12) := box30328_11_gram354_rightRows.map Grid.ofRows
private theorem box30328_11_gram354_right_eq : splitChild? row30328Orientation.signs box30328_11_gram354_run0 0 0 0 5 (182694384847535) true = box30328_11_gram354_right := by decide +kernel

private def box30328_11_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram354_left.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_11_gram355_run0 : Option (Grid 12) := box30328_11_gram355_run0Rows.map Grid.ofRows
private theorem box30328_11_gram355_run0_eq : (box30328_11_gram354_left.bind (run row30328Orientation.signs 1 0x6052)) = box30328_11_gram355_run0 := by decide +kernel

private theorem box30328_11_gram355_run : box30328_11_gram354_left.bind (run row30328Orientation.signs 1 0x6052) = box30328_11_gram355_run0 :=
  box30328_11_gram355_run0_eq

private def box30328_11_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram355_run0 0 0 0 7 (136074157382387) false).map Grid.toRows)
private def box30328_11_gram355_left : Option (Grid 12) := box30328_11_gram355_leftRows.map Grid.ofRows
private theorem box30328_11_gram355_left_eq : splitChild? row30328Orientation.signs box30328_11_gram355_run0 0 0 0 7 (136074157382387) false = box30328_11_gram355_left := by decide +kernel

private def box30328_11_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram355_run0 0 0 0 7 (136074157382387) true).map Grid.toRows)
private def box30328_11_gram355_right : Option (Grid 12) := box30328_11_gram355_rightRows.map Grid.ofRows
private theorem box30328_11_gram355_right_eq : splitChild? row30328Orientation.signs box30328_11_gram355_run0 0 0 0 7 (136074157382387) true = box30328_11_gram355_right := by decide +kernel

private def box30328_11_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram355_left.bind (run row30328Orientation.signs 9 0x763063b8b376637063b8637272a086703270))).map Grid.toRows)
private def box30328_11_gram356_run0 : Option (Grid 12) := box30328_11_gram356_run0Rows.map Grid.ofRows
private theorem box30328_11_gram356_run0_eq : (box30328_11_gram355_left.bind (run row30328Orientation.signs 9 0x763063b8b376637063b8637272a086703270)) = box30328_11_gram356_run0 := by decide +kernel

private theorem box30328_11_gram356_run : box30328_11_gram355_left.bind (run row30328Orientation.signs 9 0x763063b8b376637063b8637272a086703270) = box30328_11_gram356_run0 :=
  box30328_11_gram356_run0_eq

def box30328_11_gram356 : Tree 12 := .close 9 0x763063b8b376637063b8637272a086703270
private theorem box30328_11_gram356_checked : box30328_11_gram356.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram355_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram356_run (by decide +kernel)

private def box30328_11_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram355_right.bind (run row30328Orientation.signs 9 0x807380528760823082b68073867032707230))).map Grid.toRows)
private def box30328_11_gram357_run0 : Option (Grid 12) := box30328_11_gram357_run0Rows.map Grid.ofRows
private theorem box30328_11_gram357_run0_eq : (box30328_11_gram355_right.bind (run row30328Orientation.signs 9 0x807380528760823082b68073867032707230)) = box30328_11_gram357_run0 := by decide +kernel

private theorem box30328_11_gram357_run : box30328_11_gram355_right.bind (run row30328Orientation.signs 9 0x807380528760823082b68073867032707230) = box30328_11_gram357_run0 :=
  box30328_11_gram357_run0_eq

def box30328_11_gram357 : Tree 12 := .close 9 0x807380528760823082b68073867032707230
private theorem box30328_11_gram357_checked : box30328_11_gram357.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram355_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram357_run (by decide +kernel)

def box30328_11_gram355 : Tree 12 := .split 1 0x6052 0 7 (136074157382387) box30328_11_gram356 box30328_11_gram357
private theorem box30328_11_gram355_checked : box30328_11_gram355.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram354_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram355_run box30328_11_gram355_left_eq box30328_11_gram355_right_eq box30328_11_gram356_checked box30328_11_gram357_checked

private def box30328_11_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram354_right.bind (run row30328Orientation.signs 30 0x763063b8b387867587658730652080526052652082b68675825087308052605282a08230a8b782b68675807387656520605232a06520a05260526520))).map Grid.toRows)
private def box30328_11_gram358_run0 : Option (Grid 12) := box30328_11_gram358_run0Rows.map Grid.ofRows
private theorem box30328_11_gram358_run0_eq : (box30328_11_gram354_right.bind (run row30328Orientation.signs 30 0x763063b8b387867587658730652080526052652082b68675825087308052605282a08230a8b782b68675807387656520605232a06520a05260526520)) = box30328_11_gram358_run0 := by decide +kernel

private theorem box30328_11_gram358_run : box30328_11_gram354_right.bind (run row30328Orientation.signs 30 0x763063b8b387867587658730652080526052652082b68675825087308052605282a08230a8b782b68675807387656520605232a06520a05260526520) = box30328_11_gram358_run0 :=
  box30328_11_gram358_run0_eq

def box30328_11_gram358 : Tree 12 := .close 30 0x763063b8b387867587658730652080526052652082b68675825087308052605282a08230a8b782b68675807387656520605232a06520a05260526520
private theorem box30328_11_gram358_checked : box30328_11_gram358.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram354_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram358_run (by decide +kernel)

def box30328_11_gram354 : Tree 12 := .split 9 0xb2a680736052a6b765b7a3b7b3a787b5ba75 0 5 (182694384847535) box30328_11_gram355 box30328_11_gram358
private theorem box30328_11_gram354_checked : box30328_11_gram354.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram353_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram354_run box30328_11_gram354_left_eq box30328_11_gram354_right_eq box30328_11_gram355_checked box30328_11_gram358_checked

private def box30328_11_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram353_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_11_gram359_run0 : Option (Grid 12) := box30328_11_gram359_run0Rows.map Grid.ofRows
private theorem box30328_11_gram359_run0_eq : (box30328_11_gram353_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_11_gram359_run0 := by decide +kernel

private theorem box30328_11_gram359_run : box30328_11_gram353_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_11_gram359_run0 :=
  box30328_11_gram359_run0_eq

def box30328_11_gram359 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_11_gram359_checked : box30328_11_gram359.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram353_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram359_run (by decide +kernel)

def box30328_11_gram353 : Tree 12 := .split 0 0x0 5 7 (-76888298426220) box30328_11_gram354 box30328_11_gram359
private theorem box30328_11_gram353_checked : box30328_11_gram353.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram352_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram353_run box30328_11_gram353_left_eq box30328_11_gram353_right_eq box30328_11_gram354_checked box30328_11_gram359_checked

private def box30328_11_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram352_right.bind (run row30328Orientation.signs 11 0xa23032a7a37232a0a32072a6a073a672a37232707230))).map Grid.toRows)
private def box30328_11_gram360_run0 : Option (Grid 12) := box30328_11_gram360_run0Rows.map Grid.ofRows
private theorem box30328_11_gram360_run0_eq : (box30328_11_gram352_right.bind (run row30328Orientation.signs 11 0xa23032a7a37232a0a32072a6a073a672a37232707230)) = box30328_11_gram360_run0 := by decide +kernel

private theorem box30328_11_gram360_run : box30328_11_gram352_right.bind (run row30328Orientation.signs 11 0xa23032a7a37232a0a32072a6a073a672a37232707230) = box30328_11_gram360_run0 :=
  box30328_11_gram360_run0_eq

def box30328_11_gram360 : Tree 12 := .close 11 0xa23032a7a37232a0a32072a6a073a672a37232707230
private theorem box30328_11_gram360_checked : box30328_11_gram360.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram352_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram360_run (by decide +kernel)

def box30328_11_gram352 : Tree 12 := .split 1 0xa052 0 7 (159384271114961) box30328_11_gram353 box30328_11_gram360
private theorem box30328_11_gram352_checked : box30328_11_gram352.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram344_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram352_run box30328_11_gram352_left_eq box30328_11_gram352_right_eq box30328_11_gram353_checked box30328_11_gram360_checked

def box30328_11_gram344 : Tree 12 := .split 6 0x72a6a6b7ba7575a665b765a7 0 5 (159384271114961) box30328_11_gram345 box30328_11_gram352
theorem box30328_11_gram344_checked : box30328_11_gram344.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram280_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram344_run box30328_11_gram344_left_eq box30328_11_gram344_right_eq box30328_11_gram345_checked box30328_11_gram352_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
