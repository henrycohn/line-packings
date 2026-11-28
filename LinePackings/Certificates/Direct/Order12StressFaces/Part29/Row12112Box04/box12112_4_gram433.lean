module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.Bounds

/-! # Gram checks for row 12112 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_4_gram433_run : box12112_4_gram432_left.bind (run row12112Orientation.signs 0 0x0) = box12112_4_gram432_left :=
  run_from_zero row12112Orientation.signs 0 box12112_4_gram432_left

private def box12112_4_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram432_left 0 0 2 3 (77414261323248) false).map Grid.toRows)
private def box12112_4_gram433_left : Option (Grid 12) := box12112_4_gram433_leftRows.map Grid.ofRows
private theorem box12112_4_gram433_left_eq : splitChild? row12112Orientation.signs box12112_4_gram432_left 0 0 2 3 (77414261323248) false = box12112_4_gram433_left := by decide +kernel

private def box12112_4_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram432_left 0 0 2 3 (77414261323248) true).map Grid.toRows)
private def box12112_4_gram433_right : Option (Grid 12) := box12112_4_gram433_rightRows.map Grid.ofRows
private theorem box12112_4_gram433_right_eq : splitChild? row12112Orientation.signs box12112_4_gram432_left 0 0 2 3 (77414261323248) true = box12112_4_gram433_right := by decide +kernel

private def box12112_4_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram433_left.bind (run row12112Orientation.signs 5 0xb387b873b387b873b362))).map Grid.toRows)
private def box12112_4_gram434_run0 : Option (Grid 12) := box12112_4_gram434_run0Rows.map Grid.ofRows
private theorem box12112_4_gram434_run0_eq : (box12112_4_gram433_left.bind (run row12112Orientation.signs 5 0xb387b873b387b873b362)) = box12112_4_gram434_run0 := by decide +kernel

private theorem box12112_4_gram434_run : box12112_4_gram433_left.bind (run row12112Orientation.signs 5 0xb387b873b387b873b362) = box12112_4_gram434_run0 :=
  box12112_4_gram434_run0_eq

private def box12112_4_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram434_run0 0 0 3 6 (156297468538858) false).map Grid.toRows)
private def box12112_4_gram434_left : Option (Grid 12) := box12112_4_gram434_leftRows.map Grid.ofRows
private theorem box12112_4_gram434_left_eq : splitChild? row12112Orientation.signs box12112_4_gram434_run0 0 0 3 6 (156297468538858) false = box12112_4_gram434_left := by decide +kernel

private def box12112_4_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram434_run0 0 0 3 6 (156297468538858) true).map Grid.toRows)
private def box12112_4_gram434_right : Option (Grid 12) := box12112_4_gram434_rightRows.map Grid.ofRows
private theorem box12112_4_gram434_right_eq : splitChild? row12112Orientation.signs box12112_4_gram434_run0 0 0 3 6 (156297468538858) true = box12112_4_gram434_right := by decide +kernel

private def box12112_4_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram434_left.bind (run row12112Orientation.signs 32 0x65828231213032b68673b38776b3b873b362b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b263))).map Grid.toRows)
private def box12112_4_gram435_run0 : Option (Grid 12) := box12112_4_gram435_run0Rows.map Grid.ofRows
private theorem box12112_4_gram435_run0_eq : (box12112_4_gram434_left.bind (run row12112Orientation.signs 32 0x65828231213032b68673b38776b3b873b362b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b263)) = box12112_4_gram435_run0 := by decide +kernel

private def box12112_4_gram435_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram435_run0.bind (run row12112Orientation.signs 11 0x65828231213032b68673b38776b3b873b362b387b873))).map Grid.toRows)
private def box12112_4_gram435_run32 : Option (Grid 12) := box12112_4_gram435_run32Rows.map Grid.ofRows
private theorem box12112_4_gram435_run32_eq : (box12112_4_gram435_run0.bind (run row12112Orientation.signs 11 0x65828231213032b68673b38776b3b873b362b387b873)) = box12112_4_gram435_run32 := by decide +kernel

private theorem box12112_4_gram435_run : box12112_4_gram434_left.bind (run row12112Orientation.signs 43 0x65828231213032b68673b38776b3b873b362b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b263) = box12112_4_gram435_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x65828231213032b68673b38776b3b873b362b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b263 box12112_4_gram435_run0_eq (box12112_4_gram435_run32_eq)

private def box12112_4_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram435_run32 0 0 2 8 (-151895753921504) false).map Grid.toRows)
private def box12112_4_gram435_left : Option (Grid 12) := box12112_4_gram435_leftRows.map Grid.ofRows
private theorem box12112_4_gram435_left_eq : splitChild? row12112Orientation.signs box12112_4_gram435_run32 0 0 2 8 (-151895753921504) false = box12112_4_gram435_left := by decide +kernel

private def box12112_4_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram435_run32 0 0 2 8 (-151895753921504) true).map Grid.toRows)
private def box12112_4_gram435_right : Option (Grid 12) := box12112_4_gram435_rightRows.map Grid.ofRows
private theorem box12112_4_gram435_right_eq : splitChild? row12112Orientation.signs box12112_4_gram435_run32 0 0 2 8 (-151895753921504) true = box12112_4_gram435_right := by decide +kernel

private def box12112_4_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram435_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362))).map Grid.toRows)
private def box12112_4_gram436_run0 : Option (Grid 12) := box12112_4_gram436_run0Rows.map Grid.ofRows
private theorem box12112_4_gram436_run0_eq : (box12112_4_gram435_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362)) = box12112_4_gram436_run0 := by decide +kernel

private def box12112_4_gram436_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram436_run0.bind (run row12112Orientation.signs 12 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6))).map Grid.toRows)
private def box12112_4_gram436_run32 : Option (Grid 12) := box12112_4_gram436_run32Rows.map Grid.ofRows
private theorem box12112_4_gram436_run32_eq : (box12112_4_gram436_run0.bind (run row12112Orientation.signs 12 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6)) = box12112_4_gram436_run32 := by decide +kernel

private theorem box12112_4_gram436_run : box12112_4_gram435_left.bind (run row12112Orientation.signs 44 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362) = box12112_4_gram436_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362 box12112_4_gram436_run0_eq (box12112_4_gram436_run32_eq)

private def box12112_4_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram436_run32 0 0 3 6 (132090466355364) false).map Grid.toRows)
private def box12112_4_gram436_left : Option (Grid 12) := box12112_4_gram436_leftRows.map Grid.ofRows
private theorem box12112_4_gram436_left_eq : splitChild? row12112Orientation.signs box12112_4_gram436_run32 0 0 3 6 (132090466355364) false = box12112_4_gram436_left := by decide +kernel

private def box12112_4_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram436_run32 0 0 3 6 (132090466355364) true).map Grid.toRows)
private def box12112_4_gram436_right : Option (Grid 12) := box12112_4_gram436_rightRows.map Grid.ofRows
private theorem box12112_4_gram436_right_eq : splitChild? row12112Orientation.signs box12112_4_gram436_run32 0 0 3 6 (132090466355364) true = box12112_4_gram436_right := by decide +kernel

private def box12112_4_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram436_left.bind (run row12112Orientation.signs 32 0xb365b5a3a3b2b372b3626532a321213053b832b67285a194b873b5637563b263a2539172b3626532a1328231a321213053b8a2b8a3b7b38732b6a8b5a2857285a19476b372b3b5837183b873b5637563b2639172b36281526532a132813251328231a7212130a3b853b8a2b8a3b7b38732b6a8b5a2857285a19476b372b3b583b873b5637563b2639172b36281328231a721213053b8b38732b6a8b5a285728576b372b37283b873b5637563b263b36265328132823121305120b38732b6a8b576b3b873b563b2635063b362653281326032))).map Grid.toRows)
private def box12112_4_gram437_run0 : Option (Grid 12) := box12112_4_gram437_run0Rows.map Grid.ofRows
private theorem box12112_4_gram437_run0_eq : (box12112_4_gram436_left.bind (run row12112Orientation.signs 32 0xb365b5a3a3b2b372b3626532a321213053b832b67285a194b873b5637563b263a2539172b3626532a1328231a321213053b8a2b8a3b7b38732b6a8b5a2857285a19476b372b3b5837183b873b5637563b2639172b36281526532a132813251328231a7212130a3b853b8a2b8a3b7b38732b6a8b5a2857285a19476b372b3b583b873b5637563b2639172b36281328231a721213053b8b38732b6a8b5a285728576b372b37283b873b5637563b263b36265328132823121305120b38732b6a8b576b3b873b563b2635063b362653281326032)) = box12112_4_gram437_run0 := by decide +kernel

private def box12112_4_gram437_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram437_run0.bind (run row12112Orientation.signs 32 0xb365b5a3a3b2b372b3626532a321213053b832b67285a194b873b5637563b263a2539172b3626532a1328231a321213053b8a2b8a3b7b38732b6a8b5a2857285a19476b372b3b5837183b873b5637563b2639172b36281526532a132813251328231a7212130a3b853b8a2b8a3b7b38732b6a8b5a2857285a19476b372b3b583b873b5637563b2639172b36281328231a721))).map Grid.toRows)
private def box12112_4_gram437_run32 : Option (Grid 12) := box12112_4_gram437_run32Rows.map Grid.ofRows
private theorem box12112_4_gram437_run32_eq : (box12112_4_gram437_run0.bind (run row12112Orientation.signs 32 0xb365b5a3a3b2b372b3626532a321213053b832b67285a194b873b5637563b263a2539172b3626532a1328231a321213053b8a2b8a3b7b38732b6a8b5a2857285a19476b372b3b5837183b873b5637563b2639172b36281526532a132813251328231a7212130a3b853b8a2b8a3b7b38732b6a8b5a2857285a19476b372b3b583b873b5637563b2639172b36281328231a721)) = box12112_4_gram437_run32 := by decide +kernel

private def box12112_4_gram437_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram437_run32.bind (run row12112Orientation.signs 32 0xb365b5a3a3b2b372b3626532a321213053b832b67285a194b873b5637563b263a2539172b3626532a1328231a321213053b8a2b8a3b7b38732b6a8b5a2857285a19476b372b3b5837183b873b5637563b263))).map Grid.toRows)
private def box12112_4_gram437_run64 : Option (Grid 12) := box12112_4_gram437_run64Rows.map Grid.ofRows
private theorem box12112_4_gram437_run64_eq : (box12112_4_gram437_run32.bind (run row12112Orientation.signs 32 0xb365b5a3a3b2b372b3626532a321213053b832b67285a194b873b5637563b263a2539172b3626532a1328231a321213053b8a2b8a3b7b38732b6a8b5a2857285a19476b372b3b5837183b873b5637563b263)) = box12112_4_gram437_run64 := by decide +kernel

private def box12112_4_gram437_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram437_run64.bind (run row12112Orientation.signs 9 0xb365b5a3a3b2b372b3626532a321213053b8))).map Grid.toRows)
private def box12112_4_gram437_run96 : Option (Grid 12) := box12112_4_gram437_run96Rows.map Grid.ofRows
private theorem box12112_4_gram437_run96_eq : (box12112_4_gram437_run64.bind (run row12112Orientation.signs 9 0xb365b5a3a3b2b372b3626532a321213053b8)) = box12112_4_gram437_run96 := by decide +kernel

private theorem box12112_4_gram437_run : box12112_4_gram436_left.bind (run row12112Orientation.signs 105 0xb365b5a3a3b2b372b3626532a321213053b832b67285a194b873b5637563b263a2539172b3626532a1328231a321213053b8a2b8a3b7b38732b6a8b5a2857285a19476b372b3b5837183b873b5637563b2639172b36281526532a132813251328231a7212130a3b853b8a2b8a3b7b38732b6a8b5a2857285a19476b372b3b583b873b5637563b2639172b36281328231a721213053b8b38732b6a8b5a285728576b372b37283b873b5637563b263b36265328132823121305120b38732b6a8b576b3b873b563b2635063b362653281326032) = box12112_4_gram437_run96 :=
  run_from_eq row12112Orientation.signs 32 73 0xb365b5a3a3b2b372b3626532a321213053b832b67285a194b873b5637563b263a2539172b3626532a1328231a321213053b8a2b8a3b7b38732b6a8b5a2857285a19476b372b3b5837183b873b5637563b2639172b36281526532a132813251328231a7212130a3b853b8a2b8a3b7b38732b6a8b5a2857285a19476b372b3b583b873b5637563b2639172b36281328231a721213053b8b38732b6a8b5a285728576b372b37283b873b5637563b263b36265328132823121305120b38732b6a8b576b3b873b563b2635063b362653281326032 box12112_4_gram437_run0_eq (run_from_eq row12112Orientation.signs 32 41 0xb365b5a3a3b2b372b3626532a321213053b832b67285a194b873b5637563b263a2539172b3626532a1328231a321213053b8a2b8a3b7b38732b6a8b5a2857285a19476b372b3b5837183b873b5637563b2639172b36281526532a132813251328231a7212130a3b853b8a2b8a3b7b38732b6a8b5a2857285a19476b372b3b583b873b5637563b2639172b36281328231a721 box12112_4_gram437_run32_eq (run_from_eq row12112Orientation.signs 32 9 0xb365b5a3a3b2b372b3626532a321213053b832b67285a194b873b5637563b263a2539172b3626532a1328231a321213053b8a2b8a3b7b38732b6a8b5a2857285a19476b372b3b5837183b873b5637563b263 box12112_4_gram437_run64_eq (box12112_4_gram437_run96_eq)))

def box12112_4_gram437 : Tree 12 := .close 105 0xb365b5a3a3b2b372b3626532a321213053b832b67285a194b873b5637563b263a2539172b3626532a1328231a321213053b8a2b8a3b7b38732b6a8b5a2857285a19476b372b3b5837183b873b5637563b2639172b36281526532a132813251328231a7212130a3b853b8a2b8a3b7b38732b6a8b5a2857285a19476b372b3b583b873b5637563b2639172b36281328231a721213053b8b38732b6a8b5a285728576b372b37283b873b5637563b263b36265328132823121305120b38732b6a8b576b3b873b563b2635063b362653281326032
private theorem box12112_4_gram437_checked : box12112_4_gram437.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram436_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram437_run (by decide +kernel)

private def box12112_4_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram436_right.bind (run row12112Orientation.signs 2 0x803232b6))).map Grid.toRows)
private def box12112_4_gram438_run0 : Option (Grid 12) := box12112_4_gram438_run0Rows.map Grid.ofRows
private theorem box12112_4_gram438_run0_eq : (box12112_4_gram436_right.bind (run row12112Orientation.signs 2 0x803232b6)) = box12112_4_gram438_run0 := by decide +kernel

private theorem box12112_4_gram438_run : box12112_4_gram436_right.bind (run row12112Orientation.signs 2 0x803232b6) = box12112_4_gram438_run0 :=
  box12112_4_gram438_run0_eq

def box12112_4_gram438 : Tree 12 := .close 2 0x803232b6
private theorem box12112_4_gram438_checked : box12112_4_gram438.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram436_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram438_run (by decide +kernel)

def box12112_4_gram436 : Tree 12 := .split 44 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362 3 6 (132090466355364) box12112_4_gram437 box12112_4_gram438
private theorem box12112_4_gram436_checked : box12112_4_gram436.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram435_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram436_run box12112_4_gram436_left_eq box12112_4_gram436_right_eq box12112_4_gram437_checked box12112_4_gram438_checked

private def box12112_4_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram435_right.bind (run row12112Orientation.signs 23 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b387b873b362b263))).map Grid.toRows)
private def box12112_4_gram439_run0 : Option (Grid 12) := box12112_4_gram439_run0Rows.map Grid.ofRows
private theorem box12112_4_gram439_run0_eq : (box12112_4_gram435_right.bind (run row12112Orientation.signs 23 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b387b873b362b263)) = box12112_4_gram439_run0 := by decide +kernel

private theorem box12112_4_gram439_run : box12112_4_gram435_right.bind (run row12112Orientation.signs 23 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b387b873b362b263) = box12112_4_gram439_run0 :=
  box12112_4_gram439_run0_eq

private def box12112_4_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram439_run0 0 0 3 6 (132090466355364) false).map Grid.toRows)
private def box12112_4_gram439_left : Option (Grid 12) := box12112_4_gram439_leftRows.map Grid.ofRows
private theorem box12112_4_gram439_left_eq : splitChild? row12112Orientation.signs box12112_4_gram439_run0 0 0 3 6 (132090466355364) false = box12112_4_gram439_left := by decide +kernel

private def box12112_4_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram439_run0 0 0 3 6 (132090466355364) true).map Grid.toRows)
private def box12112_4_gram439_right : Option (Grid 12) := box12112_4_gram439_rightRows.map Grid.ofRows
private theorem box12112_4_gram439_right_eq : splitChild? row12112Orientation.signs box12112_4_gram439_run0 0 0 3 6 (132090466355364) true = box12112_4_gram439_right := by decide +kernel

private def box12112_4_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram439_left.bind (run row12112Orientation.signs 32 0xb1a5a194b583b873b563b372b1729172b3626532b1325132213032b672857563b263b372b36232b6728576b372b37563b2637263b36251207683b263506365326032))).map Grid.toRows)
private def box12112_4_gram440_run0 : Option (Grid 12) := box12112_4_gram440_run0Rows.map Grid.ofRows
private theorem box12112_4_gram440_run0_eq : (box12112_4_gram439_left.bind (run row12112Orientation.signs 32 0xb1a5a194b583b873b563b372b1729172b3626532b1325132213032b672857563b263b372b36232b6728576b372b37563b2637263b36251207683b263506365326032)) = box12112_4_gram440_run0 := by decide +kernel

private def box12112_4_gram440_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram440_run0.bind (run row12112Orientation.signs 1 0xb1a5))).map Grid.toRows)
private def box12112_4_gram440_run32 : Option (Grid 12) := box12112_4_gram440_run32Rows.map Grid.ofRows
private theorem box12112_4_gram440_run32_eq : (box12112_4_gram440_run0.bind (run row12112Orientation.signs 1 0xb1a5)) = box12112_4_gram440_run32 := by decide +kernel

private theorem box12112_4_gram440_run : box12112_4_gram439_left.bind (run row12112Orientation.signs 33 0xb1a5a194b583b873b563b372b1729172b3626532b1325132213032b672857563b263b372b36232b6728576b372b37563b2637263b36251207683b263506365326032) = box12112_4_gram440_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb1a5a194b583b873b563b372b1729172b3626532b1325132213032b672857563b263b372b36232b6728576b372b37563b2637263b36251207683b263506365326032 box12112_4_gram440_run0_eq (box12112_4_gram440_run32_eq)

def box12112_4_gram440 : Tree 12 := .close 33 0xb1a5a194b583b873b563b372b1729172b3626532b1325132213032b672857563b263b372b36232b6728576b372b37563b2637263b36251207683b263506365326032
private theorem box12112_4_gram440_checked : box12112_4_gram440.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram439_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram440_run (by decide +kernel)

private def box12112_4_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram439_right.bind (run row12112Orientation.signs 14 0xb273b263b36232b6b286728575b3b583b8738673b5637563b3626532))).map Grid.toRows)
private def box12112_4_gram441_run0 : Option (Grid 12) := box12112_4_gram441_run0Rows.map Grid.ofRows
private theorem box12112_4_gram441_run0_eq : (box12112_4_gram439_right.bind (run row12112Orientation.signs 14 0xb273b263b36232b6b286728575b3b583b8738673b5637563b3626532)) = box12112_4_gram441_run0 := by decide +kernel

private theorem box12112_4_gram441_run : box12112_4_gram439_right.bind (run row12112Orientation.signs 14 0xb273b263b36232b6b286728575b3b583b8738673b5637563b3626532) = box12112_4_gram441_run0 :=
  box12112_4_gram441_run0_eq

def box12112_4_gram441 : Tree 12 := .close 14 0xb273b263b36232b6b286728575b3b583b8738673b5637563b3626532
private theorem box12112_4_gram441_checked : box12112_4_gram441.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram439_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram441_run (by decide +kernel)

def box12112_4_gram439 : Tree 12 := .split 23 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b387b873b362b263 3 6 (132090466355364) box12112_4_gram440 box12112_4_gram441
private theorem box12112_4_gram439_checked : box12112_4_gram439.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram435_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram439_run box12112_4_gram439_left_eq box12112_4_gram439_right_eq box12112_4_gram440_checked box12112_4_gram441_checked

def box12112_4_gram435 : Tree 12 := .split 43 0x65828231213032b68673b38776b3b873b362b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b263 2 8 (-151895753921504) box12112_4_gram436 box12112_4_gram439
private theorem box12112_4_gram435_checked : box12112_4_gram435.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram434_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram435_run box12112_4_gram435_left_eq box12112_4_gram435_right_eq box12112_4_gram436_checked box12112_4_gram439_checked

private def box12112_4_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram434_right.bind (run row12112Orientation.signs 10 0x65836582865286328231213032b6b38665838673))).map Grid.toRows)
private def box12112_4_gram442_run0 : Option (Grid 12) := box12112_4_gram442_run0Rows.map Grid.ofRows
private theorem box12112_4_gram442_run0_eq : (box12112_4_gram434_right.bind (run row12112Orientation.signs 10 0x65836582865286328231213032b6b38665838673)) = box12112_4_gram442_run0 := by decide +kernel

private theorem box12112_4_gram442_run : box12112_4_gram434_right.bind (run row12112Orientation.signs 10 0x65836582865286328231213032b6b38665838673) = box12112_4_gram442_run0 :=
  box12112_4_gram442_run0_eq

def box12112_4_gram442 : Tree 12 := .close 10 0x65836582865286328231213032b6b38665838673
private theorem box12112_4_gram442_checked : box12112_4_gram442.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram434_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram442_run (by decide +kernel)

def box12112_4_gram434 : Tree 12 := .split 5 0xb387b873b387b873b362 3 6 (156297468538858) box12112_4_gram435 box12112_4_gram442
private theorem box12112_4_gram434_checked : box12112_4_gram434.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram433_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram434_run box12112_4_gram434_left_eq box12112_4_gram434_right_eq box12112_4_gram435_checked box12112_4_gram442_checked

private def box12112_4_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram433_right.bind (run row12112Orientation.signs 32 0xb387b873b362b062603221303210b387823121307283b8733210b3628132823121303210b387b8736582b36221303210b387b296b8738673b36292718231762121306120321072838132613221303210823172302130))).map Grid.toRows)
private def box12112_4_gram443_run0 : Option (Grid 12) := box12112_4_gram443_run0Rows.map Grid.ofRows
private theorem box12112_4_gram443_run0_eq : (box12112_4_gram433_right.bind (run row12112Orientation.signs 32 0xb387b873b362b062603221303210b387823121307283b8733210b3628132823121303210b387b8736582b36221303210b387b296b8738673b36292718231762121306120321072838132613221303210823172302130)) = box12112_4_gram443_run0 := by decide +kernel

private def box12112_4_gram443_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram443_run0.bind (run row12112Orientation.signs 11 0xb387b873b362b062603221303210b387823121307283))).map Grid.toRows)
private def box12112_4_gram443_run32 : Option (Grid 12) := box12112_4_gram443_run32Rows.map Grid.ofRows
private theorem box12112_4_gram443_run32_eq : (box12112_4_gram443_run0.bind (run row12112Orientation.signs 11 0xb387b873b362b062603221303210b387823121307283)) = box12112_4_gram443_run32 := by decide +kernel

private theorem box12112_4_gram443_run : box12112_4_gram433_right.bind (run row12112Orientation.signs 43 0xb387b873b362b062603221303210b387823121307283b8733210b3628132823121303210b387b8736582b36221303210b387b296b8738673b36292718231762121306120321072838132613221303210823172302130) = box12112_4_gram443_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xb387b873b362b062603221303210b387823121307283b8733210b3628132823121303210b387b8736582b36221303210b387b296b8738673b36292718231762121306120321072838132613221303210823172302130 box12112_4_gram443_run0_eq (box12112_4_gram443_run32_eq)

private def box12112_4_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram443_run32 0 0 3 6 (156297468538858) false).map Grid.toRows)
private def box12112_4_gram443_left : Option (Grid 12) := box12112_4_gram443_leftRows.map Grid.ofRows
private theorem box12112_4_gram443_left_eq : splitChild? row12112Orientation.signs box12112_4_gram443_run32 0 0 3 6 (156297468538858) false = box12112_4_gram443_left := by decide +kernel

private def box12112_4_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram443_run32 0 0 3 6 (156297468538858) true).map Grid.toRows)
private def box12112_4_gram443_right : Option (Grid 12) := box12112_4_gram443_rightRows.map Grid.ofRows
private theorem box12112_4_gram443_right_eq : splitChild? row12112Orientation.signs box12112_4_gram443_run32 0 0 3 6 (156297468538858) true = box12112_4_gram443_right := by decide +kernel

private def box12112_4_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram443_left.bind (run row12112Orientation.signs 32 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3624031b3877285b873b263b36243917521b387b873b263b362936251325186a194b173b26386539162516265326132))).map Grid.toRows)
private def box12112_4_gram444_run0 : Option (Grid 12) := box12112_4_gram444_run0Rows.map Grid.ofRows
private theorem box12112_4_gram444_run0_eq : (box12112_4_gram443_left.bind (run row12112Orientation.signs 32 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3624031b3877285b873b263b36243917521b387b873b263b362936251325186a194b173b26386539162516265326132)) = box12112_4_gram444_run0 := by decide +kernel

private def box12112_4_gram444_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram444_run0.bind (run row12112Orientation.signs 19 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263))).map Grid.toRows)
private def box12112_4_gram444_run32 : Option (Grid 12) := box12112_4_gram444_run32Rows.map Grid.ofRows
private theorem box12112_4_gram444_run32_eq : (box12112_4_gram444_run0.bind (run row12112Orientation.signs 19 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263)) = box12112_4_gram444_run32 := by decide +kernel

private theorem box12112_4_gram444_run : box12112_4_gram443_left.bind (run row12112Orientation.signs 51 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3624031b3877285b873b263b36243917521b387b873b263b362936251325186a194b173b26386539162516265326132) = box12112_4_gram444_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3624031b3877285b873b263b36243917521b387b873b263b362936251325186a194b173b26386539162516265326132 box12112_4_gram444_run0_eq (box12112_4_gram444_run32_eq)

private def box12112_4_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram444_run32 0 0 3 6 (132090466355364) false).map Grid.toRows)
private def box12112_4_gram444_left : Option (Grid 12) := box12112_4_gram444_leftRows.map Grid.ofRows
private theorem box12112_4_gram444_left_eq : splitChild? row12112Orientation.signs box12112_4_gram444_run32 0 0 3 6 (132090466355364) false = box12112_4_gram444_left := by decide +kernel

private def box12112_4_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram444_run32 0 0 3 6 (132090466355364) true).map Grid.toRows)
private def box12112_4_gram444_right : Option (Grid 12) := box12112_4_gram444_rightRows.map Grid.ofRows
private theorem box12112_4_gram444_right_eq : splitChild? row12112Orientation.signs box12112_4_gram444_run32 0 0 3 6 (132090466355364) true = box12112_4_gram444_right := by decide +kernel

private def box12112_4_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram444_left.bind (run row12112Orientation.signs 32 0xa042a2b142b1b2717251b421b480421051ba42a5b1a4b563b263b372b172b362a152a2b14031b4807285b1a472b3b873b263b063b372b172b362a152a2b143914031752184b0b48093b6728572b3b873b263b063b372b172b3629362b1324391927140317521b980728572b3b873b263b063b372b3629362439192717521728572b3b263b372b362936292717521b2637263b372b3627683b263b36291629062653261326032))).map Grid.toRows)
private def box12112_4_gram445_run0 : Option (Grid 12) := box12112_4_gram445_run0Rows.map Grid.ofRows
private theorem box12112_4_gram445_run0_eq : (box12112_4_gram444_left.bind (run row12112Orientation.signs 32 0xa042a2b142b1b2717251b421b480421051ba42a5b1a4b563b263b372b172b362a152a2b14031b4807285b1a472b3b873b263b063b372b172b362a152a2b143914031752184b0b48093b6728572b3b873b263b063b372b172b3629362b1324391927140317521b980728572b3b873b263b063b372b3629362439192717521728572b3b263b372b362936292717521b2637263b372b3627683b263b36291629062653261326032)) = box12112_4_gram445_run0 := by decide +kernel

private def box12112_4_gram445_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram445_run0.bind (run row12112Orientation.signs 32 0xa042a2b142b1b2717251b421b480421051ba42a5b1a4b563b263b372b172b362a152a2b14031b4807285b1a472b3b873b263b063b372b172b362a152a2b143914031752184b0b48093b6728572b3b873b263b063b372b172b3629362b1324391927140317521))).map Grid.toRows)
private def box12112_4_gram445_run32 : Option (Grid 12) := box12112_4_gram445_run32Rows.map Grid.ofRows
private theorem box12112_4_gram445_run32_eq : (box12112_4_gram445_run0.bind (run row12112Orientation.signs 32 0xa042a2b142b1b2717251b421b480421051ba42a5b1a4b563b263b372b172b362a152a2b14031b4807285b1a472b3b873b263b063b372b172b362a152a2b143914031752184b0b48093b6728572b3b873b263b063b372b172b3629362b1324391927140317521)) = box12112_4_gram445_run32 := by decide +kernel

private def box12112_4_gram445_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram445_run32.bind (run row12112Orientation.signs 19 0xa042a2b142b1b2717251b421b480421051ba42a5b1a4b563b263b372b172b362a152a2b14031))).map Grid.toRows)
private def box12112_4_gram445_run64 : Option (Grid 12) := box12112_4_gram445_run64Rows.map Grid.ofRows
private theorem box12112_4_gram445_run64_eq : (box12112_4_gram445_run32.bind (run row12112Orientation.signs 19 0xa042a2b142b1b2717251b421b480421051ba42a5b1a4b563b263b372b172b362a152a2b14031)) = box12112_4_gram445_run64 := by decide +kernel

private theorem box12112_4_gram445_run : box12112_4_gram444_left.bind (run row12112Orientation.signs 83 0xa042a2b142b1b2717251b421b480421051ba42a5b1a4b563b263b372b172b362a152a2b14031b4807285b1a472b3b873b263b063b372b172b362a152a2b143914031752184b0b48093b6728572b3b873b263b063b372b172b3629362b1324391927140317521b980728572b3b873b263b063b372b3629362439192717521728572b3b263b372b362936292717521b2637263b372b3627683b263b36291629062653261326032) = box12112_4_gram445_run64 :=
  run_from_eq row12112Orientation.signs 32 51 0xa042a2b142b1b2717251b421b480421051ba42a5b1a4b563b263b372b172b362a152a2b14031b4807285b1a472b3b873b263b063b372b172b362a152a2b143914031752184b0b48093b6728572b3b873b263b063b372b172b3629362b1324391927140317521b980728572b3b873b263b063b372b3629362439192717521728572b3b263b372b362936292717521b2637263b372b3627683b263b36291629062653261326032 box12112_4_gram445_run0_eq (run_from_eq row12112Orientation.signs 32 19 0xa042a2b142b1b2717251b421b480421051ba42a5b1a4b563b263b372b172b362a152a2b14031b4807285b1a472b3b873b263b063b372b172b362a152a2b143914031752184b0b48093b6728572b3b873b263b063b372b172b3629362b1324391927140317521 box12112_4_gram445_run32_eq (box12112_4_gram445_run64_eq))

def box12112_4_gram445 : Tree 12 := .close 83 0xa042a2b142b1b2717251b421b480421051ba42a5b1a4b563b263b372b172b362a152a2b14031b4807285b1a472b3b873b263b063b372b172b362a152a2b143914031752184b0b48093b6728572b3b873b263b063b372b172b3629362b1324391927140317521b980728572b3b873b263b063b372b3629362439192717521728572b3b263b372b362936292717521b2637263b372b3627683b263b36291629062653261326032
private theorem box12112_4_gram445_checked : box12112_4_gram445.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram444_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram445_run (by decide +kernel)

private def box12112_4_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram444_right.bind (run row12112Orientation.signs 26 0xb1a4b172a152b480a2b8a8b5728572b3b583b873b073b563b263b372b362b032823175216521b38772b3b873b2638163b063b362))).map Grid.toRows)
private def box12112_4_gram446_run0 : Option (Grid 12) := box12112_4_gram446_run0Rows.map Grid.ofRows
private theorem box12112_4_gram446_run0_eq : (box12112_4_gram444_right.bind (run row12112Orientation.signs 26 0xb1a4b172a152b480a2b8a8b5728572b3b583b873b073b563b263b372b362b032823175216521b38772b3b873b2638163b063b362)) = box12112_4_gram446_run0 := by decide +kernel

private theorem box12112_4_gram446_run : box12112_4_gram444_right.bind (run row12112Orientation.signs 26 0xb1a4b172a152b480a2b8a8b5728572b3b583b873b073b563b263b372b362b032823175216521b38772b3b873b2638163b063b362) = box12112_4_gram446_run0 :=
  box12112_4_gram446_run0_eq

def box12112_4_gram446 : Tree 12 := .close 26 0xb1a4b172a152b480a2b8a8b5728572b3b583b873b073b563b263b372b362b032823175216521b38772b3b873b2638163b063b362
private theorem box12112_4_gram446_checked : box12112_4_gram446.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram444_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram446_run (by decide +kernel)

def box12112_4_gram444 : Tree 12 := .split 51 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3624031b3877285b873b263b36243917521b387b873b263b362936251325186a194b173b26386539162516265326132 3 6 (132090466355364) box12112_4_gram445 box12112_4_gram446
private theorem box12112_4_gram444_checked : box12112_4_gram444.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram443_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram444_run box12112_4_gram444_left_eq box12112_4_gram444_right_eq box12112_4_gram445_checked box12112_4_gram446_checked

private def box12112_4_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram443_right.bind (run row12112Orientation.signs 15 0x86536582536286526352653232b653866385826565838673653276216130))).map Grid.toRows)
private def box12112_4_gram447_run0 : Option (Grid 12) := box12112_4_gram447_run0Rows.map Grid.ofRows
private theorem box12112_4_gram447_run0_eq : (box12112_4_gram443_right.bind (run row12112Orientation.signs 15 0x86536582536286526352653232b653866385826565838673653276216130)) = box12112_4_gram447_run0 := by decide +kernel

private theorem box12112_4_gram447_run : box12112_4_gram443_right.bind (run row12112Orientation.signs 15 0x86536582536286526352653232b653866385826565838673653276216130) = box12112_4_gram447_run0 :=
  box12112_4_gram447_run0_eq

def box12112_4_gram447 : Tree 12 := .close 15 0x86536582536286526352653232b653866385826565838673653276216130
private theorem box12112_4_gram447_checked : box12112_4_gram447.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram443_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram447_run (by decide +kernel)

def box12112_4_gram443 : Tree 12 := .split 43 0xb387b873b362b062603221303210b387823121307283b8733210b3628132823121303210b387b8736582b36221303210b387b296b8738673b36292718231762121306120321072838132613221303210823172302130 3 6 (156297468538858) box12112_4_gram444 box12112_4_gram447
private theorem box12112_4_gram443_checked : box12112_4_gram443.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram433_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram443_run box12112_4_gram443_left_eq box12112_4_gram443_right_eq box12112_4_gram444_checked box12112_4_gram447_checked

def box12112_4_gram433 : Tree 12 := .split 0 0x0 2 3 (77414261323248) box12112_4_gram434 box12112_4_gram443
theorem box12112_4_gram433_checked : box12112_4_gram433.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram432_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram433_run box12112_4_gram433_left_eq box12112_4_gram433_right_eq box12112_4_gram434_checked box12112_4_gram443_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
