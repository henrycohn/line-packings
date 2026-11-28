module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

/-! # Gram checks for row 27686 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_0_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram432_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_0_gram433_run0 : Option (Grid 12) := box27686_0_gram433_run0Rows.map Grid.ofRows
private theorem box27686_0_gram433_run0_eq : (box27686_0_gram432_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_0_gram433_run0 := by decide +kernel

private theorem box27686_0_gram433_run : box27686_0_gram432_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_0_gram433_run0 :=
  box27686_0_gram433_run0_eq

private def box27686_0_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram433_run0 0 0 1 7 (-37405218451169) false).map Grid.toRows)
private def box27686_0_gram433_left : Option (Grid 12) := box27686_0_gram433_leftRows.map Grid.ofRows
private theorem box27686_0_gram433_left_eq : splitChild? row27686Orientation.signs box27686_0_gram433_run0 0 0 1 7 (-37405218451169) false = box27686_0_gram433_left := by decide +kernel

private def box27686_0_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram433_run0 0 0 1 7 (-37405218451169) true).map Grid.toRows)
private def box27686_0_gram433_right : Option (Grid 12) := box27686_0_gram433_rightRows.map Grid.ofRows
private theorem box27686_0_gram433_right_eq : splitChild? row27686Orientation.signs box27686_0_gram433_run0 0 0 1 7 (-37405218451169) true = box27686_0_gram433_right := by decide +kernel

private def box27686_0_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram433_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_0_gram434_run0 : Option (Grid 12) := box27686_0_gram434_run0Rows.map Grid.ofRows
private theorem box27686_0_gram434_run0_eq : (box27686_0_gram433_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_0_gram434_run0 := by decide +kernel

private theorem box27686_0_gram434_run : box27686_0_gram433_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_0_gram434_run0 :=
  box27686_0_gram434_run0_eq

private def box27686_0_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram434_run0 0 0 1 10 (84995899205686) false).map Grid.toRows)
private def box27686_0_gram434_left : Option (Grid 12) := box27686_0_gram434_leftRows.map Grid.ofRows
private theorem box27686_0_gram434_left_eq : splitChild? row27686Orientation.signs box27686_0_gram434_run0 0 0 1 10 (84995899205686) false = box27686_0_gram434_left := by decide +kernel

private def box27686_0_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram434_run0 0 0 1 10 (84995899205686) true).map Grid.toRows)
private def box27686_0_gram434_right : Option (Grid 12) := box27686_0_gram434_rightRows.map Grid.ofRows
private theorem box27686_0_gram434_right_eq : splitChild? row27686Orientation.signs box27686_0_gram434_run0 0 0 1 10 (84995899205686) true = box27686_0_gram434_right := by decide +kernel

private def box27686_0_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram434_left.bind (run row27686Orientation.signs 26 0x918797847184987491748174978387a198718471874197318490718491748174978384a1a48140818490984084a7807387a1a471))).map Grid.toRows)
private def box27686_0_gram435_run0 : Option (Grid 12) := box27686_0_gram435_run0Rows.map Grid.ofRows
private theorem box27686_0_gram435_run0_eq : (box27686_0_gram434_left.bind (run row27686Orientation.signs 26 0x918797847184987491748174978387a198718471874197318490718491748174978384a1a48140818490984084a7807387a1a471)) = box27686_0_gram435_run0 := by decide +kernel

private theorem box27686_0_gram435_run : box27686_0_gram434_left.bind (run row27686Orientation.signs 26 0x918797847184987491748174978387a198718471874197318490718491748174978384a1a48140818490984084a7807387a1a471) = box27686_0_gram435_run0 :=
  box27686_0_gram435_run0_eq

def box27686_0_gram435 : Tree 12 := .close 26 0x918797847184987491748174978387a198718471874197318490718491748174978384a1a48140818490984084a7807387a1a471
private theorem box27686_0_gram435_checked : box27686_0_gram435.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram434_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram435_run (by decide +kernel)

private def box27686_0_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram434_right.bind (run row27686Orientation.signs 32 0x81a7a1847184817487a1a481a471847187418490718481939173807387a1809140819871847187419731903184a084909174819397839173807387a1a0819871973190319174819397839173807387a180919871973191748193978387a19871819391739871973191749783981091749783403198408493847343719180983043a7a073807387a1a471a371))).map Grid.toRows)
private def box27686_0_gram436_run0 : Option (Grid 12) := box27686_0_gram436_run0Rows.map Grid.ofRows
private theorem box27686_0_gram436_run0_eq : (box27686_0_gram434_right.bind (run row27686Orientation.signs 32 0x81a7a1847184817487a1a481a471847187418490718481939173807387a1809140819871847187419731903184a084909174819397839173807387a1a0819871973190319174819397839173807387a180919871973191748193978387a19871819391739871973191749783981091749783403198408493847343719180983043a7a073807387a1a471a371)) = box27686_0_gram436_run0 := by decide +kernel

private def box27686_0_gram436_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram436_run0.bind (run row27686Orientation.signs 32 0x81a7a1847184817487a1a481a471847187418490718481939173807387a1809140819871847187419731903184a084909174819397839173807387a1a0819871973190319174819397839173))).map Grid.toRows)
private def box27686_0_gram436_run32 : Option (Grid 12) := box27686_0_gram436_run32Rows.map Grid.ofRows
private theorem box27686_0_gram436_run32_eq : (box27686_0_gram436_run0.bind (run row27686Orientation.signs 32 0x81a7a1847184817487a1a481a471847187418490718481939173807387a1809140819871847187419731903184a084909174819397839173807387a1a0819871973190319174819397839173)) = box27686_0_gram436_run32 := by decide +kernel

private def box27686_0_gram436_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram436_run32.bind (run row27686Orientation.signs 6 0x81a7a1847184817487a1a481))).map Grid.toRows)
private def box27686_0_gram436_run64 : Option (Grid 12) := box27686_0_gram436_run64Rows.map Grid.ofRows
private theorem box27686_0_gram436_run64_eq : (box27686_0_gram436_run32.bind (run row27686Orientation.signs 6 0x81a7a1847184817487a1a481)) = box27686_0_gram436_run64 := by decide +kernel

private theorem box27686_0_gram436_run : box27686_0_gram434_right.bind (run row27686Orientation.signs 70 0x81a7a1847184817487a1a481a471847187418490718481939173807387a1809140819871847187419731903184a084909174819397839173807387a1a0819871973190319174819397839173807387a180919871973191748193978387a19871819391739871973191749783981091749783403198408493847343719180983043a7a073807387a1a471a371) = box27686_0_gram436_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x81a7a1847184817487a1a481a471847187418490718481939173807387a1809140819871847187419731903184a084909174819397839173807387a1a0819871973190319174819397839173807387a180919871973191748193978387a19871819391739871973191749783981091749783403198408493847343719180983043a7a073807387a1a471a371 box27686_0_gram436_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x81a7a1847184817487a1a481a471847187418490718481939173807387a1809140819871847187419731903184a084909174819397839173807387a1a0819871973190319174819397839173 box27686_0_gram436_run32_eq (box27686_0_gram436_run64_eq))

def box27686_0_gram436 : Tree 12 := .close 70 0x81a7a1847184817487a1a481a471847187418490718481939173807387a1809140819871847187419731903184a084909174819397839173807387a1a0819871973190319174819397839173807387a180919871973191748193978387a19871819391739871973191749783981091749783403198408493847343719180983043a7a073807387a1a471a371
private theorem box27686_0_gram436_checked : box27686_0_gram436.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram434_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram436_run (by decide +kernel)

def box27686_0_gram434 : Tree 12 := .split 2 0x84717031 1 10 (84995899205686) box27686_0_gram435 box27686_0_gram436
private theorem box27686_0_gram434_checked : box27686_0_gram434.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram433_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram434_run box27686_0_gram434_left_eq box27686_0_gram434_right_eq box27686_0_gram435_checked box27686_0_gram436_checked

private def box27686_0_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram433_right.bind (run row27686Orientation.signs 9 0x2130321021303210217321303210a2732173))).map Grid.toRows)
private def box27686_0_gram437_run0 : Option (Grid 12) := box27686_0_gram437_run0Rows.map Grid.ofRows
private theorem box27686_0_gram437_run0_eq : (box27686_0_gram433_right.bind (run row27686Orientation.signs 9 0x2130321021303210217321303210a2732173)) = box27686_0_gram437_run0 := by decide +kernel

private theorem box27686_0_gram437_run : box27686_0_gram433_right.bind (run row27686Orientation.signs 9 0x2130321021303210217321303210a2732173) = box27686_0_gram437_run0 :=
  box27686_0_gram437_run0_eq

private def box27686_0_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram437_run0 0 0 1 10 (84995899205686) false).map Grid.toRows)
private def box27686_0_gram437_left : Option (Grid 12) := box27686_0_gram437_leftRows.map Grid.ofRows
private theorem box27686_0_gram437_left_eq : splitChild? row27686Orientation.signs box27686_0_gram437_run0 0 0 1 10 (84995899205686) false = box27686_0_gram437_left := by decide +kernel

private def box27686_0_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram437_run0 0 0 1 10 (84995899205686) true).map Grid.toRows)
private def box27686_0_gram437_right : Option (Grid 12) := box27686_0_gram437_rightRows.map Grid.ofRows
private theorem box27686_0_gram437_right_eq : splitChild? row27686Orientation.signs box27686_0_gram437_run0 0 0 1 10 (84995899205686) true = box27686_0_gram437_right := by decide +kernel

private def box27686_0_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram437_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_0_gram438_run0 : Option (Grid 12) := box27686_0_gram438_run0Rows.map Grid.ofRows
private theorem box27686_0_gram438_run0_eq : (box27686_0_gram437_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_0_gram438_run0 := by decide +kernel

private theorem box27686_0_gram438_run : box27686_0_gram437_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_0_gram438_run0 :=
  box27686_0_gram438_run0_eq

private def box27686_0_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram438_run0 0 0 3 7 (70248578464206) false).map Grid.toRows)
private def box27686_0_gram438_left : Option (Grid 12) := box27686_0_gram438_leftRows.map Grid.ofRows
private theorem box27686_0_gram438_left_eq : splitChild? row27686Orientation.signs box27686_0_gram438_run0 0 0 3 7 (70248578464206) false = box27686_0_gram438_left := by decide +kernel

private def box27686_0_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram438_run0 0 0 3 7 (70248578464206) true).map Grid.toRows)
private def box27686_0_gram438_right : Option (Grid 12) := box27686_0_gram438_rightRows.map Grid.ofRows
private theorem box27686_0_gram438_right_eq : splitChild? row27686Orientation.signs box27686_0_gram438_run0 0 0 3 7 (70248578464206) true = box27686_0_gram438_right := by decide +kernel

private def box27686_0_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram438_left.bind (run row27686Orientation.signs 30 0x81766175763263a8a68585738571a62186212130321086a561a5a653635287a18573827352738173637287a1a27121303210217376536372a3715371))).map Grid.toRows)
private def box27686_0_gram439_run0 : Option (Grid 12) := box27686_0_gram439_run0Rows.map Grid.ofRows
private theorem box27686_0_gram439_run0_eq : (box27686_0_gram438_left.bind (run row27686Orientation.signs 30 0x81766175763263a8a68585738571a62186212130321086a561a5a653635287a18573827352738173637287a1a27121303210217376536372a3715371)) = box27686_0_gram439_run0 := by decide +kernel

private theorem box27686_0_gram439_run : box27686_0_gram438_left.bind (run row27686Orientation.signs 30 0x81766175763263a8a68585738571a62186212130321086a561a5a653635287a18573827352738173637287a1a27121303210217376536372a3715371) = box27686_0_gram439_run0 :=
  box27686_0_gram439_run0_eq

def box27686_0_gram439 : Tree 12 := .close 30 0x81766175763263a8a68585738571a62186212130321086a561a5a653635287a18573827352738173637287a1a27121303210217376536372a3715371
private theorem box27686_0_gram439_checked : box27686_0_gram439.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram438_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram439_run (by decide +kernel)

private def box27686_0_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram438_right.bind (run row27686Orientation.signs 5 0x97839830807387a17031))).map Grid.toRows)
private def box27686_0_gram440_run0 : Option (Grid 12) := box27686_0_gram440_run0Rows.map Grid.ofRows
private theorem box27686_0_gram440_run0_eq : (box27686_0_gram438_right.bind (run row27686Orientation.signs 5 0x97839830807387a17031)) = box27686_0_gram440_run0 := by decide +kernel

private theorem box27686_0_gram440_run : box27686_0_gram438_right.bind (run row27686Orientation.signs 5 0x97839830807387a17031) = box27686_0_gram440_run0 :=
  box27686_0_gram440_run0_eq

private def box27686_0_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram440_run0 0 0 1 7 (-25507548262540) false).map Grid.toRows)
private def box27686_0_gram440_left : Option (Grid 12) := box27686_0_gram440_leftRows.map Grid.ofRows
private theorem box27686_0_gram440_left_eq : splitChild? row27686Orientation.signs box27686_0_gram440_run0 0 0 1 7 (-25507548262540) false = box27686_0_gram440_left := by decide +kernel

private def box27686_0_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram440_run0 0 0 1 7 (-25507548262540) true).map Grid.toRows)
private def box27686_0_gram440_right : Option (Grid 12) := box27686_0_gram440_rightRows.map Grid.ofRows
private theorem box27686_0_gram440_right_eq : splitChild? row27686Orientation.signs box27686_0_gram440_run0 0 0 1 7 (-25507548262540) true = box27686_0_gram440_right := by decide +kernel

private def box27686_0_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram440_left.bind (run row27686Orientation.signs 32 0x87a187418490984071948193978391838173807387a1987184718741973190314031918091748493819397838173807387a184a198714371973184a084909180981043a791748173a073807387a1a471a3717031))).map Grid.toRows)
private def box27686_0_gram441_run0 : Option (Grid 12) := box27686_0_gram441_run0Rows.map Grid.ofRows
private theorem box27686_0_gram441_run0_eq : (box27686_0_gram440_left.bind (run row27686Orientation.signs 32 0x87a187418490984071948193978391838173807387a1987184718741973190314031918091748493819397838173807387a184a198714371973184a084909180981043a791748173a073807387a1a471a3717031)) = box27686_0_gram441_run0 := by decide +kernel

private def box27686_0_gram441_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram441_run0.bind (run row27686Orientation.signs 10 0x87a1874184909840719481939783918381738073))).map Grid.toRows)
private def box27686_0_gram441_run32 : Option (Grid 12) := box27686_0_gram441_run32Rows.map Grid.ofRows
private theorem box27686_0_gram441_run32_eq : (box27686_0_gram441_run0.bind (run row27686Orientation.signs 10 0x87a1874184909840719481939783918381738073)) = box27686_0_gram441_run32 := by decide +kernel

private theorem box27686_0_gram441_run : box27686_0_gram440_left.bind (run row27686Orientation.signs 42 0x87a187418490984071948193978391838173807387a1987184718741973190314031918091748493819397838173807387a184a198714371973184a084909180981043a791748173a073807387a1a471a3717031) = box27686_0_gram441_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x87a187418490984071948193978391838173807387a1987184718741973190314031918091748493819397838173807387a184a198714371973184a084909180981043a791748173a073807387a1a471a3717031 box27686_0_gram441_run0_eq (box27686_0_gram441_run32_eq)

def box27686_0_gram441 : Tree 12 := .close 42 0x87a187418490984071948193978391838173807387a1987184718741973190314031918091748493819397838173807387a184a198714371973184a084909180981043a791748173a073807387a1a471a3717031
private theorem box27686_0_gram441_checked : box27686_0_gram441.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram440_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram441_run (by decide +kernel)

private def box27686_0_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram440_right.bind (run row27686Orientation.signs 24 0x81766175763263a886a5a6858573a65386537653635287a1857163203210527381732173607287a175a1a37153717651))).map Grid.toRows)
private def box27686_0_gram442_run0 : Option (Grid 12) := box27686_0_gram442_run0Rows.map Grid.ofRows
private theorem box27686_0_gram442_run0_eq : (box27686_0_gram440_right.bind (run row27686Orientation.signs 24 0x81766175763263a886a5a6858573a65386537653635287a1857163203210527381732173607287a175a1a37153717651)) = box27686_0_gram442_run0 := by decide +kernel

private theorem box27686_0_gram442_run : box27686_0_gram440_right.bind (run row27686Orientation.signs 24 0x81766175763263a886a5a6858573a65386537653635287a1857163203210527381732173607287a175a1a37153717651) = box27686_0_gram442_run0 :=
  box27686_0_gram442_run0_eq

def box27686_0_gram442 : Tree 12 := .close 24 0x81766175763263a886a5a6858573a65386537653635287a1857163203210527381732173607287a175a1a37153717651
private theorem box27686_0_gram442_checked : box27686_0_gram442.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram440_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram442_run (by decide +kernel)

def box27686_0_gram440 : Tree 12 := .split 5 0x97839830807387a17031 1 7 (-25507548262540) box27686_0_gram441 box27686_0_gram442
private theorem box27686_0_gram440_checked : box27686_0_gram440.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram438_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram440_run box27686_0_gram440_left_eq box27686_0_gram440_right_eq box27686_0_gram441_checked box27686_0_gram442_checked

def box27686_0_gram438 : Tree 12 := .split 1 0x75a1 3 7 (70248578464206) box27686_0_gram439 box27686_0_gram440
private theorem box27686_0_gram438_checked : box27686_0_gram438.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram437_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram438_run box27686_0_gram438_left_eq box27686_0_gram438_right_eq box27686_0_gram439_checked box27686_0_gram440_checked

private def box27686_0_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram437_right.bind (run row27686Orientation.signs 3 0x817387a175a1))).map Grid.toRows)
private def box27686_0_gram443_run0 : Option (Grid 12) := box27686_0_gram443_run0Rows.map Grid.ofRows
private theorem box27686_0_gram443_run0_eq : (box27686_0_gram437_right.bind (run row27686Orientation.signs 3 0x817387a175a1)) = box27686_0_gram443_run0 := by decide +kernel

private theorem box27686_0_gram443_run : box27686_0_gram437_right.bind (run row27686Orientation.signs 3 0x817387a175a1) = box27686_0_gram443_run0 :=
  box27686_0_gram443_run0_eq

private def box27686_0_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram443_run0 0 0 3 7 (70248578464206) false).map Grid.toRows)
private def box27686_0_gram443_left : Option (Grid 12) := box27686_0_gram443_leftRows.map Grid.ofRows
private theorem box27686_0_gram443_left_eq : splitChild? row27686Orientation.signs box27686_0_gram443_run0 0 0 3 7 (70248578464206) false = box27686_0_gram443_left := by decide +kernel

private def box27686_0_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram443_run0 0 0 3 7 (70248578464206) true).map Grid.toRows)
private def box27686_0_gram443_right : Option (Grid 12) := box27686_0_gram443_rightRows.map Grid.ofRows
private theorem box27686_0_gram443_right_eq : splitChild? row27686Orientation.signs box27686_0_gram443_run0 0 0 3 7 (70248578464206) true = box27686_0_gram443_right := by decide +kernel

private def box27686_0_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram443_left.bind (run row27686Orientation.signs 32 0x63212130321063876187218661a56175826576838573827352738173637287a1a68176818671876176212130321063a861a5a6858573817387a1a62186212130321086a561a58573a27382738173a6537653635287a1213063203210527381732173607287a1a37153717031))).map Grid.toRows)
private def box27686_0_gram444_run0 : Option (Grid 12) := box27686_0_gram444_run0Rows.map Grid.ofRows
private theorem box27686_0_gram444_run0_eq : (box27686_0_gram443_left.bind (run row27686Orientation.signs 32 0x63212130321063876187218661a56175826576838573827352738173637287a1a68176818671876176212130321063a861a5a6858573817387a1a62186212130321086a561a58573a27382738173a6537653635287a1213063203210527381732173607287a1a37153717031)) = box27686_0_gram444_run0 := by decide +kernel

private def box27686_0_gram444_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram444_run0.bind (run row27686Orientation.signs 22 0x63212130321063876187218661a56175826576838573827352738173637287a1a68176818671876176212130))).map Grid.toRows)
private def box27686_0_gram444_run32 : Option (Grid 12) := box27686_0_gram444_run32Rows.map Grid.ofRows
private theorem box27686_0_gram444_run32_eq : (box27686_0_gram444_run0.bind (run row27686Orientation.signs 22 0x63212130321063876187218661a56175826576838573827352738173637287a1a68176818671876176212130)) = box27686_0_gram444_run32 := by decide +kernel

private theorem box27686_0_gram444_run : box27686_0_gram443_left.bind (run row27686Orientation.signs 54 0x63212130321063876187218661a56175826576838573827352738173637287a1a68176818671876176212130321063a861a5a6858573817387a1a62186212130321086a561a58573a27382738173a6537653635287a1213063203210527381732173607287a1a37153717031) = box27686_0_gram444_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x63212130321063876187218661a56175826576838573827352738173637287a1a68176818671876176212130321063a861a5a6858573817387a1a62186212130321086a561a58573a27382738173a6537653635287a1213063203210527381732173607287a1a37153717031 box27686_0_gram444_run0_eq (box27686_0_gram444_run32_eq)

def box27686_0_gram444 : Tree 12 := .close 54 0x63212130321063876187218661a56175826576838573827352738173637287a1a68176818671876176212130321063a861a5a6858573817387a1a62186212130321086a561a58573a27382738173a6537653635287a1213063203210527381732173607287a1a37153717031
private theorem box27686_0_gram444_checked : box27686_0_gram444.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram443_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram444_run (by decide +kernel)

private def box27686_0_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram443_right.bind (run row27686Orientation.signs 15 0x3210817387a121303210817387a121303210213032108173217387a18471))).map Grid.toRows)
private def box27686_0_gram445_run0 : Option (Grid 12) := box27686_0_gram445_run0Rows.map Grid.ofRows
private theorem box27686_0_gram445_run0_eq : (box27686_0_gram443_right.bind (run row27686Orientation.signs 15 0x3210817387a121303210817387a121303210213032108173217387a18471)) = box27686_0_gram445_run0 := by decide +kernel

private theorem box27686_0_gram445_run : box27686_0_gram443_right.bind (run row27686Orientation.signs 15 0x3210817387a121303210817387a121303210213032108173217387a18471) = box27686_0_gram445_run0 :=
  box27686_0_gram445_run0_eq

private def box27686_0_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram445_run0 0 0 1 7 (-25507548262540) false).map Grid.toRows)
private def box27686_0_gram445_left : Option (Grid 12) := box27686_0_gram445_leftRows.map Grid.ofRows
private theorem box27686_0_gram445_left_eq : splitChild? row27686Orientation.signs box27686_0_gram445_run0 0 0 1 7 (-25507548262540) false = box27686_0_gram445_left := by decide +kernel

private def box27686_0_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram445_run0 0 0 1 7 (-25507548262540) true).map Grid.toRows)
private def box27686_0_gram445_right : Option (Grid 12) := box27686_0_gram445_rightRows.map Grid.ofRows
private theorem box27686_0_gram445_right_eq : splitChild? row27686Orientation.signs box27686_0_gram445_run0 0 0 1 7 (-25507548262540) true = box27686_0_gram445_right := by decide +kernel

private def box27686_0_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram445_left.bind (run row27686Orientation.signs 32 0xb265b253b562b2a1ba81b5a8b398b198b197b1849174819397839173ba3287a1b78185718471874184909840b39881939783b1839173807387a18471973190319840b398b794b1849174819397839173807387a18471903184908193978352739173807387a1403198409174819397839843914387a184a15371437140318490984084a743a7a2738173807387a175a1a471a3717031))).map Grid.toRows)
private def box27686_0_gram446_run0 : Option (Grid 12) := box27686_0_gram446_run0Rows.map Grid.ofRows
private theorem box27686_0_gram446_run0_eq : (box27686_0_gram445_left.bind (run row27686Orientation.signs 32 0xb265b253b562b2a1ba81b5a8b398b198b197b1849174819397839173ba3287a1b78185718471874184909840b39881939783b1839173807387a18471973190319840b398b794b1849174819397839173807387a18471903184908193978352739173807387a1403198409174819397839843914387a184a15371437140318490984084a743a7a2738173807387a175a1a471a3717031)) = box27686_0_gram446_run0 := by decide +kernel

private def box27686_0_gram446_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram446_run0.bind (run row27686Orientation.signs 32 0xb265b253b562b2a1ba81b5a8b398b198b197b1849174819397839173ba3287a1b78185718471874184909840b39881939783b1839173807387a18471973190319840b398b794b1849174819397839173807387a18471))).map Grid.toRows)
private def box27686_0_gram446_run32 : Option (Grid 12) := box27686_0_gram446_run32Rows.map Grid.ofRows
private theorem box27686_0_gram446_run32_eq : (box27686_0_gram446_run0.bind (run row27686Orientation.signs 32 0xb265b253b562b2a1ba81b5a8b398b198b197b1849174819397839173ba3287a1b78185718471874184909840b39881939783b1839173807387a18471973190319840b398b794b1849174819397839173807387a18471)) = box27686_0_gram446_run32 := by decide +kernel

private def box27686_0_gram446_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram446_run32.bind (run row27686Orientation.signs 11 0xb265b253b562b2a1ba81b5a8b398b198b197b1849174))).map Grid.toRows)
private def box27686_0_gram446_run64 : Option (Grid 12) := box27686_0_gram446_run64Rows.map Grid.ofRows
private theorem box27686_0_gram446_run64_eq : (box27686_0_gram446_run32.bind (run row27686Orientation.signs 11 0xb265b253b562b2a1ba81b5a8b398b198b197b1849174)) = box27686_0_gram446_run64 := by decide +kernel

private theorem box27686_0_gram446_run : box27686_0_gram445_left.bind (run row27686Orientation.signs 75 0xb265b253b562b2a1ba81b5a8b398b198b197b1849174819397839173ba3287a1b78185718471874184909840b39881939783b1839173807387a18471973190319840b398b794b1849174819397839173807387a18471903184908193978352739173807387a1403198409174819397839843914387a184a15371437140318490984084a743a7a2738173807387a175a1a471a3717031) = box27686_0_gram446_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0xb265b253b562b2a1ba81b5a8b398b198b197b1849174819397839173ba3287a1b78185718471874184909840b39881939783b1839173807387a18471973190319840b398b794b1849174819397839173807387a18471903184908193978352739173807387a1403198409174819397839843914387a184a15371437140318490984084a743a7a2738173807387a175a1a471a3717031 box27686_0_gram446_run0_eq (run_from_eq row27686Orientation.signs 32 11 0xb265b253b562b2a1ba81b5a8b398b198b197b1849174819397839173ba3287a1b78185718471874184909840b39881939783b1839173807387a18471973190319840b398b794b1849174819397839173807387a18471 box27686_0_gram446_run32_eq (box27686_0_gram446_run64_eq))

def box27686_0_gram446 : Tree 12 := .close 75 0xb265b253b562b2a1ba81b5a8b398b198b197b1849174819397839173ba3287a1b78185718471874184909840b39881939783b1839173807387a18471973190319840b398b794b1849174819397839173807387a18471903184908193978352739173807387a1403198409174819397839843914387a184a15371437140318490984084a743a7a2738173807387a175a1a471a3717031
private theorem box27686_0_gram446_checked : box27686_0_gram446.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram445_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram446_run (by decide +kernel)

private def box27686_0_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram445_right.bind (run row27686Orientation.signs 32 0x6051602150212130321061875286218661758265857382735273817387a1867176212130321061a58173a6537653635287a15371213063203210527381732173607287a175a1a37153717031))).map Grid.toRows)
private def box27686_0_gram447_run0 : Option (Grid 12) := box27686_0_gram447_run0Rows.map Grid.ofRows
private theorem box27686_0_gram447_run0_eq : (box27686_0_gram445_right.bind (run row27686Orientation.signs 32 0x6051602150212130321061875286218661758265857382735273817387a1867176212130321061a58173a6537653635287a15371213063203210527381732173607287a175a1a37153717031)) = box27686_0_gram447_run0 := by decide +kernel

private def box27686_0_gram447_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram447_run0.bind (run row27686Orientation.signs 6 0x605160215021213032106187))).map Grid.toRows)
private def box27686_0_gram447_run32 : Option (Grid 12) := box27686_0_gram447_run32Rows.map Grid.ofRows
private theorem box27686_0_gram447_run32_eq : (box27686_0_gram447_run0.bind (run row27686Orientation.signs 6 0x605160215021213032106187)) = box27686_0_gram447_run32 := by decide +kernel

private theorem box27686_0_gram447_run : box27686_0_gram445_right.bind (run row27686Orientation.signs 38 0x6051602150212130321061875286218661758265857382735273817387a1867176212130321061a58173a6537653635287a15371213063203210527381732173607287a175a1a37153717031) = box27686_0_gram447_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x6051602150212130321061875286218661758265857382735273817387a1867176212130321061a58173a6537653635287a15371213063203210527381732173607287a175a1a37153717031 box27686_0_gram447_run0_eq (box27686_0_gram447_run32_eq)

def box27686_0_gram447 : Tree 12 := .close 38 0x6051602150212130321061875286218661758265857382735273817387a1867176212130321061a58173a6537653635287a15371213063203210527381732173607287a175a1a37153717031
private theorem box27686_0_gram447_checked : box27686_0_gram447.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram445_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram447_run (by decide +kernel)

def box27686_0_gram445 : Tree 12 := .split 15 0x3210817387a121303210817387a121303210213032108173217387a18471 1 7 (-25507548262540) box27686_0_gram446 box27686_0_gram447
private theorem box27686_0_gram445_checked : box27686_0_gram445.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram443_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram445_run box27686_0_gram445_left_eq box27686_0_gram445_right_eq box27686_0_gram446_checked box27686_0_gram447_checked

def box27686_0_gram443 : Tree 12 := .split 3 0x817387a175a1 3 7 (70248578464206) box27686_0_gram444 box27686_0_gram445
private theorem box27686_0_gram443_checked : box27686_0_gram443.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram437_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram443_run box27686_0_gram443_left_eq box27686_0_gram443_right_eq box27686_0_gram444_checked box27686_0_gram445_checked

def box27686_0_gram437 : Tree 12 := .split 9 0x2130321021303210217321303210a2732173 1 10 (84995899205686) box27686_0_gram438 box27686_0_gram443
private theorem box27686_0_gram437_checked : box27686_0_gram437.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram433_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram437_run box27686_0_gram437_left_eq box27686_0_gram437_right_eq box27686_0_gram438_checked box27686_0_gram443_checked

def box27686_0_gram433 : Tree 12 := .split 2 0x32707031 1 7 (-37405218451169) box27686_0_gram434 box27686_0_gram437
theorem box27686_0_gram433_checked : box27686_0_gram433.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram432_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram433_run box27686_0_gram433_left_eq box27686_0_gram433_right_eq box27686_0_gram434_checked box27686_0_gram437_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
