module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.Bounds

/-! # Gram checks for row 36653 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_13_gram367_run : box36653_13_gram366_left.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram366_left :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram366_left

private def box36653_13_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram366_left 0 0 0 5 (175480232555112) false).map Grid.toRows)
private def box36653_13_gram367_left : Option (Grid 11) := box36653_13_gram367_leftRows.map Grid.ofRows
private theorem box36653_13_gram367_left_eq : splitChild? row36653Orientation.signs box36653_13_gram366_left 0 0 0 5 (175480232555112) false = box36653_13_gram367_left := by decide +kernel

private def box36653_13_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram366_left 0 0 0 5 (175480232555112) true).map Grid.toRows)
private def box36653_13_gram367_right : Option (Grid 11) := box36653_13_gram367_rightRows.map Grid.ofRows
private theorem box36653_13_gram367_right_eq : splitChild? row36653Orientation.signs box36653_13_gram366_left 0 0 0 5 (175480232555112) true = box36653_13_gram367_right := by decide +kernel

private def box36653_13_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram367_left.bind (run row36653Orientation.signs 7 0xa0525310a2853180825081502150))).map Grid.toRows)
private def box36653_13_gram368_run0 : Option (Grid 11) := box36653_13_gram368_run0Rows.map Grid.ofRows
private theorem box36653_13_gram368_run0_eq : (box36653_13_gram367_left.bind (run row36653Orientation.signs 7 0xa0525310a2853180825081502150)) = box36653_13_gram368_run0 := by decide +kernel

private theorem box36653_13_gram368_run : box36653_13_gram367_left.bind (run row36653Orientation.signs 7 0xa0525310a2853180825081502150) = box36653_13_gram368_run0 :=
  box36653_13_gram368_run0_eq

private def box36653_13_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram368_run0 0 0 0 8 (26946558760064) false).map Grid.toRows)
private def box36653_13_gram368_left : Option (Grid 11) := box36653_13_gram368_leftRows.map Grid.ofRows
private theorem box36653_13_gram368_left_eq : splitChild? row36653Orientation.signs box36653_13_gram368_run0 0 0 0 8 (26946558760064) false = box36653_13_gram368_left := by decide +kernel

private def box36653_13_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram368_run0 0 0 0 8 (26946558760064) true).map Grid.toRows)
private def box36653_13_gram368_right : Option (Grid 11) := box36653_13_gram368_rightRows.map Grid.ofRows
private theorem box36653_13_gram368_right_eq : splitChild? row36653Orientation.signs box36653_13_gram368_run0 0 0 0 8 (26946558760064) true = box36653_13_gram368_right := by decide +kernel

private def box36653_13_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram368_left.bind (run row36653Orientation.signs 8 0x54205410428640866084405164a0a6805480a685405154806520a085608340515480))).map Grid.toRows)
private def box36653_13_gram369_run0 : Option (Grid 11) := box36653_13_gram369_run0Rows.map Grid.ofRows
private theorem box36653_13_gram369_run0_eq : (box36653_13_gram368_left.bind (run row36653Orientation.signs 8 0x54205410428640866084405164a0a6805480a685405154806520a085608340515480)) = box36653_13_gram369_run0 := by decide +kernel

private def box36653_13_gram369_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram369_run0.bind (run row36653Orientation.signs 8 0x54205410428640866084405164a0a6805480))).map Grid.toRows)
private def box36653_13_gram369_run8 : Option (Grid 11) := box36653_13_gram369_run8Rows.map Grid.ofRows
private theorem box36653_13_gram369_run8_eq : (box36653_13_gram369_run0.bind (run row36653Orientation.signs 8 0x54205410428640866084405164a0a6805480)) = box36653_13_gram369_run8 := by decide +kernel

private def box36653_13_gram369_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram369_run8.bind (run row36653Orientation.signs 1 0x5420))).map Grid.toRows)
private def box36653_13_gram369_run16 : Option (Grid 11) := box36653_13_gram369_run16Rows.map Grid.ofRows
private theorem box36653_13_gram369_run16_eq : (box36653_13_gram369_run8.bind (run row36653Orientation.signs 1 0x5420)) = box36653_13_gram369_run16 := by decide +kernel

private theorem box36653_13_gram369_run : box36653_13_gram368_left.bind (run row36653Orientation.signs 17 0x54205410428640866084405164a0a6805480a685405154806520a085608340515480) = box36653_13_gram369_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x54205410428640866084405164a0a6805480a685405154806520a085608340515480 box36653_13_gram369_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x54205410428640866084405164a0a6805480 box36653_13_gram369_run8_eq (box36653_13_gram369_run16_eq))

def box36653_13_gram369 : Tree 11 := .close 17 0x54205410428640866084405164a0a6805480a685405154806520a085608340515480
private theorem box36653_13_gram369_checked : box36653_13_gram369.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram368_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram369_run (by decide +kernel)

private def box36653_13_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram368_right.bind (run row36653Orientation.signs 3 0x321031808150))).map Grid.toRows)
private def box36653_13_gram370_run0 : Option (Grid 11) := box36653_13_gram370_run0Rows.map Grid.ofRows
private theorem box36653_13_gram370_run0_eq : (box36653_13_gram368_right.bind (run row36653Orientation.signs 3 0x321031808150)) = box36653_13_gram370_run0 := by decide +kernel

private theorem box36653_13_gram370_run : box36653_13_gram368_right.bind (run row36653Orientation.signs 3 0x321031808150) = box36653_13_gram370_run0 :=
  box36653_13_gram370_run0_eq

private def box36653_13_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram370_run0 0 0 5 8 (-76457783358415) false).map Grid.toRows)
private def box36653_13_gram370_left : Option (Grid 11) := box36653_13_gram370_leftRows.map Grid.ofRows
private theorem box36653_13_gram370_left_eq : splitChild? row36653Orientation.signs box36653_13_gram370_run0 0 0 5 8 (-76457783358415) false = box36653_13_gram370_left := by decide +kernel

private def box36653_13_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram370_run0 0 0 5 8 (-76457783358415) true).map Grid.toRows)
private def box36653_13_gram370_right : Option (Grid 11) := box36653_13_gram370_rightRows.map Grid.ofRows
private theorem box36653_13_gram370_right_eq : splitChild? row36653Orientation.signs box36653_13_gram370_run0 0 0 5 8 (-76457783358415) true = box36653_13_gram370_right := by decide +kernel

private def box36653_13_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram370_left.bind (run row36653Orientation.signs 8 0x64a0a685a08360526532612053a8a3856085a365653253a8a365a680a685a085658253808250))).map Grid.toRows)
private def box36653_13_gram371_run0 : Option (Grid 11) := box36653_13_gram371_run0Rows.map Grid.ofRows
private theorem box36653_13_gram371_run0_eq : (box36653_13_gram370_left.bind (run row36653Orientation.signs 8 0x64a0a685a08360526532612053a8a3856085a365653253a8a365a680a685a085658253808250)) = box36653_13_gram371_run0 := by decide +kernel

private def box36653_13_gram371_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram371_run0.bind (run row36653Orientation.signs 8 0x64a0a685a08360526532612053a8a3856085a3656532))).map Grid.toRows)
private def box36653_13_gram371_run8 : Option (Grid 11) := box36653_13_gram371_run8Rows.map Grid.ofRows
private theorem box36653_13_gram371_run8_eq : (box36653_13_gram371_run0.bind (run row36653Orientation.signs 8 0x64a0a685a08360526532612053a8a3856085a3656532)) = box36653_13_gram371_run8 := by decide +kernel

private def box36653_13_gram371_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram371_run8.bind (run row36653Orientation.signs 3 0x64a0a685a083))).map Grid.toRows)
private def box36653_13_gram371_run16 : Option (Grid 11) := box36653_13_gram371_run16Rows.map Grid.ofRows
private theorem box36653_13_gram371_run16_eq : (box36653_13_gram371_run8.bind (run row36653Orientation.signs 3 0x64a0a685a083)) = box36653_13_gram371_run16 := by decide +kernel

private theorem box36653_13_gram371_run : box36653_13_gram370_left.bind (run row36653Orientation.signs 19 0x64a0a685a08360526532612053a8a3856085a365653253a8a365a680a685a085658253808250) = box36653_13_gram371_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x64a0a685a08360526532612053a8a3856085a365653253a8a365a680a685a085658253808250 box36653_13_gram371_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x64a0a685a08360526532612053a8a3856085a3656532 box36653_13_gram371_run8_eq (box36653_13_gram371_run16_eq))

private def box36653_13_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram371_run16 0 0 0 5 (163102426405524) false).map Grid.toRows)
private def box36653_13_gram371_left : Option (Grid 11) := box36653_13_gram371_leftRows.map Grid.ofRows
private theorem box36653_13_gram371_left_eq : splitChild? row36653Orientation.signs box36653_13_gram371_run16 0 0 0 5 (163102426405524) false = box36653_13_gram371_left := by decide +kernel

private def box36653_13_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram371_run16 0 0 0 5 (163102426405524) true).map Grid.toRows)
private def box36653_13_gram371_right : Option (Grid 11) := box36653_13_gram371_rightRows.map Grid.ofRows
private theorem box36653_13_gram371_right_eq : splitChild? row36653Orientation.signs box36653_13_gram371_run16 0 0 0 5 (163102426405524) true = box36653_13_gram371_right := by decide +kernel

private def box36653_13_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram371_left.bind (run row36653Orientation.signs 8 0x432143803180814043104210321040a64286a68531656184605265324081325081502150))).map Grid.toRows)
private def box36653_13_gram372_run0 : Option (Grid 11) := box36653_13_gram372_run0Rows.map Grid.ofRows
private theorem box36653_13_gram372_run0_eq : (box36653_13_gram371_left.bind (run row36653Orientation.signs 8 0x432143803180814043104210321040a64286a68531656184605265324081325081502150)) = box36653_13_gram372_run0 := by decide +kernel

private def box36653_13_gram372_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram372_run0.bind (run row36653Orientation.signs 8 0x432143803180814043104210321040a64286a685))).map Grid.toRows)
private def box36653_13_gram372_run8 : Option (Grid 11) := box36653_13_gram372_run8Rows.map Grid.ofRows
private theorem box36653_13_gram372_run8_eq : (box36653_13_gram372_run0.bind (run row36653Orientation.signs 8 0x432143803180814043104210321040a64286a685)) = box36653_13_gram372_run8 := by decide +kernel

private def box36653_13_gram372_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram372_run8.bind (run row36653Orientation.signs 2 0x43214380))).map Grid.toRows)
private def box36653_13_gram372_run16 : Option (Grid 11) := box36653_13_gram372_run16Rows.map Grid.ofRows
private theorem box36653_13_gram372_run16_eq : (box36653_13_gram372_run8.bind (run row36653Orientation.signs 2 0x43214380)) = box36653_13_gram372_run16 := by decide +kernel

private theorem box36653_13_gram372_run : box36653_13_gram371_left.bind (run row36653Orientation.signs 18 0x432143803180814043104210321040a64286a68531656184605265324081325081502150) = box36653_13_gram372_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x432143803180814043104210321040a64286a68531656184605265324081325081502150 box36653_13_gram372_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x432143803180814043104210321040a64286a685 box36653_13_gram372_run8_eq (box36653_13_gram372_run16_eq))

def box36653_13_gram372 : Tree 11 := .close 18 0x432143803180814043104210321040a64286a68531656184605265324081325081502150
private theorem box36653_13_gram372_checked : box36653_13_gram372.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram371_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram372_run (by decide +kernel)

private def box36653_13_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram371_right.bind (run row36653Orientation.signs 7 0x6321321061846132815031502150))).map Grid.toRows)
private def box36653_13_gram373_run0 : Option (Grid 11) := box36653_13_gram373_run0Rows.map Grid.ofRows
private theorem box36653_13_gram373_run0_eq : (box36653_13_gram371_right.bind (run row36653Orientation.signs 7 0x6321321061846132815031502150)) = box36653_13_gram373_run0 := by decide +kernel

private theorem box36653_13_gram373_run : box36653_13_gram371_right.bind (run row36653Orientation.signs 7 0x6321321061846132815031502150) = box36653_13_gram373_run0 :=
  box36653_13_gram373_run0_eq

def box36653_13_gram373 : Tree 11 := .close 7 0x6321321061846132815031502150
private theorem box36653_13_gram373_checked : box36653_13_gram373.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram371_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram373_run (by decide +kernel)

def box36653_13_gram371 : Tree 11 := .split 19 0x64a0a685a08360526532612053a8a3856085a365653253a8a365a680a685a085658253808250 0 5 (163102426405524) box36653_13_gram372 box36653_13_gram373
private theorem box36653_13_gram371_checked : box36653_13_gram371.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram370_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram371_run box36653_13_gram371_left_eq box36653_13_gram371_right_eq box36653_13_gram372_checked box36653_13_gram373_checked

private def box36653_13_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram370_right.bind (run row36653Orientation.signs 8 0x4086608460524051652064205420421042866084405164a05480a685a0856582405154808250))).map Grid.toRows)
private def box36653_13_gram374_run0 : Option (Grid 11) := box36653_13_gram374_run0Rows.map Grid.ofRows
private theorem box36653_13_gram374_run0_eq : (box36653_13_gram370_right.bind (run row36653Orientation.signs 8 0x4086608460524051652064205420421042866084405164a05480a685a0856582405154808250)) = box36653_13_gram374_run0 := by decide +kernel

private def box36653_13_gram374_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram374_run0.bind (run row36653Orientation.signs 8 0x40866084605240516520642054204210428660844051))).map Grid.toRows)
private def box36653_13_gram374_run8 : Option (Grid 11) := box36653_13_gram374_run8Rows.map Grid.ofRows
private theorem box36653_13_gram374_run8_eq : (box36653_13_gram374_run0.bind (run row36653Orientation.signs 8 0x40866084605240516520642054204210428660844051)) = box36653_13_gram374_run8 := by decide +kernel

private def box36653_13_gram374_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram374_run8.bind (run row36653Orientation.signs 3 0x408660846052))).map Grid.toRows)
private def box36653_13_gram374_run16 : Option (Grid 11) := box36653_13_gram374_run16Rows.map Grid.ofRows
private theorem box36653_13_gram374_run16_eq : (box36653_13_gram374_run8.bind (run row36653Orientation.signs 3 0x408660846052)) = box36653_13_gram374_run16 := by decide +kernel

private theorem box36653_13_gram374_run : box36653_13_gram370_right.bind (run row36653Orientation.signs 19 0x4086608460524051652064205420421042866084405164a05480a685a0856582405154808250) = box36653_13_gram374_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x4086608460524051652064205420421042866084405164a05480a685a0856582405154808250 box36653_13_gram374_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x40866084605240516520642054204210428660844051 box36653_13_gram374_run8_eq (box36653_13_gram374_run16_eq))

def box36653_13_gram374 : Tree 11 := .close 19 0x4086608460524051652064205420421042866084405164a05480a685a0856582405154808250
private theorem box36653_13_gram374_checked : box36653_13_gram374.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram370_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram374_run (by decide +kernel)

def box36653_13_gram370 : Tree 11 := .split 3 0x321031808150 5 8 (-76457783358415) box36653_13_gram371 box36653_13_gram374
private theorem box36653_13_gram370_checked : box36653_13_gram370.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram368_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram370_run box36653_13_gram370_left_eq box36653_13_gram370_right_eq box36653_13_gram371_checked box36653_13_gram374_checked

def box36653_13_gram368 : Tree 11 := .split 7 0xa0525310a2853180825081502150 0 8 (26946558760064) box36653_13_gram369 box36653_13_gram370
private theorem box36653_13_gram368_checked : box36653_13_gram368.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram367_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram368_run box36653_13_gram368_left_eq box36653_13_gram368_right_eq box36653_13_gram369_checked box36653_13_gram370_checked

private theorem box36653_13_gram375_run : box36653_13_gram367_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram367_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram367_right

private def box36653_13_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram367_right 0 0 0 8 (26946558760064) false).map Grid.toRows)
private def box36653_13_gram375_left : Option (Grid 11) := box36653_13_gram375_leftRows.map Grid.ofRows
private theorem box36653_13_gram375_left_eq : splitChild? row36653Orientation.signs box36653_13_gram367_right 0 0 0 8 (26946558760064) false = box36653_13_gram375_left := by decide +kernel

private def box36653_13_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram367_right 0 0 0 8 (26946558760064) true).map Grid.toRows)
private def box36653_13_gram375_right : Option (Grid 11) := box36653_13_gram375_rightRows.map Grid.ofRows
private theorem box36653_13_gram375_right_eq : splitChild? row36653Orientation.signs box36653_13_gram367_right 0 0 0 8 (26946558760064) true = box36653_13_gram375_right := by decide +kernel

private def box36653_13_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram375_left.bind (run row36653Orientation.signs 8 0x60526520a05260526520a2856083408182508150))).map Grid.toRows)
private def box36653_13_gram376_run0 : Option (Grid 11) := box36653_13_gram376_run0Rows.map Grid.ofRows
private theorem box36653_13_gram376_run0_eq : (box36653_13_gram375_left.bind (run row36653Orientation.signs 8 0x60526520a05260526520a2856083408182508150)) = box36653_13_gram376_run0 := by decide +kernel

private def box36653_13_gram376_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram376_run0.bind (run row36653Orientation.signs 2 0x60526520))).map Grid.toRows)
private def box36653_13_gram376_run8 : Option (Grid 11) := box36653_13_gram376_run8Rows.map Grid.ofRows
private theorem box36653_13_gram376_run8_eq : (box36653_13_gram376_run0.bind (run row36653Orientation.signs 2 0x60526520)) = box36653_13_gram376_run8 := by decide +kernel

private theorem box36653_13_gram376_run : box36653_13_gram375_left.bind (run row36653Orientation.signs 10 0x60526520a05260526520a2856083408182508150) = box36653_13_gram376_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x60526520a05260526520a2856083408182508150 box36653_13_gram376_run0_eq (box36653_13_gram376_run8_eq)

private def box36653_13_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram376_run8 0 0 5 8 (-76457783358415) false).map Grid.toRows)
private def box36653_13_gram376_left : Option (Grid 11) := box36653_13_gram376_leftRows.map Grid.ofRows
private theorem box36653_13_gram376_left_eq : splitChild? row36653Orientation.signs box36653_13_gram376_run8 0 0 5 8 (-76457783358415) false = box36653_13_gram376_left := by decide +kernel

private def box36653_13_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram376_run8 0 0 5 8 (-76457783358415) true).map Grid.toRows)
private def box36653_13_gram376_right : Option (Grid 11) := box36653_13_gram376_rightRows.map Grid.ofRows
private theorem box36653_13_gram376_right_eq : splitChild? row36653Orientation.signs box36653_13_gram376_run8 0 0 5 8 (-76457783358415) true = box36653_13_gram376_right := by decide +kernel

private def box36653_13_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram376_left.bind (run row36653Orientation.signs 8 0x504154204286408660844051648054805410408664a0a680a685a085))).map Grid.toRows)
private def box36653_13_gram377_run0 : Option (Grid 11) := box36653_13_gram377_run0Rows.map Grid.ofRows
private theorem box36653_13_gram377_run0_eq : (box36653_13_gram376_left.bind (run row36653Orientation.signs 8 0x504154204286408660844051648054805410408664a0a680a685a085)) = box36653_13_gram377_run0 := by decide +kernel

private def box36653_13_gram377_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram377_run0.bind (run row36653Orientation.signs 6 0x504154204286408660844051))).map Grid.toRows)
private def box36653_13_gram377_run8 : Option (Grid 11) := box36653_13_gram377_run8Rows.map Grid.ofRows
private theorem box36653_13_gram377_run8_eq : (box36653_13_gram377_run0.bind (run row36653Orientation.signs 6 0x504154204286408660844051)) = box36653_13_gram377_run8 := by decide +kernel

private theorem box36653_13_gram377_run : box36653_13_gram376_left.bind (run row36653Orientation.signs 14 0x504154204286408660844051648054805410408664a0a680a685a085) = box36653_13_gram377_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x504154204286408660844051648054805410408664a0a680a685a085 box36653_13_gram377_run0_eq (box36653_13_gram377_run8_eq)

def box36653_13_gram377 : Tree 11 := .close 14 0x504154204286408660844051648054805410408664a0a680a685a085
private theorem box36653_13_gram377_checked : box36653_13_gram377.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram376_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram377_run (by decide +kernel)

private def box36653_13_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram376_right.bind (run row36653Orientation.signs 8 0x408660846052405164a0a6805480a085405165805480))).map Grid.toRows)
private def box36653_13_gram378_run0 : Option (Grid 11) := box36653_13_gram378_run0Rows.map Grid.ofRows
private theorem box36653_13_gram378_run0_eq : (box36653_13_gram376_right.bind (run row36653Orientation.signs 8 0x408660846052405164a0a6805480a085405165805480)) = box36653_13_gram378_run0 := by decide +kernel

private def box36653_13_gram378_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram378_run0.bind (run row36653Orientation.signs 3 0x408660846052))).map Grid.toRows)
private def box36653_13_gram378_run8 : Option (Grid 11) := box36653_13_gram378_run8Rows.map Grid.ofRows
private theorem box36653_13_gram378_run8_eq : (box36653_13_gram378_run0.bind (run row36653Orientation.signs 3 0x408660846052)) = box36653_13_gram378_run8 := by decide +kernel

private theorem box36653_13_gram378_run : box36653_13_gram376_right.bind (run row36653Orientation.signs 11 0x408660846052405164a0a6805480a085405165805480) = box36653_13_gram378_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x408660846052405164a0a6805480a085405165805480 box36653_13_gram378_run0_eq (box36653_13_gram378_run8_eq)

def box36653_13_gram378 : Tree 11 := .close 11 0x408660846052405164a0a6805480a085405165805480
private theorem box36653_13_gram378_checked : box36653_13_gram378.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram376_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram378_run (by decide +kernel)

def box36653_13_gram376 : Tree 11 := .split 10 0x60526520a05260526520a2856083408182508150 5 8 (-76457783358415) box36653_13_gram377 box36653_13_gram378
private theorem box36653_13_gram376_checked : box36653_13_gram376.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram375_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram376_run box36653_13_gram376_left_eq box36653_13_gram376_right_eq box36653_13_gram377_checked box36653_13_gram378_checked

private theorem box36653_13_gram379_run : box36653_13_gram375_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram375_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram375_right

private def box36653_13_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram375_right 0 0 5 8 (-76457783358415) false).map Grid.toRows)
private def box36653_13_gram379_left : Option (Grid 11) := box36653_13_gram379_leftRows.map Grid.ofRows
private theorem box36653_13_gram379_left_eq : splitChild? row36653Orientation.signs box36653_13_gram375_right 0 0 5 8 (-76457783358415) false = box36653_13_gram379_left := by decide +kernel

private def box36653_13_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram375_right 0 0 5 8 (-76457783358415) true).map Grid.toRows)
private def box36653_13_gram379_right : Option (Grid 11) := box36653_13_gram379_rightRows.map Grid.ofRows
private theorem box36653_13_gram379_right_eq : splitChild? row36653Orientation.signs box36653_13_gram375_right 0 0 5 8 (-76457783358415) true = box36653_13_gram379_right := by decide +kernel

private def box36653_13_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram379_left.bind (run row36653Orientation.signs 3 0xa052a2858250))).map Grid.toRows)
private def box36653_13_gram380_run0 : Option (Grid 11) := box36653_13_gram380_run0Rows.map Grid.ofRows
private theorem box36653_13_gram380_run0_eq : (box36653_13_gram379_left.bind (run row36653Orientation.signs 3 0xa052a2858250)) = box36653_13_gram380_run0 := by decide +kernel

private theorem box36653_13_gram380_run : box36653_13_gram379_left.bind (run row36653Orientation.signs 3 0xa052a2858250) = box36653_13_gram380_run0 :=
  box36653_13_gram380_run0_eq

private def box36653_13_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram380_run0 0 0 0 5 (187858038704699) false).map Grid.toRows)
private def box36653_13_gram380_left : Option (Grid 11) := box36653_13_gram380_leftRows.map Grid.ofRows
private theorem box36653_13_gram380_left_eq : splitChild? row36653Orientation.signs box36653_13_gram380_run0 0 0 0 5 (187858038704699) false = box36653_13_gram380_left := by decide +kernel

private def box36653_13_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram380_run0 0 0 0 5 (187858038704699) true).map Grid.toRows)
private def box36653_13_gram380_right : Option (Grid 11) := box36653_13_gram380_rightRows.map Grid.ofRows
private theorem box36653_13_gram380_right_eq : splitChild? row36653Orientation.signs box36653_13_gram380_run0 0 0 0 5 (187858038704699) true = box36653_13_gram380_right := by decide +kernel

private def box36653_13_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram380_left.bind (run row36653Orientation.signs 8 0x632132106184316264a06184605261326120321064a8a685a0856085658240813180825081502150))).map Grid.toRows)
private def box36653_13_gram381_run0 : Option (Grid 11) := box36653_13_gram381_run0Rows.map Grid.ofRows
private theorem box36653_13_gram381_run0_eq : (box36653_13_gram380_left.bind (run row36653Orientation.signs 8 0x632132106184316264a06184605261326120321064a8a685a0856085658240813180825081502150)) = box36653_13_gram381_run0 := by decide +kernel

private def box36653_13_gram381_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram381_run0.bind (run row36653Orientation.signs 8 0x632132106184316264a06184605261326120321064a8a685))).map Grid.toRows)
private def box36653_13_gram381_run8 : Option (Grid 11) := box36653_13_gram381_run8Rows.map Grid.ofRows
private theorem box36653_13_gram381_run8_eq : (box36653_13_gram381_run0.bind (run row36653Orientation.signs 8 0x632132106184316264a06184605261326120321064a8a685)) = box36653_13_gram381_run8 := by decide +kernel

private def box36653_13_gram381_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram381_run8.bind (run row36653Orientation.signs 4 0x6321321061843162))).map Grid.toRows)
private def box36653_13_gram381_run16 : Option (Grid 11) := box36653_13_gram381_run16Rows.map Grid.ofRows
private theorem box36653_13_gram381_run16_eq : (box36653_13_gram381_run8.bind (run row36653Orientation.signs 4 0x6321321061843162)) = box36653_13_gram381_run16 := by decide +kernel

private theorem box36653_13_gram381_run : box36653_13_gram380_left.bind (run row36653Orientation.signs 20 0x632132106184316264a06184605261326120321064a8a685a0856085658240813180825081502150) = box36653_13_gram381_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x632132106184316264a06184605261326120321064a8a685a0856085658240813180825081502150 box36653_13_gram381_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x632132106184316264a06184605261326120321064a8a685 box36653_13_gram381_run8_eq (box36653_13_gram381_run16_eq))

def box36653_13_gram381 : Tree 11 := .close 20 0x632132106184316264a06184605261326120321064a8a685a0856085658240813180825081502150
private theorem box36653_13_gram381_checked : box36653_13_gram381.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram380_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram381_run (by decide +kernel)

private def box36653_13_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram380_right.bind (run row36653Orientation.signs 8 0x632161846453816265326132531032103162615265325310321031626184615264a03210a685a08565823180825081502150))).map Grid.toRows)
private def box36653_13_gram382_run0 : Option (Grid 11) := box36653_13_gram382_run0Rows.map Grid.ofRows
private theorem box36653_13_gram382_run0_eq : (box36653_13_gram380_right.bind (run row36653Orientation.signs 8 0x632161846453816265326132531032103162615265325310321031626184615264a03210a685a08565823180825081502150)) = box36653_13_gram382_run0 := by decide +kernel

private def box36653_13_gram382_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram382_run0.bind (run row36653Orientation.signs 8 0x632161846453816265326132531032103162615265325310321031626184615264a0))).map Grid.toRows)
private def box36653_13_gram382_run8 : Option (Grid 11) := box36653_13_gram382_run8Rows.map Grid.ofRows
private theorem box36653_13_gram382_run8_eq : (box36653_13_gram382_run0.bind (run row36653Orientation.signs 8 0x632161846453816265326132531032103162615265325310321031626184615264a0)) = box36653_13_gram382_run8 := by decide +kernel

private def box36653_13_gram382_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram382_run8.bind (run row36653Orientation.signs 8 0x632161846453816265326132531032103162))).map Grid.toRows)
private def box36653_13_gram382_run16 : Option (Grid 11) := box36653_13_gram382_run16Rows.map Grid.ofRows
private theorem box36653_13_gram382_run16_eq : (box36653_13_gram382_run8.bind (run row36653Orientation.signs 8 0x632161846453816265326132531032103162)) = box36653_13_gram382_run16 := by decide +kernel

private def box36653_13_gram382_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram382_run16.bind (run row36653Orientation.signs 1 0x6321))).map Grid.toRows)
private def box36653_13_gram382_run24 : Option (Grid 11) := box36653_13_gram382_run24Rows.map Grid.ofRows
private theorem box36653_13_gram382_run24_eq : (box36653_13_gram382_run16.bind (run row36653Orientation.signs 1 0x6321)) = box36653_13_gram382_run24 := by decide +kernel

private theorem box36653_13_gram382_run : box36653_13_gram380_right.bind (run row36653Orientation.signs 25 0x632161846453816265326132531032103162615265325310321031626184615264a03210a685a08565823180825081502150) = box36653_13_gram382_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x632161846453816265326132531032103162615265325310321031626184615264a03210a685a08565823180825081502150 box36653_13_gram382_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x632161846453816265326132531032103162615265325310321031626184615264a0 box36653_13_gram382_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x632161846453816265326132531032103162 box36653_13_gram382_run16_eq (box36653_13_gram382_run24_eq)))

def box36653_13_gram382 : Tree 11 := .close 25 0x632161846453816265326132531032103162615265325310321031626184615264a03210a685a08565823180825081502150
private theorem box36653_13_gram382_checked : box36653_13_gram382.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram380_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram382_run (by decide +kernel)

def box36653_13_gram380 : Tree 11 := .split 3 0xa052a2858250 0 5 (187858038704699) box36653_13_gram381 box36653_13_gram382
private theorem box36653_13_gram380_checked : box36653_13_gram380.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram379_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram380_run box36653_13_gram380_left_eq box36653_13_gram380_right_eq box36653_13_gram381_checked box36653_13_gram382_checked

private def box36653_13_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram379_right.bind (run row36653Orientation.signs 8 0x608460524051648065205420428660846052405164a06520542042866084405164a0a6805480a085a052605240515480a685a2856582405154808250))).map Grid.toRows)
private def box36653_13_gram383_run0 : Option (Grid 11) := box36653_13_gram383_run0Rows.map Grid.ofRows
private theorem box36653_13_gram383_run0_eq : (box36653_13_gram379_right.bind (run row36653Orientation.signs 8 0x608460524051648065205420428660846052405164a06520542042866084405164a0a6805480a085a052605240515480a685a2856582405154808250)) = box36653_13_gram383_run0 := by decide +kernel

private def box36653_13_gram383_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram383_run0.bind (run row36653Orientation.signs 8 0x608460524051648065205420428660846052405164a06520542042866084405164a0a6805480a085a0526052))).map Grid.toRows)
private def box36653_13_gram383_run8 : Option (Grid 11) := box36653_13_gram383_run8Rows.map Grid.ofRows
private theorem box36653_13_gram383_run8_eq : (box36653_13_gram383_run0.bind (run row36653Orientation.signs 8 0x608460524051648065205420428660846052405164a06520542042866084405164a0a6805480a085a0526052)) = box36653_13_gram383_run8 := by decide +kernel

private def box36653_13_gram383_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram383_run8.bind (run row36653Orientation.signs 8 0x608460524051648065205420428660846052405164a0652054204286))).map Grid.toRows)
private def box36653_13_gram383_run16 : Option (Grid 11) := box36653_13_gram383_run16Rows.map Grid.ofRows
private theorem box36653_13_gram383_run16_eq : (box36653_13_gram383_run8.bind (run row36653Orientation.signs 8 0x608460524051648065205420428660846052405164a0652054204286)) = box36653_13_gram383_run16 := by decide +kernel

private def box36653_13_gram383_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram383_run16.bind (run row36653Orientation.signs 6 0x608460524051648065205420))).map Grid.toRows)
private def box36653_13_gram383_run24 : Option (Grid 11) := box36653_13_gram383_run24Rows.map Grid.ofRows
private theorem box36653_13_gram383_run24_eq : (box36653_13_gram383_run16.bind (run row36653Orientation.signs 6 0x608460524051648065205420)) = box36653_13_gram383_run24 := by decide +kernel

private theorem box36653_13_gram383_run : box36653_13_gram379_right.bind (run row36653Orientation.signs 30 0x608460524051648065205420428660846052405164a06520542042866084405164a0a6805480a085a052605240515480a685a2856582405154808250) = box36653_13_gram383_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x608460524051648065205420428660846052405164a06520542042866084405164a0a6805480a085a052605240515480a685a2856582405154808250 box36653_13_gram383_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x608460524051648065205420428660846052405164a06520542042866084405164a0a6805480a085a0526052 box36653_13_gram383_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x608460524051648065205420428660846052405164a0652054204286 box36653_13_gram383_run16_eq (box36653_13_gram383_run24_eq)))

def box36653_13_gram383 : Tree 11 := .close 30 0x608460524051648065205420428660846052405164a06520542042866084405164a0a6805480a085a052605240515480a685a2856582405154808250
private theorem box36653_13_gram383_checked : box36653_13_gram383.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram379_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram383_run (by decide +kernel)

def box36653_13_gram379 : Tree 11 := .split 0 0x0 5 8 (-76457783358415) box36653_13_gram380 box36653_13_gram383
private theorem box36653_13_gram379_checked : box36653_13_gram379.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram375_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram379_run box36653_13_gram379_left_eq box36653_13_gram379_right_eq box36653_13_gram380_checked box36653_13_gram383_checked

def box36653_13_gram375 : Tree 11 := .split 0 0x0 0 8 (26946558760064) box36653_13_gram376 box36653_13_gram379
private theorem box36653_13_gram375_checked : box36653_13_gram375.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram367_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram375_run box36653_13_gram375_left_eq box36653_13_gram375_right_eq box36653_13_gram376_checked box36653_13_gram379_checked

def box36653_13_gram367 : Tree 11 := .split 0 0x0 0 5 (175480232555112) box36653_13_gram368 box36653_13_gram375
theorem box36653_13_gram367_checked : box36653_13_gram367.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram366_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram367_run box36653_13_gram367_left_eq box36653_13_gram367_right_eq box36653_13_gram368_checked box36653_13_gram375_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
