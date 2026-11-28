module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17606 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17606_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17606Pattern row17606Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box17606_0_start : Option (Grid 12) := box17606_0_startRows.map Grid.ofRows
private theorem box17606_0_start_eq : (some (angleStart row17606Pattern row17606Cuts (203787883138514, 204157319045446))) = box17606_0_start := by decide +kernel

private theorem box17606_0_gram0_run : box17606_0_start.bind (run row17606Orientation.signs 0 0x0) = box17606_0_start :=
  run_from_zero row17606Orientation.signs 0 box17606_0_start

private def box17606_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_0_start 0 0 0 5 (111320701832466) false).map Grid.toRows)
private def box17606_0_gram0_left : Option (Grid 12) := box17606_0_gram0_leftRows.map Grid.ofRows
private theorem box17606_0_gram0_left_eq : splitChild? row17606Orientation.signs box17606_0_start 0 0 0 5 (111320701832466) false = box17606_0_gram0_left := by decide +kernel

private def box17606_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_0_start 0 0 0 5 (111320701832466) true).map Grid.toRows)
private def box17606_0_gram0_right : Option (Grid 12) := box17606_0_gram0_rightRows.map Grid.ofRows
private theorem box17606_0_gram0_right_eq : splitChild? row17606Orientation.signs box17606_0_start 0 0 0 5 (111320701832466) true = box17606_0_gram0_right := by decide +kernel

private theorem box17606_0_gram1_run : box17606_0_gram0_left.bind (run row17606Orientation.signs 0 0x0) = box17606_0_gram0_left :=
  run_from_zero row17606Orientation.signs 0 box17606_0_gram0_left

private def box17606_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_0_gram0_left 0 0 1 5 (111320701832466) false).map Grid.toRows)
private def box17606_0_gram1_left : Option (Grid 12) := box17606_0_gram1_leftRows.map Grid.ofRows
private theorem box17606_0_gram1_left_eq : splitChild? row17606Orientation.signs box17606_0_gram0_left 0 0 1 5 (111320701832466) false = box17606_0_gram1_left := by decide +kernel

private def box17606_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_0_gram0_left 0 0 1 5 (111320701832466) true).map Grid.toRows)
private def box17606_0_gram1_right : Option (Grid 12) := box17606_0_gram1_rightRows.map Grid.ofRows
private theorem box17606_0_gram1_right_eq : splitChild? row17606Orientation.signs box17606_0_gram0_left 0 0 1 5 (111320701832466) true = box17606_0_gram1_right := by decide +kernel

private theorem box17606_0_gram2_run : box17606_0_gram1_left.bind (run row17606Orientation.signs 0 0x0) = box17606_0_gram1_left :=
  run_from_zero row17606Orientation.signs 0 box17606_0_gram1_left

private def box17606_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_0_gram1_left 0 0 0 5 (64902393225976) false).map Grid.toRows)
private def box17606_0_gram2_left : Option (Grid 12) := box17606_0_gram2_leftRows.map Grid.ofRows
private theorem box17606_0_gram2_left_eq : splitChild? row17606Orientation.signs box17606_0_gram1_left 0 0 0 5 (64902393225976) false = box17606_0_gram2_left := by decide +kernel

private def box17606_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_0_gram1_left 0 0 0 5 (64902393225976) true).map Grid.toRows)
private def box17606_0_gram2_right : Option (Grid 12) := box17606_0_gram2_rightRows.map Grid.ofRows
private theorem box17606_0_gram2_right_eq : splitChild? row17606Orientation.signs box17606_0_gram1_left 0 0 0 5 (64902393225976) true = box17606_0_gram2_right := by decide +kernel

private def box17606_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_0_gram2_left.bind (run row17606Orientation.signs 3 0x509797a59560))).map Grid.toRows)
private def box17606_0_gram3_run0 : Option (Grid 12) := box17606_0_gram3_run0Rows.map Grid.ofRows
private theorem box17606_0_gram3_run0_eq : (box17606_0_gram2_left.bind (run row17606Orientation.signs 3 0x509797a59560)) = box17606_0_gram3_run0 := by decide +kernel

private theorem box17606_0_gram3_run : box17606_0_gram2_left.bind (run row17606Orientation.signs 3 0x509797a59560) = box17606_0_gram3_run0 :=
  box17606_0_gram3_run0_eq

def box17606_0_gram3 : Tree 12 := .close 3 0x509797a59560
private theorem box17606_0_gram3_checked : box17606_0_gram3.checkToFrom row17606Orientation.signs (fun _ => false) box17606_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box17606_0_gram3_run (by decide +kernel)

private def box17606_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_0_gram2_right.bind (run row17606Orientation.signs 12 0x9085859380939583985385b195608572605282b121505310))).map Grid.toRows)
private def box17606_0_gram4_run0 : Option (Grid 12) := box17606_0_gram4_run0Rows.map Grid.ofRows
private theorem box17606_0_gram4_run0_eq : (box17606_0_gram2_right.bind (run row17606Orientation.signs 12 0x9085859380939583985385b195608572605282b121505310)) = box17606_0_gram4_run0 := by decide +kernel

private theorem box17606_0_gram4_run : box17606_0_gram2_right.bind (run row17606Orientation.signs 12 0x9085859380939583985385b195608572605282b121505310) = box17606_0_gram4_run0 :=
  box17606_0_gram4_run0_eq

def box17606_0_gram4 : Tree 12 := .close 12 0x9085859380939583985385b195608572605282b121505310
private theorem box17606_0_gram4_checked : box17606_0_gram4.checkToFrom row17606Orientation.signs (fun _ => false) box17606_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box17606_0_gram4_run (by decide +kernel)

def box17606_0_gram2 : Tree 12 := .split 0 0x0 0 5 (64902393225976) box17606_0_gram3 box17606_0_gram4
private theorem box17606_0_gram2_checked : box17606_0_gram2.checkToFrom row17606Orientation.signs (fun _ => false) box17606_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box17606_0_gram2_run box17606_0_gram2_left_eq box17606_0_gram2_right_eq box17606_0_gram3_checked box17606_0_gram4_checked

private def box17606_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_0_gram1_right.bind (run row17606Orientation.signs 32 0x97a59785985385b1852175909560215021305320512053103210509797a57095b15482b1956021305120321095a4b15450219460215021305120321040515021213051203210213032102150))).map Grid.toRows)
private def box17606_0_gram5_run0 : Option (Grid 12) := box17606_0_gram5_run0Rows.map Grid.ofRows
private theorem box17606_0_gram5_run0_eq : (box17606_0_gram1_right.bind (run row17606Orientation.signs 32 0x97a59785985385b1852175909560215021305320512053103210509797a57095b15482b1956021305120321095a4b15450219460215021305120321040515021213051203210213032102150)) = box17606_0_gram5_run0 := by decide +kernel

private def box17606_0_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_0_gram5_run0.bind (run row17606Orientation.signs 6 0x97a59785985385b185217590))).map Grid.toRows)
private def box17606_0_gram5_run32 : Option (Grid 12) := box17606_0_gram5_run32Rows.map Grid.ofRows
private theorem box17606_0_gram5_run32_eq : (box17606_0_gram5_run0.bind (run row17606Orientation.signs 6 0x97a59785985385b185217590)) = box17606_0_gram5_run32 := by decide +kernel

private theorem box17606_0_gram5_run : box17606_0_gram1_right.bind (run row17606Orientation.signs 38 0x97a59785985385b1852175909560215021305320512053103210509797a57095b15482b1956021305120321095a4b15450219460215021305120321040515021213051203210213032102150) = box17606_0_gram5_run32 :=
  run_from_eq row17606Orientation.signs 32 6 0x97a59785985385b1852175909560215021305320512053103210509797a57095b15482b1956021305120321095a4b15450219460215021305120321040515021213051203210213032102150 box17606_0_gram5_run0_eq (box17606_0_gram5_run32_eq)

def box17606_0_gram5 : Tree 12 := .close 38 0x97a59785985385b1852175909560215021305320512053103210509797a57095b15482b1956021305120321095a4b15450219460215021305120321040515021213051203210213032102150
private theorem box17606_0_gram5_checked : box17606_0_gram5.checkToFrom row17606Orientation.signs (fun _ => false) box17606_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box17606_0_gram5_run (by decide +kernel)

def box17606_0_gram1 : Tree 12 := .split 0 0x0 1 5 (111320701832466) box17606_0_gram2 box17606_0_gram5
private theorem box17606_0_gram1_checked : box17606_0_gram1.checkToFrom row17606Orientation.signs (fun _ => false) box17606_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box17606_0_gram1_run box17606_0_gram1_left_eq box17606_0_gram1_right_eq box17606_0_gram2_checked box17606_0_gram5_checked

private theorem box17606_0_gram6_run : box17606_0_gram0_right.bind (run row17606Orientation.signs 0 0x0) = box17606_0_gram0_right :=
  run_from_zero row17606Orientation.signs 0 box17606_0_gram0_right

private def box17606_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_0_gram0_right 0 0 1 5 (111320701832466) false).map Grid.toRows)
private def box17606_0_gram6_left : Option (Grid 12) := box17606_0_gram6_leftRows.map Grid.ofRows
private theorem box17606_0_gram6_left_eq : splitChild? row17606Orientation.signs box17606_0_gram0_right 0 0 1 5 (111320701832466) false = box17606_0_gram6_left := by decide +kernel

private def box17606_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_0_gram0_right 0 0 1 5 (111320701832466) true).map Grid.toRows)
private def box17606_0_gram6_right : Option (Grid 12) := box17606_0_gram6_rightRows.map Grid.ofRows
private theorem box17606_0_gram6_right_eq : splitChild? row17606Orientation.signs box17606_0_gram0_right 0 0 1 5 (111320701832466) true = box17606_0_gram6_right := by decide +kernel

private def box17606_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_0_gram6_left.bind (run row17606Orientation.signs 18 0x81a5a185a87585b1a58151a881a5a87585b1857282b12150504140314310403143104051))).map Grid.toRows)
private def box17606_0_gram7_run0 : Option (Grid 12) := box17606_0_gram7_run0Rows.map Grid.ofRows
private theorem box17606_0_gram7_run0_eq : (box17606_0_gram6_left.bind (run row17606Orientation.signs 18 0x81a5a185a87585b1a58151a881a5a87585b1857282b12150504140314310403143104051)) = box17606_0_gram7_run0 := by decide +kernel

private theorem box17606_0_gram7_run : box17606_0_gram6_left.bind (run row17606Orientation.signs 18 0x81a5a185a87585b1a58151a881a5a87585b1857282b12150504140314310403143104051) = box17606_0_gram7_run0 :=
  box17606_0_gram7_run0_eq

def box17606_0_gram7 : Tree 12 := .close 18 0x81a5a185a87585b1a58151a881a5a87585b1857282b12150504140314310403143104051
private theorem box17606_0_gram7_checked : box17606_0_gram7.checkToFrom row17606Orientation.signs (fun _ => false) box17606_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box17606_0_gram7_run (by decide +kernel)

private theorem box17606_0_gram8_run : box17606_0_gram6_right.bind (run row17606Orientation.signs 0 0x0) = box17606_0_gram6_right :=
  run_from_zero row17606Orientation.signs 0 box17606_0_gram6_right

private def box17606_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_0_gram6_right 0 0 0 5 (157739010438956) false).map Grid.toRows)
private def box17606_0_gram8_left : Option (Grid 12) := box17606_0_gram8_leftRows.map Grid.ofRows
private theorem box17606_0_gram8_left_eq : splitChild? row17606Orientation.signs box17606_0_gram6_right 0 0 0 5 (157739010438956) false = box17606_0_gram8_left := by decide +kernel

private def box17606_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_0_gram6_right 0 0 0 5 (157739010438956) true).map Grid.toRows)
private def box17606_0_gram8_right : Option (Grid 12) := box17606_0_gram8_rightRows.map Grid.ofRows
private theorem box17606_0_gram8_right_eq : splitChild? row17606Orientation.signs box17606_0_gram6_right 0 0 0 5 (157739010438956) true = box17606_0_gram8_right := by decide +kernel

private def box17606_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_0_gram8_left.bind (run row17606Orientation.signs 32 0x709250928072905282b18130213097a5709592658072605232808270956097509250709550928072905282b1213097a5709592653280827095608072905282b17095926595602130905292659560905297a592659560956292606052))).map Grid.toRows)
private def box17606_0_gram9_run0 : Option (Grid 12) := box17606_0_gram9_run0Rows.map Grid.ofRows
private theorem box17606_0_gram9_run0_eq : (box17606_0_gram8_left.bind (run row17606Orientation.signs 32 0x709250928072905282b18130213097a5709592658072605232808270956097509250709550928072905282b1213097a5709592653280827095608072905282b17095926595602130905292659560905297a592659560956292606052)) = box17606_0_gram9_run0 := by decide +kernel

private def box17606_0_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_0_gram9_run0.bind (run row17606Orientation.signs 14 0x709250928072905282b18130213097a5709592658072605232808270))).map Grid.toRows)
private def box17606_0_gram9_run32 : Option (Grid 12) := box17606_0_gram9_run32Rows.map Grid.ofRows
private theorem box17606_0_gram9_run32_eq : (box17606_0_gram9_run0.bind (run row17606Orientation.signs 14 0x709250928072905282b18130213097a5709592658072605232808270)) = box17606_0_gram9_run32 := by decide +kernel

private theorem box17606_0_gram9_run : box17606_0_gram8_left.bind (run row17606Orientation.signs 46 0x709250928072905282b18130213097a5709592658072605232808270956097509250709550928072905282b1213097a5709592653280827095608072905282b17095926595602130905292659560905297a592659560956292606052) = box17606_0_gram9_run32 :=
  run_from_eq row17606Orientation.signs 32 14 0x709250928072905282b18130213097a5709592658072605232808270956097509250709550928072905282b1213097a5709592653280827095608072905282b17095926595602130905292659560905297a592659560956292606052 box17606_0_gram9_run0_eq (box17606_0_gram9_run32_eq)

private def box17606_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_0_gram9_run32 0 0 1 5 (157739010438956) false).map Grid.toRows)
private def box17606_0_gram9_left : Option (Grid 12) := box17606_0_gram9_leftRows.map Grid.ofRows
private theorem box17606_0_gram9_left_eq : splitChild? row17606Orientation.signs box17606_0_gram9_run32 0 0 1 5 (157739010438956) false = box17606_0_gram9_left := by decide +kernel

private def box17606_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_0_gram9_run32 0 0 1 5 (157739010438956) true).map Grid.toRows)
private def box17606_0_gram9_right : Option (Grid 12) := box17606_0_gram9_rightRows.map Grid.ofRows
private theorem box17606_0_gram9_right_eq : splitChild? row17606Orientation.signs box17606_0_gram9_run32 0 0 1 5 (157739010438956) true = box17606_0_gram9_right := by decide +kernel

private def box17606_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_0_gram9_left.bind (run row17606Orientation.signs 15 0x8297928797a597859265985385b182b18270956092502150813085205310))).map Grid.toRows)
private def box17606_0_gram10_run0 : Option (Grid 12) := box17606_0_gram10_run0Rows.map Grid.ofRows
private theorem box17606_0_gram10_run0_eq : (box17606_0_gram9_left.bind (run row17606Orientation.signs 15 0x8297928797a597859265985385b182b18270956092502150813085205310)) = box17606_0_gram10_run0 := by decide +kernel

private theorem box17606_0_gram10_run : box17606_0_gram9_left.bind (run row17606Orientation.signs 15 0x8297928797a597859265985385b182b18270956092502150813085205310) = box17606_0_gram10_run0 :=
  box17606_0_gram10_run0_eq

def box17606_0_gram10 : Tree 12 := .close 15 0x8297928797a597859265985385b182b18270956092502150813085205310
private theorem box17606_0_gram10_checked : box17606_0_gram10.checkToFrom row17606Orientation.signs (fun _ => false) box17606_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box17606_0_gram10_run (by decide +kernel)

private def box17606_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_0_gram9_right.bind (run row17606Orientation.signs 5 0x31203287739521545310))).map Grid.toRows)
private def box17606_0_gram11_run0 : Option (Grid 12) := box17606_0_gram11_run0Rows.map Grid.ofRows
private theorem box17606_0_gram11_run0_eq : (box17606_0_gram9_right.bind (run row17606Orientation.signs 5 0x31203287739521545310)) = box17606_0_gram11_run0 := by decide +kernel

private theorem box17606_0_gram11_run : box17606_0_gram9_right.bind (run row17606Orientation.signs 5 0x31203287739521545310) = box17606_0_gram11_run0 :=
  box17606_0_gram11_run0_eq

def box17606_0_gram11 : Tree 12 := .close 5 0x31203287739521545310
private theorem box17606_0_gram11_checked : box17606_0_gram11.checkToFrom row17606Orientation.signs (fun _ => false) box17606_0_gram9_right = true :=
  Tree.checkToFrom_close_eq box17606_0_gram11_run (by decide +kernel)

def box17606_0_gram9 : Tree 12 := .split 46 0x709250928072905282b18130213097a5709592658072605232808270956097509250709550928072905282b1213097a5709592653280827095608072905282b17095926595602130905292659560905297a592659560956292606052 1 5 (157739010438956) box17606_0_gram10 box17606_0_gram11
private theorem box17606_0_gram9_checked : box17606_0_gram9.checkToFrom row17606Orientation.signs (fun _ => false) box17606_0_gram8_left = true :=
  Tree.checkToFrom_split_eq box17606_0_gram9_run box17606_0_gram9_left_eq box17606_0_gram9_right_eq box17606_0_gram10_checked box17606_0_gram11_checked

private def box17606_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_0_gram8_right.bind (run row17606Orientation.signs 24 0x853282b14031324021304310539640524031425063403240431040314310405240314250431040314310321040525310))).map Grid.toRows)
private def box17606_0_gram12_run0 : Option (Grid 12) := box17606_0_gram12_run0Rows.map Grid.ofRows
private theorem box17606_0_gram12_run0_eq : (box17606_0_gram8_right.bind (run row17606Orientation.signs 24 0x853282b14031324021304310539640524031425063403240431040314310405240314250431040314310321040525310)) = box17606_0_gram12_run0 := by decide +kernel

private theorem box17606_0_gram12_run : box17606_0_gram8_right.bind (run row17606Orientation.signs 24 0x853282b14031324021304310539640524031425063403240431040314310405240314250431040314310321040525310) = box17606_0_gram12_run0 :=
  box17606_0_gram12_run0_eq

private def box17606_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_0_gram12_run0 0 0 1 5 (157739010438956) false).map Grid.toRows)
private def box17606_0_gram12_left : Option (Grid 12) := box17606_0_gram12_leftRows.map Grid.ofRows
private theorem box17606_0_gram12_left_eq : splitChild? row17606Orientation.signs box17606_0_gram12_run0 0 0 1 5 (157739010438956) false = box17606_0_gram12_left := by decide +kernel

private def box17606_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_0_gram12_run0 0 0 1 5 (157739010438956) true).map Grid.toRows)
private def box17606_0_gram12_right : Option (Grid 12) := box17606_0_gram12_rightRows.map Grid.ofRows
private theorem box17606_0_gram12_right_eq : splitChild? row17606Orientation.signs box17606_0_gram12_run0 0 0 1 5 (157739010438956) true = box17606_0_gram12_right := by decide +kernel

private def box17606_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_0_gram12_left.bind (run row17606Orientation.signs 8 0x304143a9a385a87585b19460b1545310))).map Grid.toRows)
private def box17606_0_gram13_run0 : Option (Grid 12) := box17606_0_gram13_run0Rows.map Grid.ofRows
private theorem box17606_0_gram13_run0_eq : (box17606_0_gram12_left.bind (run row17606Orientation.signs 8 0x304143a9a385a87585b19460b1545310)) = box17606_0_gram13_run0 := by decide +kernel

private theorem box17606_0_gram13_run : box17606_0_gram12_left.bind (run row17606Orientation.signs 8 0x304143a9a385a87585b19460b1545310) = box17606_0_gram13_run0 :=
  box17606_0_gram13_run0_eq

def box17606_0_gram13 : Tree 12 := .close 8 0x304143a9a385a87585b19460b1545310
private theorem box17606_0_gram13_checked : box17606_0_gram13.checkToFrom row17606Orientation.signs (fun _ => false) box17606_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box17606_0_gram13_run (by decide +kernel)

private def box17606_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_0_gram12_right.bind (run row17606Orientation.signs 32 0x328773a5a395956282b1321053969265956263429231432121303210926521b48253425391434321213032105396b154215442539543946063403240213053104310))).map Grid.toRows)
private def box17606_0_gram14_run0 : Option (Grid 12) := box17606_0_gram14_run0Rows.map Grid.ofRows
private theorem box17606_0_gram14_run0_eq : (box17606_0_gram12_right.bind (run row17606Orientation.signs 32 0x328773a5a395956282b1321053969265956263429231432121303210926521b48253425391434321213032105396b154215442539543946063403240213053104310)) = box17606_0_gram14_run0 := by decide +kernel

private def box17606_0_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_0_gram14_run0.bind (run row17606Orientation.signs 1 0x3287))).map Grid.toRows)
private def box17606_0_gram14_run32 : Option (Grid 12) := box17606_0_gram14_run32Rows.map Grid.ofRows
private theorem box17606_0_gram14_run32_eq : (box17606_0_gram14_run0.bind (run row17606Orientation.signs 1 0x3287)) = box17606_0_gram14_run32 := by decide +kernel

private theorem box17606_0_gram14_run : box17606_0_gram12_right.bind (run row17606Orientation.signs 33 0x328773a5a395956282b1321053969265956263429231432121303210926521b48253425391434321213032105396b154215442539543946063403240213053104310) = box17606_0_gram14_run32 :=
  run_from_eq row17606Orientation.signs 32 1 0x328773a5a395956282b1321053969265956263429231432121303210926521b48253425391434321213032105396b154215442539543946063403240213053104310 box17606_0_gram14_run0_eq (box17606_0_gram14_run32_eq)

def box17606_0_gram14 : Tree 12 := .close 33 0x328773a5a395956282b1321053969265956263429231432121303210926521b48253425391434321213032105396b154215442539543946063403240213053104310
private theorem box17606_0_gram14_checked : box17606_0_gram14.checkToFrom row17606Orientation.signs (fun _ => false) box17606_0_gram12_right = true :=
  Tree.checkToFrom_close_eq box17606_0_gram14_run (by decide +kernel)

def box17606_0_gram12 : Tree 12 := .split 24 0x853282b14031324021304310539640524031425063403240431040314310405240314250431040314310321040525310 1 5 (157739010438956) box17606_0_gram13 box17606_0_gram14
private theorem box17606_0_gram12_checked : box17606_0_gram12.checkToFrom row17606Orientation.signs (fun _ => false) box17606_0_gram8_right = true :=
  Tree.checkToFrom_split_eq box17606_0_gram12_run box17606_0_gram12_left_eq box17606_0_gram12_right_eq box17606_0_gram13_checked box17606_0_gram14_checked

def box17606_0_gram8 : Tree 12 := .split 0 0x0 0 5 (157739010438956) box17606_0_gram9 box17606_0_gram12
private theorem box17606_0_gram8_checked : box17606_0_gram8.checkToFrom row17606Orientation.signs (fun _ => false) box17606_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box17606_0_gram8_run box17606_0_gram8_left_eq box17606_0_gram8_right_eq box17606_0_gram9_checked box17606_0_gram12_checked

def box17606_0_gram6 : Tree 12 := .split 0 0x0 1 5 (111320701832466) box17606_0_gram7 box17606_0_gram8
private theorem box17606_0_gram6_checked : box17606_0_gram6.checkToFrom row17606Orientation.signs (fun _ => false) box17606_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box17606_0_gram6_run box17606_0_gram6_left_eq box17606_0_gram6_right_eq box17606_0_gram7_checked box17606_0_gram8_checked

def box17606_0_gram0 : Tree 12 := .split 0 0x0 0 5 (111320701832466) box17606_0_gram1 box17606_0_gram6
private theorem box17606_0_gram0_checked : box17606_0_gram0.checkToFrom row17606Orientation.signs (fun _ => false) box17606_0_start = true :=
  Tree.checkToFrom_split_eq box17606_0_gram0_run box17606_0_gram0_left_eq box17606_0_gram0_right_eq box17606_0_gram1_checked box17606_0_gram6_checked

def box17606_0 : CoherenceTree 12 := .box box17606_0_gram0

theorem box17606_0_checked : box17606_0.withAngles row17606Pattern row17606Orientation.signs row17606Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17606Pattern) (s := row17606Orientation.signs) (cuts := row17606Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box17606_0_gram0)
    box17606_0_start_eq box17606_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
