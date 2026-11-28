module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17470Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17470Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17470 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17470_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17470Pattern row17470Cuts (194217733930352, 194647598996347)))).map Grid.toRows)
private def box17470_0_start : Option (Grid 11) := box17470_0_startRows.map Grid.ofRows
private theorem box17470_0_start_eq : (some (angleStart row17470Pattern row17470Cuts (194217733930352, 194647598996347))) = box17470_0_start := by decide +kernel

private def box17470_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_start.bind (run row17470Orientation.signs 8 0x4031213053a8a27592658265a17360729562))).map Grid.toRows)
private def box17470_0_gram0_run0 : Option (Grid 11) := box17470_0_gram0_run0Rows.map Grid.ofRows
private theorem box17470_0_gram0_run0_eq : (box17470_0_start.bind (run row17470Orientation.signs 8 0x4031213053a8a27592658265a17360729562)) = box17470_0_gram0_run0 := by decide +kernel

private def box17470_0_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram0_run0.bind (run row17470Orientation.signs 1 0x4031))).map Grid.toRows)
private def box17470_0_gram0_run8 : Option (Grid 11) := box17470_0_gram0_run8Rows.map Grid.ofRows
private theorem box17470_0_gram0_run8_eq : (box17470_0_gram0_run0.bind (run row17470Orientation.signs 1 0x4031)) = box17470_0_gram0_run8 := by decide +kernel

private theorem box17470_0_gram0_run : box17470_0_start.bind (run row17470Orientation.signs 9 0x4031213053a8a27592658265a17360729562) = box17470_0_gram0_run8 :=
  run_from_eq row17470Orientation.signs 8 1 0x4031213053a8a27592658265a17360729562 box17470_0_gram0_run0_eq (box17470_0_gram0_run8_eq)

private def box17470_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_0_gram0_run8 0 0 0 5 (91131121481243) false).map Grid.toRows)
private def box17470_0_gram0_left : Option (Grid 11) := box17470_0_gram0_leftRows.map Grid.ofRows
private theorem box17470_0_gram0_left_eq : splitChild? row17470Orientation.signs box17470_0_gram0_run8 0 0 0 5 (91131121481243) false = box17470_0_gram0_left := by decide +kernel

private def box17470_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_0_gram0_run8 0 0 0 5 (91131121481243) true).map Grid.toRows)
private def box17470_0_gram0_right : Option (Grid 11) := box17470_0_gram0_rightRows.map Grid.ofRows
private theorem box17470_0_gram0_right_eq : splitChild? row17470Orientation.signs box17470_0_gram0_run8 0 0 0 5 (91131121481243) true = box17470_0_gram0_right := by decide +kernel

private def box17470_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram0_left.bind (run row17470Orientation.signs 3 0x906590626052))).map Grid.toRows)
private def box17470_0_gram1_run0 : Option (Grid 11) := box17470_0_gram1_run0Rows.map Grid.ofRows
private theorem box17470_0_gram1_run0_eq : (box17470_0_gram0_left.bind (run row17470Orientation.signs 3 0x906590626052)) = box17470_0_gram1_run0 := by decide +kernel

private theorem box17470_0_gram1_run : box17470_0_gram0_left.bind (run row17470Orientation.signs 3 0x906590626052) = box17470_0_gram1_run0 :=
  box17470_0_gram1_run0_eq

private def box17470_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_0_gram1_run0 0 0 3 5 (-107950670465162) false).map Grid.toRows)
private def box17470_0_gram1_left : Option (Grid 11) := box17470_0_gram1_leftRows.map Grid.ofRows
private theorem box17470_0_gram1_left_eq : splitChild? row17470Orientation.signs box17470_0_gram1_run0 0 0 3 5 (-107950670465162) false = box17470_0_gram1_left := by decide +kernel

private def box17470_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_0_gram1_run0 0 0 3 5 (-107950670465162) true).map Grid.toRows)
private def box17470_0_gram1_right : Option (Grid 11) := box17470_0_gram1_rightRows.map Grid.ofRows
private theorem box17470_0_gram1_right_eq : splitChild? row17470Orientation.signs box17470_0_gram1_run0 0 0 3 5 (-107950670465162) true = box17470_0_gram1_right := by decide +kernel

private def box17470_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram1_left.bind (run row17470Orientation.signs 5 0xa04151a4a17221303285))).map Grid.toRows)
private def box17470_0_gram2_run0 : Option (Grid 11) := box17470_0_gram2_run0Rows.map Grid.ofRows
private theorem box17470_0_gram2_run0_eq : (box17470_0_gram1_left.bind (run row17470Orientation.signs 5 0xa04151a4a17221303285)) = box17470_0_gram2_run0 := by decide +kernel

private theorem box17470_0_gram2_run : box17470_0_gram1_left.bind (run row17470Orientation.signs 5 0xa04151a4a17221303285) = box17470_0_gram2_run0 :=
  box17470_0_gram2_run0_eq

private def box17470_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_0_gram2_run0 0 0 0 5 (39372882723691) false).map Grid.toRows)
private def box17470_0_gram2_left : Option (Grid 11) := box17470_0_gram2_leftRows.map Grid.ofRows
private theorem box17470_0_gram2_left_eq : splitChild? row17470Orientation.signs box17470_0_gram2_run0 0 0 0 5 (39372882723691) false = box17470_0_gram2_left := by decide +kernel

private def box17470_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_0_gram2_run0 0 0 0 5 (39372882723691) true).map Grid.toRows)
private def box17470_0_gram2_right : Option (Grid 11) := box17470_0_gram2_rightRows.map Grid.ofRows
private theorem box17470_0_gram2_right_eq : splitChild? row17470Orientation.signs box17470_0_gram2_run0 0 0 0 5 (39372882723691) true = box17470_0_gram2_right := by decide +kernel

private def box17470_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram2_left.bind (run row17470Orientation.signs 8 0xa194a1838172a980915021303285876582659065a0526052958086505120))).map Grid.toRows)
private def box17470_0_gram3_run0 : Option (Grid 11) := box17470_0_gram3_run0Rows.map Grid.ofRows
private theorem box17470_0_gram3_run0_eq : (box17470_0_gram2_left.bind (run row17470Orientation.signs 8 0xa194a1838172a980915021303285876582659065a0526052958086505120)) = box17470_0_gram3_run0 := by decide +kernel

private def box17470_0_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram3_run0.bind (run row17470Orientation.signs 7 0xa194a1838172a980915021303285))).map Grid.toRows)
private def box17470_0_gram3_run8 : Option (Grid 11) := box17470_0_gram3_run8Rows.map Grid.ofRows
private theorem box17470_0_gram3_run8_eq : (box17470_0_gram3_run0.bind (run row17470Orientation.signs 7 0xa194a1838172a980915021303285)) = box17470_0_gram3_run8 := by decide +kernel

private theorem box17470_0_gram3_run : box17470_0_gram2_left.bind (run row17470Orientation.signs 15 0xa194a1838172a980915021303285876582659065a0526052958086505120) = box17470_0_gram3_run8 :=
  run_from_eq row17470Orientation.signs 8 7 0xa194a1838172a980915021303285876582659065a0526052958086505120 box17470_0_gram3_run0_eq (box17470_0_gram3_run8_eq)

def box17470_0_gram3 : Tree 11 := .close 15 0xa194a1838172a980915021303285876582659065a0526052958086505120
private theorem box17470_0_gram3_checked : box17470_0_gram3.checkToFrom row17470Orientation.signs (fun _ => false) box17470_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box17470_0_gram3_run (by decide +kernel)

private def box17470_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram2_right.bind (run row17470Orientation.signs 7 0x6120617221303285826590658650))).map Grid.toRows)
private def box17470_0_gram4_run0 : Option (Grid 11) := box17470_0_gram4_run0Rows.map Grid.ofRows
private theorem box17470_0_gram4_run0_eq : (box17470_0_gram2_right.bind (run row17470Orientation.signs 7 0x6120617221303285826590658650)) = box17470_0_gram4_run0 := by decide +kernel

private theorem box17470_0_gram4_run : box17470_0_gram2_right.bind (run row17470Orientation.signs 7 0x6120617221303285826590658650) = box17470_0_gram4_run0 :=
  box17470_0_gram4_run0_eq

private def box17470_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_0_gram4_run0 0 0 3 5 (-151299134730755) false).map Grid.toRows)
private def box17470_0_gram4_left : Option (Grid 11) := box17470_0_gram4_leftRows.map Grid.ofRows
private theorem box17470_0_gram4_left_eq : splitChild? row17470Orientation.signs box17470_0_gram4_run0 0 0 3 5 (-151299134730755) false = box17470_0_gram4_left := by decide +kernel

private def box17470_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_0_gram4_run0 0 0 3 5 (-151299134730755) true).map Grid.toRows)
private def box17470_0_gram4_right : Option (Grid 11) := box17470_0_gram4_rightRows.map Grid.ofRows
private theorem box17470_0_gram4_right_eq : splitChild? row17470Orientation.signs box17470_0_gram4_run0 0 0 3 5 (-151299134730755) true = box17470_0_gram4_right := by decide +kernel

private def box17470_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram4_left.bind (run row17470Orientation.signs 8 0x619591a4a9809580904140a1a183a053817261502150531091a451a4a18381722130a375327587535130))).map Grid.toRows)
private def box17470_0_gram5_run0 : Option (Grid 11) := box17470_0_gram5_run0Rows.map Grid.ofRows
private theorem box17470_0_gram5_run0_eq : (box17470_0_gram4_left.bind (run row17470Orientation.signs 8 0x619591a4a9809580904140a1a183a053817261502150531091a451a4a18381722130a375327587535130)) = box17470_0_gram5_run0 := by decide +kernel

private def box17470_0_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram5_run0.bind (run row17470Orientation.signs 8 0x619591a4a9809580904140a1a183a053817261502150531091a4))).map Grid.toRows)
private def box17470_0_gram5_run8 : Option (Grid 11) := box17470_0_gram5_run8Rows.map Grid.ofRows
private theorem box17470_0_gram5_run8_eq : (box17470_0_gram5_run0.bind (run row17470Orientation.signs 8 0x619591a4a9809580904140a1a183a053817261502150531091a4)) = box17470_0_gram5_run8 := by decide +kernel

private def box17470_0_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram5_run8.bind (run row17470Orientation.signs 5 0x619591a4a98095809041))).map Grid.toRows)
private def box17470_0_gram5_run16 : Option (Grid 11) := box17470_0_gram5_run16Rows.map Grid.ofRows
private theorem box17470_0_gram5_run16_eq : (box17470_0_gram5_run8.bind (run row17470Orientation.signs 5 0x619591a4a98095809041)) = box17470_0_gram5_run16 := by decide +kernel

private theorem box17470_0_gram5_run : box17470_0_gram4_left.bind (run row17470Orientation.signs 21 0x619591a4a9809580904140a1a183a053817261502150531091a451a4a18381722130a375327587535130) = box17470_0_gram5_run16 :=
  run_from_eq row17470Orientation.signs 8 13 0x619591a4a9809580904140a1a183a053817261502150531091a451a4a18381722130a375327587535130 box17470_0_gram5_run0_eq (run_from_eq row17470Orientation.signs 8 5 0x619591a4a9809580904140a1a183a053817261502150531091a4 box17470_0_gram5_run8_eq (box17470_0_gram5_run16_eq))

def box17470_0_gram5 : Tree 11 := .close 21 0x619591a4a9809580904140a1a183a053817261502150531091a451a4a18381722130a375327587535130
private theorem box17470_0_gram5_checked : box17470_0_gram5.checkToFrom row17470Orientation.signs (fun _ => false) box17470_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box17470_0_gram5_run (by decide +kernel)

private def box17470_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram4_right.bind (run row17470Orientation.signs 6 0xa87587a351838172a3758753))).map Grid.toRows)
private def box17470_0_gram6_run0 : Option (Grid 11) := box17470_0_gram6_run0Rows.map Grid.ofRows
private theorem box17470_0_gram6_run0_eq : (box17470_0_gram4_right.bind (run row17470Orientation.signs 6 0xa87587a351838172a3758753)) = box17470_0_gram6_run0 := by decide +kernel

private theorem box17470_0_gram6_run : box17470_0_gram4_right.bind (run row17470Orientation.signs 6 0xa87587a351838172a3758753) = box17470_0_gram6_run0 :=
  box17470_0_gram6_run0_eq

private def box17470_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_0_gram6_run0 0 0 0 5 (65252002102467) false).map Grid.toRows)
private def box17470_0_gram6_left : Option (Grid 11) := box17470_0_gram6_leftRows.map Grid.ofRows
private theorem box17470_0_gram6_left_eq : splitChild? row17470Orientation.signs box17470_0_gram6_run0 0 0 0 5 (65252002102467) false = box17470_0_gram6_left := by decide +kernel

private def box17470_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_0_gram6_run0 0 0 0 5 (65252002102467) true).map Grid.toRows)
private def box17470_0_gram6_right : Option (Grid 11) := box17470_0_gram6_rightRows.map Grid.ofRows
private theorem box17470_0_gram6_right_eq : splitChild? row17470Orientation.signs box17470_0_gram6_run0 0 0 0 5 (65252002102467) true = box17470_0_gram6_right := by decide +kernel

private def box17470_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram6_left.bind (run row17470Orientation.signs 8 0xa194a183a9809165906580526052958061505130))).map Grid.toRows)
private def box17470_0_gram7_run0 : Option (Grid 11) := box17470_0_gram7_run0Rows.map Grid.ofRows
private theorem box17470_0_gram7_run0_eq : (box17470_0_gram6_left.bind (run row17470Orientation.signs 8 0xa194a183a9809165906580526052958061505130)) = box17470_0_gram7_run0 := by decide +kernel

private def box17470_0_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram7_run0.bind (run row17470Orientation.signs 2 0xa194a183))).map Grid.toRows)
private def box17470_0_gram7_run8 : Option (Grid 11) := box17470_0_gram7_run8Rows.map Grid.ofRows
private theorem box17470_0_gram7_run8_eq : (box17470_0_gram7_run0.bind (run row17470Orientation.signs 2 0xa194a183)) = box17470_0_gram7_run8 := by decide +kernel

private theorem box17470_0_gram7_run : box17470_0_gram6_left.bind (run row17470Orientation.signs 10 0xa194a183a9809165906580526052958061505130) = box17470_0_gram7_run8 :=
  run_from_eq row17470Orientation.signs 8 2 0xa194a183a9809165906580526052958061505130 box17470_0_gram7_run0_eq (box17470_0_gram7_run8_eq)

def box17470_0_gram7 : Tree 11 := .close 10 0xa194a183a9809165906580526052958061505130
private theorem box17470_0_gram7_checked : box17470_0_gram7.checkToFrom row17470Orientation.signs (fun _ => false) box17470_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box17470_0_gram7_run (by decide +kernel)

private def box17470_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram6_right.bind (run row17470Orientation.signs 8 0x931093a890a891a4a941903191659065a18381726172958061502150906591a451a4a183a053958281728052825021505130))).map Grid.toRows)
private def box17470_0_gram8_run0 : Option (Grid 11) := box17470_0_gram8_run0Rows.map Grid.ofRows
private theorem box17470_0_gram8_run0_eq : (box17470_0_gram6_right.bind (run row17470Orientation.signs 8 0x931093a890a891a4a941903191659065a18381726172958061502150906591a451a4a183a053958281728052825021505130)) = box17470_0_gram8_run0 := by decide +kernel

private def box17470_0_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram8_run0.bind (run row17470Orientation.signs 8 0x931093a890a891a4a941903191659065a18381726172958061502150906591a451a4))).map Grid.toRows)
private def box17470_0_gram8_run8 : Option (Grid 11) := box17470_0_gram8_run8Rows.map Grid.ofRows
private theorem box17470_0_gram8_run8_eq : (box17470_0_gram8_run0.bind (run row17470Orientation.signs 8 0x931093a890a891a4a941903191659065a18381726172958061502150906591a451a4)) = box17470_0_gram8_run8 := by decide +kernel

private def box17470_0_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram8_run8.bind (run row17470Orientation.signs 8 0x931093a890a891a4a941903191659065a183))).map Grid.toRows)
private def box17470_0_gram8_run16 : Option (Grid 11) := box17470_0_gram8_run16Rows.map Grid.ofRows
private theorem box17470_0_gram8_run16_eq : (box17470_0_gram8_run8.bind (run row17470Orientation.signs 8 0x931093a890a891a4a941903191659065a183)) = box17470_0_gram8_run16 := by decide +kernel

private def box17470_0_gram8_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram8_run16.bind (run row17470Orientation.signs 1 0x9310))).map Grid.toRows)
private def box17470_0_gram8_run24 : Option (Grid 11) := box17470_0_gram8_run24Rows.map Grid.ofRows
private theorem box17470_0_gram8_run24_eq : (box17470_0_gram8_run16.bind (run row17470Orientation.signs 1 0x9310)) = box17470_0_gram8_run24 := by decide +kernel

private theorem box17470_0_gram8_run : box17470_0_gram6_right.bind (run row17470Orientation.signs 25 0x931093a890a891a4a941903191659065a18381726172958061502150906591a451a4a183a053958281728052825021505130) = box17470_0_gram8_run24 :=
  run_from_eq row17470Orientation.signs 8 17 0x931093a890a891a4a941903191659065a18381726172958061502150906591a451a4a183a053958281728052825021505130 box17470_0_gram8_run0_eq (run_from_eq row17470Orientation.signs 8 9 0x931093a890a891a4a941903191659065a18381726172958061502150906591a451a4 box17470_0_gram8_run8_eq (run_from_eq row17470Orientation.signs 8 1 0x931093a890a891a4a941903191659065a183 box17470_0_gram8_run16_eq (box17470_0_gram8_run24_eq)))

def box17470_0_gram8 : Tree 11 := .close 25 0x931093a890a891a4a941903191659065a18381726172958061502150906591a451a4a183a053958281728052825021505130
private theorem box17470_0_gram8_checked : box17470_0_gram8.checkToFrom row17470Orientation.signs (fun _ => false) box17470_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box17470_0_gram8_run (by decide +kernel)

def box17470_0_gram6 : Tree 11 := .split 6 0xa87587a351838172a3758753 0 5 (65252002102467) box17470_0_gram7 box17470_0_gram8
private theorem box17470_0_gram6_checked : box17470_0_gram6.checkToFrom row17470Orientation.signs (fun _ => false) box17470_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box17470_0_gram6_run box17470_0_gram6_left_eq box17470_0_gram6_right_eq box17470_0_gram7_checked box17470_0_gram8_checked

def box17470_0_gram4 : Tree 11 := .split 7 0x6120617221303285826590658650 3 5 (-151299134730755) box17470_0_gram5 box17470_0_gram6
private theorem box17470_0_gram4_checked : box17470_0_gram4.checkToFrom row17470Orientation.signs (fun _ => false) box17470_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box17470_0_gram4_run box17470_0_gram4_left_eq box17470_0_gram4_right_eq box17470_0_gram5_checked box17470_0_gram6_checked

def box17470_0_gram2 : Tree 11 := .split 5 0xa04151a4a17221303285 0 5 (39372882723691) box17470_0_gram3 box17470_0_gram4
private theorem box17470_0_gram2_checked : box17470_0_gram2.checkToFrom row17470Orientation.signs (fun _ => false) box17470_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box17470_0_gram2_run box17470_0_gram2_left_eq box17470_0_gram2_right_eq box17470_0_gram3_checked box17470_0_gram4_checked

private def box17470_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram1_right.bind (run row17470Orientation.signs 4 0x6072708563758753))).map Grid.toRows)
private def box17470_0_gram9_run0 : Option (Grid 11) := box17470_0_gram9_run0Rows.map Grid.ofRows
private theorem box17470_0_gram9_run0_eq : (box17470_0_gram1_right.bind (run row17470Orientation.signs 4 0x6072708563758753)) = box17470_0_gram9_run0 := by decide +kernel

private theorem box17470_0_gram9_run : box17470_0_gram1_right.bind (run row17470Orientation.signs 4 0x6072708563758753) = box17470_0_gram9_run0 :=
  box17470_0_gram9_run0_eq

private def box17470_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_0_gram9_run0 0 0 0 5 (39372882723691) false).map Grid.toRows)
private def box17470_0_gram9_left : Option (Grid 11) := box17470_0_gram9_leftRows.map Grid.ofRows
private theorem box17470_0_gram9_left_eq : splitChild? row17470Orientation.signs box17470_0_gram9_run0 0 0 0 5 (39372882723691) false = box17470_0_gram9_left := by decide +kernel

private def box17470_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_0_gram9_run0 0 0 0 5 (39372882723691) true).map Grid.toRows)
private def box17470_0_gram9_right : Option (Grid 11) := box17470_0_gram9_rightRows.map Grid.ofRows
private theorem box17470_0_gram9_right_eq : splitChild? row17470Orientation.signs box17470_0_gram9_run0 0 0 0 5 (39372882723691) true = box17470_0_gram9_right := by decide +kernel

private def box17470_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram9_left.bind (run row17470Orientation.signs 2 0x60536350))).map Grid.toRows)
private def box17470_0_gram10_run0 : Option (Grid 11) := box17470_0_gram10_run0Rows.map Grid.ofRows
private theorem box17470_0_gram10_run0_eq : (box17470_0_gram9_left.bind (run row17470Orientation.signs 2 0x60536350)) = box17470_0_gram10_run0 := by decide +kernel

private theorem box17470_0_gram10_run : box17470_0_gram9_left.bind (run row17470Orientation.signs 2 0x60536350) = box17470_0_gram10_run0 :=
  box17470_0_gram10_run0_eq

def box17470_0_gram10 : Tree 11 := .close 2 0x60536350
private theorem box17470_0_gram10_checked : box17470_0_gram10.checkToFrom row17470Orientation.signs (fun _ => false) box17470_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box17470_0_gram10_run (by decide +kernel)

private def box17470_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram9_right.bind (run row17470Orientation.signs 2 0x82658650))).map Grid.toRows)
private def box17470_0_gram11_run0 : Option (Grid 11) := box17470_0_gram11_run0Rows.map Grid.ofRows
private theorem box17470_0_gram11_run0_eq : (box17470_0_gram9_right.bind (run row17470Orientation.signs 2 0x82658650)) = box17470_0_gram11_run0 := by decide +kernel

private theorem box17470_0_gram11_run : box17470_0_gram9_right.bind (run row17470Orientation.signs 2 0x82658650) = box17470_0_gram11_run0 :=
  box17470_0_gram11_run0_eq

private def box17470_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_0_gram11_run0 0 0 3 5 (-67385559630009) false).map Grid.toRows)
private def box17470_0_gram11_left : Option (Grid 11) := box17470_0_gram11_leftRows.map Grid.ofRows
private theorem box17470_0_gram11_left_eq : splitChild? row17470Orientation.signs box17470_0_gram11_run0 0 0 3 5 (-67385559630009) false = box17470_0_gram11_left := by decide +kernel

private def box17470_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_0_gram11_run0 0 0 3 5 (-67385559630009) true).map Grid.toRows)
private def box17470_0_gram11_right : Option (Grid 11) := box17470_0_gram11_rightRows.map Grid.ofRows
private theorem box17470_0_gram11_right_eq : splitChild? row17470Orientation.signs box17470_0_gram11_run0 0 0 3 5 (-67385559630009) true = box17470_0_gram11_right := by decide +kernel

private def box17470_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram11_left.bind (run row17470Orientation.signs 8 0x97319721213093103210219692659165906591a4a1726172517292719041a98095806130213063853285906591a45183a1726072a98095808650825021309065a0838073705360723270a0857085a8758753))).map Grid.toRows)
private def box17470_0_gram12_run0 : Option (Grid 11) := box17470_0_gram12_run0Rows.map Grid.ofRows
private theorem box17470_0_gram12_run0_eq : (box17470_0_gram11_left.bind (run row17470Orientation.signs 8 0x97319721213093103210219692659165906591a4a1726172517292719041a98095806130213063853285906591a45183a1726072a98095808650825021309065a0838073705360723270a0857085a8758753)) = box17470_0_gram12_run0 := by decide +kernel

private def box17470_0_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram12_run0.bind (run row17470Orientation.signs 8 0x97319721213093103210219692659165906591a4a1726172517292719041a98095806130213063853285906591a45183a1726072a98095808650825021309065a083))).map Grid.toRows)
private def box17470_0_gram12_run8 : Option (Grid 11) := box17470_0_gram12_run8Rows.map Grid.ofRows
private theorem box17470_0_gram12_run8_eq : (box17470_0_gram12_run0.bind (run row17470Orientation.signs 8 0x97319721213093103210219692659165906591a4a1726172517292719041a98095806130213063853285906591a45183a1726072a98095808650825021309065a083)) = box17470_0_gram12_run8 := by decide +kernel

private def box17470_0_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram12_run8.bind (run row17470Orientation.signs 8 0x97319721213093103210219692659165906591a4a1726172517292719041a98095806130213063853285906591a45183a172))).map Grid.toRows)
private def box17470_0_gram12_run16 : Option (Grid 11) := box17470_0_gram12_run16Rows.map Grid.ofRows
private theorem box17470_0_gram12_run16_eq : (box17470_0_gram12_run8.bind (run row17470Orientation.signs 8 0x97319721213093103210219692659165906591a4a1726172517292719041a98095806130213063853285906591a45183a172)) = box17470_0_gram12_run16 := by decide +kernel

private def box17470_0_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram12_run16.bind (run row17470Orientation.signs 8 0x97319721213093103210219692659165906591a4a1726172517292719041a9809580))).map Grid.toRows)
private def box17470_0_gram12_run24 : Option (Grid 11) := box17470_0_gram12_run24Rows.map Grid.ofRows
private theorem box17470_0_gram12_run24_eq : (box17470_0_gram12_run16.bind (run row17470Orientation.signs 8 0x97319721213093103210219692659165906591a4a1726172517292719041a9809580)) = box17470_0_gram12_run24 := by decide +kernel

private def box17470_0_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram12_run24.bind (run row17470Orientation.signs 8 0x973197212130931032102196926591659065))).map Grid.toRows)
private def box17470_0_gram12_run32 : Option (Grid 11) := box17470_0_gram12_run32Rows.map Grid.ofRows
private theorem box17470_0_gram12_run32_eq : (box17470_0_gram12_run24.bind (run row17470Orientation.signs 8 0x973197212130931032102196926591659065)) = box17470_0_gram12_run32 := by decide +kernel

private def box17470_0_gram12_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram12_run32.bind (run row17470Orientation.signs 1 0x9731))).map Grid.toRows)
private def box17470_0_gram12_run40 : Option (Grid 11) := box17470_0_gram12_run40Rows.map Grid.ofRows
private theorem box17470_0_gram12_run40_eq : (box17470_0_gram12_run32.bind (run row17470Orientation.signs 1 0x9731)) = box17470_0_gram12_run40 := by decide +kernel

private theorem box17470_0_gram12_run : box17470_0_gram11_left.bind (run row17470Orientation.signs 41 0x97319721213093103210219692659165906591a4a1726172517292719041a98095806130213063853285906591a45183a1726072a98095808650825021309065a0838073705360723270a0857085a8758753) = box17470_0_gram12_run40 :=
  run_from_eq row17470Orientation.signs 8 33 0x97319721213093103210219692659165906591a4a1726172517292719041a98095806130213063853285906591a45183a1726072a98095808650825021309065a0838073705360723270a0857085a8758753 box17470_0_gram12_run0_eq (run_from_eq row17470Orientation.signs 8 25 0x97319721213093103210219692659165906591a4a1726172517292719041a98095806130213063853285906591a45183a1726072a98095808650825021309065a083 box17470_0_gram12_run8_eq (run_from_eq row17470Orientation.signs 8 17 0x97319721213093103210219692659165906591a4a1726172517292719041a98095806130213063853285906591a45183a172 box17470_0_gram12_run16_eq (run_from_eq row17470Orientation.signs 8 9 0x97319721213093103210219692659165906591a4a1726172517292719041a9809580 box17470_0_gram12_run24_eq (run_from_eq row17470Orientation.signs 8 1 0x973197212130931032102196926591659065 box17470_0_gram12_run32_eq (box17470_0_gram12_run40_eq)))))

def box17470_0_gram12 : Tree 11 := .close 41 0x97319721213093103210219692659165906591a4a1726172517292719041a98095806130213063853285906591a45183a1726072a98095808650825021309065a0838073705360723270a0857085a8758753
private theorem box17470_0_gram12_checked : box17470_0_gram12.checkToFrom row17470Orientation.signs (fun _ => false) box17470_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box17470_0_gram12_run (by decide +kernel)

private def box17470_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram11_right.bind (run row17470Orientation.signs 4 0x6530638563756053))).map Grid.toRows)
private def box17470_0_gram13_run0 : Option (Grid 11) := box17470_0_gram13_run0Rows.map Grid.ofRows
private theorem box17470_0_gram13_run0_eq : (box17470_0_gram11_right.bind (run row17470Orientation.signs 4 0x6530638563756053)) = box17470_0_gram13_run0 := by decide +kernel

private theorem box17470_0_gram13_run : box17470_0_gram11_right.bind (run row17470Orientation.signs 4 0x6530638563756053) = box17470_0_gram13_run0 :=
  box17470_0_gram13_run0_eq

def box17470_0_gram13 : Tree 11 := .close 4 0x6530638563756053
private theorem box17470_0_gram13_checked : box17470_0_gram13.checkToFrom row17470Orientation.signs (fun _ => false) box17470_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box17470_0_gram13_run (by decide +kernel)

def box17470_0_gram11 : Tree 11 := .split 2 0x82658650 3 5 (-67385559630009) box17470_0_gram12 box17470_0_gram13
private theorem box17470_0_gram11_checked : box17470_0_gram11.checkToFrom row17470Orientation.signs (fun _ => false) box17470_0_gram9_right = true :=
  Tree.checkToFrom_split_eq box17470_0_gram11_run box17470_0_gram11_left_eq box17470_0_gram11_right_eq box17470_0_gram12_checked box17470_0_gram13_checked

def box17470_0_gram9 : Tree 11 := .split 4 0x6072708563758753 0 5 (39372882723691) box17470_0_gram10 box17470_0_gram11
private theorem box17470_0_gram9_checked : box17470_0_gram9.checkToFrom row17470Orientation.signs (fun _ => false) box17470_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box17470_0_gram9_run box17470_0_gram9_left_eq box17470_0_gram9_right_eq box17470_0_gram10_checked box17470_0_gram11_checked

def box17470_0_gram1 : Tree 11 := .split 3 0x906590626052 3 5 (-107950670465162) box17470_0_gram2 box17470_0_gram9
private theorem box17470_0_gram1_checked : box17470_0_gram1.checkToFrom row17470Orientation.signs (fun _ => false) box17470_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box17470_0_gram1_run box17470_0_gram1_left_eq box17470_0_gram1_right_eq box17470_0_gram2_checked box17470_0_gram9_checked

private def box17470_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram0_right.bind (run row17470Orientation.signs 1 0x6052))).map Grid.toRows)
private def box17470_0_gram14_run0 : Option (Grid 11) := box17470_0_gram14_run0Rows.map Grid.ofRows
private theorem box17470_0_gram14_run0_eq : (box17470_0_gram0_right.bind (run row17470Orientation.signs 1 0x6052)) = box17470_0_gram14_run0 := by decide +kernel

private theorem box17470_0_gram14_run : box17470_0_gram0_right.bind (run row17470Orientation.signs 1 0x6052) = box17470_0_gram14_run0 :=
  box17470_0_gram14_run0_eq

private def box17470_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_0_gram14_run0 0 0 3 5 (-98813700689230) false).map Grid.toRows)
private def box17470_0_gram14_left : Option (Grid 11) := box17470_0_gram14_leftRows.map Grid.ofRows
private theorem box17470_0_gram14_left_eq : splitChild? row17470Orientation.signs box17470_0_gram14_run0 0 0 3 5 (-98813700689230) false = box17470_0_gram14_left := by decide +kernel

private def box17470_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_0_gram14_run0 0 0 3 5 (-98813700689230) true).map Grid.toRows)
private def box17470_0_gram14_right : Option (Grid 11) := box17470_0_gram14_rightRows.map Grid.ofRows
private theorem box17470_0_gram14_right_eq : splitChild? row17470Orientation.signs box17470_0_gram14_run0 0 0 3 5 (-98813700689230) true = box17470_0_gram14_right := by decide +kernel

private theorem box17470_0_gram15_run : box17470_0_gram14_left.bind (run row17470Orientation.signs 0 0x0) = box17470_0_gram14_left :=
  run_from_zero row17470Orientation.signs 0 box17470_0_gram14_left

private def box17470_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_0_gram14_left 0 0 0 5 (130899040320905) false).map Grid.toRows)
private def box17470_0_gram15_left : Option (Grid 11) := box17470_0_gram15_leftRows.map Grid.ofRows
private theorem box17470_0_gram15_left_eq : splitChild? row17470Orientation.signs box17470_0_gram14_left 0 0 0 5 (130899040320905) false = box17470_0_gram15_left := by decide +kernel

private def box17470_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_0_gram14_left 0 0 0 5 (130899040320905) true).map Grid.toRows)
private def box17470_0_gram15_right : Option (Grid 11) := box17470_0_gram15_rightRows.map Grid.ofRows
private theorem box17470_0_gram15_right_eq : splitChild? row17470Orientation.signs box17470_0_gram14_left 0 0 0 5 (130899040320905) true = box17470_0_gram15_right := by decide +kernel

private theorem box17470_0_gram16_run : box17470_0_gram15_left.bind (run row17470Orientation.signs 0 0x0) = box17470_0_gram15_left :=
  run_from_zero row17470Orientation.signs 0 box17470_0_gram15_left

private def box17470_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_0_gram15_left 0 0 3 5 (-134519331910095) false).map Grid.toRows)
private def box17470_0_gram16_left : Option (Grid 11) := box17470_0_gram16_leftRows.map Grid.ofRows
private theorem box17470_0_gram16_left_eq : splitChild? row17470Orientation.signs box17470_0_gram15_left 0 0 3 5 (-134519331910095) false = box17470_0_gram16_left := by decide +kernel

private def box17470_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_0_gram15_left 0 0 3 5 (-134519331910095) true).map Grid.toRows)
private def box17470_0_gram16_right : Option (Grid 11) := box17470_0_gram16_rightRows.map Grid.ofRows
private theorem box17470_0_gram16_right_eq : splitChild? row17470Orientation.signs box17470_0_gram15_left 0 0 3 5 (-134519331910095) true = box17470_0_gram16_right := by decide +kernel

private def box17470_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram16_left.bind (run row17470Orientation.signs 1 0x5130))).map Grid.toRows)
private def box17470_0_gram17_run0 : Option (Grid 11) := box17470_0_gram17_run0Rows.map Grid.ofRows
private theorem box17470_0_gram17_run0_eq : (box17470_0_gram16_left.bind (run row17470Orientation.signs 1 0x5130)) = box17470_0_gram17_run0 := by decide +kernel

private theorem box17470_0_gram17_run : box17470_0_gram16_left.bind (run row17470Orientation.signs 1 0x5130) = box17470_0_gram17_run0 :=
  box17470_0_gram17_run0_eq

def box17470_0_gram17 : Tree 11 := .close 1 0x5130
private theorem box17470_0_gram17_checked : box17470_0_gram17.checkToFrom row17470Orientation.signs (fun _ => false) box17470_0_gram16_left = true :=
  Tree.checkToFrom_close_eq box17470_0_gram17_run (by decide +kernel)

private def box17470_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram16_right.bind (run row17470Orientation.signs 8 0x97319721931091a49041a980906240a19041a1838172607240a12170708591a4a183a0837083a0538052827081707085a875a3758753))).map Grid.toRows)
private def box17470_0_gram18_run0 : Option (Grid 11) := box17470_0_gram18_run0Rows.map Grid.ofRows
private theorem box17470_0_gram18_run0_eq : (box17470_0_gram16_right.bind (run row17470Orientation.signs 8 0x97319721931091a49041a980906240a19041a1838172607240a12170708591a4a183a0837083a0538052827081707085a875a3758753)) = box17470_0_gram18_run0 := by decide +kernel

private def box17470_0_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram18_run0.bind (run row17470Orientation.signs 8 0x97319721931091a49041a980906240a19041a1838172607240a12170708591a4a183a0837083))).map Grid.toRows)
private def box17470_0_gram18_run8 : Option (Grid 11) := box17470_0_gram18_run8Rows.map Grid.ofRows
private theorem box17470_0_gram18_run8_eq : (box17470_0_gram18_run0.bind (run row17470Orientation.signs 8 0x97319721931091a49041a980906240a19041a1838172607240a12170708591a4a183a0837083)) = box17470_0_gram18_run8 := by decide +kernel

private def box17470_0_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram18_run8.bind (run row17470Orientation.signs 8 0x97319721931091a49041a980906240a19041a1838172))).map Grid.toRows)
private def box17470_0_gram18_run16 : Option (Grid 11) := box17470_0_gram18_run16Rows.map Grid.ofRows
private theorem box17470_0_gram18_run16_eq : (box17470_0_gram18_run8.bind (run row17470Orientation.signs 8 0x97319721931091a49041a980906240a19041a1838172)) = box17470_0_gram18_run16 := by decide +kernel

private def box17470_0_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram18_run16.bind (run row17470Orientation.signs 3 0x973197219310))).map Grid.toRows)
private def box17470_0_gram18_run24 : Option (Grid 11) := box17470_0_gram18_run24Rows.map Grid.ofRows
private theorem box17470_0_gram18_run24_eq : (box17470_0_gram18_run16.bind (run row17470Orientation.signs 3 0x973197219310)) = box17470_0_gram18_run24 := by decide +kernel

private theorem box17470_0_gram18_run : box17470_0_gram16_right.bind (run row17470Orientation.signs 27 0x97319721931091a49041a980906240a19041a1838172607240a12170708591a4a183a0837083a0538052827081707085a875a3758753) = box17470_0_gram18_run24 :=
  run_from_eq row17470Orientation.signs 8 19 0x97319721931091a49041a980906240a19041a1838172607240a12170708591a4a183a0837083a0538052827081707085a875a3758753 box17470_0_gram18_run0_eq (run_from_eq row17470Orientation.signs 8 11 0x97319721931091a49041a980906240a19041a1838172607240a12170708591a4a183a0837083 box17470_0_gram18_run8_eq (run_from_eq row17470Orientation.signs 8 3 0x97319721931091a49041a980906240a19041a1838172 box17470_0_gram18_run16_eq (box17470_0_gram18_run24_eq)))

def box17470_0_gram18 : Tree 11 := .close 27 0x97319721931091a49041a980906240a19041a1838172607240a12170708591a4a183a0837083a0538052827081707085a875a3758753
private theorem box17470_0_gram18_checked : box17470_0_gram18.checkToFrom row17470Orientation.signs (fun _ => false) box17470_0_gram16_right = true :=
  Tree.checkToFrom_close_eq box17470_0_gram18_run (by decide +kernel)

def box17470_0_gram16 : Tree 11 := .split 0 0x0 3 5 (-134519331910095) box17470_0_gram17 box17470_0_gram18
private theorem box17470_0_gram16_checked : box17470_0_gram16.checkToFrom row17470Orientation.signs (fun _ => false) box17470_0_gram15_left = true :=
  Tree.checkToFrom_split_eq box17470_0_gram16_run box17470_0_gram16_left_eq box17470_0_gram16_right_eq box17470_0_gram17_checked box17470_0_gram18_checked

private def box17470_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram15_right.bind (run row17470Orientation.signs 1 0x5130))).map Grid.toRows)
private def box17470_0_gram19_run0 : Option (Grid 11) := box17470_0_gram19_run0Rows.map Grid.ofRows
private theorem box17470_0_gram19_run0_eq : (box17470_0_gram15_right.bind (run row17470Orientation.signs 1 0x5130)) = box17470_0_gram19_run0 := by decide +kernel

private theorem box17470_0_gram19_run : box17470_0_gram15_right.bind (run row17470Orientation.signs 1 0x5130) = box17470_0_gram19_run0 :=
  box17470_0_gram19_run0_eq

def box17470_0_gram19 : Tree 11 := .close 1 0x5130
private theorem box17470_0_gram19_checked : box17470_0_gram19.checkToFrom row17470Orientation.signs (fun _ => false) box17470_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box17470_0_gram19_run (by decide +kernel)

def box17470_0_gram15 : Tree 11 := .split 0 0x0 0 5 (130899040320905) box17470_0_gram16 box17470_0_gram19
private theorem box17470_0_gram15_checked : box17470_0_gram15.checkToFrom row17470Orientation.signs (fun _ => false) box17470_0_gram14_left = true :=
  Tree.checkToFrom_split_eq box17470_0_gram15_run box17470_0_gram15_left_eq box17470_0_gram15_right_eq box17470_0_gram16_checked box17470_0_gram19_checked

private def box17470_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram14_right.bind (run row17470Orientation.signs 1 0x8753))).map Grid.toRows)
private def box17470_0_gram20_run0 : Option (Grid 11) := box17470_0_gram20_run0Rows.map Grid.ofRows
private theorem box17470_0_gram20_run0_eq : (box17470_0_gram14_right.bind (run row17470Orientation.signs 1 0x8753)) = box17470_0_gram20_run0 := by decide +kernel

private theorem box17470_0_gram20_run : box17470_0_gram14_right.bind (run row17470Orientation.signs 1 0x8753) = box17470_0_gram20_run0 :=
  box17470_0_gram20_run0_eq

private def box17470_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_0_gram20_run0 0 0 0 5 (142889360238795) false).map Grid.toRows)
private def box17470_0_gram20_left : Option (Grid 11) := box17470_0_gram20_leftRows.map Grid.ofRows
private theorem box17470_0_gram20_left_eq : splitChild? row17470Orientation.signs box17470_0_gram20_run0 0 0 0 5 (142889360238795) false = box17470_0_gram20_left := by decide +kernel

private def box17470_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_0_gram20_run0 0 0 0 5 (142889360238795) true).map Grid.toRows)
private def box17470_0_gram20_right : Option (Grid 11) := box17470_0_gram20_rightRows.map Grid.ofRows
private theorem box17470_0_gram20_right_eq : splitChild? row17470Orientation.signs box17470_0_gram20_run0 0 0 0 5 (142889360238795) true = box17470_0_gram20_right := by decide +kernel

private def box17470_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram20_left.bind (run row17470Orientation.signs 4 0x321021707065a052))).map Grid.toRows)
private def box17470_0_gram21_run0 : Option (Grid 11) := box17470_0_gram21_run0Rows.map Grid.ofRows
private theorem box17470_0_gram21_run0_eq : (box17470_0_gram20_left.bind (run row17470Orientation.signs 4 0x321021707065a052)) = box17470_0_gram21_run0 := by decide +kernel

private theorem box17470_0_gram21_run : box17470_0_gram20_left.bind (run row17470Orientation.signs 4 0x321021707065a052) = box17470_0_gram21_run0 :=
  box17470_0_gram21_run0_eq

private def box17470_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_0_gram21_run0 0 0 3 5 (-60033721311604) false).map Grid.toRows)
private def box17470_0_gram21_left : Option (Grid 11) := box17470_0_gram21_leftRows.map Grid.ofRows
private theorem box17470_0_gram21_left_eq : splitChild? row17470Orientation.signs box17470_0_gram21_run0 0 0 3 5 (-60033721311604) false = box17470_0_gram21_left := by decide +kernel

private def box17470_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_0_gram21_run0 0 0 3 5 (-60033721311604) true).map Grid.toRows)
private def box17470_0_gram21_right : Option (Grid 11) := box17470_0_gram21_rightRows.map Grid.ofRows
private theorem box17470_0_gram21_right_eq : splitChild? row17470Orientation.signs box17470_0_gram21_run0 0 0 3 5 (-60033721311604) true = box17470_0_gram21_right := by decide +kernel

private def box17470_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram21_left.bind (run row17470Orientation.signs 3 0xa875a3758753))).map Grid.toRows)
private def box17470_0_gram22_run0 : Option (Grid 11) := box17470_0_gram22_run0Rows.map Grid.ofRows
private theorem box17470_0_gram22_run0_eq : (box17470_0_gram21_left.bind (run row17470Orientation.signs 3 0xa875a3758753)) = box17470_0_gram22_run0 := by decide +kernel

private theorem box17470_0_gram22_run : box17470_0_gram21_left.bind (run row17470Orientation.signs 3 0xa875a3758753) = box17470_0_gram22_run0 :=
  box17470_0_gram22_run0_eq

private def box17470_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_0_gram22_run0 0 0 0 5 (117010240860019) false).map Grid.toRows)
private def box17470_0_gram22_left : Option (Grid 11) := box17470_0_gram22_leftRows.map Grid.ofRows
private theorem box17470_0_gram22_left_eq : splitChild? row17470Orientation.signs box17470_0_gram22_run0 0 0 0 5 (117010240860019) false = box17470_0_gram22_left := by decide +kernel

private def box17470_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_0_gram22_run0 0 0 0 5 (117010240860019) true).map Grid.toRows)
private def box17470_0_gram22_right : Option (Grid 11) := box17470_0_gram22_rightRows.map Grid.ofRows
private theorem box17470_0_gram22_right_eq : splitChild? row17470Orientation.signs box17470_0_gram22_run0 0 0 0 5 (117010240860019) true = box17470_0_gram22_right := by decide +kernel

private def box17470_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram22_left.bind (run row17470Orientation.signs 8 0x309190319380913093a891a490a4906240a19271a051a941978051808130513091a451a4a1837183a0839172906292719780817021707085a875a375906591a4a1837083875360725380817070a57085a0839062805260528250))).map Grid.toRows)
private def box17470_0_gram23_run0 : Option (Grid 11) := box17470_0_gram23_run0Rows.map Grid.ofRows
private theorem box17470_0_gram23_run0_eq : (box17470_0_gram22_left.bind (run row17470Orientation.signs 8 0x309190319380913093a891a490a4906240a19271a051a941978051808130513091a451a4a1837183a0839172906292719780817021707085a875a375906591a4a1837083875360725380817070a57085a0839062805260528250)) = box17470_0_gram23_run0 := by decide +kernel

private def box17470_0_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram23_run0.bind (run row17470Orientation.signs 8 0x309190319380913093a891a490a4906240a19271a051a941978051808130513091a451a4a1837183a0839172906292719780817021707085a875a375906591a4a1837083875360725380))).map Grid.toRows)
private def box17470_0_gram23_run8 : Option (Grid 11) := box17470_0_gram23_run8Rows.map Grid.ofRows
private theorem box17470_0_gram23_run8_eq : (box17470_0_gram23_run0.bind (run row17470Orientation.signs 8 0x309190319380913093a891a490a4906240a19271a051a941978051808130513091a451a4a1837183a0839172906292719780817021707085a875a375906591a4a1837083875360725380)) = box17470_0_gram23_run8 := by decide +kernel

private def box17470_0_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram23_run8.bind (run row17470Orientation.signs 8 0x309190319380913093a891a490a4906240a19271a051a941978051808130513091a451a4a1837183a0839172906292719780817021707085a875))).map Grid.toRows)
private def box17470_0_gram23_run16 : Option (Grid 11) := box17470_0_gram23_run16Rows.map Grid.ofRows
private theorem box17470_0_gram23_run16_eq : (box17470_0_gram23_run8.bind (run row17470Orientation.signs 8 0x309190319380913093a891a490a4906240a19271a051a941978051808130513091a451a4a1837183a0839172906292719780817021707085a875)) = box17470_0_gram23_run16 := by decide +kernel

private def box17470_0_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram23_run16.bind (run row17470Orientation.signs 8 0x309190319380913093a891a490a4906240a19271a051a941978051808130513091a451a4a1837183a083))).map Grid.toRows)
private def box17470_0_gram23_run24 : Option (Grid 11) := box17470_0_gram23_run24Rows.map Grid.ofRows
private theorem box17470_0_gram23_run24_eq : (box17470_0_gram23_run16.bind (run row17470Orientation.signs 8 0x309190319380913093a891a490a4906240a19271a051a941978051808130513091a451a4a1837183a083)) = box17470_0_gram23_run24 := by decide +kernel

private def box17470_0_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram23_run24.bind (run row17470Orientation.signs 8 0x309190319380913093a891a490a4906240a19271a051a9419780))).map Grid.toRows)
private def box17470_0_gram23_run32 : Option (Grid 11) := box17470_0_gram23_run32Rows.map Grid.ofRows
private theorem box17470_0_gram23_run32_eq : (box17470_0_gram23_run24.bind (run row17470Orientation.signs 8 0x309190319380913093a891a490a4906240a19271a051a9419780)) = box17470_0_gram23_run32 := by decide +kernel

private def box17470_0_gram23_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram23_run32.bind (run row17470Orientation.signs 5 0x309190319380913093a8))).map Grid.toRows)
private def box17470_0_gram23_run40 : Option (Grid 11) := box17470_0_gram23_run40Rows.map Grid.ofRows
private theorem box17470_0_gram23_run40_eq : (box17470_0_gram23_run32.bind (run row17470Orientation.signs 5 0x309190319380913093a8)) = box17470_0_gram23_run40 := by decide +kernel

private theorem box17470_0_gram23_run : box17470_0_gram22_left.bind (run row17470Orientation.signs 45 0x309190319380913093a891a490a4906240a19271a051a941978051808130513091a451a4a1837183a0839172906292719780817021707085a875a375906591a4a1837083875360725380817070a57085a0839062805260528250) = box17470_0_gram23_run40 :=
  run_from_eq row17470Orientation.signs 8 37 0x309190319380913093a891a490a4906240a19271a051a941978051808130513091a451a4a1837183a0839172906292719780817021707085a875a375906591a4a1837083875360725380817070a57085a0839062805260528250 box17470_0_gram23_run0_eq (run_from_eq row17470Orientation.signs 8 29 0x309190319380913093a891a490a4906240a19271a051a941978051808130513091a451a4a1837183a0839172906292719780817021707085a875a375906591a4a1837083875360725380 box17470_0_gram23_run8_eq (run_from_eq row17470Orientation.signs 8 21 0x309190319380913093a891a490a4906240a19271a051a941978051808130513091a451a4a1837183a0839172906292719780817021707085a875 box17470_0_gram23_run16_eq (run_from_eq row17470Orientation.signs 8 13 0x309190319380913093a891a490a4906240a19271a051a941978051808130513091a451a4a1837183a083 box17470_0_gram23_run24_eq (run_from_eq row17470Orientation.signs 8 5 0x309190319380913093a891a490a4906240a19271a051a9419780 box17470_0_gram23_run32_eq (box17470_0_gram23_run40_eq)))))

def box17470_0_gram23 : Tree 11 := .close 45 0x309190319380913093a891a490a4906240a19271a051a941978051808130513091a451a4a1837183a0839172906292719780817021707085a875a375906591a4a1837083875360725380817070a57085a0839062805260528250
private theorem box17470_0_gram23_checked : box17470_0_gram23.checkToFrom row17470Orientation.signs (fun _ => false) box17470_0_gram22_left = true :=
  Tree.checkToFrom_close_eq box17470_0_gram23_run (by decide +kernel)

private def box17470_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram22_right.bind (run row17470Orientation.signs 8 0xa194a9839380913093a890629271a941904191a4a1839172978081702170706590626052))).map Grid.toRows)
private def box17470_0_gram24_run0 : Option (Grid 11) := box17470_0_gram24_run0Rows.map Grid.ofRows
private theorem box17470_0_gram24_run0_eq : (box17470_0_gram22_right.bind (run row17470Orientation.signs 8 0xa194a9839380913093a890629271a941904191a4a1839172978081702170706590626052)) = box17470_0_gram24_run0 := by decide +kernel

private def box17470_0_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram24_run0.bind (run row17470Orientation.signs 8 0xa194a9839380913093a890629271a941904191a4))).map Grid.toRows)
private def box17470_0_gram24_run8 : Option (Grid 11) := box17470_0_gram24_run8Rows.map Grid.ofRows
private theorem box17470_0_gram24_run8_eq : (box17470_0_gram24_run0.bind (run row17470Orientation.signs 8 0xa194a9839380913093a890629271a941904191a4)) = box17470_0_gram24_run8 := by decide +kernel

private def box17470_0_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram24_run8.bind (run row17470Orientation.signs 2 0xa194a983))).map Grid.toRows)
private def box17470_0_gram24_run16 : Option (Grid 11) := box17470_0_gram24_run16Rows.map Grid.ofRows
private theorem box17470_0_gram24_run16_eq : (box17470_0_gram24_run8.bind (run row17470Orientation.signs 2 0xa194a983)) = box17470_0_gram24_run16 := by decide +kernel

private theorem box17470_0_gram24_run : box17470_0_gram22_right.bind (run row17470Orientation.signs 18 0xa194a9839380913093a890629271a941904191a4a1839172978081702170706590626052) = box17470_0_gram24_run16 :=
  run_from_eq row17470Orientation.signs 8 10 0xa194a9839380913093a890629271a941904191a4a1839172978081702170706590626052 box17470_0_gram24_run0_eq (run_from_eq row17470Orientation.signs 8 2 0xa194a9839380913093a890629271a941904191a4 box17470_0_gram24_run8_eq (box17470_0_gram24_run16_eq))

def box17470_0_gram24 : Tree 11 := .close 18 0xa194a9839380913093a890629271a941904191a4a1839172978081702170706590626052
private theorem box17470_0_gram24_checked : box17470_0_gram24.checkToFrom row17470Orientation.signs (fun _ => false) box17470_0_gram22_right = true :=
  Tree.checkToFrom_close_eq box17470_0_gram24_run (by decide +kernel)

def box17470_0_gram22 : Tree 11 := .split 3 0xa875a3758753 0 5 (117010240860019) box17470_0_gram23 box17470_0_gram24
private theorem box17470_0_gram22_checked : box17470_0_gram22.checkToFrom row17470Orientation.signs (fun _ => false) box17470_0_gram21_left = true :=
  Tree.checkToFrom_split_eq box17470_0_gram22_run box17470_0_gram22_left_eq box17470_0_gram22_right_eq box17470_0_gram23_checked box17470_0_gram24_checked

private def box17470_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram21_right.bind (run row17470Orientation.signs 8 0x2197978591a4a19495a3a953a1729172a941213032109586a375936591a486738753a1729172213053a897869586a8758675637532758753a253))).map Grid.toRows)
private def box17470_0_gram25_run0 : Option (Grid 11) := box17470_0_gram25_run0Rows.map Grid.ofRows
private theorem box17470_0_gram25_run0_eq : (box17470_0_gram21_right.bind (run row17470Orientation.signs 8 0x2197978591a4a19495a3a953a1729172a941213032109586a375936591a486738753a1729172213053a897869586a8758675637532758753a253)) = box17470_0_gram25_run0 := by decide +kernel

private def box17470_0_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram25_run0.bind (run row17470Orientation.signs 8 0x2197978591a4a19495a3a953a1729172a941213032109586a375936591a486738753a1729172213053a8))).map Grid.toRows)
private def box17470_0_gram25_run8 : Option (Grid 11) := box17470_0_gram25_run8Rows.map Grid.ofRows
private theorem box17470_0_gram25_run8_eq : (box17470_0_gram25_run0.bind (run row17470Orientation.signs 8 0x2197978591a4a19495a3a953a1729172a941213032109586a375936591a486738753a1729172213053a8)) = box17470_0_gram25_run8 := by decide +kernel

private def box17470_0_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram25_run8.bind (run row17470Orientation.signs 8 0x2197978591a4a19495a3a953a1729172a941213032109586a375))).map Grid.toRows)
private def box17470_0_gram25_run16 : Option (Grid 11) := box17470_0_gram25_run16Rows.map Grid.ofRows
private theorem box17470_0_gram25_run16_eq : (box17470_0_gram25_run8.bind (run row17470Orientation.signs 8 0x2197978591a4a19495a3a953a1729172a941213032109586a375)) = box17470_0_gram25_run16 := by decide +kernel

private def box17470_0_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram25_run16.bind (run row17470Orientation.signs 5 0x2197978591a4a19495a3))).map Grid.toRows)
private def box17470_0_gram25_run24 : Option (Grid 11) := box17470_0_gram25_run24Rows.map Grid.ofRows
private theorem box17470_0_gram25_run24_eq : (box17470_0_gram25_run16.bind (run row17470Orientation.signs 5 0x2197978591a4a19495a3)) = box17470_0_gram25_run24 := by decide +kernel

private theorem box17470_0_gram25_run : box17470_0_gram21_right.bind (run row17470Orientation.signs 29 0x2197978591a4a19495a3a953a1729172a941213032109586a375936591a486738753a1729172213053a897869586a8758675637532758753a253) = box17470_0_gram25_run24 :=
  run_from_eq row17470Orientation.signs 8 21 0x2197978591a4a19495a3a953a1729172a941213032109586a375936591a486738753a1729172213053a897869586a8758675637532758753a253 box17470_0_gram25_run0_eq (run_from_eq row17470Orientation.signs 8 13 0x2197978591a4a19495a3a953a1729172a941213032109586a375936591a486738753a1729172213053a8 box17470_0_gram25_run8_eq (run_from_eq row17470Orientation.signs 8 5 0x2197978591a4a19495a3a953a1729172a941213032109586a375 box17470_0_gram25_run16_eq (box17470_0_gram25_run24_eq)))

def box17470_0_gram25 : Tree 11 := .close 29 0x2197978591a4a19495a3a953a1729172a941213032109586a375936591a486738753a1729172213053a897869586a8758675637532758753a253
private theorem box17470_0_gram25_checked : box17470_0_gram25.checkToFrom row17470Orientation.signs (fun _ => false) box17470_0_gram21_right = true :=
  Tree.checkToFrom_close_eq box17470_0_gram25_run (by decide +kernel)

def box17470_0_gram21 : Tree 11 := .split 4 0x321021707065a052 3 5 (-60033721311604) box17470_0_gram22 box17470_0_gram25
private theorem box17470_0_gram21_checked : box17470_0_gram21.checkToFrom row17470Orientation.signs (fun _ => false) box17470_0_gram20_left = true :=
  Tree.checkToFrom_split_eq box17470_0_gram21_run box17470_0_gram21_left_eq box17470_0_gram21_right_eq box17470_0_gram22_checked box17470_0_gram25_checked

private def box17470_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram20_right.bind (run row17470Orientation.signs 8 0xa194a983a183917297809380817021709065706590626052))).map Grid.toRows)
private def box17470_0_gram26_run0 : Option (Grid 11) := box17470_0_gram26_run0Rows.map Grid.ofRows
private theorem box17470_0_gram26_run0_eq : (box17470_0_gram20_right.bind (run row17470Orientation.signs 8 0xa194a983a183917297809380817021709065706590626052)) = box17470_0_gram26_run0 := by decide +kernel

private def box17470_0_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_0_gram26_run0.bind (run row17470Orientation.signs 4 0xa194a983a1839172))).map Grid.toRows)
private def box17470_0_gram26_run8 : Option (Grid 11) := box17470_0_gram26_run8Rows.map Grid.ofRows
private theorem box17470_0_gram26_run8_eq : (box17470_0_gram26_run0.bind (run row17470Orientation.signs 4 0xa194a983a1839172)) = box17470_0_gram26_run8 := by decide +kernel

private theorem box17470_0_gram26_run : box17470_0_gram20_right.bind (run row17470Orientation.signs 12 0xa194a983a183917297809380817021709065706590626052) = box17470_0_gram26_run8 :=
  run_from_eq row17470Orientation.signs 8 4 0xa194a983a183917297809380817021709065706590626052 box17470_0_gram26_run0_eq (box17470_0_gram26_run8_eq)

def box17470_0_gram26 : Tree 11 := .close 12 0xa194a983a183917297809380817021709065706590626052
private theorem box17470_0_gram26_checked : box17470_0_gram26.checkToFrom row17470Orientation.signs (fun _ => false) box17470_0_gram20_right = true :=
  Tree.checkToFrom_close_eq box17470_0_gram26_run (by decide +kernel)

def box17470_0_gram20 : Tree 11 := .split 1 0x8753 0 5 (142889360238795) box17470_0_gram21 box17470_0_gram26
private theorem box17470_0_gram20_checked : box17470_0_gram20.checkToFrom row17470Orientation.signs (fun _ => false) box17470_0_gram14_right = true :=
  Tree.checkToFrom_split_eq box17470_0_gram20_run box17470_0_gram20_left_eq box17470_0_gram20_right_eq box17470_0_gram21_checked box17470_0_gram26_checked

def box17470_0_gram14 : Tree 11 := .split 1 0x6052 3 5 (-98813700689230) box17470_0_gram15 box17470_0_gram20
private theorem box17470_0_gram14_checked : box17470_0_gram14.checkToFrom row17470Orientation.signs (fun _ => false) box17470_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box17470_0_gram14_run box17470_0_gram14_left_eq box17470_0_gram14_right_eq box17470_0_gram15_checked box17470_0_gram20_checked

def box17470_0_gram0 : Tree 11 := .split 9 0x4031213053a8a27592658265a17360729562 0 5 (91131121481243) box17470_0_gram1 box17470_0_gram14
private theorem box17470_0_gram0_checked : box17470_0_gram0.checkToFrom row17470Orientation.signs (fun _ => false) box17470_0_start = true :=
  Tree.checkToFrom_split_eq box17470_0_gram0_run box17470_0_gram0_left_eq box17470_0_gram0_right_eq box17470_0_gram1_checked box17470_0_gram14_checked

def box17470_0 : CoherenceTree 11 := .box box17470_0_gram0

theorem box17470_0_checked : box17470_0.withAngles row17470Pattern row17470Orientation.signs row17470Cuts
    (fun _ _ => false) (194217733930352, 194647598996347) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17470Pattern) (s := row17470Orientation.signs) (cuts := row17470Cuts)
    (finish := (fun _ _ => false)) (b := (194217733930352, 194647598996347)) (t := box17470_0_gram0)
    box17470_0_start_eq box17470_0_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
