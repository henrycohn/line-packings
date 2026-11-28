module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29682Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29682Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29682 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29682_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29682Pattern row29682Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box29682_10_start : Option (Grid 12) := box29682_10_startRows.map Grid.ofRows
private theorem box29682_10_start_eq : (some (angleStart row29682Pattern row29682Cuts (208221114021707, 208590549928640))) = box29682_10_start := by decide +kernel

private def box29682_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_10_start.bind (run row29682Orientation.signs 9 0xb6a5a596956373922130b7a9329795a3a470))).map Grid.toRows)
private def box29682_10_gram0_run0 : Option (Grid 12) := box29682_10_gram0_run0Rows.map Grid.ofRows
private theorem box29682_10_gram0_run0_eq : (box29682_10_start.bind (run row29682Orientation.signs 9 0xb6a5a596956373922130b7a9329795a3a470)) = box29682_10_gram0_run0 := by decide +kernel

private theorem box29682_10_gram0_run : box29682_10_start.bind (run row29682Orientation.signs 9 0xb6a5a596956373922130b7a9329795a3a470) = box29682_10_gram0_run0 :=
  box29682_10_gram0_run0_eq

private def box29682_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_10_gram0_run0 0 0 0 6 (105075406319126) false).map Grid.toRows)
private def box29682_10_gram0_left : Option (Grid 12) := box29682_10_gram0_leftRows.map Grid.ofRows
private theorem box29682_10_gram0_left_eq : splitChild? row29682Orientation.signs box29682_10_gram0_run0 0 0 0 6 (105075406319126) false = box29682_10_gram0_left := by decide +kernel

private def box29682_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_10_gram0_run0 0 0 0 6 (105075406319126) true).map Grid.toRows)
private def box29682_10_gram0_right : Option (Grid 12) := box29682_10_gram0_rightRows.map Grid.ofRows
private theorem box29682_10_gram0_right_eq : splitChild? row29682Orientation.signs box29682_10_gram0_run0 0 0 0 6 (105075406319126) true = box29682_10_gram0_right := by decide +kernel

private theorem box29682_10_gram1_run : box29682_10_gram0_left.bind (run row29682Orientation.signs 0 0x0) = box29682_10_gram0_left :=
  run_from_zero row29682Orientation.signs 0 box29682_10_gram0_left

private def box29682_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_10_gram0_left 0 0 0 6 (67864011912447) false).map Grid.toRows)
private def box29682_10_gram1_left : Option (Grid 12) := box29682_10_gram1_leftRows.map Grid.ofRows
private theorem box29682_10_gram1_left_eq : splitChild? row29682Orientation.signs box29682_10_gram0_left 0 0 0 6 (67864011912447) false = box29682_10_gram1_left := by decide +kernel

private def box29682_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_10_gram0_left 0 0 0 6 (67864011912447) true).map Grid.toRows)
private def box29682_10_gram1_right : Option (Grid 12) := box29682_10_gram1_rightRows.map Grid.ofRows
private theorem box29682_10_gram1_right_eq : splitChild? row29682Orientation.signs box29682_10_gram0_left 0 0 0 6 (67864011912447) true = box29682_10_gram1_right := by decide +kernel

private def box29682_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_10_gram1_left.bind (run row29682Orientation.signs 8 0x1082807280627062872176a021606130))).map Grid.toRows)
private def box29682_10_gram2_run0 : Option (Grid 12) := box29682_10_gram2_run0Rows.map Grid.ofRows
private theorem box29682_10_gram2_run0_eq : (box29682_10_gram1_left.bind (run row29682Orientation.signs 8 0x1082807280627062872176a021606130)) = box29682_10_gram2_run0 := by decide +kernel

private theorem box29682_10_gram2_run : box29682_10_gram1_left.bind (run row29682Orientation.signs 8 0x1082807280627062872176a021606130) = box29682_10_gram2_run0 :=
  box29682_10_gram2_run0_eq

def box29682_10_gram2 : Tree 12 := .close 8 0x1082807280627062872176a021606130
private theorem box29682_10_gram2_checked : box29682_10_gram2.checkToFrom row29682Orientation.signs (fun _ => false) box29682_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box29682_10_gram2_run (by decide +kernel)

private def box29682_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_10_gram1_right.bind (run row29682Orientation.signs 32 0xb297b287b7848742b7a0b4a8b0a8b2984297b082a87280728742a8b1a821213094b84297b19792a6b784a2638192719280929872b7a097a0b4a094a0a47087603260321094b842a792a6b0a550a4a263b0929872706297a076a0b4a054a0a190a470876091302130321050a992a6a2768076b093a093a2639063706276a02130321090a6b0a5b165a163a0635063216061307620))).map Grid.toRows)
private def box29682_10_gram3_run0 : Option (Grid 12) := box29682_10_gram3_run0Rows.map Grid.ofRows
private theorem box29682_10_gram3_run0_eq : (box29682_10_gram1_right.bind (run row29682Orientation.signs 32 0xb297b287b7848742b7a0b4a8b0a8b2984297b082a87280728742a8b1a821213094b84297b19792a6b784a2638192719280929872b7a097a0b4a094a0a47087603260321094b842a792a6b0a550a4a263b0929872706297a076a0b4a054a0a190a470876091302130321050a992a6a2768076b093a093a2639063706276a02130321090a6b0a5b165a163a0635063216061307620)) = box29682_10_gram3_run0 := by decide +kernel

private def box29682_10_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_10_gram3_run0.bind (run row29682Orientation.signs 32 0xb297b287b7848742b7a0b4a8b0a8b2984297b082a87280728742a8b1a821213094b84297b19792a6b784a2638192719280929872b7a097a0b4a094a0a47087603260321094b842a792a6b0a550a4a263b0929872))).map Grid.toRows)
private def box29682_10_gram3_run32 : Option (Grid 12) := box29682_10_gram3_run32Rows.map Grid.ofRows
private theorem box29682_10_gram3_run32_eq : (box29682_10_gram3_run0.bind (run row29682Orientation.signs 32 0xb297b287b7848742b7a0b4a8b0a8b2984297b082a87280728742a8b1a821213094b84297b19792a6b784a2638192719280929872b7a097a0b4a094a0a47087603260321094b842a792a6b0a550a4a263b0929872)) = box29682_10_gram3_run32 := by decide +kernel

private def box29682_10_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_10_gram3_run32.bind (run row29682Orientation.signs 10 0xb297b287b7848742b7a0b4a8b0a8b2984297b082))).map Grid.toRows)
private def box29682_10_gram3_run64 : Option (Grid 12) := box29682_10_gram3_run64Rows.map Grid.ofRows
private theorem box29682_10_gram3_run64_eq : (box29682_10_gram3_run32.bind (run row29682Orientation.signs 10 0xb297b287b7848742b7a0b4a8b0a8b2984297b082)) = box29682_10_gram3_run64 := by decide +kernel

private theorem box29682_10_gram3_run : box29682_10_gram1_right.bind (run row29682Orientation.signs 74 0xb297b287b7848742b7a0b4a8b0a8b2984297b082a87280728742a8b1a821213094b84297b19792a6b784a2638192719280929872b7a097a0b4a094a0a47087603260321094b842a792a6b0a550a4a263b0929872706297a076a0b4a054a0a190a470876091302130321050a992a6a2768076b093a093a2639063706276a02130321090a6b0a5b165a163a0635063216061307620) = box29682_10_gram3_run64 :=
  run_from_eq row29682Orientation.signs 32 42 0xb297b287b7848742b7a0b4a8b0a8b2984297b082a87280728742a8b1a821213094b84297b19792a6b784a2638192719280929872b7a097a0b4a094a0a47087603260321094b842a792a6b0a550a4a263b0929872706297a076a0b4a054a0a190a470876091302130321050a992a6a2768076b093a093a2639063706276a02130321090a6b0a5b165a163a0635063216061307620 box29682_10_gram3_run0_eq (run_from_eq row29682Orientation.signs 32 10 0xb297b287b7848742b7a0b4a8b0a8b2984297b082a87280728742a8b1a821213094b84297b19792a6b784a2638192719280929872b7a097a0b4a094a0a47087603260321094b842a792a6b0a550a4a263b0929872 box29682_10_gram3_run32_eq (box29682_10_gram3_run64_eq))

def box29682_10_gram3 : Tree 12 := .close 74 0xb297b287b7848742b7a0b4a8b0a8b2984297b082a87280728742a8b1a821213094b84297b19792a6b784a2638192719280929872b7a097a0b4a094a0a47087603260321094b842a792a6b0a550a4a263b0929872706297a076a0b4a054a0a190a470876091302130321050a992a6a2768076b093a093a2639063706276a02130321090a6b0a5b165a163a0635063216061307620
private theorem box29682_10_gram3_checked : box29682_10_gram3.checkToFrom row29682Orientation.signs (fun _ => false) box29682_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box29682_10_gram3_run (by decide +kernel)

def box29682_10_gram1 : Tree 12 := .split 0 0x0 0 6 (67864011912447) box29682_10_gram2 box29682_10_gram3
private theorem box29682_10_gram1_checked : box29682_10_gram1.checkToFrom row29682Orientation.signs (fun _ => false) box29682_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box29682_10_gram1_run box29682_10_gram1_left_eq box29682_10_gram1_right_eq box29682_10_gram2_checked box29682_10_gram3_checked

private def box29682_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_10_gram0_right.bind (run row29682Orientation.signs 3 0xa19090635063))).map Grid.toRows)
private def box29682_10_gram4_run0 : Option (Grid 12) := box29682_10_gram4_run0Rows.map Grid.ofRows
private theorem box29682_10_gram4_run0_eq : (box29682_10_gram0_right.bind (run row29682Orientation.signs 3 0xa19090635063)) = box29682_10_gram4_run0 := by decide +kernel

private theorem box29682_10_gram4_run : box29682_10_gram0_right.bind (run row29682Orientation.signs 3 0xa19090635063) = box29682_10_gram4_run0 :=
  box29682_10_gram4_run0_eq

private def box29682_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_10_gram4_run0 0 0 0 6 (136547097920404) false).map Grid.toRows)
private def box29682_10_gram4_left : Option (Grid 12) := box29682_10_gram4_leftRows.map Grid.ofRows
private theorem box29682_10_gram4_left_eq : splitChild? row29682Orientation.signs box29682_10_gram4_run0 0 0 0 6 (136547097920404) false = box29682_10_gram4_left := by decide +kernel

private def box29682_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_10_gram4_run0 0 0 0 6 (136547097920404) true).map Grid.toRows)
private def box29682_10_gram4_right : Option (Grid 12) := box29682_10_gram4_rightRows.map Grid.ofRows
private theorem box29682_10_gram4_right_eq : splitChild? row29682Orientation.signs box29682_10_gram4_run0 0 0 0 6 (136547097920404) true = box29682_10_gram4_right := by decide +kernel

private theorem box29682_10_gram5_run : box29682_10_gram4_left.bind (run row29682Orientation.signs 0 0x0) = box29682_10_gram4_left :=
  run_from_zero row29682Orientation.signs 0 box29682_10_gram4_left

private def box29682_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_10_gram4_left 0 0 0 6 (120811252119765) false).map Grid.toRows)
private def box29682_10_gram5_left : Option (Grid 12) := box29682_10_gram5_leftRows.map Grid.ofRows
private theorem box29682_10_gram5_left_eq : splitChild? row29682Orientation.signs box29682_10_gram4_left 0 0 0 6 (120811252119765) false = box29682_10_gram5_left := by decide +kernel

private def box29682_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_10_gram4_left 0 0 0 6 (120811252119765) true).map Grid.toRows)
private def box29682_10_gram5_right : Option (Grid 12) := box29682_10_gram5_rightRows.map Grid.ofRows
private theorem box29682_10_gram5_right_eq : splitChild? row29682Orientation.signs box29682_10_gram4_left 0 0 0 6 (120811252119765) true = box29682_10_gram5_right := by decide +kernel

private def box29682_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_10_gram5_left.bind (run row29682Orientation.signs 32 0x73a581747541b19771848174874243a1b7a04297b78494b8b298987287424297b4a054a0a47094b8987287424297b0a594b89872a0318721b4a0a1908392719242a792a6b0a5a263a2913210b165b06591a3a1639861506121606130))).map Grid.toRows)
private def box29682_10_gram6_run0 : Option (Grid 12) := box29682_10_gram6_run0Rows.map Grid.ofRows
private theorem box29682_10_gram6_run0_eq : (box29682_10_gram5_left.bind (run row29682Orientation.signs 32 0x73a581747541b19771848174874243a1b7a04297b78494b8b298987287424297b4a054a0a47094b8987287424297b0a594b89872a0318721b4a0a1908392719242a792a6b0a5a263a2913210b165b06591a3a1639861506121606130)) = box29682_10_gram6_run0 := by decide +kernel

private def box29682_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_10_gram6_run0.bind (run row29682Orientation.signs 14 0x73a581747541b19771848174874243a1b7a04297b78494b8b2989872))).map Grid.toRows)
private def box29682_10_gram6_run32 : Option (Grid 12) := box29682_10_gram6_run32Rows.map Grid.ofRows
private theorem box29682_10_gram6_run32_eq : (box29682_10_gram6_run0.bind (run row29682Orientation.signs 14 0x73a581747541b19771848174874243a1b7a04297b78494b8b2989872)) = box29682_10_gram6_run32 := by decide +kernel

private theorem box29682_10_gram6_run : box29682_10_gram5_left.bind (run row29682Orientation.signs 46 0x73a581747541b19771848174874243a1b7a04297b78494b8b298987287424297b4a054a0a47094b8987287424297b0a594b89872a0318721b4a0a1908392719242a792a6b0a5a263a2913210b165b06591a3a1639861506121606130) = box29682_10_gram6_run32 :=
  run_from_eq row29682Orientation.signs 32 14 0x73a581747541b19771848174874243a1b7a04297b78494b8b298987287424297b4a054a0a47094b8987287424297b0a594b89872a0318721b4a0a1908392719242a792a6b0a5a263a2913210b165b06591a3a1639861506121606130 box29682_10_gram6_run0_eq (box29682_10_gram6_run32_eq)

private def box29682_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_10_gram6_run32 0 0 0 6 (112943329219445) false).map Grid.toRows)
private def box29682_10_gram6_left : Option (Grid 12) := box29682_10_gram6_leftRows.map Grid.ofRows
private theorem box29682_10_gram6_left_eq : splitChild? row29682Orientation.signs box29682_10_gram6_run32 0 0 0 6 (112943329219445) false = box29682_10_gram6_left := by decide +kernel

private def box29682_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_10_gram6_run32 0 0 0 6 (112943329219445) true).map Grid.toRows)
private def box29682_10_gram6_right : Option (Grid 12) := box29682_10_gram6_rightRows.map Grid.ofRows
private theorem box29682_10_gram6_right_eq : splitChild? row29682Orientation.signs box29682_10_gram6_run32 0 0 0 6 (112943329219445) true = box29682_10_gram6_right := by decide +kernel

private def box29682_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_10_gram6_left.bind (run row29682Orientation.signs 17 0xb09797a6b0a5768476a3a06390637382708264328361906180615061645132606130))).map Grid.toRows)
private def box29682_10_gram7_run0 : Option (Grid 12) := box29682_10_gram7_run0Rows.map Grid.ofRows
private theorem box29682_10_gram7_run0_eq : (box29682_10_gram6_left.bind (run row29682Orientation.signs 17 0xb09797a6b0a5768476a3a06390637382708264328361906180615061645132606130)) = box29682_10_gram7_run0 := by decide +kernel

private theorem box29682_10_gram7_run : box29682_10_gram6_left.bind (run row29682Orientation.signs 17 0xb09797a6b0a5768476a3a06390637382708264328361906180615061645132606130) = box29682_10_gram7_run0 :=
  box29682_10_gram7_run0_eq

def box29682_10_gram7 : Tree 12 := .close 17 0xb09797a6b0a5768476a3a06390637382708264328361906180615061645132606130
private theorem box29682_10_gram7_checked : box29682_10_gram7.checkToFrom row29682Orientation.signs (fun _ => false) box29682_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box29682_10_gram7_run (by decide +kernel)

private def box29682_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_10_gram6_right.bind (run row29682Orientation.signs 32 0xb29792a6b784a263b4924291b2819421b7909470326094b84297b19792a6b0a5b165b065817491a3a263a16390635063b79271927082b2819861326190618061506121606130))).map Grid.toRows)
private def box29682_10_gram8_run0 : Option (Grid 12) := box29682_10_gram8_run0Rows.map Grid.ofRows
private theorem box29682_10_gram8_run0_eq : (box29682_10_gram6_right.bind (run row29682Orientation.signs 32 0xb29792a6b784a263b4924291b2819421b7909470326094b84297b19792a6b0a5b165b065817491a3a263a16390635063b79271927082b2819861326190618061506121606130)) = box29682_10_gram8_run0 := by decide +kernel

private def box29682_10_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_10_gram8_run0.bind (run row29682Orientation.signs 3 0xb29792a6b784))).map Grid.toRows)
private def box29682_10_gram8_run32 : Option (Grid 12) := box29682_10_gram8_run32Rows.map Grid.ofRows
private theorem box29682_10_gram8_run32_eq : (box29682_10_gram8_run0.bind (run row29682Orientation.signs 3 0xb29792a6b784)) = box29682_10_gram8_run32 := by decide +kernel

private theorem box29682_10_gram8_run : box29682_10_gram6_right.bind (run row29682Orientation.signs 35 0xb29792a6b784a263b4924291b2819421b7909470326094b84297b19792a6b0a5b165b065817491a3a263a16390635063b79271927082b2819861326190618061506121606130) = box29682_10_gram8_run32 :=
  run_from_eq row29682Orientation.signs 32 3 0xb29792a6b784a263b4924291b2819421b7909470326094b84297b19792a6b0a5b165b065817491a3a263a16390635063b79271927082b2819861326190618061506121606130 box29682_10_gram8_run0_eq (box29682_10_gram8_run32_eq)

def box29682_10_gram8 : Tree 12 := .close 35 0xb29792a6b784a263b4924291b2819421b7909470326094b84297b19792a6b0a5b165b065817491a3a263a16390635063b79271927082b2819861326190618061506121606130
private theorem box29682_10_gram8_checked : box29682_10_gram8.checkToFrom row29682Orientation.signs (fun _ => false) box29682_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box29682_10_gram8_run (by decide +kernel)

def box29682_10_gram6 : Tree 12 := .split 46 0x73a581747541b19771848174874243a1b7a04297b78494b8b298987287424297b4a054a0a47094b8987287424297b0a594b89872a0318721b4a0a1908392719242a792a6b0a5a263a2913210b165b06591a3a1639861506121606130 0 6 (112943329219445) box29682_10_gram7 box29682_10_gram8
private theorem box29682_10_gram6_checked : box29682_10_gram6.checkToFrom row29682Orientation.signs (fun _ => false) box29682_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box29682_10_gram6_run box29682_10_gram6_left_eq box29682_10_gram6_right_eq box29682_10_gram7_checked box29682_10_gram8_checked

private def box29682_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_10_gram5_right.bind (run row29682Orientation.signs 27 0x92b8b297b78498728791b7a0b4a0b097b0a5b78481748721b4a0b7907190a470b06591a3a163a063906350637062982176a021606130))).map Grid.toRows)
private def box29682_10_gram9_run0 : Option (Grid 12) := box29682_10_gram9_run0Rows.map Grid.ofRows
private theorem box29682_10_gram9_run0_eq : (box29682_10_gram5_right.bind (run row29682Orientation.signs 27 0x92b8b297b78498728791b7a0b4a0b097b0a5b78481748721b4a0b7907190a470b06591a3a163a063906350637062982176a021606130)) = box29682_10_gram9_run0 := by decide +kernel

private theorem box29682_10_gram9_run : box29682_10_gram5_right.bind (run row29682Orientation.signs 27 0x92b8b297b78498728791b7a0b4a0b097b0a5b78481748721b4a0b7907190a470b06591a3a163a063906350637062982176a021606130) = box29682_10_gram9_run0 :=
  box29682_10_gram9_run0_eq

def box29682_10_gram9 : Tree 12 := .close 27 0x92b8b297b78498728791b7a0b4a0b097b0a5b78481748721b4a0b7907190a470b06591a3a163a063906350637062982176a021606130
private theorem box29682_10_gram9_checked : box29682_10_gram9.checkToFrom row29682Orientation.signs (fun _ => false) box29682_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box29682_10_gram9_run (by decide +kernel)

def box29682_10_gram5 : Tree 12 := .split 0 0x0 0 6 (120811252119765) box29682_10_gram6 box29682_10_gram9
private theorem box29682_10_gram5_checked : box29682_10_gram5.checkToFrom row29682Orientation.signs (fun _ => false) box29682_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box29682_10_gram5_run box29682_10_gram5_left_eq box29682_10_gram5_right_eq box29682_10_gram6_checked box29682_10_gram9_checked

private def box29682_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_10_gram4_right.bind (run row29682Orientation.signs 1 0x6130))).map Grid.toRows)
private def box29682_10_gram10_run0 : Option (Grid 12) := box29682_10_gram10_run0Rows.map Grid.ofRows
private theorem box29682_10_gram10_run0_eq : (box29682_10_gram4_right.bind (run row29682Orientation.signs 1 0x6130)) = box29682_10_gram10_run0 := by decide +kernel

private theorem box29682_10_gram10_run : box29682_10_gram4_right.bind (run row29682Orientation.signs 1 0x6130) = box29682_10_gram10_run0 :=
  box29682_10_gram10_run0_eq

def box29682_10_gram10 : Tree 12 := .close 1 0x6130
private theorem box29682_10_gram10_checked : box29682_10_gram10.checkToFrom row29682Orientation.signs (fun _ => false) box29682_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box29682_10_gram10_run (by decide +kernel)

def box29682_10_gram4 : Tree 12 := .split 3 0xa19090635063 0 6 (136547097920404) box29682_10_gram5 box29682_10_gram10
private theorem box29682_10_gram4_checked : box29682_10_gram4.checkToFrom row29682Orientation.signs (fun _ => false) box29682_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box29682_10_gram4_run box29682_10_gram4_left_eq box29682_10_gram4_right_eq box29682_10_gram5_checked box29682_10_gram10_checked

def box29682_10_gram0 : Tree 12 := .split 9 0xb6a5a596956373922130b7a9329795a3a470 0 6 (105075406319126) box29682_10_gram1 box29682_10_gram4
private theorem box29682_10_gram0_checked : box29682_10_gram0.checkToFrom row29682Orientation.signs (fun _ => false) box29682_10_start = true :=
  Tree.checkToFrom_split_eq box29682_10_gram0_run box29682_10_gram0_left_eq box29682_10_gram0_right_eq box29682_10_gram1_checked box29682_10_gram4_checked

def box29682_10 : CoherenceTree 12 := .box box29682_10_gram0

theorem box29682_10_checked : box29682_10.withAngles row29682Pattern row29682Orientation.signs row29682Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29682Pattern) (s := row29682Orientation.signs) (cuts := row29682Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box29682_10_gram0)
    box29682_10_start_eq box29682_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
