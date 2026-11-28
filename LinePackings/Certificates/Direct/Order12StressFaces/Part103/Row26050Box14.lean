module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26050 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26050_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26050Pattern row26050Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box26050_14_start : Option (Grid 12) := box26050_14_startRows.map Grid.ofRows
private theorem box26050_14_start_eq : (some (angleStart row26050Pattern row26050Cuts (208959985835573, 209329421742506))) = box26050_14_start := by decide +kernel

private def box26050_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_14_start.bind (run row26050Orientation.signs 10 0x32712130321054a38493a853b471327143902130))).map Grid.toRows)
private def box26050_14_gram0_run0 : Option (Grid 12) := box26050_14_gram0_run0Rows.map Grid.ofRows
private theorem box26050_14_gram0_run0_eq : (box26050_14_start.bind (run row26050Orientation.signs 10 0x32712130321054a38493a853b471327143902130)) = box26050_14_gram0_run0 := by decide +kernel

private theorem box26050_14_gram0_run : box26050_14_start.bind (run row26050Orientation.signs 10 0x32712130321054a38493a853b471327143902130) = box26050_14_gram0_run0 :=
  box26050_14_gram0_run0_eq

private def box26050_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_14_gram0_run0 0 0 3 6 (-119053892000608) false).map Grid.toRows)
private def box26050_14_gram0_left : Option (Grid 12) := box26050_14_gram0_leftRows.map Grid.ofRows
private theorem box26050_14_gram0_left_eq : splitChild? row26050Orientation.signs box26050_14_gram0_run0 0 0 3 6 (-119053892000608) false = box26050_14_gram0_left := by decide +kernel

private def box26050_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_14_gram0_run0 0 0 3 6 (-119053892000608) true).map Grid.toRows)
private def box26050_14_gram0_right : Option (Grid 12) := box26050_14_gram0_rightRows.map Grid.ofRows
private theorem box26050_14_gram0_right_eq : splitChild? row26050Orientation.signs box26050_14_gram0_run0 0 0 3 6 (-119053892000608) true = box26050_14_gram0_right := by decide +kernel

private def box26050_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_14_gram0_left.bind (run row26050Orientation.signs 6 0x763161977196619376836173))).map Grid.toRows)
private def box26050_14_gram1_run0 : Option (Grid 12) := box26050_14_gram1_run0Rows.map Grid.ofRows
private theorem box26050_14_gram1_run0_eq : (box26050_14_gram0_left.bind (run row26050Orientation.signs 6 0x763161977196619376836173)) = box26050_14_gram1_run0 := by decide +kernel

private theorem box26050_14_gram1_run : box26050_14_gram0_left.bind (run row26050Orientation.signs 6 0x763161977196619376836173) = box26050_14_gram1_run0 :=
  box26050_14_gram1_run0_eq

def box26050_14_gram1 : Tree 12 := .close 6 0x763161977196619376836173
private theorem box26050_14_gram1_checked : box26050_14_gram1.checkToFrom row26050Orientation.signs (fun _ => false) box26050_14_gram0_left = true :=
  Tree.checkToFrom_close_eq box26050_14_gram1_run (by decide +kernel)

private def box26050_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_14_gram0_right.bind (run row26050Orientation.signs 26 0xa19470939783807387212130321021303210ba53b382b0828271327121303210b9a7a97432717430213032106183327121303210))).map Grid.toRows)
private def box26050_14_gram2_run0 : Option (Grid 12) := box26050_14_gram2_run0Rows.map Grid.ofRows
private theorem box26050_14_gram2_run0_eq : (box26050_14_gram0_right.bind (run row26050Orientation.signs 26 0xa19470939783807387212130321021303210ba53b382b0828271327121303210b9a7a97432717430213032106183327121303210)) = box26050_14_gram2_run0 := by decide +kernel

private theorem box26050_14_gram2_run : box26050_14_gram0_right.bind (run row26050Orientation.signs 26 0xa19470939783807387212130321021303210ba53b382b0828271327121303210b9a7a97432717430213032106183327121303210) = box26050_14_gram2_run0 :=
  box26050_14_gram2_run0_eq

private def box26050_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_14_gram2_run0 0 0 0 6 (78746814301977) false).map Grid.toRows)
private def box26050_14_gram2_left : Option (Grid 12) := box26050_14_gram2_leftRows.map Grid.ofRows
private theorem box26050_14_gram2_left_eq : splitChild? row26050Orientation.signs box26050_14_gram2_run0 0 0 0 6 (78746814301977) false = box26050_14_gram2_left := by decide +kernel

private def box26050_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_14_gram2_run0 0 0 0 6 (78746814301977) true).map Grid.toRows)
private def box26050_14_gram2_right : Option (Grid 12) := box26050_14_gram2_rightRows.map Grid.ofRows
private theorem box26050_14_gram2_right_eq : splitChild? row26050Orientation.signs box26050_14_gram2_run0 0 0 0 6 (78746814301977) true = box26050_14_gram2_right := by decide +kernel

private def box26050_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_14_gram2_left.bind (run row26050Orientation.signs 12 0x308787968096709697869086987676818790769061809860))).map Grid.toRows)
private def box26050_14_gram3_run0 : Option (Grid 12) := box26050_14_gram3_run0Rows.map Grid.ofRows
private theorem box26050_14_gram3_run0_eq : (box26050_14_gram2_left.bind (run row26050Orientation.signs 12 0x308787968096709697869086987676818790769061809860)) = box26050_14_gram3_run0 := by decide +kernel

private theorem box26050_14_gram3_run : box26050_14_gram2_left.bind (run row26050Orientation.signs 12 0x308787968096709697869086987676818790769061809860) = box26050_14_gram3_run0 :=
  box26050_14_gram3_run0_eq

def box26050_14_gram3 : Tree 12 := .close 12 0x308787968096709697869086987676818790769061809860
private theorem box26050_14_gram3_checked : box26050_14_gram3.checkToFrom row26050Orientation.signs (fun _ => false) box26050_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box26050_14_gram3_run (by decide +kernel)

private theorem box26050_14_gram4_run : box26050_14_gram2_right.bind (run row26050Orientation.signs 0 0x0) = box26050_14_gram2_right :=
  run_from_zero row26050Orientation.signs 0 box26050_14_gram2_right

private def box26050_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_14_gram2_right 0 0 3 6 (-73916127129659) false).map Grid.toRows)
private def box26050_14_gram4_left : Option (Grid 12) := box26050_14_gram4_leftRows.map Grid.ofRows
private theorem box26050_14_gram4_left_eq : splitChild? row26050Orientation.signs box26050_14_gram2_right 0 0 3 6 (-73916127129659) false = box26050_14_gram4_left := by decide +kernel

private def box26050_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_14_gram2_right 0 0 3 6 (-73916127129659) true).map Grid.toRows)
private def box26050_14_gram4_right : Option (Grid 12) := box26050_14_gram4_rightRows.map Grid.ofRows
private theorem box26050_14_gram4_right_eq : splitChild? row26050Orientation.signs box26050_14_gram2_right 0 0 3 6 (-73916127129659) true = box26050_14_gram4_right := by decide +kernel

private def box26050_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_14_gram4_left.bind (run row26050Orientation.signs 9 0xb490b980a8b7b097b4a5b983ba53b3766173))).map Grid.toRows)
private def box26050_14_gram5_run0 : Option (Grid 12) := box26050_14_gram5_run0Rows.map Grid.ofRows
private theorem box26050_14_gram5_run0_eq : (box26050_14_gram4_left.bind (run row26050Orientation.signs 9 0xb490b980a8b7b097b4a5b983ba53b3766173)) = box26050_14_gram5_run0 := by decide +kernel

private theorem box26050_14_gram5_run : box26050_14_gram4_left.bind (run row26050Orientation.signs 9 0xb490b980a8b7b097b4a5b983ba53b3766173) = box26050_14_gram5_run0 :=
  box26050_14_gram5_run0_eq

private def box26050_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_14_gram5_run0 0 0 0 6 (103731040323611) false).map Grid.toRows)
private def box26050_14_gram5_left : Option (Grid 12) := box26050_14_gram5_leftRows.map Grid.ofRows
private theorem box26050_14_gram5_left_eq : splitChild? row26050Orientation.signs box26050_14_gram5_run0 0 0 0 6 (103731040323611) false = box26050_14_gram5_left := by decide +kernel

private def box26050_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_14_gram5_run0 0 0 0 6 (103731040323611) true).map Grid.toRows)
private def box26050_14_gram5_right : Option (Grid 12) := box26050_14_gram5_rightRows.map Grid.ofRows
private theorem box26050_14_gram5_right_eq : splitChild? row26050Orientation.signs box26050_14_gram5_run0 0 0 0 6 (103731040323611) true = box26050_14_gram5_right := by decide +kernel

private theorem box26050_14_gram6_run : box26050_14_gram5_left.bind (run row26050Orientation.signs 0 0x0) = box26050_14_gram5_left :=
  run_from_zero row26050Orientation.signs 0 box26050_14_gram5_left

private def box26050_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_14_gram5_left 0 0 3 6 (-96485009565134) false).map Grid.toRows)
private def box26050_14_gram6_left : Option (Grid 12) := box26050_14_gram6_leftRows.map Grid.ofRows
private theorem box26050_14_gram6_left_eq : splitChild? row26050Orientation.signs box26050_14_gram5_left 0 0 3 6 (-96485009565134) false = box26050_14_gram6_left := by decide +kernel

private def box26050_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_14_gram5_left 0 0 3 6 (-96485009565134) true).map Grid.toRows)
private def box26050_14_gram6_right : Option (Grid 12) := box26050_14_gram6_rightRows.map Grid.ofRows
private theorem box26050_14_gram6_right_eq : splitChild? row26050Orientation.signs box26050_14_gram5_left 0 0 3 6 (-96485009565134) true = box26050_14_gram6_right := by decide +kernel

private def box26050_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_14_gram6_left.bind (run row26050Orientation.signs 18 0x91a4a983a172a281a871a821218082609186a19481936193a98361738073986387639163))).map Grid.toRows)
private def box26050_14_gram7_run0 : Option (Grid 12) := box26050_14_gram7_run0Rows.map Grid.ofRows
private theorem box26050_14_gram7_run0_eq : (box26050_14_gram6_left.bind (run row26050Orientation.signs 18 0x91a4a983a172a281a871a821218082609186a19481936193a98361738073986387639163)) = box26050_14_gram7_run0 := by decide +kernel

private theorem box26050_14_gram7_run : box26050_14_gram6_left.bind (run row26050Orientation.signs 18 0x91a4a983a172a281a871a821218082609186a19481936193a98361738073986387639163) = box26050_14_gram7_run0 :=
  box26050_14_gram7_run0_eq

def box26050_14_gram7 : Tree 12 := .close 18 0x91a4a983a172a281a871a821218082609186a19481936193a98361738073986387639163
private theorem box26050_14_gram7_checked : box26050_14_gram7.checkToFrom row26050Orientation.signs (fun _ => false) box26050_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box26050_14_gram7_run (by decide +kernel)

private def box26050_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_14_gram6_right.bind (run row26050Orientation.signs 32 0x431040b8b097b4a5b082ba3254a1a28184904390b98043803210b9a7b097b3879086a1947093a983978391634081327184906180218098608260a8b7807398638763))).map Grid.toRows)
private def box26050_14_gram8_run0 : Option (Grid 12) := box26050_14_gram8_run0Rows.map Grid.ofRows
private theorem box26050_14_gram8_run0_eq : (box26050_14_gram6_right.bind (run row26050Orientation.signs 32 0x431040b8b097b4a5b082ba3254a1a28184904390b98043803210b9a7b097b3879086a1947093a983978391634081327184906180218098608260a8b7807398638763)) = box26050_14_gram8_run0 := by decide +kernel

private def box26050_14_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_14_gram8_run0.bind (run row26050Orientation.signs 1 0x4310))).map Grid.toRows)
private def box26050_14_gram8_run32 : Option (Grid 12) := box26050_14_gram8_run32Rows.map Grid.ofRows
private theorem box26050_14_gram8_run32_eq : (box26050_14_gram8_run0.bind (run row26050Orientation.signs 1 0x4310)) = box26050_14_gram8_run32 := by decide +kernel

private theorem box26050_14_gram8_run : box26050_14_gram6_right.bind (run row26050Orientation.signs 33 0x431040b8b097b4a5b082ba3254a1a28184904390b98043803210b9a7b097b3879086a1947093a983978391634081327184906180218098608260a8b7807398638763) = box26050_14_gram8_run32 :=
  run_from_eq row26050Orientation.signs 32 1 0x431040b8b097b4a5b082ba3254a1a28184904390b98043803210b9a7b097b3879086a1947093a983978391634081327184906180218098608260a8b7807398638763 box26050_14_gram8_run0_eq (box26050_14_gram8_run32_eq)

def box26050_14_gram8 : Tree 12 := .close 33 0x431040b8b097b4a5b082ba3254a1a28184904390b98043803210b9a7b097b3879086a1947093a983978391634081327184906180218098608260a8b7807398638763
private theorem box26050_14_gram8_checked : box26050_14_gram8.checkToFrom row26050Orientation.signs (fun _ => false) box26050_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box26050_14_gram8_run (by decide +kernel)

def box26050_14_gram6 : Tree 12 := .split 0 0x0 3 6 (-96485009565134) box26050_14_gram7 box26050_14_gram8
private theorem box26050_14_gram6_checked : box26050_14_gram6.checkToFrom row26050Orientation.signs (fun _ => false) box26050_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box26050_14_gram6_run box26050_14_gram6_left_eq box26050_14_gram6_right_eq box26050_14_gram7_checked box26050_14_gram8_checked

private def box26050_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_14_gram5_right.bind (run row26050Orientation.signs 32 0xb09595a450a4b084a08495a3a9834081a871872184b08490b980b48021808260b940a940a8409840b097b4a5a184a084ba53a853b0826082a07254a1a2814081854184b0b940a8b7b097b376b4a5a194a98354a18721a890b980b68021808260b940b097a194a084a9839173a07284b0a890b980a8b7a297a0849783b0826082a072872184b0928021808260b940a8b7a297b097a9749783b0826082a081872184907490b9809280218082609830b097a0737063b08260828062706282616120))).map Grid.toRows)
private def box26050_14_gram9_run0 : Option (Grid 12) := box26050_14_gram9_run0Rows.map Grid.ofRows
private theorem box26050_14_gram9_run0_eq : (box26050_14_gram5_right.bind (run row26050Orientation.signs 32 0xb09595a450a4b084a08495a3a9834081a871872184b08490b980b48021808260b940a940a8409840b097b4a5a184a084ba53a853b0826082a07254a1a2814081854184b0b940a8b7b097b376b4a5a194a98354a18721a890b980b68021808260b940b097a194a084a9839173a07284b0a890b980a8b7a297a0849783b0826082a072872184b0928021808260b940a8b7a297b097a9749783b0826082a081872184907490b9809280218082609830b097a0737063b08260828062706282616120)) = box26050_14_gram9_run0 := by decide +kernel

private def box26050_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_14_gram9_run0.bind (run row26050Orientation.signs 32 0xb09595a450a4b084a08495a3a9834081a871872184b08490b980b48021808260b940a940a8409840b097b4a5a184a084ba53a853b0826082a07254a1a2814081854184b0b940a8b7b097b376b4a5a194a98354a18721a890b980b68021808260b940b097a194a084a9839173a07284b0a890b980a8b7a297a0849783b0826082))).map Grid.toRows)
private def box26050_14_gram9_run32 : Option (Grid 12) := box26050_14_gram9_run32Rows.map Grid.ofRows
private theorem box26050_14_gram9_run32_eq : (box26050_14_gram9_run0.bind (run row26050Orientation.signs 32 0xb09595a450a4b084a08495a3a9834081a871872184b08490b980b48021808260b940a940a8409840b097b4a5a184a084ba53a853b0826082a07254a1a2814081854184b0b940a8b7b097b376b4a5a194a98354a18721a890b980b68021808260b940b097a194a084a9839173a07284b0a890b980a8b7a297a0849783b0826082)) = box26050_14_gram9_run32 := by decide +kernel

private def box26050_14_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_14_gram9_run32.bind (run row26050Orientation.signs 32 0xb09595a450a4b084a08495a3a9834081a871872184b08490b980b48021808260b940a940a8409840b097b4a5a184a084ba53a853b0826082a07254a1a2814081))).map Grid.toRows)
private def box26050_14_gram9_run64 : Option (Grid 12) := box26050_14_gram9_run64Rows.map Grid.ofRows
private theorem box26050_14_gram9_run64_eq : (box26050_14_gram9_run32.bind (run row26050Orientation.signs 32 0xb09595a450a4b084a08495a3a9834081a871872184b08490b980b48021808260b940a940a8409840b097b4a5a184a084ba53a853b0826082a07254a1a2814081)) = box26050_14_gram9_run64 := by decide +kernel

private theorem box26050_14_gram9_run : box26050_14_gram5_right.bind (run row26050Orientation.signs 96 0xb09595a450a4b084a08495a3a9834081a871872184b08490b980b48021808260b940a940a8409840b097b4a5a184a084ba53a853b0826082a07254a1a2814081854184b0b940a8b7b097b376b4a5a194a98354a18721a890b980b68021808260b940b097a194a084a9839173a07284b0a890b980a8b7a297a0849783b0826082a072872184b0928021808260b940a8b7a297b097a9749783b0826082a081872184907490b9809280218082609830b097a0737063b08260828062706282616120) = box26050_14_gram9_run64 :=
  run_from_eq row26050Orientation.signs 32 64 0xb09595a450a4b084a08495a3a9834081a871872184b08490b980b48021808260b940a940a8409840b097b4a5a184a084ba53a853b0826082a07254a1a2814081854184b0b940a8b7b097b376b4a5a194a98354a18721a890b980b68021808260b940b097a194a084a9839173a07284b0a890b980a8b7a297a0849783b0826082a072872184b0928021808260b940a8b7a297b097a9749783b0826082a081872184907490b9809280218082609830b097a0737063b08260828062706282616120 box26050_14_gram9_run0_eq (run_from_eq row26050Orientation.signs 32 32 0xb09595a450a4b084a08495a3a9834081a871872184b08490b980b48021808260b940a940a8409840b097b4a5a184a084ba53a853b0826082a07254a1a2814081854184b0b940a8b7b097b376b4a5a194a98354a18721a890b980b68021808260b940b097a194a084a9839173a07284b0a890b980a8b7a297a0849783b0826082 box26050_14_gram9_run32_eq (box26050_14_gram9_run64_eq))

def box26050_14_gram9 : Tree 12 := .close 96 0xb09595a450a4b084a08495a3a9834081a871872184b08490b980b48021808260b940a940a8409840b097b4a5a184a084ba53a853b0826082a07254a1a2814081854184b0b940a8b7b097b376b4a5a194a98354a18721a890b980b68021808260b940b097a194a084a9839173a07284b0a890b980a8b7a297a0849783b0826082a072872184b0928021808260b940a8b7a297b097a9749783b0826082a081872184907490b9809280218082609830b097a0737063b08260828062706282616120
private theorem box26050_14_gram9_checked : box26050_14_gram9.checkToFrom row26050Orientation.signs (fun _ => false) box26050_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box26050_14_gram9_run (by decide +kernel)

def box26050_14_gram5 : Tree 12 := .split 9 0xb490b980a8b7b097b4a5b983ba53b3766173 0 6 (103731040323611) box26050_14_gram6 box26050_14_gram9
private theorem box26050_14_gram5_checked : box26050_14_gram5.checkToFrom row26050Orientation.signs (fun _ => false) box26050_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box26050_14_gram5_run box26050_14_gram5_left_eq box26050_14_gram5_right_eq box26050_14_gram6_checked box26050_14_gram9_checked

private def box26050_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_14_gram4_right.bind (run row26050Orientation.signs 32 0x106361a260a2a081a871a671a271a6317621a280218063986098a69782969276a184a0849083817361738073986387637163a07276218490928021806398a8b7a297829692769783768381736173807398638763408184909280639861839863))).map Grid.toRows)
private def box26050_14_gram10_run0 : Option (Grid 12) := box26050_14_gram10_run0Rows.map Grid.ofRows
private theorem box26050_14_gram10_run0_eq : (box26050_14_gram4_right.bind (run row26050Orientation.signs 32 0x106361a260a2a081a871a671a271a6317621a280218063986098a69782969276a184a0849083817361738073986387637163a07276218490928021806398a8b7a297829692769783768381736173807398638763408184909280639861839863)) = box26050_14_gram10_run0 := by decide +kernel

private def box26050_14_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_14_gram10_run0.bind (run row26050Orientation.signs 16 0x106361a260a2a081a871a671a271a6317621a280218063986098a69782969276))).map Grid.toRows)
private def box26050_14_gram10_run32 : Option (Grid 12) := box26050_14_gram10_run32Rows.map Grid.ofRows
private theorem box26050_14_gram10_run32_eq : (box26050_14_gram10_run0.bind (run row26050Orientation.signs 16 0x106361a260a2a081a871a671a271a6317621a280218063986098a69782969276)) = box26050_14_gram10_run32 := by decide +kernel

private theorem box26050_14_gram10_run : box26050_14_gram4_right.bind (run row26050Orientation.signs 48 0x106361a260a2a081a871a671a271a6317621a280218063986098a69782969276a184a0849083817361738073986387637163a07276218490928021806398a8b7a297829692769783768381736173807398638763408184909280639861839863) = box26050_14_gram10_run32 :=
  run_from_eq row26050Orientation.signs 32 16 0x106361a260a2a081a871a671a271a6317621a280218063986098a69782969276a184a0849083817361738073986387637163a07276218490928021806398a8b7a297829692769783768381736173807398638763408184909280639861839863 box26050_14_gram10_run0_eq (box26050_14_gram10_run32_eq)

def box26050_14_gram10 : Tree 12 := .close 48 0x106361a260a2a081a871a671a271a6317621a280218063986098a69782969276a184a0849083817361738073986387637163a07276218490928021806398a8b7a297829692769783768381736173807398638763408184909280639861839863
private theorem box26050_14_gram10_checked : box26050_14_gram10.checkToFrom row26050Orientation.signs (fun _ => false) box26050_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box26050_14_gram10_run (by decide +kernel)

def box26050_14_gram4 : Tree 12 := .split 0 0x0 3 6 (-73916127129659) box26050_14_gram5 box26050_14_gram10
private theorem box26050_14_gram4_checked : box26050_14_gram4.checkToFrom row26050Orientation.signs (fun _ => false) box26050_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box26050_14_gram4_run box26050_14_gram4_left_eq box26050_14_gram4_right_eq box26050_14_gram5_checked box26050_14_gram10_checked

def box26050_14_gram2 : Tree 12 := .split 26 0xa19470939783807387212130321021303210ba53b382b0828271327121303210b9a7a97432717430213032106183327121303210 0 6 (78746814301977) box26050_14_gram3 box26050_14_gram4
private theorem box26050_14_gram2_checked : box26050_14_gram2.checkToFrom row26050Orientation.signs (fun _ => false) box26050_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box26050_14_gram2_run box26050_14_gram2_left_eq box26050_14_gram2_right_eq box26050_14_gram3_checked box26050_14_gram4_checked

def box26050_14_gram0 : Tree 12 := .split 10 0x32712130321054a38493a853b471327143902130 3 6 (-119053892000608) box26050_14_gram1 box26050_14_gram2
private theorem box26050_14_gram0_checked : box26050_14_gram0.checkToFrom row26050Orientation.signs (fun _ => false) box26050_14_start = true :=
  Tree.checkToFrom_split_eq box26050_14_gram0_run box26050_14_gram0_left_eq box26050_14_gram0_right_eq box26050_14_gram1_checked box26050_14_gram2_checked

def box26050_14 : CoherenceTree 12 := .box box26050_14_gram0

theorem box26050_14_checked : box26050_14.withAngles row26050Pattern row26050Orientation.signs row26050Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26050Pattern) (s := row26050Orientation.signs) (cuts := row26050Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box26050_14_gram0)
    box26050_14_start_eq box26050_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
