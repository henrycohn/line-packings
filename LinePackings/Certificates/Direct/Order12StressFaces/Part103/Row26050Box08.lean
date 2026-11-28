module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26050 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26050_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26050Pattern row26050Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box26050_8_start : Option (Grid 12) := box26050_8_startRows.map Grid.ofRows
private theorem box26050_8_start_eq : (some (angleStart row26050Pattern row26050Cuts (206743370393976, 207112806300908))) = box26050_8_start := by decide +kernel

private def box26050_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_8_start.bind (run row26050Orientation.signs 4 0x8493a853b4714390))).map Grid.toRows)
private def box26050_8_gram0_run0 : Option (Grid 12) := box26050_8_gram0_run0Rows.map Grid.ofRows
private theorem box26050_8_gram0_run0_eq : (box26050_8_start.bind (run row26050Orientation.signs 4 0x8493a853b4714390)) = box26050_8_gram0_run0 := by decide +kernel

private theorem box26050_8_gram0_run : box26050_8_start.bind (run row26050Orientation.signs 4 0x8493a853b4714390) = box26050_8_gram0_run0 :=
  box26050_8_gram0_run0_eq

private def box26050_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_8_gram0_run0 0 0 3 6 (-114671920349500) false).map Grid.toRows)
private def box26050_8_gram0_left : Option (Grid 12) := box26050_8_gram0_leftRows.map Grid.ofRows
private theorem box26050_8_gram0_left_eq : splitChild? row26050Orientation.signs box26050_8_gram0_run0 0 0 3 6 (-114671920349500) false = box26050_8_gram0_left := by decide +kernel

private def box26050_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_8_gram0_run0 0 0 3 6 (-114671920349500) true).map Grid.toRows)
private def box26050_8_gram0_right : Option (Grid 12) := box26050_8_gram0_rightRows.map Grid.ofRows
private theorem box26050_8_gram0_right_eq : splitChild? row26050Orientation.signs box26050_8_gram0_run0 0 0 3 6 (-114671920349500) true = box26050_8_gram0_right := by decide +kernel

private def box26050_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_8_gram0_left.bind (run row26050Orientation.signs 9 0x918681936193986363716197619376836173))).map Grid.toRows)
private def box26050_8_gram1_run0 : Option (Grid 12) := box26050_8_gram1_run0Rows.map Grid.ofRows
private theorem box26050_8_gram1_run0_eq : (box26050_8_gram0_left.bind (run row26050Orientation.signs 9 0x918681936193986363716197619376836173)) = box26050_8_gram1_run0 := by decide +kernel

private theorem box26050_8_gram1_run : box26050_8_gram0_left.bind (run row26050Orientation.signs 9 0x918681936193986363716197619376836173) = box26050_8_gram1_run0 :=
  box26050_8_gram1_run0_eq

def box26050_8_gram1 : Tree 12 := .close 9 0x918681936193986363716197619376836173
private theorem box26050_8_gram1_checked : box26050_8_gram1.checkToFrom row26050Orientation.signs (fun _ => false) box26050_8_gram0_left = true :=
  Tree.checkToFrom_close_eq box26050_8_gram1_run (by decide +kernel)

private def box26050_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_8_gram0_right.bind (run row26050Orientation.signs 27 0xa8b79173ba3232109783a2738073b372872121303210327121303210b9a78271327121303210a9743271743021303210327121303210))).map Grid.toRows)
private def box26050_8_gram2_run0 : Option (Grid 12) := box26050_8_gram2_run0Rows.map Grid.ofRows
private theorem box26050_8_gram2_run0_eq : (box26050_8_gram0_right.bind (run row26050Orientation.signs 27 0xa8b79173ba3232109783a2738073b372872121303210327121303210b9a78271327121303210a9743271743021303210327121303210)) = box26050_8_gram2_run0 := by decide +kernel

private theorem box26050_8_gram2_run : box26050_8_gram0_right.bind (run row26050Orientation.signs 27 0xa8b79173ba3232109783a2738073b372872121303210327121303210b9a78271327121303210a9743271743021303210327121303210) = box26050_8_gram2_run0 :=
  box26050_8_gram2_run0_eq

private def box26050_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_8_gram2_run0 0 0 0 6 (76956330710070) false).map Grid.toRows)
private def box26050_8_gram2_left : Option (Grid 12) := box26050_8_gram2_leftRows.map Grid.ofRows
private theorem box26050_8_gram2_left_eq : splitChild? row26050Orientation.signs box26050_8_gram2_run0 0 0 0 6 (76956330710070) false = box26050_8_gram2_left := by decide +kernel

private def box26050_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_8_gram2_run0 0 0 0 6 (76956330710070) true).map Grid.toRows)
private def box26050_8_gram2_right : Option (Grid 12) := box26050_8_gram2_rightRows.map Grid.ofRows
private theorem box26050_8_gram2_right_eq : splitChild? row26050Orientation.signs box26050_8_gram2_run0 0 0 0 6 (76956330710070) true = box26050_8_gram2_right := by decide +kernel

private def box26050_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_8_gram2_left.bind (run row26050Orientation.signs 4 0x9762928176909860))).map Grid.toRows)
private def box26050_8_gram3_run0 : Option (Grid 12) := box26050_8_gram3_run0Rows.map Grid.ofRows
private theorem box26050_8_gram3_run0_eq : (box26050_8_gram2_left.bind (run row26050Orientation.signs 4 0x9762928176909860)) = box26050_8_gram3_run0 := by decide +kernel

private theorem box26050_8_gram3_run : box26050_8_gram2_left.bind (run row26050Orientation.signs 4 0x9762928176909860) = box26050_8_gram3_run0 :=
  box26050_8_gram3_run0_eq

def box26050_8_gram3 : Tree 12 := .close 4 0x9762928176909860
private theorem box26050_8_gram3_checked : box26050_8_gram3.checkToFrom row26050Orientation.signs (fun _ => false) box26050_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box26050_8_gram3_run (by decide +kernel)

private theorem box26050_8_gram4_run : box26050_8_gram2_right.bind (run row26050Orientation.signs 0 0x0) = box26050_8_gram2_right :=
  run_from_zero row26050Orientation.signs 0 box26050_8_gram2_right

private def box26050_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_8_gram2_right 0 0 3 6 (-68451477373796) false).map Grid.toRows)
private def box26050_8_gram4_left : Option (Grid 12) := box26050_8_gram4_leftRows.map Grid.ofRows
private theorem box26050_8_gram4_left_eq : splitChild? row26050Orientation.signs box26050_8_gram2_right 0 0 3 6 (-68451477373796) false = box26050_8_gram4_left := by decide +kernel

private def box26050_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_8_gram2_right 0 0 3 6 (-68451477373796) true).map Grid.toRows)
private def box26050_8_gram4_right : Option (Grid 12) := box26050_8_gram4_rightRows.map Grid.ofRows
private theorem box26050_8_gram4_right_eq : splitChild? row26050Orientation.signs box26050_8_gram2_right 0 0 3 6 (-68451477373796) true = box26050_8_gram4_right := by decide +kernel

private def box26050_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_8_gram4_left.bind (run row26050Orientation.signs 1 0x6173))).map Grid.toRows)
private def box26050_8_gram5_run0 : Option (Grid 12) := box26050_8_gram5_run0Rows.map Grid.ofRows
private theorem box26050_8_gram5_run0_eq : (box26050_8_gram4_left.bind (run row26050Orientation.signs 1 0x6173)) = box26050_8_gram5_run0 := by decide +kernel

private theorem box26050_8_gram5_run : box26050_8_gram4_left.bind (run row26050Orientation.signs 1 0x6173) = box26050_8_gram5_run0 :=
  box26050_8_gram5_run0_eq

private def box26050_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_8_gram5_run0 0 0 0 6 (104059239641164) false).map Grid.toRows)
private def box26050_8_gram5_left : Option (Grid 12) := box26050_8_gram5_leftRows.map Grid.ofRows
private theorem box26050_8_gram5_left_eq : splitChild? row26050Orientation.signs box26050_8_gram5_run0 0 0 0 6 (104059239641164) false = box26050_8_gram5_left := by decide +kernel

private def box26050_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_8_gram5_run0 0 0 0 6 (104059239641164) true).map Grid.toRows)
private def box26050_8_gram5_right : Option (Grid 12) := box26050_8_gram5_rightRows.map Grid.ofRows
private theorem box26050_8_gram5_right_eq : splitChild? row26050Orientation.signs box26050_8_gram5_run0 0 0 0 6 (104059239641164) true = box26050_8_gram5_right := by decide +kernel

private def box26050_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_8_gram5_left.bind (run row26050Orientation.signs 32 0x97a4a983748184b0a89084909860a8b7b097b4a5a974709397838073a072ba3254a1a281a0818721b4907490b980b9a7b097a1948193a0937093b983a9839783b08298608260))).map Grid.toRows)
private def box26050_8_gram6_run0 : Option (Grid 12) := box26050_8_gram6_run0Rows.map Grid.ofRows
private theorem box26050_8_gram6_run0_eq : (box26050_8_gram5_left.bind (run row26050Orientation.signs 32 0x97a4a983748184b0a89084909860a8b7b097b4a5a974709397838073a072ba3254a1a281a0818721b4907490b980b9a7b097a1948193a0937093b983a9839783b08298608260)) = box26050_8_gram6_run0 := by decide +kernel

private def box26050_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_8_gram6_run0.bind (run row26050Orientation.signs 3 0x97a4a9837481))).map Grid.toRows)
private def box26050_8_gram6_run32 : Option (Grid 12) := box26050_8_gram6_run32Rows.map Grid.ofRows
private theorem box26050_8_gram6_run32_eq : (box26050_8_gram6_run0.bind (run row26050Orientation.signs 3 0x97a4a9837481)) = box26050_8_gram6_run32 := by decide +kernel

private theorem box26050_8_gram6_run : box26050_8_gram5_left.bind (run row26050Orientation.signs 35 0x97a4a983748184b0a89084909860a8b7b097b4a5a974709397838073a072ba3254a1a281a0818721b4907490b980b9a7b097a1948193a0937093b983a9839783b08298608260) = box26050_8_gram6_run32 :=
  run_from_eq row26050Orientation.signs 32 3 0x97a4a983748184b0a89084909860a8b7b097b4a5a974709397838073a072ba3254a1a281a0818721b4907490b980b9a7b097a1948193a0937093b983a9839783b08298608260 box26050_8_gram6_run0_eq (box26050_8_gram6_run32_eq)

def box26050_8_gram6 : Tree 12 := .close 35 0x97a4a983748184b0a89084909860a8b7b097b4a5a974709397838073a072ba3254a1a281a0818721b4907490b980b9a7b097a1948193a0937093b983a9839783b08298608260
private theorem box26050_8_gram6_checked : box26050_8_gram6.checkToFrom row26050Orientation.signs (fun _ => false) box26050_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box26050_8_gram6_run (by decide +kernel)

private def box26050_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_8_gram5_right.bind (run row26050Orientation.signs 32 0xb09754a3a0724081b45184b04390b980b940a8b7b097b185ba3285b1408184b0b9403210b097b387b45187218490b18554a370939783b490b980928021808260b9a7b0979276b182b082608285b1b4713271872176217490b98021808260b185a9747093b9839783a273b182b0826082b37232718721826032106082749021808260983060828062706282616120))).map Grid.toRows)
private def box26050_8_gram7_run0 : Option (Grid 12) := box26050_8_gram7_run0Rows.map Grid.ofRows
private theorem box26050_8_gram7_run0_eq : (box26050_8_gram5_right.bind (run row26050Orientation.signs 32 0xb09754a3a0724081b45184b04390b980b940a8b7b097b185ba3285b1408184b0b9403210b097b387b45187218490b18554a370939783b490b980928021808260b9a7b0979276b182b082608285b1b4713271872176217490b98021808260b185a9747093b9839783a273b182b0826082b37232718721826032106082749021808260983060828062706282616120)) = box26050_8_gram7_run0 := by decide +kernel

private def box26050_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_8_gram7_run0.bind (run row26050Orientation.signs 32 0xb09754a3a0724081b45184b04390b980b940a8b7b097b185ba3285b1408184b0b9403210b097b387b45187218490b18554a370939783b490b980928021808260b9a7b0979276b182b082608285b1))).map Grid.toRows)
private def box26050_8_gram7_run32 : Option (Grid 12) := box26050_8_gram7_run32Rows.map Grid.ofRows
private theorem box26050_8_gram7_run32_eq : (box26050_8_gram7_run0.bind (run row26050Orientation.signs 32 0xb09754a3a0724081b45184b04390b980b940a8b7b097b185ba3285b1408184b0b9403210b097b387b45187218490b18554a370939783b490b980928021808260b9a7b0979276b182b082608285b1)) = box26050_8_gram7_run32 := by decide +kernel

private def box26050_8_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_8_gram7_run32.bind (run row26050Orientation.signs 7 0xb09754a3a0724081b45184b04390))).map Grid.toRows)
private def box26050_8_gram7_run64 : Option (Grid 12) := box26050_8_gram7_run64Rows.map Grid.ofRows
private theorem box26050_8_gram7_run64_eq : (box26050_8_gram7_run32.bind (run row26050Orientation.signs 7 0xb09754a3a0724081b45184b04390)) = box26050_8_gram7_run64 := by decide +kernel

private theorem box26050_8_gram7_run : box26050_8_gram5_right.bind (run row26050Orientation.signs 71 0xb09754a3a0724081b45184b04390b980b940a8b7b097b185ba3285b1408184b0b9403210b097b387b45187218490b18554a370939783b490b980928021808260b9a7b0979276b182b082608285b1b4713271872176217490b98021808260b185a9747093b9839783a273b182b0826082b37232718721826032106082749021808260983060828062706282616120) = box26050_8_gram7_run64 :=
  run_from_eq row26050Orientation.signs 32 39 0xb09754a3a0724081b45184b04390b980b940a8b7b097b185ba3285b1408184b0b9403210b097b387b45187218490b18554a370939783b490b980928021808260b9a7b0979276b182b082608285b1b4713271872176217490b98021808260b185a9747093b9839783a273b182b0826082b37232718721826032106082749021808260983060828062706282616120 box26050_8_gram7_run0_eq (run_from_eq row26050Orientation.signs 32 7 0xb09754a3a0724081b45184b04390b980b940a8b7b097b185ba3285b1408184b0b9403210b097b387b45187218490b18554a370939783b490b980928021808260b9a7b0979276b182b082608285b1 box26050_8_gram7_run32_eq (box26050_8_gram7_run64_eq))

private def box26050_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_8_gram7_run64 0 0 3 6 (-91561698861648) false).map Grid.toRows)
private def box26050_8_gram7_left : Option (Grid 12) := box26050_8_gram7_leftRows.map Grid.ofRows
private theorem box26050_8_gram7_left_eq : splitChild? row26050Orientation.signs box26050_8_gram7_run64 0 0 3 6 (-91561698861648) false = box26050_8_gram7_left := by decide +kernel

private def box26050_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_8_gram7_run64 0 0 3 6 (-91561698861648) true).map Grid.toRows)
private def box26050_8_gram7_right : Option (Grid 12) := box26050_8_gram7_rightRows.map Grid.ofRows
private theorem box26050_8_gram7_right_eq : splitChild? row26050Orientation.signs box26050_8_gram7_run64 0 0 3 6 (-91561698861648) true = box26050_8_gram7_right := by decide +kernel

private def box26050_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_8_gram7_left.bind (run row26050Orientation.signs 30 0xa8718761a84184a0a8908490a1807130a8b7a097a194a084a97481936193a983978390836173a0739863876391637063ba32408184b0749032607430))).map Grid.toRows)
private def box26050_8_gram8_run0 : Option (Grid 12) := box26050_8_gram8_run0Rows.map Grid.ofRows
private theorem box26050_8_gram8_run0_eq : (box26050_8_gram7_left.bind (run row26050Orientation.signs 30 0xa8718761a84184a0a8908490a1807130a8b7a097a194a084a97481936193a983978390836173a0739863876391637063ba32408184b0749032607430)) = box26050_8_gram8_run0 := by decide +kernel

private theorem box26050_8_gram8_run : box26050_8_gram7_left.bind (run row26050Orientation.signs 30 0xa8718761a84184a0a8908490a1807130a8b7a097a194a084a97481936193a983978390836173a0739863876391637063ba32408184b0749032607430) = box26050_8_gram8_run0 :=
  box26050_8_gram8_run0_eq

def box26050_8_gram8 : Tree 12 := .close 30 0xa8718761a84184a0a8908490a1807130a8b7a097a194a084a97481936193a983978390836173a0739863876391637063ba32408184b0749032607430
private theorem box26050_8_gram8_checked : box26050_8_gram8.checkToFrom row26050Orientation.signs (fun _ => false) box26050_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box26050_8_gram8_run (by decide +kernel)

private def box26050_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_8_gram7_right.bind (run row26050Orientation.signs 32 0x21a7a194a983a281a8902180a9b7a8b78296a974a072ba32a2813271749092802180b9407430a8b7b097b3878296b376a194709397839863876391634081b45184b04390b980b680b940))).map Grid.toRows)
private def box26050_8_gram9_run0 : Option (Grid 12) := box26050_8_gram9_run0Rows.map Grid.ofRows
private theorem box26050_8_gram9_run0_eq : (box26050_8_gram7_right.bind (run row26050Orientation.signs 32 0x21a7a194a983a281a8902180a9b7a8b78296a974a072ba32a2813271749092802180b9407430a8b7b097b3878296b376a194709397839863876391634081b45184b04390b980b680b940)) = box26050_8_gram9_run0 := by decide +kernel

private def box26050_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_8_gram9_run0.bind (run row26050Orientation.signs 5 0x21a7a194a983a281a890))).map Grid.toRows)
private def box26050_8_gram9_run32 : Option (Grid 12) := box26050_8_gram9_run32Rows.map Grid.ofRows
private theorem box26050_8_gram9_run32_eq : (box26050_8_gram9_run0.bind (run row26050Orientation.signs 5 0x21a7a194a983a281a890)) = box26050_8_gram9_run32 := by decide +kernel

private theorem box26050_8_gram9_run : box26050_8_gram7_right.bind (run row26050Orientation.signs 37 0x21a7a194a983a281a8902180a9b7a8b78296a974a072ba32a2813271749092802180b9407430a8b7b097b3878296b376a194709397839863876391634081b45184b04390b980b680b940) = box26050_8_gram9_run32 :=
  run_from_eq row26050Orientation.signs 32 5 0x21a7a194a983a281a8902180a9b7a8b78296a974a072ba32a2813271749092802180b9407430a8b7b097b3878296b376a194709397839863876391634081b45184b04390b980b680b940 box26050_8_gram9_run0_eq (box26050_8_gram9_run32_eq)

def box26050_8_gram9 : Tree 12 := .close 37 0x21a7a194a983a281a8902180a9b7a8b78296a974a072ba32a2813271749092802180b9407430a8b7b097b3878296b376a194709397839863876391634081b45184b04390b980b680b940
private theorem box26050_8_gram9_checked : box26050_8_gram9.checkToFrom row26050Orientation.signs (fun _ => false) box26050_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box26050_8_gram9_run (by decide +kernel)

def box26050_8_gram7 : Tree 12 := .split 71 0xb09754a3a0724081b45184b04390b980b940a8b7b097b185ba3285b1408184b0b9403210b097b387b45187218490b18554a370939783b490b980928021808260b9a7b0979276b182b082608285b1b4713271872176217490b98021808260b185a9747093b9839783a273b182b0826082b37232718721826032106082749021808260983060828062706282616120 3 6 (-91561698861648) box26050_8_gram8 box26050_8_gram9
private theorem box26050_8_gram7_checked : box26050_8_gram7.checkToFrom row26050Orientation.signs (fun _ => false) box26050_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box26050_8_gram7_run box26050_8_gram7_left_eq box26050_8_gram7_right_eq box26050_8_gram8_checked box26050_8_gram9_checked

def box26050_8_gram5 : Tree 12 := .split 1 0x6173 0 6 (104059239641164) box26050_8_gram6 box26050_8_gram7
private theorem box26050_8_gram5_checked : box26050_8_gram5.checkToFrom row26050Orientation.signs (fun _ => false) box26050_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box26050_8_gram5_run box26050_8_gram5_left_eq box26050_8_gram5_right_eq box26050_8_gram6_checked box26050_8_gram7_checked

private def box26050_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_8_gram4_right.bind (run row26050Orientation.signs 27 0x40b8b4a7b0977093978380738763b082ba3274818490b98074306398b38782969276807398638763b082408184909280639876839863))).map Grid.toRows)
private def box26050_8_gram10_run0 : Option (Grid 12) := box26050_8_gram10_run0Rows.map Grid.ofRows
private theorem box26050_8_gram10_run0_eq : (box26050_8_gram4_right.bind (run row26050Orientation.signs 27 0x40b8b4a7b0977093978380738763b082ba3274818490b98074306398b38782969276807398638763b082408184909280639876839863)) = box26050_8_gram10_run0 := by decide +kernel

private theorem box26050_8_gram10_run : box26050_8_gram4_right.bind (run row26050Orientation.signs 27 0x40b8b4a7b0977093978380738763b082ba3274818490b98074306398b38782969276807398638763b082408184909280639876839863) = box26050_8_gram10_run0 :=
  box26050_8_gram10_run0_eq

def box26050_8_gram10 : Tree 12 := .close 27 0x40b8b4a7b0977093978380738763b082ba3274818490b98074306398b38782969276807398638763b082408184909280639876839863
private theorem box26050_8_gram10_checked : box26050_8_gram10.checkToFrom row26050Orientation.signs (fun _ => false) box26050_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box26050_8_gram10_run (by decide +kernel)

def box26050_8_gram4 : Tree 12 := .split 0 0x0 3 6 (-68451477373796) box26050_8_gram5 box26050_8_gram10
private theorem box26050_8_gram4_checked : box26050_8_gram4.checkToFrom row26050Orientation.signs (fun _ => false) box26050_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box26050_8_gram4_run box26050_8_gram4_left_eq box26050_8_gram4_right_eq box26050_8_gram5_checked box26050_8_gram10_checked

def box26050_8_gram2 : Tree 12 := .split 27 0xa8b79173ba3232109783a2738073b372872121303210327121303210b9a78271327121303210a9743271743021303210327121303210 0 6 (76956330710070) box26050_8_gram3 box26050_8_gram4
private theorem box26050_8_gram2_checked : box26050_8_gram2.checkToFrom row26050Orientation.signs (fun _ => false) box26050_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box26050_8_gram2_run box26050_8_gram2_left_eq box26050_8_gram2_right_eq box26050_8_gram3_checked box26050_8_gram4_checked

def box26050_8_gram0 : Tree 12 := .split 4 0x8493a853b4714390 3 6 (-114671920349500) box26050_8_gram1 box26050_8_gram2
private theorem box26050_8_gram0_checked : box26050_8_gram0.checkToFrom row26050Orientation.signs (fun _ => false) box26050_8_start = true :=
  Tree.checkToFrom_split_eq box26050_8_gram0_run box26050_8_gram0_left_eq box26050_8_gram0_right_eq box26050_8_gram1_checked box26050_8_gram2_checked

def box26050_8 : CoherenceTree 12 := .box box26050_8_gram0

theorem box26050_8_checked : box26050_8.withAngles row26050Pattern row26050Orientation.signs row26050Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26050Pattern) (s := row26050Orientation.signs) (cuts := row26050Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box26050_8_gram0)
    box26050_8_start_eq box26050_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
