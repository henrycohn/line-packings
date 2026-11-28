module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26050 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26050_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26050Pattern row26050Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box26050_9_start : Option (Grid 12) := box26050_9_startRows.map Grid.ofRows
private theorem box26050_9_start_eq : (some (angleStart row26050Pattern row26050Cuts (207112806300908, 207482242207841))) = box26050_9_start := by decide +kernel

private def box26050_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_9_start.bind (run row26050Orientation.signs 16 0x3271b45121303210b1853271213032108493a093a853b4713271439021303210))).map Grid.toRows)
private def box26050_9_gram0_run0 : Option (Grid 12) := box26050_9_gram0_run0Rows.map Grid.ofRows
private theorem box26050_9_gram0_run0_eq : (box26050_9_start.bind (run row26050Orientation.signs 16 0x3271b45121303210b1853271213032108493a093a853b4713271439021303210)) = box26050_9_gram0_run0 := by decide +kernel

private theorem box26050_9_gram0_run : box26050_9_start.bind (run row26050Orientation.signs 16 0x3271b45121303210b1853271213032108493a093a853b4713271439021303210) = box26050_9_gram0_run0 :=
  box26050_9_gram0_run0_eq

private def box26050_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_9_gram0_run0 0 0 3 6 (-115399824534878) false).map Grid.toRows)
private def box26050_9_gram0_left : Option (Grid 12) := box26050_9_gram0_leftRows.map Grid.ofRows
private theorem box26050_9_gram0_left_eq : splitChild? row26050Orientation.signs box26050_9_gram0_run0 0 0 3 6 (-115399824534878) false = box26050_9_gram0_left := by decide +kernel

private def box26050_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_9_gram0_run0 0 0 3 6 (-115399824534878) true).map Grid.toRows)
private def box26050_9_gram0_right : Option (Grid 12) := box26050_9_gram0_rightRows.map Grid.ofRows
private theorem box26050_9_gram0_right_eq : splitChild? row26050Orientation.signs box26050_9_gram0_run0 0 0 3 6 (-115399824534878) true = box26050_9_gram0_right := by decide +kernel

private def box26050_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_9_gram0_left.bind (run row26050Orientation.signs 11 0x61936173639163716197918661939783768361738721))).map Grid.toRows)
private def box26050_9_gram1_run0 : Option (Grid 12) := box26050_9_gram1_run0Rows.map Grid.ofRows
private theorem box26050_9_gram1_run0_eq : (box26050_9_gram0_left.bind (run row26050Orientation.signs 11 0x61936173639163716197918661939783768361738721)) = box26050_9_gram1_run0 := by decide +kernel

private theorem box26050_9_gram1_run : box26050_9_gram0_left.bind (run row26050Orientation.signs 11 0x61936173639163716197918661939783768361738721) = box26050_9_gram1_run0 :=
  box26050_9_gram1_run0_eq

def box26050_9_gram1 : Tree 12 := .close 11 0x61936173639163716197918661939783768361738721
private theorem box26050_9_gram1_checked : box26050_9_gram1.checkToFrom row26050Orientation.signs (fun _ => false) box26050_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box26050_9_gram1_run (by decide +kernel)

private def box26050_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_9_gram0_right.bind (run row26050Orientation.signs 29 0xa8b79173ba323210b387b9839783a2738073b372872121303210b9a78271327121303210327121303210a9743271743021303210327121303210))).map Grid.toRows)
private def box26050_9_gram2_run0 : Option (Grid 12) := box26050_9_gram2_run0Rows.map Grid.ofRows
private theorem box26050_9_gram2_run0_eq : (box26050_9_gram0_right.bind (run row26050Orientation.signs 29 0xa8b79173ba323210b387b9839783a2738073b372872121303210b9a78271327121303210327121303210a9743271743021303210327121303210)) = box26050_9_gram2_run0 := by decide +kernel

private theorem box26050_9_gram2_run : box26050_9_gram0_right.bind (run row26050Orientation.signs 29 0xa8b79173ba323210b387b9839783a2738073b372872121303210b9a78271327121303210327121303210a9743271743021303210327121303210) = box26050_9_gram2_run0 :=
  box26050_9_gram2_run0_eq

private def box26050_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_9_gram2_run0 0 0 0 6 (77269640699009) false).map Grid.toRows)
private def box26050_9_gram2_left : Option (Grid 12) := box26050_9_gram2_leftRows.map Grid.ofRows
private theorem box26050_9_gram2_left_eq : splitChild? row26050Orientation.signs box26050_9_gram2_run0 0 0 0 6 (77269640699009) false = box26050_9_gram2_left := by decide +kernel

private def box26050_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_9_gram2_run0 0 0 0 6 (77269640699009) true).map Grid.toRows)
private def box26050_9_gram2_right : Option (Grid 12) := box26050_9_gram2_rightRows.map Grid.ofRows
private theorem box26050_9_gram2_right_eq : splitChild? row26050Orientation.signs box26050_9_gram2_run0 0 0 0 6 (77269640699009) true = box26050_9_gram2_right := by decide +kernel

private def box26050_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_9_gram2_left.bind (run row26050Orientation.signs 5 0x97629281769091809860))).map Grid.toRows)
private def box26050_9_gram3_run0 : Option (Grid 12) := box26050_9_gram3_run0Rows.map Grid.ofRows
private theorem box26050_9_gram3_run0_eq : (box26050_9_gram2_left.bind (run row26050Orientation.signs 5 0x97629281769091809860)) = box26050_9_gram3_run0 := by decide +kernel

private theorem box26050_9_gram3_run : box26050_9_gram2_left.bind (run row26050Orientation.signs 5 0x97629281769091809860) = box26050_9_gram3_run0 :=
  box26050_9_gram3_run0_eq

def box26050_9_gram3 : Tree 12 := .close 5 0x97629281769091809860
private theorem box26050_9_gram3_checked : box26050_9_gram3.checkToFrom row26050Orientation.signs (fun _ => false) box26050_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box26050_9_gram3_run (by decide +kernel)

private theorem box26050_9_gram4_run : box26050_9_gram2_right.bind (run row26050Orientation.signs 0 0x0) = box26050_9_gram2_right :=
  run_from_zero row26050Orientation.signs 0 box26050_9_gram2_right

private def box26050_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_9_gram2_right 0 0 3 6 (-69358615698396) false).map Grid.toRows)
private def box26050_9_gram4_left : Option (Grid 12) := box26050_9_gram4_leftRows.map Grid.ofRows
private theorem box26050_9_gram4_left_eq : splitChild? row26050Orientation.signs box26050_9_gram2_right 0 0 3 6 (-69358615698396) false = box26050_9_gram4_left := by decide +kernel

private def box26050_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_9_gram2_right 0 0 3 6 (-69358615698396) true).map Grid.toRows)
private def box26050_9_gram4_right : Option (Grid 12) := box26050_9_gram4_rightRows.map Grid.ofRows
private theorem box26050_9_gram4_right_eq : splitChild? row26050Orientation.signs box26050_9_gram2_right 0 0 3 6 (-69358615698396) true = box26050_9_gram4_right := by decide +kernel

private def box26050_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_9_gram4_left.bind (run row26050Orientation.signs 2 0xb9836173))).map Grid.toRows)
private def box26050_9_gram5_run0 : Option (Grid 12) := box26050_9_gram5_run0Rows.map Grid.ofRows
private theorem box26050_9_gram5_run0_eq : (box26050_9_gram4_left.bind (run row26050Orientation.signs 2 0xb9836173)) = box26050_9_gram5_run0 := by decide +kernel

private theorem box26050_9_gram5_run : box26050_9_gram4_left.bind (run row26050Orientation.signs 2 0xb9836173) = box26050_9_gram5_run0 :=
  box26050_9_gram5_run0_eq

private def box26050_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_9_gram5_run0 0 0 0 6 (104119873678423) false).map Grid.toRows)
private def box26050_9_gram5_left : Option (Grid 12) := box26050_9_gram5_leftRows.map Grid.ofRows
private theorem box26050_9_gram5_left_eq : splitChild? row26050Orientation.signs box26050_9_gram5_run0 0 0 0 6 (104119873678423) false = box26050_9_gram5_left := by decide +kernel

private def box26050_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_9_gram5_run0 0 0 0 6 (104119873678423) true).map Grid.toRows)
private def box26050_9_gram5_right : Option (Grid 12) := box26050_9_gram5_rightRows.map Grid.ofRows
private theorem box26050_9_gram5_right_eq : splitChild? row26050Orientation.signs box26050_9_gram5_run0 0 0 0 6 (104119873678423) true = box26050_9_gram5_right := by decide +kernel

private def box26050_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_9_gram5_left.bind (run row26050Orientation.signs 32 0x72a1a271a231a130a194a094a9839173a072a281408184b0a890849098608260a8b7b097b4a5a194a974978391738073a072ba3254a1a281a08184518721b4907490b980b9a7b097a1948193b983a9839783b08298608260))).map Grid.toRows)
private def box26050_9_gram6_run0 : Option (Grid 12) := box26050_9_gram6_run0Rows.map Grid.ofRows
private theorem box26050_9_gram6_run0_eq : (box26050_9_gram5_left.bind (run row26050Orientation.signs 32 0x72a1a271a231a130a194a094a9839173a072a281408184b0a890849098608260a8b7b097b4a5a194a974978391738073a072ba3254a1a281a08184518721b4907490b980b9a7b097a1948193b983a9839783b08298608260)) = box26050_9_gram6_run0 := by decide +kernel

private def box26050_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_9_gram6_run0.bind (run row26050Orientation.signs 12 0x72a1a271a231a130a194a094a9839173a072a281408184b0))).map Grid.toRows)
private def box26050_9_gram6_run32 : Option (Grid 12) := box26050_9_gram6_run32Rows.map Grid.ofRows
private theorem box26050_9_gram6_run32_eq : (box26050_9_gram6_run0.bind (run row26050Orientation.signs 12 0x72a1a271a231a130a194a094a9839173a072a281408184b0)) = box26050_9_gram6_run32 := by decide +kernel

private theorem box26050_9_gram6_run : box26050_9_gram5_left.bind (run row26050Orientation.signs 44 0x72a1a271a231a130a194a094a9839173a072a281408184b0a890849098608260a8b7b097b4a5a194a974978391738073a072ba3254a1a281a08184518721b4907490b980b9a7b097a1948193b983a9839783b08298608260) = box26050_9_gram6_run32 :=
  run_from_eq row26050Orientation.signs 32 12 0x72a1a271a231a130a194a094a9839173a072a281408184b0a890849098608260a8b7b097b4a5a194a974978391738073a072ba3254a1a281a08184518721b4907490b980b9a7b097a1948193b983a9839783b08298608260 box26050_9_gram6_run0_eq (box26050_9_gram6_run32_eq)

def box26050_9_gram6 : Tree 12 := .close 44 0x72a1a271a231a130a194a094a9839173a072a281408184b0a890849098608260a8b7b097b4a5a194a974978391738073a072ba3254a1a281a08184518721b4907490b980b9a7b097a1948193b983a9839783b08298608260
private theorem box26050_9_gram6_checked : box26050_9_gram6.checkToFrom row26050Orientation.signs (fun _ => false) box26050_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box26050_9_gram6_run (by decide +kernel)

private def box26050_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_9_gram5_right.bind (run row26050Orientation.signs 15 0xa8b7b08282603210b3876082872121808260983060828062706282616120))).map Grid.toRows)
private def box26050_9_gram7_run0 : Option (Grid 12) := box26050_9_gram7_run0Rows.map Grid.ofRows
private theorem box26050_9_gram7_run0_eq : (box26050_9_gram5_right.bind (run row26050Orientation.signs 15 0xa8b7b08282603210b3876082872121808260983060828062706282616120)) = box26050_9_gram7_run0 := by decide +kernel

private theorem box26050_9_gram7_run : box26050_9_gram5_right.bind (run row26050Orientation.signs 15 0xa8b7b08282603210b3876082872121808260983060828062706282616120) = box26050_9_gram7_run0 :=
  box26050_9_gram7_run0_eq

private def box26050_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_9_gram7_run0 0 0 3 6 (-92379220116637) false).map Grid.toRows)
private def box26050_9_gram7_left : Option (Grid 12) := box26050_9_gram7_leftRows.map Grid.ofRows
private theorem box26050_9_gram7_left_eq : splitChild? row26050Orientation.signs box26050_9_gram7_run0 0 0 3 6 (-92379220116637) false = box26050_9_gram7_left := by decide +kernel

private def box26050_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_9_gram7_run0 0 0 3 6 (-92379220116637) true).map Grid.toRows)
private def box26050_9_gram7_right : Option (Grid 12) := box26050_9_gram7_rightRows.map Grid.ofRows
private theorem box26050_9_gram7_right_eq : splitChild? row26050Orientation.signs box26050_9_gram7_run0 0 0 3 6 (-92379220116637) true = box26050_9_gram7_right := by decide +kernel

private def box26050_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_9_gram7_left.bind (run row26050Orientation.signs 32 0xa0848073a072a2814081a8618761826184b0b49084902180a8b7a697b097a19481936193a983978391839083a673617398638763916371637063ba32b98032607630))).map Grid.toRows)
private def box26050_9_gram8_run0 : Option (Grid 12) := box26050_9_gram8_run0Rows.map Grid.ofRows
private theorem box26050_9_gram8_run0_eq : (box26050_9_gram7_left.bind (run row26050Orientation.signs 32 0xa0848073a072a2814081a8618761826184b0b49084902180a8b7a697b097a19481936193a983978391839083a673617398638763916371637063ba32b98032607630)) = box26050_9_gram8_run0 := by decide +kernel

private def box26050_9_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_9_gram8_run0.bind (run row26050Orientation.signs 1 0xa084))).map Grid.toRows)
private def box26050_9_gram8_run32 : Option (Grid 12) := box26050_9_gram8_run32Rows.map Grid.ofRows
private theorem box26050_9_gram8_run32_eq : (box26050_9_gram8_run0.bind (run row26050Orientation.signs 1 0xa084)) = box26050_9_gram8_run32 := by decide +kernel

private theorem box26050_9_gram8_run : box26050_9_gram7_left.bind (run row26050Orientation.signs 33 0xa0848073a072a2814081a8618761826184b0b49084902180a8b7a697b097a19481936193a983978391839083a673617398638763916371637063ba32b98032607630) = box26050_9_gram8_run32 :=
  run_from_eq row26050Orientation.signs 32 1 0xa0848073a072a2814081a8618761826184b0b49084902180a8b7a697b097a19481936193a983978391839083a673617398638763916371637063ba32b98032607630 box26050_9_gram8_run0_eq (box26050_9_gram8_run32_eq)

def box26050_9_gram8 : Tree 12 := .close 33 0xa0848073a072a2814081a8618761826184b0b49084902180a8b7a697b097a19481936193a983978391839083a673617398638763916371637063ba32b98032607630
private theorem box26050_9_gram8_checked : box26050_9_gram8.checkToFrom row26050Orientation.signs (fun _ => false) box26050_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box26050_9_gram8_run (by decide +kernel)

private def box26050_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_9_gram7_right.bind (run row26050Orientation.signs 23 0x21a7a194a983a890a280218082969276a0847163a072a0814081762184909280a8b7a1946193986387639163ba32))).map Grid.toRows)
private def box26050_9_gram9_run0 : Option (Grid 12) := box26050_9_gram9_run0Rows.map Grid.ofRows
private theorem box26050_9_gram9_run0_eq : (box26050_9_gram7_right.bind (run row26050Orientation.signs 23 0x21a7a194a983a890a280218082969276a0847163a072a0814081762184909280a8b7a1946193986387639163ba32)) = box26050_9_gram9_run0 := by decide +kernel

private theorem box26050_9_gram9_run : box26050_9_gram7_right.bind (run row26050Orientation.signs 23 0x21a7a194a983a890a280218082969276a0847163a072a0814081762184909280a8b7a1946193986387639163ba32) = box26050_9_gram9_run0 :=
  box26050_9_gram9_run0_eq

def box26050_9_gram9 : Tree 12 := .close 23 0x21a7a194a983a890a280218082969276a0847163a072a0814081762184909280a8b7a1946193986387639163ba32
private theorem box26050_9_gram9_checked : box26050_9_gram9.checkToFrom row26050Orientation.signs (fun _ => false) box26050_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box26050_9_gram9_run (by decide +kernel)

def box26050_9_gram7 : Tree 12 := .split 15 0xa8b7b08282603210b3876082872121808260983060828062706282616120 3 6 (-92379220116637) box26050_9_gram8 box26050_9_gram9
private theorem box26050_9_gram7_checked : box26050_9_gram7.checkToFrom row26050Orientation.signs (fun _ => false) box26050_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box26050_9_gram7_run box26050_9_gram7_left_eq box26050_9_gram7_right_eq box26050_9_gram8_checked box26050_9_gram9_checked

def box26050_9_gram5 : Tree 12 := .split 2 0xb9836173 0 6 (104119873678423) box26050_9_gram6 box26050_9_gram7
private theorem box26050_9_gram5_checked : box26050_9_gram5.checkToFrom row26050Orientation.signs (fun _ => false) box26050_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box26050_9_gram5_run box26050_9_gram5_left_eq box26050_9_gram5_right_eq box26050_9_gram6_checked box26050_9_gram7_checked

private def box26050_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_9_gram4_right.bind (run row26050Orientation.signs 22 0x40b8b4a7b0977093978380738763ba3274818490b98074306398b387807398638763b0824081849063989863))).map Grid.toRows)
private def box26050_9_gram10_run0 : Option (Grid 12) := box26050_9_gram10_run0Rows.map Grid.ofRows
private theorem box26050_9_gram10_run0_eq : (box26050_9_gram4_right.bind (run row26050Orientation.signs 22 0x40b8b4a7b0977093978380738763ba3274818490b98074306398b387807398638763b0824081849063989863)) = box26050_9_gram10_run0 := by decide +kernel

private theorem box26050_9_gram10_run : box26050_9_gram4_right.bind (run row26050Orientation.signs 22 0x40b8b4a7b0977093978380738763ba3274818490b98074306398b387807398638763b0824081849063989863) = box26050_9_gram10_run0 :=
  box26050_9_gram10_run0_eq

def box26050_9_gram10 : Tree 12 := .close 22 0x40b8b4a7b0977093978380738763ba3274818490b98074306398b387807398638763b0824081849063989863
private theorem box26050_9_gram10_checked : box26050_9_gram10.checkToFrom row26050Orientation.signs (fun _ => false) box26050_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box26050_9_gram10_run (by decide +kernel)

def box26050_9_gram4 : Tree 12 := .split 0 0x0 3 6 (-69358615698396) box26050_9_gram5 box26050_9_gram10
private theorem box26050_9_gram4_checked : box26050_9_gram4.checkToFrom row26050Orientation.signs (fun _ => false) box26050_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box26050_9_gram4_run box26050_9_gram4_left_eq box26050_9_gram4_right_eq box26050_9_gram5_checked box26050_9_gram10_checked

def box26050_9_gram2 : Tree 12 := .split 29 0xa8b79173ba323210b387b9839783a2738073b372872121303210b9a78271327121303210327121303210a9743271743021303210327121303210 0 6 (77269640699009) box26050_9_gram3 box26050_9_gram4
private theorem box26050_9_gram2_checked : box26050_9_gram2.checkToFrom row26050Orientation.signs (fun _ => false) box26050_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box26050_9_gram2_run box26050_9_gram2_left_eq box26050_9_gram2_right_eq box26050_9_gram3_checked box26050_9_gram4_checked

def box26050_9_gram0 : Tree 12 := .split 16 0x3271b45121303210b1853271213032108493a093a853b4713271439021303210 3 6 (-115399824534878) box26050_9_gram1 box26050_9_gram2
private theorem box26050_9_gram0_checked : box26050_9_gram0.checkToFrom row26050Orientation.signs (fun _ => false) box26050_9_start = true :=
  Tree.checkToFrom_split_eq box26050_9_gram0_run box26050_9_gram0_left_eq box26050_9_gram0_right_eq box26050_9_gram1_checked box26050_9_gram2_checked

def box26050_9 : CoherenceTree 12 := .box box26050_9_gram0

theorem box26050_9_checked : box26050_9.withAngles row26050Pattern row26050Orientation.signs row26050Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26050Pattern) (s := row26050Orientation.signs) (cuts := row26050Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box26050_9_gram0)
    box26050_9_start_eq box26050_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
