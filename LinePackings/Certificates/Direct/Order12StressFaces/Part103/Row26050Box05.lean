module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26050 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26050_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26050Pattern row26050Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box26050_5_start : Option (Grid 12) := box26050_5_startRows.map Grid.ofRows
private theorem box26050_5_start_eq : (some (angleStart row26050Pattern row26050Cuts (205635062673177, 206004498580110))) = box26050_5_start := by decide +kernel

private def box26050_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_5_start.bind (run row26050Orientation.signs 10 0x327121303210a19454a3a8533271439042902130))).map Grid.toRows)
private def box26050_5_gram0_run0 : Option (Grid 12) := box26050_5_gram0_run0Rows.map Grid.ofRows
private theorem box26050_5_gram0_run0_eq : (box26050_5_start.bind (run row26050Orientation.signs 10 0x327121303210a19454a3a8533271439042902130)) = box26050_5_gram0_run0 := by decide +kernel

private theorem box26050_5_gram0_run : box26050_5_start.bind (run row26050Orientation.signs 10 0x327121303210a19454a3a8533271439042902130) = box26050_5_gram0_run0 :=
  box26050_5_gram0_run0_eq

private def box26050_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_5_gram0_run0 0 0 3 6 (-112494026408898) false).map Grid.toRows)
private def box26050_5_gram0_left : Option (Grid 12) := box26050_5_gram0_leftRows.map Grid.ofRows
private theorem box26050_5_gram0_left_eq : splitChild? row26050Orientation.signs box26050_5_gram0_run0 0 0 3 6 (-112494026408898) false = box26050_5_gram0_left := by decide +kernel

private def box26050_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_5_gram0_run0 0 0 3 6 (-112494026408898) true).map Grid.toRows)
private def box26050_5_gram0_right : Option (Grid 12) := box26050_5_gram0_rightRows.map Grid.ofRows
private theorem box26050_5_gram0_right_eq : splitChild? row26050Orientation.signs box26050_5_gram0_run0 0 0 3 6 (-112494026408898) true = box26050_5_gram0_right := by decide +kernel

private def box26050_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_5_gram0_left.bind (run row26050Orientation.signs 9 0x819681936193986363716197619376836173))).map Grid.toRows)
private def box26050_5_gram1_run0 : Option (Grid 12) := box26050_5_gram1_run0Rows.map Grid.ofRows
private theorem box26050_5_gram1_run0_eq : (box26050_5_gram0_left.bind (run row26050Orientation.signs 9 0x819681936193986363716197619376836173)) = box26050_5_gram1_run0 := by decide +kernel

private theorem box26050_5_gram1_run : box26050_5_gram0_left.bind (run row26050Orientation.signs 9 0x819681936193986363716197619376836173) = box26050_5_gram1_run0 :=
  box26050_5_gram1_run0_eq

def box26050_5_gram1 : Tree 12 := .close 9 0x819681936193986363716197619376836173
private theorem box26050_5_gram1_checked : box26050_5_gram1.checkToFrom row26050Orientation.signs (fun _ => false) box26050_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box26050_5_gram1_run (by decide +kernel)

private def box26050_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_5_gram0_right.bind (run row26050Orientation.signs 20 0xa8b7ba322130a2733271321080738721213032108271327121303210327121303210327121303210))).map Grid.toRows)
private def box26050_5_gram2_run0 : Option (Grid 12) := box26050_5_gram2_run0Rows.map Grid.ofRows
private theorem box26050_5_gram2_run0_eq : (box26050_5_gram0_right.bind (run row26050Orientation.signs 20 0xa8b7ba322130a2733271321080738721213032108271327121303210327121303210327121303210)) = box26050_5_gram2_run0 := by decide +kernel

private theorem box26050_5_gram2_run : box26050_5_gram0_right.bind (run row26050Orientation.signs 20 0xa8b7ba322130a2733271321080738721213032108271327121303210327121303210327121303210) = box26050_5_gram2_run0 :=
  box26050_5_gram2_run0_eq

private def box26050_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_5_gram2_run0 0 0 0 6 (75983377165166) false).map Grid.toRows)
private def box26050_5_gram2_left : Option (Grid 12) := box26050_5_gram2_leftRows.map Grid.ofRows
private theorem box26050_5_gram2_left_eq : splitChild? row26050Orientation.signs box26050_5_gram2_run0 0 0 0 6 (75983377165166) false = box26050_5_gram2_left := by decide +kernel

private def box26050_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_5_gram2_run0 0 0 0 6 (75983377165166) true).map Grid.toRows)
private def box26050_5_gram2_right : Option (Grid 12) := box26050_5_gram2_rightRows.map Grid.ofRows
private theorem box26050_5_gram2_right_eq : splitChild? row26050Orientation.signs box26050_5_gram2_run0 0 0 0 6 (75983377165166) true = box26050_5_gram2_right := by decide +kernel

private def box26050_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_5_gram2_left.bind (run row26050Orientation.signs 4 0x9762769092809860))).map Grid.toRows)
private def box26050_5_gram3_run0 : Option (Grid 12) := box26050_5_gram3_run0Rows.map Grid.ofRows
private theorem box26050_5_gram3_run0_eq : (box26050_5_gram2_left.bind (run row26050Orientation.signs 4 0x9762769092809860)) = box26050_5_gram3_run0 := by decide +kernel

private theorem box26050_5_gram3_run : box26050_5_gram2_left.bind (run row26050Orientation.signs 4 0x9762769092809860) = box26050_5_gram3_run0 :=
  box26050_5_gram3_run0_eq

def box26050_5_gram3 : Tree 12 := .close 4 0x9762769092809860
private theorem box26050_5_gram3_checked : box26050_5_gram3.checkToFrom row26050Orientation.signs (fun _ => false) box26050_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box26050_5_gram3_run (by decide +kernel)

private theorem box26050_5_gram4_run : box26050_5_gram2_right.bind (run row26050Orientation.signs 0 0x0) = box26050_5_gram2_right :=
  run_from_zero row26050Orientation.signs 0 box26050_5_gram2_right

private def box26050_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_5_gram2_right 0 0 3 6 (-65738790323292) false).map Grid.toRows)
private def box26050_5_gram4_left : Option (Grid 12) := box26050_5_gram4_leftRows.map Grid.ofRows
private theorem box26050_5_gram4_left_eq : splitChild? row26050Orientation.signs box26050_5_gram2_right 0 0 3 6 (-65738790323292) false = box26050_5_gram4_left := by decide +kernel

private def box26050_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_5_gram2_right 0 0 3 6 (-65738790323292) true).map Grid.toRows)
private def box26050_5_gram4_right : Option (Grid 12) := box26050_5_gram4_rightRows.map Grid.ofRows
private theorem box26050_5_gram4_right_eq : splitChild? row26050Orientation.signs box26050_5_gram2_right 0 0 3 6 (-65738790323292) true = box26050_5_gram4_right := by decide +kernel

private def box26050_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_5_gram4_left.bind (run row26050Orientation.signs 3 0x619361739863))).map Grid.toRows)
private def box26050_5_gram5_run0 : Option (Grid 12) := box26050_5_gram5_run0Rows.map Grid.ofRows
private theorem box26050_5_gram5_run0_eq : (box26050_5_gram4_left.bind (run row26050Orientation.signs 3 0x619361739863)) = box26050_5_gram5_run0 := by decide +kernel

private theorem box26050_5_gram5_run : box26050_5_gram4_left.bind (run row26050Orientation.signs 3 0x619361739863) = box26050_5_gram5_run0 :=
  box26050_5_gram5_run0_eq

private def box26050_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_5_gram5_run0 0 0 0 6 (103906499229234) false).map Grid.toRows)
private def box26050_5_gram5_left : Option (Grid 12) := box26050_5_gram5_leftRows.map Grid.ofRows
private theorem box26050_5_gram5_left_eq : splitChild? row26050Orientation.signs box26050_5_gram5_run0 0 0 0 6 (103906499229234) false = box26050_5_gram5_left := by decide +kernel

private def box26050_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_5_gram5_run0 0 0 0 6 (103906499229234) true).map Grid.toRows)
private def box26050_5_gram5_right : Option (Grid 12) := box26050_5_gram5_rightRows.map Grid.ofRows
private theorem box26050_5_gram5_right_eq : splitChild? row26050Orientation.signs box26050_5_gram5_run0 0 0 0 6 (103906499229234) true = box26050_5_gram5_right := by decide +kernel

private def box26050_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_5_gram5_left.bind (run row26050Orientation.signs 32 0xa194a974a9739173a172a281a871746187217690749064906180976064978296709692769076a194a97481937093a983978364817621849092809180618098608260))).map Grid.toRows)
private def box26050_5_gram6_run0 : Option (Grid 12) := box26050_5_gram6_run0Rows.map Grid.ofRows
private theorem box26050_5_gram6_run0_eq : (box26050_5_gram5_left.bind (run row26050Orientation.signs 32 0xa194a974a9739173a172a281a871746187217690749064906180976064978296709692769076a194a97481937093a983978364817621849092809180618098608260)) = box26050_5_gram6_run0 := by decide +kernel

private def box26050_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_5_gram6_run0.bind (run row26050Orientation.signs 1 0xa194))).map Grid.toRows)
private def box26050_5_gram6_run32 : Option (Grid 12) := box26050_5_gram6_run32Rows.map Grid.ofRows
private theorem box26050_5_gram6_run32_eq : (box26050_5_gram6_run0.bind (run row26050Orientation.signs 1 0xa194)) = box26050_5_gram6_run32 := by decide +kernel

private theorem box26050_5_gram6_run : box26050_5_gram5_left.bind (run row26050Orientation.signs 33 0xa194a974a9739173a172a281a871746187217690749064906180976064978296709692769076a194a97481937093a983978364817621849092809180618098608260) = box26050_5_gram6_run32 :=
  run_from_eq row26050Orientation.signs 32 1 0xa194a974a9739173a172a281a871746187217690749064906180976064978296709692769076a194a97481937093a983978364817621849092809180618098608260 box26050_5_gram6_run0_eq (box26050_5_gram6_run32_eq)

def box26050_5_gram6 : Tree 12 := .close 33 0xa194a974a9739173a172a281a871746187217690749064906180976064978296709692769076a194a97481937093a983978364817621849092809180618098608260
private theorem box26050_5_gram6_checked : box26050_5_gram6.checkToFrom row26050Orientation.signs (fun _ => false) box26050_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box26050_5_gram6_run (by decide +kernel)

private def box26050_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_5_gram5_right.bind (run row26050Orientation.signs 9 0xb18521808260b18260828062706282616120))).map Grid.toRows)
private def box26050_5_gram7_run0 : Option (Grid 12) := box26050_5_gram7_run0Rows.map Grid.ofRows
private theorem box26050_5_gram7_run0_eq : (box26050_5_gram5_right.bind (run row26050Orientation.signs 9 0xb18521808260b18260828062706282616120)) = box26050_5_gram7_run0 := by decide +kernel

private theorem box26050_5_gram7_run : box26050_5_gram5_right.bind (run row26050Orientation.signs 9 0xb18521808260b18260828062706282616120) = box26050_5_gram7_run0 :=
  box26050_5_gram7_run0_eq

private def box26050_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_5_gram7_run0 0 0 3 6 (-89116408366095) false).map Grid.toRows)
private def box26050_5_gram7_left : Option (Grid 12) := box26050_5_gram7_leftRows.map Grid.ofRows
private theorem box26050_5_gram7_left_eq : splitChild? row26050Orientation.signs box26050_5_gram7_run0 0 0 3 6 (-89116408366095) false = box26050_5_gram7_left := by decide +kernel

private def box26050_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_5_gram7_run0 0 0 3 6 (-89116408366095) true).map Grid.toRows)
private def box26050_5_gram7_right : Option (Grid 12) := box26050_5_gram7_rightRows.map Grid.ofRows
private theorem box26050_5_gram7_right_eq : splitChild? row26050Orientation.signs box26050_5_gram7_run0 0 0 3 6 (-89116408366095) true = box26050_5_gram7_right := by decide +kernel

private def box26050_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_5_gram7_left.bind (run row26050Orientation.signs 32 0xa084a072a2814081a8718761826184b0a8908790b4908490b980b9a7a194a97481936193b983a98397836173b073a073986371637063b082b372a072b471b451))).map Grid.toRows)
private def box26050_5_gram8_run0 : Option (Grid 12) := box26050_5_gram8_run0Rows.map Grid.ofRows
private theorem box26050_5_gram8_run0_eq : (box26050_5_gram7_left.bind (run row26050Orientation.signs 32 0xa084a072a2814081a8718761826184b0a8908790b4908490b980b9a7a194a97481936193b983a98397836173b073a073986371637063b082b372a072b471b451)) = box26050_5_gram8_run0 := by decide +kernel

private theorem box26050_5_gram8_run : box26050_5_gram7_left.bind (run row26050Orientation.signs 32 0xa084a072a2814081a8718761826184b0a8908790b4908490b980b9a7a194a97481936193b983a98397836173b073a073986371637063b082b372a072b471b451) = box26050_5_gram8_run0 :=
  box26050_5_gram8_run0_eq

def box26050_5_gram8 : Tree 12 := .close 32 0xa084a072a2814081a8718761826184b0a8908790b4908490b980b9a7a194a97481936193b983a98397836173b073a073986371637063b082b372a072b471b451
private theorem box26050_5_gram8_checked : box26050_5_gram8.checkToFrom row26050Orientation.signs (fun _ => false) box26050_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box26050_5_gram8_run (by decide +kernel)

private def box26050_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_5_gram7_right.bind (run row26050Orientation.signs 32 0xa18484b2a172a2814281b45184b0a89084902180a940a8b782969276a1b5b182b082a072ba32a28140813271b4517621b4908490b98092802180a8b7b9a7b38782969276a194a9747093b9839783986387639163b182b082b372ba32b4717621749092803210))).map Grid.toRows)
private def box26050_5_gram9_run0 : Option (Grid 12) := box26050_5_gram9_run0Rows.map Grid.ofRows
private theorem box26050_5_gram9_run0_eq : (box26050_5_gram7_right.bind (run row26050Orientation.signs 32 0xa18484b2a172a2814281b45184b0a89084902180a940a8b782969276a1b5b182b082a072ba32a28140813271b4517621b4908490b98092802180a8b7b9a7b38782969276a194a9747093b9839783986387639163b182b082b372ba32b4717621749092803210)) = box26050_5_gram9_run0 := by decide +kernel

private def box26050_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_5_gram9_run0.bind (run row26050Orientation.signs 19 0xa18484b2a172a2814281b45184b0a89084902180a940a8b782969276a1b5b182b082a072ba32))).map Grid.toRows)
private def box26050_5_gram9_run32 : Option (Grid 12) := box26050_5_gram9_run32Rows.map Grid.ofRows
private theorem box26050_5_gram9_run32_eq : (box26050_5_gram9_run0.bind (run row26050Orientation.signs 19 0xa18484b2a172a2814281b45184b0a89084902180a940a8b782969276a1b5b182b082a072ba32)) = box26050_5_gram9_run32 := by decide +kernel

private theorem box26050_5_gram9_run : box26050_5_gram7_right.bind (run row26050Orientation.signs 51 0xa18484b2a172a2814281b45184b0a89084902180a940a8b782969276a1b5b182b082a072ba32a28140813271b4517621b4908490b98092802180a8b7b9a7b38782969276a194a9747093b9839783986387639163b182b082b372ba32b4717621749092803210) = box26050_5_gram9_run32 :=
  run_from_eq row26050Orientation.signs 32 19 0xa18484b2a172a2814281b45184b0a89084902180a940a8b782969276a1b5b182b082a072ba32a28140813271b4517621b4908490b98092802180a8b7b9a7b38782969276a194a9747093b9839783986387639163b182b082b372ba32b4717621749092803210 box26050_5_gram9_run0_eq (box26050_5_gram9_run32_eq)

def box26050_5_gram9 : Tree 12 := .close 51 0xa18484b2a172a2814281b45184b0a89084902180a940a8b782969276a1b5b182b082a072ba32a28140813271b4517621b4908490b98092802180a8b7b9a7b38782969276a194a9747093b9839783986387639163b182b082b372ba32b4717621749092803210
private theorem box26050_5_gram9_checked : box26050_5_gram9.checkToFrom row26050Orientation.signs (fun _ => false) box26050_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box26050_5_gram9_run (by decide +kernel)

def box26050_5_gram7 : Tree 12 := .split 9 0xb18521808260b18260828062706282616120 3 6 (-89116408366095) box26050_5_gram8 box26050_5_gram9
private theorem box26050_5_gram7_checked : box26050_5_gram7.checkToFrom row26050Orientation.signs (fun _ => false) box26050_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box26050_5_gram7_run box26050_5_gram7_left_eq box26050_5_gram7_right_eq box26050_5_gram8_checked box26050_5_gram9_checked

def box26050_5_gram5 : Tree 12 := .split 3 0x619361739863 0 6 (103906499229234) box26050_5_gram6 box26050_5_gram7
private theorem box26050_5_gram5_checked : box26050_5_gram5.checkToFrom row26050Orientation.signs (fun _ => false) box26050_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box26050_5_gram5_run box26050_5_gram5_left_eq box26050_5_gram5_right_eq box26050_5_gram6_checked box26050_5_gram7_checked

private def box26050_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_5_gram4_right.bind (run row26050Orientation.signs 32 0xa0979086a084a97470939783807360739863876370636082a0727481a28176218490218074306398a8b7829692867093978361738073986387637163408184909280639861839863))).map Grid.toRows)
private def box26050_5_gram10_run0 : Option (Grid 12) := box26050_5_gram10_run0Rows.map Grid.ofRows
private theorem box26050_5_gram10_run0_eq : (box26050_5_gram4_right.bind (run row26050Orientation.signs 32 0xa0979086a084a97470939783807360739863876370636082a0727481a28176218490218074306398a8b7829692867093978361738073986387637163408184909280639861839863)) = box26050_5_gram10_run0 := by decide +kernel

private def box26050_5_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_5_gram10_run0.bind (run row26050Orientation.signs 4 0xa0979086a084a974))).map Grid.toRows)
private def box26050_5_gram10_run32 : Option (Grid 12) := box26050_5_gram10_run32Rows.map Grid.ofRows
private theorem box26050_5_gram10_run32_eq : (box26050_5_gram10_run0.bind (run row26050Orientation.signs 4 0xa0979086a084a974)) = box26050_5_gram10_run32 := by decide +kernel

private theorem box26050_5_gram10_run : box26050_5_gram4_right.bind (run row26050Orientation.signs 36 0xa0979086a084a97470939783807360739863876370636082a0727481a28176218490218074306398a8b7829692867093978361738073986387637163408184909280639861839863) = box26050_5_gram10_run32 :=
  run_from_eq row26050Orientation.signs 32 4 0xa0979086a084a97470939783807360739863876370636082a0727481a28176218490218074306398a8b7829692867093978361738073986387637163408184909280639861839863 box26050_5_gram10_run0_eq (box26050_5_gram10_run32_eq)

def box26050_5_gram10 : Tree 12 := .close 36 0xa0979086a084a97470939783807360739863876370636082a0727481a28176218490218074306398a8b7829692867093978361738073986387637163408184909280639861839863
private theorem box26050_5_gram10_checked : box26050_5_gram10.checkToFrom row26050Orientation.signs (fun _ => false) box26050_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box26050_5_gram10_run (by decide +kernel)

def box26050_5_gram4 : Tree 12 := .split 0 0x0 3 6 (-65738790323292) box26050_5_gram5 box26050_5_gram10
private theorem box26050_5_gram4_checked : box26050_5_gram4.checkToFrom row26050Orientation.signs (fun _ => false) box26050_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box26050_5_gram4_run box26050_5_gram4_left_eq box26050_5_gram4_right_eq box26050_5_gram5_checked box26050_5_gram10_checked

def box26050_5_gram2 : Tree 12 := .split 20 0xa8b7ba322130a2733271321080738721213032108271327121303210327121303210327121303210 0 6 (75983377165166) box26050_5_gram3 box26050_5_gram4
private theorem box26050_5_gram2_checked : box26050_5_gram2.checkToFrom row26050Orientation.signs (fun _ => false) box26050_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box26050_5_gram2_run box26050_5_gram2_left_eq box26050_5_gram2_right_eq box26050_5_gram3_checked box26050_5_gram4_checked

def box26050_5_gram0 : Tree 12 := .split 10 0x327121303210a19454a3a8533271439042902130 3 6 (-112494026408898) box26050_5_gram1 box26050_5_gram2
private theorem box26050_5_gram0_checked : box26050_5_gram0.checkToFrom row26050Orientation.signs (fun _ => false) box26050_5_start = true :=
  Tree.checkToFrom_split_eq box26050_5_gram0_run box26050_5_gram0_left_eq box26050_5_gram0_right_eq box26050_5_gram1_checked box26050_5_gram2_checked

def box26050_5 : CoherenceTree 12 := .box box26050_5_gram0

theorem box26050_5_checked : box26050_5.withAngles row26050Pattern row26050Orientation.signs row26050Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26050Pattern) (s := row26050Orientation.signs) (cuts := row26050Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box26050_5_gram0)
    box26050_5_start_eq box26050_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
