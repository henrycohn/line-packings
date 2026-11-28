module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box00.Bounds

/-! # Gram checks for row 13231 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box13231_0_gram27_run : box13231_0_gram1_right.bind (run row13231Orientation.signs 0 0x0) = box13231_0_gram1_right :=
  run_from_zero row13231Orientation.signs 0 box13231_0_gram1_right

private def box13231_0_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram1_right 0 0 3 4 (61246738316794) false).map Grid.toRows)
private def box13231_0_gram27_left : Option (Grid 12) := box13231_0_gram27_leftRows.map Grid.ofRows
private theorem box13231_0_gram27_left_eq : splitChild? row13231Orientation.signs box13231_0_gram1_right 0 0 3 4 (61246738316794) false = box13231_0_gram27_left := by decide +kernel

private def box13231_0_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram1_right 0 0 3 4 (61246738316794) true).map Grid.toRows)
private def box13231_0_gram27_right : Option (Grid 12) := box13231_0_gram27_rightRows.map Grid.ofRows
private theorem box13231_0_gram27_right_eq : splitChild? row13231Orientation.signs box13231_0_gram1_right 0 0 3 4 (61246738316794) true = box13231_0_gram27_right := by decide +kernel

private def box13231_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram27_left.bind (run row13231Orientation.signs 2 0x54b38453))).map Grid.toRows)
private def box13231_0_gram28_run0 : Option (Grid 12) := box13231_0_gram28_run0Rows.map Grid.ofRows
private theorem box13231_0_gram28_run0_eq : (box13231_0_gram27_left.bind (run row13231Orientation.signs 2 0x54b38453)) = box13231_0_gram28_run0 := by decide +kernel

private theorem box13231_0_gram28_run : box13231_0_gram27_left.bind (run row13231Orientation.signs 2 0x54b38453) = box13231_0_gram28_run0 :=
  box13231_0_gram28_run0_eq

private def box13231_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram28_run0 0 0 4 7 (-58946565276177) false).map Grid.toRows)
private def box13231_0_gram28_left : Option (Grid 12) := box13231_0_gram28_leftRows.map Grid.ofRows
private theorem box13231_0_gram28_left_eq : splitChild? row13231Orientation.signs box13231_0_gram28_run0 0 0 4 7 (-58946565276177) false = box13231_0_gram28_left := by decide +kernel

private def box13231_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram28_run0 0 0 4 7 (-58946565276177) true).map Grid.toRows)
private def box13231_0_gram28_right : Option (Grid 12) := box13231_0_gram28_rightRows.map Grid.ofRows
private theorem box13231_0_gram28_right_eq : splitChild? row13231Orientation.signs box13231_0_gram28_run0 0 0 4 7 (-58946565276177) true = box13231_0_gram28_right := by decide +kernel

private def box13231_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram28_left.bind (run row13231Orientation.signs 5 0xa9b7b1a7a3b4ba749174))).map Grid.toRows)
private def box13231_0_gram29_run0 : Option (Grid 12) := box13231_0_gram29_run0Rows.map Grid.ofRows
private theorem box13231_0_gram29_run0_eq : (box13231_0_gram28_left.bind (run row13231Orientation.signs 5 0xa9b7b1a7a3b4ba749174)) = box13231_0_gram29_run0 := by decide +kernel

private theorem box13231_0_gram29_run : box13231_0_gram28_left.bind (run row13231Orientation.signs 5 0xa9b7b1a7a3b4ba749174) = box13231_0_gram29_run0 :=
  box13231_0_gram29_run0_eq

private def box13231_0_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram29_run0 0 0 3 4 (37428308195352) false).map Grid.toRows)
private def box13231_0_gram29_left : Option (Grid 12) := box13231_0_gram29_leftRows.map Grid.ofRows
private theorem box13231_0_gram29_left_eq : splitChild? row13231Orientation.signs box13231_0_gram29_run0 0 0 3 4 (37428308195352) false = box13231_0_gram29_left := by decide +kernel

private def box13231_0_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram29_run0 0 0 3 4 (37428308195352) true).map Grid.toRows)
private def box13231_0_gram29_right : Option (Grid 12) := box13231_0_gram29_rightRows.map Grid.ofRows
private theorem box13231_0_gram29_right_eq : splitChild? row13231Orientation.signs box13231_0_gram29_run0 0 0 3 4 (37428308195352) true = box13231_0_gram29_right := by decide +kernel

private def box13231_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram29_left.bind (run row13231Orientation.signs 27 0x54b360524071b397b943704350434071937454b37183a07381437043903151209384538454b370b3847384535143b0435043b0414031))).map Grid.toRows)
private def box13231_0_gram30_run0 : Option (Grid 12) := box13231_0_gram30_run0Rows.map Grid.ofRows
private theorem box13231_0_gram30_run0_eq : (box13231_0_gram29_left.bind (run row13231Orientation.signs 27 0x54b360524071b397b943704350434071937454b37183a07381437043903151209384538454b370b3847384535143b0435043b0414031)) = box13231_0_gram30_run0 := by decide +kernel

private theorem box13231_0_gram30_run : box13231_0_gram29_left.bind (run row13231Orientation.signs 27 0x54b360524071b397b943704350434071937454b37183a07381437043903151209384538454b370b3847384535143b0435043b0414031) = box13231_0_gram30_run0 :=
  box13231_0_gram30_run0_eq

private def box13231_0_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram30_run0 0 0 4 7 (-81614908877311) false).map Grid.toRows)
private def box13231_0_gram30_left : Option (Grid 12) := box13231_0_gram30_leftRows.map Grid.ofRows
private theorem box13231_0_gram30_left_eq : splitChild? row13231Orientation.signs box13231_0_gram30_run0 0 0 4 7 (-81614908877311) false = box13231_0_gram30_left := by decide +kernel

private def box13231_0_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram30_run0 0 0 4 7 (-81614908877311) true).map Grid.toRows)
private def box13231_0_gram30_right : Option (Grid 12) := box13231_0_gram30_rightRows.map Grid.ofRows
private theorem box13231_0_gram30_right_eq : splitChild? row13231Orientation.signs box13231_0_gram30_run0 0 0 4 7 (-81614908877311) true = box13231_0_gram30_right := by decide +kernel

private def box13231_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram30_left.bind (run row13231Orientation.signs 24 0x61206052a0715043a1b4538454b38453b3a7b6a45384a35454b3b143a5b7b3a7649792a6ba74a974a374b17451747543))).map Grid.toRows)
private def box13231_0_gram31_run0 : Option (Grid 12) := box13231_0_gram31_run0Rows.map Grid.ofRows
private theorem box13231_0_gram31_run0_eq : (box13231_0_gram30_left.bind (run row13231Orientation.signs 24 0x61206052a0715043a1b4538454b38453b3a7b6a45384a35454b3b143a5b7b3a7649792a6ba74a974a374b17451747543)) = box13231_0_gram31_run0 := by decide +kernel

private theorem box13231_0_gram31_run : box13231_0_gram30_left.bind (run row13231Orientation.signs 24 0x61206052a0715043a1b4538454b38453b3a7b6a45384a35454b3b143a5b7b3a7649792a6ba74a974a374b17451747543) = box13231_0_gram31_run0 :=
  box13231_0_gram31_run0_eq

private def box13231_0_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram31_run0 0 0 3 4 (25519093134631) false).map Grid.toRows)
private def box13231_0_gram31_left : Option (Grid 12) := box13231_0_gram31_leftRows.map Grid.ofRows
private theorem box13231_0_gram31_left_eq : splitChild? row13231Orientation.signs box13231_0_gram31_run0 0 0 3 4 (25519093134631) false = box13231_0_gram31_left := by decide +kernel

private def box13231_0_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram31_run0 0 0 3 4 (25519093134631) true).map Grid.toRows)
private def box13231_0_gram31_right : Option (Grid 12) := box13231_0_gram31_rightRows.map Grid.ofRows
private theorem box13231_0_gram31_right_eq : splitChild? row13231Orientation.signs box13231_0_gram31_run0 0 0 3 4 (25519093134631) true = box13231_0_gram31_right := by decide +kernel

private def box13231_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram31_left.bind (run row13231Orientation.signs 29 0x70969076607470439062605276a165a19071407176a0512064a8a5b75087a1b4a0b4619484737543b143914371435143b0438043704350434031))).map Grid.toRows)
private def box13231_0_gram32_run0 : Option (Grid 12) := box13231_0_gram32_run0Rows.map Grid.ofRows
private theorem box13231_0_gram32_run0_eq : (box13231_0_gram31_left.bind (run row13231Orientation.signs 29 0x70969076607470439062605276a165a19071407176a0512064a8a5b75087a1b4a0b4619484737543b143914371435143b0438043704350434031)) = box13231_0_gram32_run0 := by decide +kernel

private theorem box13231_0_gram32_run : box13231_0_gram31_left.bind (run row13231Orientation.signs 29 0x70969076607470439062605276a165a19071407176a0512064a8a5b75087a1b4a0b4619484737543b143914371435143b0438043704350434031) = box13231_0_gram32_run0 :=
  box13231_0_gram32_run0_eq

def box13231_0_gram32 : Tree 12 := .close 29 0x70969076607470439062605276a165a19071407176a0512064a8a5b75087a1b4a0b4619484737543b143914371435143b0438043704350434031
private theorem box13231_0_gram32_checked : box13231_0_gram32.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram31_left = true :=
  Tree.checkToFrom_close_eq box13231_0_gram32_run (by decide +kernel)

private def box13231_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram31_right.bind (run row13231Orientation.signs 26 0xa096609460a3a96290526052a25192b0b250215063b964a8b3a790a66394a074a3548473b94395435143b0439043704350434031))).map Grid.toRows)
private def box13231_0_gram33_run0 : Option (Grid 12) := box13231_0_gram33_run0Rows.map Grid.ofRows
private theorem box13231_0_gram33_run0_eq : (box13231_0_gram31_right.bind (run row13231Orientation.signs 26 0xa096609460a3a96290526052a25192b0b250215063b964a8b3a790a66394a074a3548473b94395435143b0439043704350434031)) = box13231_0_gram33_run0 := by decide +kernel

private theorem box13231_0_gram33_run : box13231_0_gram31_right.bind (run row13231Orientation.signs 26 0xa096609460a3a96290526052a25192b0b250215063b964a8b3a790a66394a074a3548473b94395435143b0439043704350434031) = box13231_0_gram33_run0 :=
  box13231_0_gram33_run0_eq

def box13231_0_gram33 : Tree 12 := .close 26 0xa096609460a3a96290526052a25192b0b250215063b964a8b3a790a66394a074a3548473b94395435143b0439043704350434031
private theorem box13231_0_gram33_checked : box13231_0_gram33.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram31_right = true :=
  Tree.checkToFrom_close_eq box13231_0_gram33_run (by decide +kernel)

def box13231_0_gram31 : Tree 12 := .split 24 0x61206052a0715043a1b4538454b38453b3a7b6a45384a35454b3b143a5b7b3a7649792a6ba74a974a374b17451747543 3 4 (25519093134631) box13231_0_gram32 box13231_0_gram33
private theorem box13231_0_gram31_checked : box13231_0_gram31.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram30_left = true :=
  Tree.checkToFrom_split_eq box13231_0_gram31_run box13231_0_gram31_left_eq box13231_0_gram31_right_eq box13231_0_gram32_checked box13231_0_gram33_checked

private def box13231_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram30_right.bind (run row13231Orientation.signs 23 0x9253954392434251329021504210409792a690a643855384a974937453745174a074907484739743704350434071))).map Grid.toRows)
private def box13231_0_gram34_run0 : Option (Grid 12) := box13231_0_gram34_run0Rows.map Grid.ofRows
private theorem box13231_0_gram34_run0_eq : (box13231_0_gram30_right.bind (run row13231Orientation.signs 23 0x9253954392434251329021504210409792a690a643855384a974937453745174a074907484739743704350434071)) = box13231_0_gram34_run0 := by decide +kernel

private theorem box13231_0_gram34_run : box13231_0_gram30_right.bind (run row13231Orientation.signs 23 0x9253954392434251329021504210409792a690a643855384a974937453745174a074907484739743704350434071) = box13231_0_gram34_run0 :=
  box13231_0_gram34_run0_eq

def box13231_0_gram34 : Tree 12 := .close 23 0x9253954392434251329021504210409792a690a643855384a974937453745174a074907484739743704350434071
private theorem box13231_0_gram34_checked : box13231_0_gram34.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram30_right = true :=
  Tree.checkToFrom_close_eq box13231_0_gram34_run (by decide +kernel)

def box13231_0_gram30 : Tree 12 := .split 27 0x54b360524071b397b943704350434071937454b37183a07381437043903151209384538454b370b3847384535143b0435043b0414031 4 7 (-81614908877311) box13231_0_gram31 box13231_0_gram34
private theorem box13231_0_gram30_checked : box13231_0_gram30.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram29_left = true :=
  Tree.checkToFrom_split_eq box13231_0_gram30_run box13231_0_gram30_left_eq box13231_0_gram30_right_eq box13231_0_gram31_checked box13231_0_gram34_checked

private def box13231_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram29_right.bind (run row13231Orientation.signs 15 0x6052504354b3b3a7a35454b35140a5b7a374845375435043a04190414031))).map Grid.toRows)
private def box13231_0_gram35_run0 : Option (Grid 12) := box13231_0_gram35_run0Rows.map Grid.ofRows
private theorem box13231_0_gram35_run0_eq : (box13231_0_gram29_right.bind (run row13231Orientation.signs 15 0x6052504354b3b3a7a35454b35140a5b7a374845375435043a04190414031)) = box13231_0_gram35_run0 := by decide +kernel

private theorem box13231_0_gram35_run : box13231_0_gram29_right.bind (run row13231Orientation.signs 15 0x6052504354b3b3a7a35454b35140a5b7a374845375435043a04190414031) = box13231_0_gram35_run0 :=
  box13231_0_gram35_run0_eq

private def box13231_0_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram35_run0 0 0 4 7 (-81614908877311) false).map Grid.toRows)
private def box13231_0_gram35_left : Option (Grid 12) := box13231_0_gram35_leftRows.map Grid.ofRows
private theorem box13231_0_gram35_left_eq : splitChild? row13231Orientation.signs box13231_0_gram35_run0 0 0 4 7 (-81614908877311) false = box13231_0_gram35_left := by decide +kernel

private def box13231_0_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram35_run0 0 0 4 7 (-81614908877311) true).map Grid.toRows)
private def box13231_0_gram35_right : Option (Grid 12) := box13231_0_gram35_rightRows.map Grid.ofRows
private theorem box13231_0_gram35_right_eq : splitChild? row13231Orientation.signs box13231_0_gram35_run0 0 0 4 7 (-81614908877311) true = box13231_0_gram35_right := by decide +kernel

private def box13231_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram35_left.bind (run row13231Orientation.signs 32 0x9721724072302130321032b9b3a792a642a6a29692857285a3b4a354b254825454b39543a25142502150a5b7b3a7a35454b342b37543514350434251b3a7a3b454b35143b3a7a354a5b76497a1b4b9a49384ba74a974a374b17491748473754371437043))).map Grid.toRows)
private def box13231_0_gram36_run0 : Option (Grid 12) := box13231_0_gram36_run0Rows.map Grid.ofRows
private theorem box13231_0_gram36_run0_eq : (box13231_0_gram35_left.bind (run row13231Orientation.signs 32 0x9721724072302130321032b9b3a792a642a6a29692857285a3b4a354b254825454b39543a25142502150a5b7b3a7a35454b342b37543514350434251b3a7a3b454b35143b3a7a354a5b76497a1b4b9a49384ba74a974a374b17491748473754371437043)) = box13231_0_gram36_run0 := by decide +kernel

private def box13231_0_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram36_run0.bind (run row13231Orientation.signs 18 0x9721724072302130321032b9b3a792a642a6a29692857285a3b4a354b254825454b39543))).map Grid.toRows)
private def box13231_0_gram36_run32 : Option (Grid 12) := box13231_0_gram36_run32Rows.map Grid.ofRows
private theorem box13231_0_gram36_run32_eq : (box13231_0_gram36_run0.bind (run row13231Orientation.signs 18 0x9721724072302130321032b9b3a792a642a6a29692857285a3b4a354b254825454b39543)) = box13231_0_gram36_run32 := by decide +kernel

private theorem box13231_0_gram36_run : box13231_0_gram35_left.bind (run row13231Orientation.signs 50 0x9721724072302130321032b9b3a792a642a6a29692857285a3b4a354b254825454b39543a25142502150a5b7b3a7a35454b342b37543514350434251b3a7a3b454b35143b3a7a354a5b76497a1b4b9a49384ba74a974a374b17491748473754371437043) = box13231_0_gram36_run32 :=
  run_from_eq row13231Orientation.signs 32 18 0x9721724072302130321032b9b3a792a642a6a29692857285a3b4a354b254825454b39543a25142502150a5b7b3a7a35454b342b37543514350434251b3a7a3b454b35143b3a7a354a5b76497a1b4b9a49384ba74a974a374b17491748473754371437043 box13231_0_gram36_run0_eq (box13231_0_gram36_run32_eq)

def box13231_0_gram36 : Tree 12 := .close 50 0x9721724072302130321032b9b3a792a642a6a29692857285a3b4a354b254825454b39543a25142502150a5b7b3a7a35454b342b37543514350434251b3a7a3b454b35143b3a7a354a5b76497a1b4b9a49384ba74a974a374b17491748473754371437043
private theorem box13231_0_gram36_checked : box13231_0_gram36.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram35_left = true :=
  Tree.checkToFrom_close_eq box13231_0_gram36_run (by decide +kernel)

private def box13231_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram35_right.bind (run row13231Orientation.signs 32 0x709470939062927172a0917021509740934051a8a5b760a772a690a670a6a09676a49374917471837543814351435043769064a892a690a6a29693845384a974a074907484737043))).map Grid.toRows)
private def box13231_0_gram37_run0 : Option (Grid 12) := box13231_0_gram37_run0Rows.map Grid.ofRows
private theorem box13231_0_gram37_run0_eq : (box13231_0_gram35_right.bind (run row13231Orientation.signs 32 0x709470939062927172a0917021509740934051a8a5b760a772a690a670a6a09676a49374917471837543814351435043769064a892a690a6a29693845384a974a074907484737043)) = box13231_0_gram37_run0 := by decide +kernel

private def box13231_0_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram37_run0.bind (run row13231Orientation.signs 4 0x7094709390629271))).map Grid.toRows)
private def box13231_0_gram37_run32 : Option (Grid 12) := box13231_0_gram37_run32Rows.map Grid.ofRows
private theorem box13231_0_gram37_run32_eq : (box13231_0_gram37_run0.bind (run row13231Orientation.signs 4 0x7094709390629271)) = box13231_0_gram37_run32 := by decide +kernel

private theorem box13231_0_gram37_run : box13231_0_gram35_right.bind (run row13231Orientation.signs 36 0x709470939062927172a0917021509740934051a8a5b760a772a690a670a6a09676a49374917471837543814351435043769064a892a690a6a29693845384a974a074907484737043) = box13231_0_gram37_run32 :=
  run_from_eq row13231Orientation.signs 32 4 0x709470939062927172a0917021509740934051a8a5b760a772a690a670a6a09676a49374917471837543814351435043769064a892a690a6a29693845384a974a074907484737043 box13231_0_gram37_run0_eq (box13231_0_gram37_run32_eq)

def box13231_0_gram37 : Tree 12 := .close 36 0x709470939062927172a0917021509740934051a8a5b760a772a690a670a6a09676a49374917471837543814351435043769064a892a690a6a29693845384a974a074907484737043
private theorem box13231_0_gram37_checked : box13231_0_gram37.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram35_right = true :=
  Tree.checkToFrom_close_eq box13231_0_gram37_run (by decide +kernel)

def box13231_0_gram35 : Tree 12 := .split 15 0x6052504354b3b3a7a35454b35140a5b7a374845375435043a04190414031 4 7 (-81614908877311) box13231_0_gram36 box13231_0_gram37
private theorem box13231_0_gram35_checked : box13231_0_gram35.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram29_right = true :=
  Tree.checkToFrom_split_eq box13231_0_gram35_run box13231_0_gram35_left_eq box13231_0_gram35_right_eq box13231_0_gram36_checked box13231_0_gram37_checked

def box13231_0_gram29 : Tree 12 := .split 5 0xa9b7b1a7a3b4ba749174 3 4 (37428308195352) box13231_0_gram30 box13231_0_gram35
private theorem box13231_0_gram29_checked : box13231_0_gram29.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram28_left = true :=
  Tree.checkToFrom_split_eq box13231_0_gram29_run box13231_0_gram29_left_eq box13231_0_gram29_right_eq box13231_0_gram30_checked box13231_0_gram35_checked

private def box13231_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram28_right.bind (run row13231Orientation.signs 10 0x83748473845374ba439793845384ba7453748473))).map Grid.toRows)
private def box13231_0_gram38_run0 : Option (Grid 12) := box13231_0_gram38_run0Rows.map Grid.ofRows
private theorem box13231_0_gram38_run0_eq : (box13231_0_gram28_right.bind (run row13231Orientation.signs 10 0x83748473845374ba439793845384ba7453748473)) = box13231_0_gram38_run0 := by decide +kernel

private theorem box13231_0_gram38_run : box13231_0_gram28_right.bind (run row13231Orientation.signs 10 0x83748473845374ba439793845384ba7453748473) = box13231_0_gram38_run0 :=
  box13231_0_gram38_run0_eq

def box13231_0_gram38 : Tree 12 := .close 10 0x83748473845374ba439793845384ba7453748473
private theorem box13231_0_gram38_checked : box13231_0_gram38.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram28_right = true :=
  Tree.checkToFrom_close_eq box13231_0_gram38_run (by decide +kernel)

def box13231_0_gram28 : Tree 12 := .split 2 0x54b38453 4 7 (-58946565276177) box13231_0_gram29 box13231_0_gram38
private theorem box13231_0_gram28_checked : box13231_0_gram28.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram27_left = true :=
  Tree.checkToFrom_split_eq box13231_0_gram28_run box13231_0_gram28_left_eq box13231_0_gram28_right_eq box13231_0_gram29_checked box13231_0_gram38_checked

private theorem box13231_0_gram39_run : box13231_0_gram27_right.bind (run row13231Orientation.signs 0 0x0) = box13231_0_gram27_right :=
  run_from_zero row13231Orientation.signs 0 box13231_0_gram27_right

private def box13231_0_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram27_right 0 0 4 7 (-58946565276177) false).map Grid.toRows)
private def box13231_0_gram39_left : Option (Grid 12) := box13231_0_gram39_leftRows.map Grid.ofRows
private theorem box13231_0_gram39_left_eq : splitChild? row13231Orientation.signs box13231_0_gram27_right 0 0 4 7 (-58946565276177) false = box13231_0_gram39_left := by decide +kernel

private def box13231_0_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram27_right 0 0 4 7 (-58946565276177) true).map Grid.toRows)
private def box13231_0_gram39_right : Option (Grid 12) := box13231_0_gram39_rightRows.map Grid.ofRows
private theorem box13231_0_gram39_right_eq : splitChild? row13231Orientation.signs box13231_0_gram27_right 0 0 4 7 (-58946565276177) true = box13231_0_gram39_right := by decide +kernel

private def box13231_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram39_left.bind (run row13231Orientation.signs 4 0xb041a9b7b1a7ba74))).map Grid.toRows)
private def box13231_0_gram40_run0 : Option (Grid 12) := box13231_0_gram40_run0Rows.map Grid.ofRows
private theorem box13231_0_gram40_run0_eq : (box13231_0_gram39_left.bind (run row13231Orientation.signs 4 0xb041a9b7b1a7ba74)) = box13231_0_gram40_run0 := by decide +kernel

private theorem box13231_0_gram40_run : box13231_0_gram39_left.bind (run row13231Orientation.signs 4 0xb041a9b7b1a7ba74) = box13231_0_gram40_run0 :=
  box13231_0_gram40_run0_eq

private def box13231_0_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram40_run0 0 0 3 4 (85065168438236) false).map Grid.toRows)
private def box13231_0_gram40_left : Option (Grid 12) := box13231_0_gram40_leftRows.map Grid.ofRows
private theorem box13231_0_gram40_left_eq : splitChild? row13231Orientation.signs box13231_0_gram40_run0 0 0 3 4 (85065168438236) false = box13231_0_gram40_left := by decide +kernel

private def box13231_0_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram40_run0 0 0 3 4 (85065168438236) true).map Grid.toRows)
private def box13231_0_gram40_right : Option (Grid 12) := box13231_0_gram40_rightRows.map Grid.ofRows
private theorem box13231_0_gram40_right_eq : splitChild? row13231Orientation.signs box13231_0_gram40_run0 0 0 3 4 (85065168438236) true = box13231_0_gram40_right := by decide +kernel

private def box13231_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram40_left.bind (run row13231Orientation.signs 5 0x72304210b04370434031))).map Grid.toRows)
private def box13231_0_gram41_run0 : Option (Grid 12) := box13231_0_gram41_run0Rows.map Grid.ofRows
private theorem box13231_0_gram41_run0_eq : (box13231_0_gram40_left.bind (run row13231Orientation.signs 5 0x72304210b04370434031)) = box13231_0_gram41_run0 := by decide +kernel

private theorem box13231_0_gram41_run : box13231_0_gram40_left.bind (run row13231Orientation.signs 5 0x72304210b04370434031) = box13231_0_gram41_run0 :=
  box13231_0_gram41_run0_eq

private def box13231_0_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram41_run0 0 0 4 7 (-81614908877311) false).map Grid.toRows)
private def box13231_0_gram41_left : Option (Grid 12) := box13231_0_gram41_leftRows.map Grid.ofRows
private theorem box13231_0_gram41_left_eq : splitChild? row13231Orientation.signs box13231_0_gram41_run0 0 0 4 7 (-81614908877311) false = box13231_0_gram41_left := by decide +kernel

private def box13231_0_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram41_run0 0 0 4 7 (-81614908877311) true).map Grid.toRows)
private def box13231_0_gram41_right : Option (Grid 12) := box13231_0_gram41_rightRows.map Grid.ofRows
private theorem box13231_0_gram41_right_eq : splitChild? row13231Orientation.signs box13231_0_gram41_run0 0 0 4 7 (-81614908877311) true = box13231_0_gram41_right := by decide +kernel

private def box13231_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram41_left.bind (run row13231Orientation.signs 10 0xb3a7a3b454b3b3a7a37492a6a3b4b9a4ba74a974))).map Grid.toRows)
private def box13231_0_gram42_run0 : Option (Grid 12) := box13231_0_gram42_run0Rows.map Grid.ofRows
private theorem box13231_0_gram42_run0_eq : (box13231_0_gram41_left.bind (run row13231Orientation.signs 10 0xb3a7a3b454b3b3a7a37492a6a3b4b9a4ba74a974)) = box13231_0_gram42_run0 := by decide +kernel

private theorem box13231_0_gram42_run : box13231_0_gram41_left.bind (run row13231Orientation.signs 10 0xb3a7a3b454b3b3a7a37492a6a3b4b9a4ba74a974) = box13231_0_gram42_run0 :=
  box13231_0_gram42_run0_eq

private def box13231_0_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram42_run0 0 0 3 4 (73155953377515) false).map Grid.toRows)
private def box13231_0_gram42_left : Option (Grid 12) := box13231_0_gram42_leftRows.map Grid.ofRows
private theorem box13231_0_gram42_left_eq : splitChild? row13231Orientation.signs box13231_0_gram42_run0 0 0 3 4 (73155953377515) false = box13231_0_gram42_left := by decide +kernel

private def box13231_0_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram42_run0 0 0 3 4 (73155953377515) true).map Grid.toRows)
private def box13231_0_gram42_right : Option (Grid 12) := box13231_0_gram42_rightRows.map Grid.ofRows
private theorem box13231_0_gram42_right_eq : splitChild? row13231Orientation.signs box13231_0_gram42_run0 0 0 3 4 (73155953377515) true = box13231_0_gram42_right := by decide +kernel

private def box13231_0_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram42_left.bind (run row13231Orientation.signs 14 0xa296a2b392b3b25332b0b250b3a7a3949384a3748473b04350434031))).map Grid.toRows)
private def box13231_0_gram43_run0 : Option (Grid 12) := box13231_0_gram43_run0Rows.map Grid.ofRows
private theorem box13231_0_gram43_run0_eq : (box13231_0_gram42_left.bind (run row13231Orientation.signs 14 0xa296a2b392b3b25332b0b250b3a7a3949384a3748473b04350434031)) = box13231_0_gram43_run0 := by decide +kernel

private theorem box13231_0_gram43_run : box13231_0_gram42_left.bind (run row13231Orientation.signs 14 0xa296a2b392b3b25332b0b250b3a7a3949384a3748473b04350434031) = box13231_0_gram43_run0 :=
  box13231_0_gram43_run0_eq

def box13231_0_gram43 : Tree 12 := .close 14 0xa296a2b392b3b25332b0b250b3a7a3949384a3748473b04350434031
private theorem box13231_0_gram43_checked : box13231_0_gram43.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram42_left = true :=
  Tree.checkToFrom_close_eq box13231_0_gram43_run (by decide +kernel)

private def box13231_0_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram42_right.bind (run row13231Orientation.signs 14 0xa296a2b392b3b25332b0b250b3a7a3b49384a3748473b04350434031))).map Grid.toRows)
private def box13231_0_gram44_run0 : Option (Grid 12) := box13231_0_gram44_run0Rows.map Grid.ofRows
private theorem box13231_0_gram44_run0_eq : (box13231_0_gram42_right.bind (run row13231Orientation.signs 14 0xa296a2b392b3b25332b0b250b3a7a3b49384a3748473b04350434031)) = box13231_0_gram44_run0 := by decide +kernel

private theorem box13231_0_gram44_run : box13231_0_gram42_right.bind (run row13231Orientation.signs 14 0xa296a2b392b3b25332b0b250b3a7a3b49384a3748473b04350434031) = box13231_0_gram44_run0 :=
  box13231_0_gram44_run0_eq

def box13231_0_gram44 : Tree 12 := .close 14 0xa296a2b392b3b25332b0b250b3a7a3b49384a3748473b04350434031
private theorem box13231_0_gram44_checked : box13231_0_gram44.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram42_right = true :=
  Tree.checkToFrom_close_eq box13231_0_gram44_run (by decide +kernel)

def box13231_0_gram42 : Tree 12 := .split 10 0xb3a7a3b454b3b3a7a37492a6a3b4b9a4ba74a974 3 4 (73155953377515) box13231_0_gram43 box13231_0_gram44
private theorem box13231_0_gram42_checked : box13231_0_gram42.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram41_left = true :=
  Tree.checkToFrom_split_eq box13231_0_gram42_run box13231_0_gram42_left_eq box13231_0_gram42_right_eq box13231_0_gram43_checked box13231_0_gram44_checked

private def box13231_0_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram41_right.bind (run row13231Orientation.signs 23 0x92a6a2b392b3b2533240b3a742a6a296a394a3749374927172a0a296a3b4a0b49384ba74a9749174847371437043))).map Grid.toRows)
private def box13231_0_gram45_run0 : Option (Grid 12) := box13231_0_gram45_run0Rows.map Grid.ofRows
private theorem box13231_0_gram45_run0_eq : (box13231_0_gram41_right.bind (run row13231Orientation.signs 23 0x92a6a2b392b3b2533240b3a742a6a296a394a3749374927172a0a296a3b4a0b49384ba74a9749174847371437043)) = box13231_0_gram45_run0 := by decide +kernel

private theorem box13231_0_gram45_run : box13231_0_gram41_right.bind (run row13231Orientation.signs 23 0x92a6a2b392b3b2533240b3a742a6a296a394a3749374927172a0a296a3b4a0b49384ba74a9749174847371437043) = box13231_0_gram45_run0 :=
  box13231_0_gram45_run0_eq

def box13231_0_gram45 : Tree 12 := .close 23 0x92a6a2b392b3b2533240b3a742a6a296a394a3749374927172a0a296a3b4a0b49384ba74a9749174847371437043
private theorem box13231_0_gram45_checked : box13231_0_gram45.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram41_right = true :=
  Tree.checkToFrom_close_eq box13231_0_gram45_run (by decide +kernel)

def box13231_0_gram41 : Tree 12 := .split 5 0x72304210b04370434031 4 7 (-81614908877311) box13231_0_gram42 box13231_0_gram45
private theorem box13231_0_gram41_checked : box13231_0_gram41.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram40_left = true :=
  Tree.checkToFrom_split_eq box13231_0_gram41_run box13231_0_gram41_left_eq box13231_0_gram41_right_eq box13231_0_gram42_checked box13231_0_gram45_checked

private def box13231_0_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram40_right.bind (run row13231Orientation.signs 10 0x4031431070838043403143104031431084734031))).map Grid.toRows)
private def box13231_0_gram46_run0 : Option (Grid 12) := box13231_0_gram46_run0Rows.map Grid.ofRows
private theorem box13231_0_gram46_run0_eq : (box13231_0_gram40_right.bind (run row13231Orientation.signs 10 0x4031431070838043403143104031431084734031)) = box13231_0_gram46_run0 := by decide +kernel

private theorem box13231_0_gram46_run : box13231_0_gram40_right.bind (run row13231Orientation.signs 10 0x4031431070838043403143104031431084734031) = box13231_0_gram46_run0 :=
  box13231_0_gram46_run0_eq

private def box13231_0_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram46_run0 0 0 4 7 (-81614908877311) false).map Grid.toRows)
private def box13231_0_gram46_left : Option (Grid 12) := box13231_0_gram46_leftRows.map Grid.ofRows
private theorem box13231_0_gram46_left_eq : splitChild? row13231Orientation.signs box13231_0_gram46_run0 0 0 4 7 (-81614908877311) false = box13231_0_gram46_left := by decide +kernel

private def box13231_0_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_0_gram46_run0 0 0 4 7 (-81614908877311) true).map Grid.toRows)
private def box13231_0_gram46_right : Option (Grid 12) := box13231_0_gram46_rightRows.map Grid.ofRows
private theorem box13231_0_gram46_right_eq : splitChild? row13231Orientation.signs box13231_0_gram46_run0 0 0 4 7 (-81614908877311) true = box13231_0_gram46_right := by decide +kernel

private def box13231_0_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram46_left.bind (run row13231Orientation.signs 17 0x3120219792a672a0a2307230a296a0b4ba74a974a3749174b0747143b04370434310))).map Grid.toRows)
private def box13231_0_gram47_run0 : Option (Grid 12) := box13231_0_gram47_run0Rows.map Grid.ofRows
private theorem box13231_0_gram47_run0_eq : (box13231_0_gram46_left.bind (run row13231Orientation.signs 17 0x3120219792a672a0a2307230a296a0b4ba74a974a3749174b0747143b04370434310)) = box13231_0_gram47_run0 := by decide +kernel

private theorem box13231_0_gram47_run : box13231_0_gram46_left.bind (run row13231Orientation.signs 17 0x3120219792a672a0a2307230a296a0b4ba74a974a3749174b0747143b04370434310) = box13231_0_gram47_run0 :=
  box13231_0_gram47_run0_eq

def box13231_0_gram47 : Tree 12 := .close 17 0x3120219792a672a0a2307230a296a0b4ba74a974a3749174b0747143b04370434310
private theorem box13231_0_gram47_checked : box13231_0_gram47.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram46_left = true :=
  Tree.checkToFrom_close_eq box13231_0_gram47_run (by decide +kernel)

private def box13231_0_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram46_right.bind (run row13231Orientation.signs 18 0x3120219792a69174714372a0a2307230a296a0b4a3949384ba74a974b0748473b0437043))).map Grid.toRows)
private def box13231_0_gram48_run0 : Option (Grid 12) := box13231_0_gram48_run0Rows.map Grid.ofRows
private theorem box13231_0_gram48_run0_eq : (box13231_0_gram46_right.bind (run row13231Orientation.signs 18 0x3120219792a69174714372a0a2307230a296a0b4a3949384ba74a974b0748473b0437043)) = box13231_0_gram48_run0 := by decide +kernel

private theorem box13231_0_gram48_run : box13231_0_gram46_right.bind (run row13231Orientation.signs 18 0x3120219792a69174714372a0a2307230a296a0b4a3949384ba74a974b0748473b0437043) = box13231_0_gram48_run0 :=
  box13231_0_gram48_run0_eq

def box13231_0_gram48 : Tree 12 := .close 18 0x3120219792a69174714372a0a2307230a296a0b4a3949384ba74a974b0748473b0437043
private theorem box13231_0_gram48_checked : box13231_0_gram48.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram46_right = true :=
  Tree.checkToFrom_close_eq box13231_0_gram48_run (by decide +kernel)

def box13231_0_gram46 : Tree 12 := .split 10 0x4031431070838043403143104031431084734031 4 7 (-81614908877311) box13231_0_gram47 box13231_0_gram48
private theorem box13231_0_gram46_checked : box13231_0_gram46.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram40_right = true :=
  Tree.checkToFrom_split_eq box13231_0_gram46_run box13231_0_gram46_left_eq box13231_0_gram46_right_eq box13231_0_gram47_checked box13231_0_gram48_checked

def box13231_0_gram40 : Tree 12 := .split 4 0xb041a9b7b1a7ba74 3 4 (85065168438236) box13231_0_gram41 box13231_0_gram46
private theorem box13231_0_gram40_checked : box13231_0_gram40.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram39_left = true :=
  Tree.checkToFrom_split_eq box13231_0_gram40_run box13231_0_gram40_left_eq box13231_0_gram40_right_eq box13231_0_gram41_checked box13231_0_gram46_checked

private def box13231_0_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_0_gram39_right.bind (run row13231Orientation.signs 3 0xba7474baba74))).map Grid.toRows)
private def box13231_0_gram49_run0 : Option (Grid 12) := box13231_0_gram49_run0Rows.map Grid.ofRows
private theorem box13231_0_gram49_run0_eq : (box13231_0_gram39_right.bind (run row13231Orientation.signs 3 0xba7474baba74)) = box13231_0_gram49_run0 := by decide +kernel

private theorem box13231_0_gram49_run : box13231_0_gram39_right.bind (run row13231Orientation.signs 3 0xba7474baba74) = box13231_0_gram49_run0 :=
  box13231_0_gram49_run0_eq

def box13231_0_gram49 : Tree 12 := .close 3 0xba7474baba74
private theorem box13231_0_gram49_checked : box13231_0_gram49.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram39_right = true :=
  Tree.checkToFrom_close_eq box13231_0_gram49_run (by decide +kernel)

def box13231_0_gram39 : Tree 12 := .split 0 0x0 4 7 (-58946565276177) box13231_0_gram40 box13231_0_gram49
private theorem box13231_0_gram39_checked : box13231_0_gram39.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram27_right = true :=
  Tree.checkToFrom_split_eq box13231_0_gram39_run box13231_0_gram39_left_eq box13231_0_gram39_right_eq box13231_0_gram40_checked box13231_0_gram49_checked

def box13231_0_gram27 : Tree 12 := .split 0 0x0 3 4 (61246738316794) box13231_0_gram28 box13231_0_gram39
theorem box13231_0_gram27_checked : box13231_0_gram27.checkToFrom row13231Orientation.signs (fun _ => false) box13231_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box13231_0_gram27_run box13231_0_gram27_left_eq box13231_0_gram27_right_eq box13231_0_gram28_checked box13231_0_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
