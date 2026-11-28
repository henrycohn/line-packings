module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box04.Bounds

/-! # Gram checks for row 13231 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13231_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram1_left.bind (run row13231Orientation.signs 2 0x64977584))).map Grid.toRows)
private def box13231_4_gram2_run0 : Option (Grid 12) := box13231_4_gram2_run0Rows.map Grid.ofRows
private theorem box13231_4_gram2_run0_eq : (box13231_4_gram1_left.bind (run row13231Orientation.signs 2 0x64977584)) = box13231_4_gram2_run0 := by decide +kernel

private theorem box13231_4_gram2_run : box13231_4_gram1_left.bind (run row13231Orientation.signs 2 0x64977584) = box13231_4_gram2_run0 :=
  box13231_4_gram2_run0_eq

private def box13231_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram2_run0 0 0 3 4 (64837470614226) false).map Grid.toRows)
private def box13231_4_gram2_left : Option (Grid 12) := box13231_4_gram2_leftRows.map Grid.ofRows
private theorem box13231_4_gram2_left_eq : splitChild? row13231Orientation.signs box13231_4_gram2_run0 0 0 3 4 (64837470614226) false = box13231_4_gram2_left := by decide +kernel

private def box13231_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram2_run0 0 0 3 4 (64837470614226) true).map Grid.toRows)
private def box13231_4_gram2_right : Option (Grid 12) := box13231_4_gram2_rightRows.map Grid.ofRows
private theorem box13231_4_gram2_right_eq : splitChild? row13231Orientation.signs box13231_4_gram2_run0 0 0 3 4 (64837470614226) true = box13231_4_gram2_right := by decide +kernel

private def box13231_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram2_left.bind (run row13231Orientation.signs 4 0xb053504354b34031))).map Grid.toRows)
private def box13231_4_gram3_run0 : Option (Grid 12) := box13231_4_gram3_run0Rows.map Grid.ofRows
private theorem box13231_4_gram3_run0_eq : (box13231_4_gram2_left.bind (run row13231Orientation.signs 4 0xb053504354b34031)) = box13231_4_gram3_run0 := by decide +kernel

private theorem box13231_4_gram3_run : box13231_4_gram2_left.bind (run row13231Orientation.signs 4 0xb053504354b34031) = box13231_4_gram3_run0 :=
  box13231_4_gram3_run0_eq

private def box13231_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram3_run0 0 0 4 7 (-139278035364633) false).map Grid.toRows)
private def box13231_4_gram3_left : Option (Grid 12) := box13231_4_gram3_leftRows.map Grid.ofRows
private theorem box13231_4_gram3_left_eq : splitChild? row13231Orientation.signs box13231_4_gram3_run0 0 0 4 7 (-139278035364633) false = box13231_4_gram3_left := by decide +kernel

private def box13231_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram3_run0 0 0 4 7 (-139278035364633) true).map Grid.toRows)
private def box13231_4_gram3_right : Option (Grid 12) := box13231_4_gram3_rightRows.map Grid.ofRows
private theorem box13231_4_gram3_right_eq : splitChild? row13231Orientation.signs box13231_4_gram3_run0 0 0 4 7 (-139278035364633) true = box13231_4_gram3_right := by decide +kernel

private def box13231_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram3_left.bind (run row13231Orientation.signs 7 0x76a4619464979374917481748473))).map Grid.toRows)
private def box13231_4_gram4_run0 : Option (Grid 12) := box13231_4_gram4_run0Rows.map Grid.ofRows
private theorem box13231_4_gram4_run0_eq : (box13231_4_gram3_left.bind (run row13231Orientation.signs 7 0x76a4619464979374917481748473)) = box13231_4_gram4_run0 := by decide +kernel

private theorem box13231_4_gram4_run : box13231_4_gram3_left.bind (run row13231Orientation.signs 7 0x76a4619464979374917481748473) = box13231_4_gram4_run0 :=
  box13231_4_gram4_run0_eq

private def box13231_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram4_run0 0 0 3 4 (41371205271068) false).map Grid.toRows)
private def box13231_4_gram4_left : Option (Grid 12) := box13231_4_gram4_leftRows.map Grid.ofRows
private theorem box13231_4_gram4_left_eq : splitChild? row13231Orientation.signs box13231_4_gram4_run0 0 0 3 4 (41371205271068) false = box13231_4_gram4_left := by decide +kernel

private def box13231_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram4_run0 0 0 3 4 (41371205271068) true).map Grid.toRows)
private def box13231_4_gram4_right : Option (Grid 12) := box13231_4_gram4_rightRows.map Grid.ofRows
private theorem box13231_4_gram4_right_eq : splitChild? row13231Orientation.signs box13231_4_gram4_run0 0 0 3 4 (41371205271068) true = box13231_4_gram4_right := by decide +kernel

private def box13231_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram4_left.bind (run row13231Orientation.signs 32 0x408770969076708490748073605276a165a16071706161706197605276a165a161706130605276a161305120619765a4605276a16130a5b465a454b351435043605263b9b387a5b465a4538454b3b843504365a15120b387a5b45384708454b37183b843814351438043903163a7b8a4b6a4a584a3845384ba7454b37483847393414031))).map Grid.toRows)
private def box13231_4_gram5_run0 : Option (Grid 12) := box13231_4_gram5_run0Rows.map Grid.ofRows
private theorem box13231_4_gram5_run0_eq : (box13231_4_gram4_left.bind (run row13231Orientation.signs 32 0x408770969076708490748073605276a165a16071706161706197605276a165a161706130605276a161305120619765a4605276a16130a5b465a454b351435043605263b9b387a5b465a4538454b3b843504365a15120b387a5b45384708454b37183b843814351438043903163a7b8a4b6a4a584a3845384ba7454b37483847393414031)) = box13231_4_gram5_run0 := by decide +kernel

private def box13231_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram5_run0.bind (run row13231Orientation.signs 32 0x408770969076708490748073605276a165a16071706161706197605276a165a161706130605276a161305120619765a4605276a16130a5b465a454b351435043605263b9))).map Grid.toRows)
private def box13231_4_gram5_run32 : Option (Grid 12) := box13231_4_gram5_run32Rows.map Grid.ofRows
private theorem box13231_4_gram5_run32_eq : (box13231_4_gram5_run0.bind (run row13231Orientation.signs 32 0x408770969076708490748073605276a165a16071706161706197605276a165a161706130605276a161305120619765a4605276a16130a5b465a454b351435043605263b9)) = box13231_4_gram5_run32 := by decide +kernel

private def box13231_4_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram5_run32.bind (run row13231Orientation.signs 2 0x40877096))).map Grid.toRows)
private def box13231_4_gram5_run64 : Option (Grid 12) := box13231_4_gram5_run64Rows.map Grid.ofRows
private theorem box13231_4_gram5_run64_eq : (box13231_4_gram5_run32.bind (run row13231Orientation.signs 2 0x40877096)) = box13231_4_gram5_run64 := by decide +kernel

private theorem box13231_4_gram5_run : box13231_4_gram4_left.bind (run row13231Orientation.signs 66 0x408770969076708490748073605276a165a16071706161706197605276a165a161706130605276a161305120619765a4605276a16130a5b465a454b351435043605263b9b387a5b465a4538454b3b843504365a15120b387a5b45384708454b37183b843814351438043903163a7b8a4b6a4a584a3845384ba7454b37483847393414031) = box13231_4_gram5_run64 :=
  run_from_eq row13231Orientation.signs 32 34 0x408770969076708490748073605276a165a16071706161706197605276a165a161706130605276a161305120619765a4605276a16130a5b465a454b351435043605263b9b387a5b465a4538454b3b843504365a15120b387a5b45384708454b37183b843814351438043903163a7b8a4b6a4a584a3845384ba7454b37483847393414031 box13231_4_gram5_run0_eq (run_from_eq row13231Orientation.signs 32 2 0x408770969076708490748073605276a165a16071706161706197605276a165a161706130605276a161305120619765a4605276a16130a5b465a454b351435043605263b9 box13231_4_gram5_run32_eq (box13231_4_gram5_run64_eq))

def box13231_4_gram5 : Tree 12 := .close 66 0x408770969076708490748073605276a165a16071706161706197605276a165a161706130605276a161305120619765a4605276a16130a5b465a454b351435043605263b9b387a5b465a4538454b3b843504365a15120b387a5b45384708454b37183b843814351438043903163a7b8a4b6a4a584a3845384ba7454b37483847393414031
private theorem box13231_4_gram5_checked : box13231_4_gram5.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box13231_4_gram5_run (by decide +kernel)

private def box13231_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram4_right.bind (run row13231Orientation.signs 32 0x70969076605276a19071607161706094a184708465b3718381438043704350436052903163b963a7b6a476a4a384938453845084ba74937454b37483847380434031))).map Grid.toRows)
private def box13231_4_gram6_run0 : Option (Grid 12) := box13231_4_gram6_run0Rows.map Grid.ofRows
private theorem box13231_4_gram6_run0_eq : (box13231_4_gram4_right.bind (run row13231Orientation.signs 32 0x70969076605276a19071607161706094a184708465b3718381438043704350436052903163b963a7b6a476a4a384938453845084ba74937454b37483847380434031)) = box13231_4_gram6_run0 := by decide +kernel

private def box13231_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram6_run0.bind (run row13231Orientation.signs 1 0x7096))).map Grid.toRows)
private def box13231_4_gram6_run32 : Option (Grid 12) := box13231_4_gram6_run32Rows.map Grid.ofRows
private theorem box13231_4_gram6_run32_eq : (box13231_4_gram6_run0.bind (run row13231Orientation.signs 1 0x7096)) = box13231_4_gram6_run32 := by decide +kernel

private theorem box13231_4_gram6_run : box13231_4_gram4_right.bind (run row13231Orientation.signs 33 0x70969076605276a19071607161706094a184708465b3718381438043704350436052903163b963a7b6a476a4a384938453845084ba74937454b37483847380434031) = box13231_4_gram6_run32 :=
  run_from_eq row13231Orientation.signs 32 1 0x70969076605276a19071607161706094a184708465b3718381438043704350436052903163b963a7b6a476a4a384938453845084ba74937454b37483847380434031 box13231_4_gram6_run0_eq (box13231_4_gram6_run32_eq)

def box13231_4_gram6 : Tree 12 := .close 33 0x70969076605276a19071607161706094a184708465b3718381438043704350436052903163b963a7b6a476a4a384938453845084ba74937454b37483847380434031
private theorem box13231_4_gram6_checked : box13231_4_gram6.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box13231_4_gram6_run (by decide +kernel)

def box13231_4_gram4 : Tree 12 := .split 7 0x76a4619464979374917481748473 3 4 (41371205271068) box13231_4_gram5 box13231_4_gram6
private theorem box13231_4_gram4_checked : box13231_4_gram4.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box13231_4_gram4_run box13231_4_gram4_left_eq box13231_4_gram4_right_eq box13231_4_gram5_checked box13231_4_gram6_checked

private theorem box13231_4_gram7_run : box13231_4_gram3_right.bind (run row13231Orientation.signs 0 0x0) = box13231_4_gram3_right :=
  run_from_zero row13231Orientation.signs 0 box13231_4_gram3_right

private def box13231_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram3_right 0 0 3 4 (41371205271068) false).map Grid.toRows)
private def box13231_4_gram7_left : Option (Grid 12) := box13231_4_gram7_leftRows.map Grid.ofRows
private theorem box13231_4_gram7_left_eq : splitChild? row13231Orientation.signs box13231_4_gram3_right 0 0 3 4 (41371205271068) false = box13231_4_gram7_left := by decide +kernel

private def box13231_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram3_right 0 0 3 4 (41371205271068) true).map Grid.toRows)
private def box13231_4_gram7_right : Option (Grid 12) := box13231_4_gram7_rightRows.map Grid.ofRows
private theorem box13231_4_gram7_right_eq : splitChild? row13231Orientation.signs box13231_4_gram3_right 0 0 3 4 (41371205271068) true = box13231_4_gram7_right := by decide +kernel

private def box13231_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram7_left.bind (run row13231Orientation.signs 3 0xb05450434031))).map Grid.toRows)
private def box13231_4_gram8_run0 : Option (Grid 12) := box13231_4_gram8_run0Rows.map Grid.ofRows
private theorem box13231_4_gram8_run0_eq : (box13231_4_gram7_left.bind (run row13231Orientation.signs 3 0xb05450434031)) = box13231_4_gram8_run0 := by decide +kernel

private theorem box13231_4_gram8_run : box13231_4_gram7_left.bind (run row13231Orientation.signs 3 0xb05450434031) = box13231_4_gram8_run0 :=
  box13231_4_gram8_run0_eq

private def box13231_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram8_run0 0 0 4 7 (-121485072722942) false).map Grid.toRows)
private def box13231_4_gram8_left : Option (Grid 12) := box13231_4_gram8_leftRows.map Grid.ofRows
private theorem box13231_4_gram8_left_eq : splitChild? row13231Orientation.signs box13231_4_gram8_run0 0 0 4 7 (-121485072722942) false = box13231_4_gram8_left := by decide +kernel

private def box13231_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram8_run0 0 0 4 7 (-121485072722942) true).map Grid.toRows)
private def box13231_4_gram8_right : Option (Grid 12) := box13231_4_gram8_rightRows.map Grid.ofRows
private theorem box13231_4_gram8_right_eq : splitChild? row13231Orientation.signs box13231_4_gram8_run0 0 0 4 7 (-121485072722942) true = box13231_4_gram8_right := by decide +kernel

private def box13231_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram8_left.bind (run row13231Orientation.signs 28 0x54b3a5b7b3a763a775b4a3b454b370b3b043b3a7a3b4b3a7a3b4b3a7a3b4b6a476a463946194a9b7b3a76497a3b4ba749374917484737543))).map Grid.toRows)
private def box13231_4_gram9_run0 : Option (Grid 12) := box13231_4_gram9_run0Rows.map Grid.ofRows
private theorem box13231_4_gram9_run0_eq : (box13231_4_gram8_left.bind (run row13231Orientation.signs 28 0x54b3a5b7b3a763a775b4a3b454b370b3b043b3a7a3b4b3a7a3b4b3a7a3b4b6a476a463946194a9b7b3a76497a3b4ba749374917484737543)) = box13231_4_gram9_run0 := by decide +kernel

private theorem box13231_4_gram9_run : box13231_4_gram8_left.bind (run row13231Orientation.signs 28 0x54b3a5b7b3a763a775b4a3b454b370b3b043b3a7a3b4b3a7a3b4b3a7a3b4b6a476a463946194a9b7b3a76497a3b4ba749374917484737543) = box13231_4_gram9_run0 :=
  box13231_4_gram9_run0_eq

private def box13231_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram9_run0 0 0 3 4 (29638072599489) false).map Grid.toRows)
private def box13231_4_gram9_left : Option (Grid 12) := box13231_4_gram9_leftRows.map Grid.ofRows
private theorem box13231_4_gram9_left_eq : splitChild? row13231Orientation.signs box13231_4_gram9_run0 0 0 3 4 (29638072599489) false = box13231_4_gram9_left := by decide +kernel

private def box13231_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram9_run0 0 0 3 4 (29638072599489) true).map Grid.toRows)
private def box13231_4_gram9_right : Option (Grid 12) := box13231_4_gram9_rightRows.map Grid.ofRows
private theorem box13231_4_gram9_right_eq : splitChild? row13231Orientation.signs box13231_4_gram9_run0 0 0 3 4 (29638072599489) true = box13231_4_gram9_right := by decide +kernel

private def box13231_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram9_left.bind (run row13231Orientation.signs 22 0x976076406430632060b963a790a6a3b4b943b0436052a071907165a4a58493848473a0737043504390414031))).map Grid.toRows)
private def box13231_4_gram10_run0 : Option (Grid 12) := box13231_4_gram10_run0Rows.map Grid.ofRows
private theorem box13231_4_gram10_run0_eq : (box13231_4_gram9_left.bind (run row13231Orientation.signs 22 0x976076406430632060b963a790a6a3b4b943b0436052a071907165a4a58493848473a0737043504390414031)) = box13231_4_gram10_run0 := by decide +kernel

private theorem box13231_4_gram10_run : box13231_4_gram9_left.bind (run row13231Orientation.signs 22 0x976076406430632060b963a790a6a3b4b943b0436052a071907165a4a58493848473a0737043504390414031) = box13231_4_gram10_run0 :=
  box13231_4_gram10_run0_eq

def box13231_4_gram10 : Tree 12 := .close 22 0x976076406430632060b963a790a6a3b4b943b0436052a071907165a4a58493848473a0737043504390414031
private theorem box13231_4_gram10_checked : box13231_4_gram10.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box13231_4_gram10_run (by decide +kernel)

private def box13231_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram9_right.bind (run row13231Orientation.signs 32 0x6094906260529071607192b06470b250612092a690a665a465b354b371838143b04350436052a971a0719071a25121b0b2505140a5b7b3a7b1a775b46394a5845384a084a374607465b354b371838473a073754381435143b0437043504390414031))).map Grid.toRows)
private def box13231_4_gram11_run0 : Option (Grid 12) := box13231_4_gram11_run0Rows.map Grid.ofRows
private theorem box13231_4_gram11_run0_eq : (box13231_4_gram9_right.bind (run row13231Orientation.signs 32 0x6094906260529071607192b06470b250612092a690a665a465b354b371838143b04350436052a971a0719071a25121b0b2505140a5b7b3a7b1a775b46394a5845384a084a374607465b354b371838473a073754381435143b0437043504390414031)) = box13231_4_gram11_run0 := by decide +kernel

private def box13231_4_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram11_run0.bind (run row13231Orientation.signs 17 0x6094906260529071607192b06470b250612092a690a665a465b354b371838143b043))).map Grid.toRows)
private def box13231_4_gram11_run32 : Option (Grid 12) := box13231_4_gram11_run32Rows.map Grid.ofRows
private theorem box13231_4_gram11_run32_eq : (box13231_4_gram11_run0.bind (run row13231Orientation.signs 17 0x6094906260529071607192b06470b250612092a690a665a465b354b371838143b043)) = box13231_4_gram11_run32 := by decide +kernel

private theorem box13231_4_gram11_run : box13231_4_gram9_right.bind (run row13231Orientation.signs 49 0x6094906260529071607192b06470b250612092a690a665a465b354b371838143b04350436052a971a0719071a25121b0b2505140a5b7b3a7b1a775b46394a5845384a084a374607465b354b371838473a073754381435143b0437043504390414031) = box13231_4_gram11_run32 :=
  run_from_eq row13231Orientation.signs 32 17 0x6094906260529071607192b06470b250612092a690a665a465b354b371838143b04350436052a971a0719071a25121b0b2505140a5b7b3a7b1a775b46394a5845384a084a374607465b354b371838473a073754381435143b0437043504390414031 box13231_4_gram11_run0_eq (box13231_4_gram11_run32_eq)

def box13231_4_gram11 : Tree 12 := .close 49 0x6094906260529071607192b06470b250612092a690a665a465b354b371838143b04350436052a971a0719071a25121b0b2505140a5b7b3a7b1a775b46394a5845384a084a374607465b354b371838473a073754381435143b0437043504390414031
private theorem box13231_4_gram11_checked : box13231_4_gram11.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box13231_4_gram11_run (by decide +kernel)

def box13231_4_gram9 : Tree 12 := .split 28 0x54b3a5b7b3a763a775b4a3b454b370b3b043b3a7a3b4b3a7a3b4b3a7a3b4b6a476a463946194a9b7b3a76497a3b4ba749374917484737543 3 4 (29638072599489) box13231_4_gram10 box13231_4_gram11
private theorem box13231_4_gram9_checked : box13231_4_gram9.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box13231_4_gram9_run box13231_4_gram9_left_eq box13231_4_gram9_right_eq box13231_4_gram10_checked box13231_4_gram11_checked

private def box13231_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram8_right.bind (run row13231Orientation.signs 28 0x70969076605276a190716170612090a6704350436052a1b4a0b465a454b370b3b0439041a9b7a5b7b3a7b1a7a3b476a46194ba7491747543))).map Grid.toRows)
private def box13231_4_gram12_run0 : Option (Grid 12) := box13231_4_gram12_run0Rows.map Grid.ofRows
private theorem box13231_4_gram12_run0_eq : (box13231_4_gram8_right.bind (run row13231Orientation.signs 28 0x70969076605276a190716170612090a6704350436052a1b4a0b465a454b370b3b0439041a9b7a5b7b3a7b1a7a3b476a46194ba7491747543)) = box13231_4_gram12_run0 := by decide +kernel

private theorem box13231_4_gram12_run : box13231_4_gram8_right.bind (run row13231Orientation.signs 28 0x70969076605276a190716170612090a6704350436052a1b4a0b465a454b370b3b0439041a9b7a5b7b3a7b1a7a3b476a46194ba7491747543) = box13231_4_gram12_run0 :=
  box13231_4_gram12_run0_eq

def box13231_4_gram12 : Tree 12 := .close 28 0x70969076605276a190716170612090a6704350436052a1b4a0b465a454b370b3b0439041a9b7a5b7b3a7b1a7a3b476a46194ba7491747543
private theorem box13231_4_gram12_checked : box13231_4_gram12.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box13231_4_gram12_run (by decide +kernel)

def box13231_4_gram8 : Tree 12 := .split 3 0xb05450434031 4 7 (-121485072722942) box13231_4_gram9 box13231_4_gram12
private theorem box13231_4_gram8_checked : box13231_4_gram8.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram7_left = true :=
  Tree.checkToFrom_split_eq box13231_4_gram8_run box13231_4_gram8_left_eq box13231_4_gram8_right_eq box13231_4_gram9_checked box13231_4_gram12_checked

private def box13231_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram7_right.bind (run row13231Orientation.signs 7 0x7083804351408473504390414031))).map Grid.toRows)
private def box13231_4_gram13_run0 : Option (Grid 12) := box13231_4_gram13_run0Rows.map Grid.ofRows
private theorem box13231_4_gram13_run0_eq : (box13231_4_gram7_right.bind (run row13231Orientation.signs 7 0x7083804351408473504390414031)) = box13231_4_gram13_run0 := by decide +kernel

private theorem box13231_4_gram13_run : box13231_4_gram7_right.bind (run row13231Orientation.signs 7 0x7083804351408473504390414031) = box13231_4_gram13_run0 :=
  box13231_4_gram13_run0_eq

private def box13231_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram13_run0 0 0 4 7 (-121485072722942) false).map Grid.toRows)
private def box13231_4_gram13_left : Option (Grid 12) := box13231_4_gram13_leftRows.map Grid.ofRows
private theorem box13231_4_gram13_left_eq : splitChild? row13231Orientation.signs box13231_4_gram13_run0 0 0 4 7 (-121485072722942) false = box13231_4_gram13_left := by decide +kernel

private def box13231_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram13_run0 0 0 4 7 (-121485072722942) true).map Grid.toRows)
private def box13231_4_gram13_right : Option (Grid 12) := box13231_4_gram13_rightRows.map Grid.ofRows
private theorem box13231_4_gram13_right_eq : splitChild? row13231Orientation.signs box13231_4_gram13_run0 0 0 4 7 (-121485072722942) true = box13231_4_gram13_right := by decide +kernel

private def box13231_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram13_left.bind (run row13231Orientation.signs 9 0xb6a476a46194a9b76497a5b4ba7493749174))).map Grid.toRows)
private def box13231_4_gram14_run0 : Option (Grid 12) := box13231_4_gram14_run0Rows.map Grid.ofRows
private theorem box13231_4_gram14_run0_eq : (box13231_4_gram13_left.bind (run row13231Orientation.signs 9 0xb6a476a46194a9b76497a5b4ba7493749174)) = box13231_4_gram14_run0 := by decide +kernel

private theorem box13231_4_gram14_run : box13231_4_gram13_left.bind (run row13231Orientation.signs 9 0xb6a476a46194a9b76497a5b4ba7493749174) = box13231_4_gram14_run0 :=
  box13231_4_gram14_run0_eq

private def box13231_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram14_run0 0 0 3 4 (53104337942647) false).map Grid.toRows)
private def box13231_4_gram14_left : Option (Grid 12) := box13231_4_gram14_leftRows.map Grid.ofRows
private theorem box13231_4_gram14_left_eq : splitChild? row13231Orientation.signs box13231_4_gram14_run0 0 0 3 4 (53104337942647) false = box13231_4_gram14_left := by decide +kernel

private def box13231_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram14_run0 0 0 3 4 (53104337942647) true).map Grid.toRows)
private def box13231_4_gram14_right : Option (Grid 12) := box13231_4_gram14_rightRows.map Grid.ofRows
private theorem box13231_4_gram14_right_eq : splitChild? row13231Orientation.signs box13231_4_gram14_run0 0 0 3 4 (53104337942647) true = box13231_4_gram14_right := by decide +kernel

private def box13231_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram14_left.bind (run row13231Orientation.signs 32 0x9076605276a165a1907161706120a1b46074a5b371435143605265b354b37183b143814350432150b14063b963a7b1a7a3b4a584b374b07454b3847351437043504393414031))).map Grid.toRows)
private def box13231_4_gram15_run0 : Option (Grid 12) := box13231_4_gram15_run0Rows.map Grid.ofRows
private theorem box13231_4_gram15_run0_eq : (box13231_4_gram14_left.bind (run row13231Orientation.signs 32 0x9076605276a165a1907161706120a1b46074a5b371435143605265b354b37183b143814350432150b14063b963a7b1a7a3b4a584b374b07454b3847351437043504393414031)) = box13231_4_gram15_run0 := by decide +kernel

private def box13231_4_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram15_run0.bind (run row13231Orientation.signs 3 0x9076605276a1))).map Grid.toRows)
private def box13231_4_gram15_run32 : Option (Grid 12) := box13231_4_gram15_run32Rows.map Grid.ofRows
private theorem box13231_4_gram15_run32_eq : (box13231_4_gram15_run0.bind (run row13231Orientation.signs 3 0x9076605276a1)) = box13231_4_gram15_run32 := by decide +kernel

private theorem box13231_4_gram15_run : box13231_4_gram14_left.bind (run row13231Orientation.signs 35 0x9076605276a165a1907161706120a1b46074a5b371435143605265b354b37183b143814350432150b14063b963a7b1a7a3b4a584b374b07454b3847351437043504393414031) = box13231_4_gram15_run32 :=
  run_from_eq row13231Orientation.signs 32 3 0x9076605276a165a1907161706120a1b46074a5b371435143605265b354b37183b143814350432150b14063b963a7b1a7a3b4a584b374b07454b3847351437043504393414031 box13231_4_gram15_run0_eq (box13231_4_gram15_run32_eq)

def box13231_4_gram15 : Tree 12 := .close 35 0x9076605276a165a1907161706120a1b46074a5b371435143605265b354b37183b143814350432150b14063b963a7b1a7a3b4a584b374b07454b3847351437043504393414031
private theorem box13231_4_gram15_checked : box13231_4_gram15.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box13231_4_gram15_run (by decide +kernel)

private def box13231_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram14_right.bind (run row13231Orientation.signs 32 0xb0929062b05292b0b29092a690a6a084a2b3b253b0436052a9713240a8b7b38742a6a1b4609465b37183b14381439043804350434251b2502150b840b140a23063b963a7b1a7a3b4a0b4a3849384937454b384735143b043804350434031))).map Grid.toRows)
private def box13231_4_gram16_run0 : Option (Grid 12) := box13231_4_gram16_run0Rows.map Grid.ofRows
private theorem box13231_4_gram16_run0_eq : (box13231_4_gram14_right.bind (run row13231Orientation.signs 32 0xb0929062b05292b0b29092a690a6a084a2b3b253b0436052a9713240a8b7b38742a6a1b4609465b37183b14381439043804350434251b2502150b840b140a23063b963a7b1a7a3b4a0b4a3849384937454b384735143b043804350434031)) = box13231_4_gram16_run0 := by decide +kernel

private def box13231_4_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram16_run0.bind (run row13231Orientation.signs 15 0xb0929062b05292b0b29092a690a6a084a2b3b253b0436052a9713240a8b7))).map Grid.toRows)
private def box13231_4_gram16_run32 : Option (Grid 12) := box13231_4_gram16_run32Rows.map Grid.ofRows
private theorem box13231_4_gram16_run32_eq : (box13231_4_gram16_run0.bind (run row13231Orientation.signs 15 0xb0929062b05292b0b29092a690a6a084a2b3b253b0436052a9713240a8b7)) = box13231_4_gram16_run32 := by decide +kernel

private theorem box13231_4_gram16_run : box13231_4_gram14_right.bind (run row13231Orientation.signs 47 0xb0929062b05292b0b29092a690a6a084a2b3b253b0436052a9713240a8b7b38742a6a1b4609465b37183b14381439043804350434251b2502150b840b140a23063b963a7b1a7a3b4a0b4a3849384937454b384735143b043804350434031) = box13231_4_gram16_run32 :=
  run_from_eq row13231Orientation.signs 32 15 0xb0929062b05292b0b29092a690a6a084a2b3b253b0436052a9713240a8b7b38742a6a1b4609465b37183b14381439043804350434251b2502150b840b140a23063b963a7b1a7a3b4a0b4a3849384937454b384735143b043804350434031 box13231_4_gram16_run0_eq (box13231_4_gram16_run32_eq)

def box13231_4_gram16 : Tree 12 := .close 47 0xb0929062b05292b0b29092a690a6a084a2b3b253b0436052a9713240a8b7b38742a6a1b4609465b37183b14381439043804350434251b2502150b840b140a23063b963a7b1a7a3b4a0b4a3849384937454b384735143b043804350434031
private theorem box13231_4_gram16_checked : box13231_4_gram16.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box13231_4_gram16_run (by decide +kernel)

def box13231_4_gram14 : Tree 12 := .split 9 0xb6a476a46194a9b76497a5b4ba7493749174 3 4 (53104337942647) box13231_4_gram15 box13231_4_gram16
private theorem box13231_4_gram14_checked : box13231_4_gram14.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram13_left = true :=
  Tree.checkToFrom_split_eq box13231_4_gram14_run box13231_4_gram14_left_eq box13231_4_gram14_right_eq box13231_4_gram15_checked box13231_4_gram16_checked

private def box13231_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram13_right.bind (run row13231Orientation.signs 32 0x2094927492b342b3b253907290525342504272a1728021708240324072b992a642a6a296a25192b0214090a6a0b46074b25454b372b372435143b043605276a1425061203210b3a74296a3b454b3504360524251b3a792a6a3b4a1b454b35143a2512150a5b7b3a7b1a7a3b4a1b454b37543b14351435043b3a7a3b454b3b3a7b1a7a3b4a1b4b3a7b1a7a3b4a1b4a9b7b3a7b1a7a1b4b9a4a974a37490749071a9b7b1a7a3b476a46194ba7491747043))).map Grid.toRows)
private def box13231_4_gram17_run0 : Option (Grid 12) := box13231_4_gram17_run0Rows.map Grid.ofRows
private theorem box13231_4_gram17_run0_eq : (box13231_4_gram13_right.bind (run row13231Orientation.signs 32 0x2094927492b342b3b253907290525342504272a1728021708240324072b992a642a6a296a25192b0214090a6a0b46074b25454b372b372435143b043605276a1425061203210b3a74296a3b454b3504360524251b3a792a6a3b4a1b454b35143a2512150a5b7b3a7b1a7a3b4a1b454b37543b14351435043b3a7a3b454b3b3a7b1a7a3b4a1b4b3a7b1a7a3b4a1b4a9b7b3a7b1a7a1b4b9a4a974a37490749071a9b7b1a7a3b476a46194ba7491747043)) = box13231_4_gram17_run0 := by decide +kernel

private def box13231_4_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram17_run0.bind (run row13231Orientation.signs 32 0x2094927492b342b3b253907290525342504272a1728021708240324072b992a642a6a296a25192b0214090a6a0b46074b25454b372b372435143b043605276a1425061203210b3a74296a3b454b3504360524251b3a792a6a3b4a1b454b35143a2512150a5b7b3a7b1a7a3b4a1b454b3))).map Grid.toRows)
private def box13231_4_gram17_run32 : Option (Grid 12) := box13231_4_gram17_run32Rows.map Grid.ofRows
private theorem box13231_4_gram17_run32_eq : (box13231_4_gram17_run0.bind (run row13231Orientation.signs 32 0x2094927492b342b3b253907290525342504272a1728021708240324072b992a642a6a296a25192b0214090a6a0b46074b25454b372b372435143b043605276a1425061203210b3a74296a3b454b3504360524251b3a792a6a3b4a1b454b35143a2512150a5b7b3a7b1a7a3b4a1b454b3)) = box13231_4_gram17_run32 := by decide +kernel

private def box13231_4_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram17_run32.bind (run row13231Orientation.signs 24 0x2094927492b342b3b253907290525342504272a1728021708240324072b992a642a6a296a25192b0214090a6a0b46074))).map Grid.toRows)
private def box13231_4_gram17_run64 : Option (Grid 12) := box13231_4_gram17_run64Rows.map Grid.ofRows
private theorem box13231_4_gram17_run64_eq : (box13231_4_gram17_run32.bind (run row13231Orientation.signs 24 0x2094927492b342b3b253907290525342504272a1728021708240324072b992a642a6a296a25192b0214090a6a0b46074)) = box13231_4_gram17_run64 := by decide +kernel

private theorem box13231_4_gram17_run : box13231_4_gram13_right.bind (run row13231Orientation.signs 88 0x2094927492b342b3b253907290525342504272a1728021708240324072b992a642a6a296a25192b0214090a6a0b46074b25454b372b372435143b043605276a1425061203210b3a74296a3b454b3504360524251b3a792a6a3b4a1b454b35143a2512150a5b7b3a7b1a7a3b4a1b454b37543b14351435043b3a7a3b454b3b3a7b1a7a3b4a1b4b3a7b1a7a3b4a1b4a9b7b3a7b1a7a1b4b9a4a974a37490749071a9b7b1a7a3b476a46194ba7491747043) = box13231_4_gram17_run64 :=
  run_from_eq row13231Orientation.signs 32 56 0x2094927492b342b3b253907290525342504272a1728021708240324072b992a642a6a296a25192b0214090a6a0b46074b25454b372b372435143b043605276a1425061203210b3a74296a3b454b3504360524251b3a792a6a3b4a1b454b35143a2512150a5b7b3a7b1a7a3b4a1b454b37543b14351435043b3a7a3b454b3b3a7b1a7a3b4a1b4b3a7b1a7a3b4a1b4a9b7b3a7b1a7a1b4b9a4a974a37490749071a9b7b1a7a3b476a46194ba7491747043 box13231_4_gram17_run0_eq (run_from_eq row13231Orientation.signs 32 24 0x2094927492b342b3b253907290525342504272a1728021708240324072b992a642a6a296a25192b0214090a6a0b46074b25454b372b372435143b043605276a1425061203210b3a74296a3b454b3504360524251b3a792a6a3b4a1b454b35143a2512150a5b7b3a7b1a7a3b4a1b454b3 box13231_4_gram17_run32_eq (box13231_4_gram17_run64_eq))

def box13231_4_gram17 : Tree 12 := .close 88 0x2094927492b342b3b253907290525342504272a1728021708240324072b992a642a6a296a25192b0214090a6a0b46074b25454b372b372435143b043605276a1425061203210b3a74296a3b454b3504360524251b3a792a6a3b4a1b454b35143a2512150a5b7b3a7b1a7a3b4a1b454b37543b14351435043b3a7a3b454b3b3a7b1a7a3b4a1b4b3a7b1a7a3b4a1b4a9b7b3a7b1a7a1b4b9a4a974a37490749071a9b7b1a7a3b476a46194ba7491747043
private theorem box13231_4_gram17_checked : box13231_4_gram17.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box13231_4_gram17_run (by decide +kernel)

def box13231_4_gram13 : Tree 12 := .split 7 0x7083804351408473504390414031 4 7 (-121485072722942) box13231_4_gram14 box13231_4_gram17
private theorem box13231_4_gram13_checked : box13231_4_gram13.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box13231_4_gram13_run box13231_4_gram13_left_eq box13231_4_gram13_right_eq box13231_4_gram14_checked box13231_4_gram17_checked

def box13231_4_gram7 : Tree 12 := .split 0 0x0 3 4 (41371205271068) box13231_4_gram8 box13231_4_gram13
private theorem box13231_4_gram7_checked : box13231_4_gram7.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box13231_4_gram7_run box13231_4_gram7_left_eq box13231_4_gram7_right_eq box13231_4_gram8_checked box13231_4_gram13_checked

def box13231_4_gram3 : Tree 12 := .split 4 0xb053504354b34031 4 7 (-139278035364633) box13231_4_gram4 box13231_4_gram7
private theorem box13231_4_gram3_checked : box13231_4_gram3.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box13231_4_gram3_run box13231_4_gram3_left_eq box13231_4_gram3_right_eq box13231_4_gram4_checked box13231_4_gram7_checked

private def box13231_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram2_right.bind (run row13231Orientation.signs 3 0x7483a0414031))).map Grid.toRows)
private def box13231_4_gram18_run0 : Option (Grid 12) := box13231_4_gram18_run0Rows.map Grid.ofRows
private theorem box13231_4_gram18_run0_eq : (box13231_4_gram2_right.bind (run row13231Orientation.signs 3 0x7483a0414031)) = box13231_4_gram18_run0 := by decide +kernel

private theorem box13231_4_gram18_run : box13231_4_gram2_right.bind (run row13231Orientation.signs 3 0x7483a0414031) = box13231_4_gram18_run0 :=
  box13231_4_gram18_run0_eq

private def box13231_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram18_run0 0 0 4 7 (-127288159026692) false).map Grid.toRows)
private def box13231_4_gram18_left : Option (Grid 12) := box13231_4_gram18_leftRows.map Grid.ofRows
private theorem box13231_4_gram18_left_eq : splitChild? row13231Orientation.signs box13231_4_gram18_run0 0 0 4 7 (-127288159026692) false = box13231_4_gram18_left := by decide +kernel

private def box13231_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram18_run0 0 0 4 7 (-127288159026692) true).map Grid.toRows)
private def box13231_4_gram18_right : Option (Grid 12) := box13231_4_gram18_rightRows.map Grid.ofRows
private theorem box13231_4_gram18_right_eq : splitChild? row13231Orientation.signs box13231_4_gram18_run0 0 0 4 7 (-127288159026692) true = box13231_4_gram18_right := by decide +kernel

private def box13231_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram18_left.bind (run row13231Orientation.signs 32 0x6094904360524031649064806098438790b690a6b6a460945084907465b374838073b043904370436052a97140316480638086407084508465b354b384738073605263a7b38743877084508465b354b3b8a374838473804370439041403163b9a9b7a3b7b3a763a7b3874387a3b4b8a4b6a4ba749174b8a37483847354b7a3b7b3a7b0a764974387a3b4a0847084ba74937484737043))).map Grid.toRows)
private def box13231_4_gram19_run0 : Option (Grid 12) := box13231_4_gram19_run0Rows.map Grid.ofRows
private theorem box13231_4_gram19_run0_eq : (box13231_4_gram18_left.bind (run row13231Orientation.signs 32 0x6094904360524031649064806098438790b690a6b6a460945084907465b374838073b043904370436052a97140316480638086407084508465b354b384738073605263a7b38743877084508465b354b3b8a374838473804370439041403163b9a9b7a3b7b3a763a7b3874387a3b4b8a4b6a4ba749174b8a37483847354b7a3b7b3a7b0a764974387a3b4a0847084ba74937484737043)) = box13231_4_gram19_run0 := by decide +kernel

private def box13231_4_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram19_run0.bind (run row13231Orientation.signs 32 0x6094904360524031649064806098438790b690a6b6a460945084907465b374838073b043904370436052a97140316480638086407084508465b354b384738073605263a7b38743877084508465b354b3b8a374838473))).map Grid.toRows)
private def box13231_4_gram19_run32 : Option (Grid 12) := box13231_4_gram19_run32Rows.map Grid.ofRows
private theorem box13231_4_gram19_run32_eq : (box13231_4_gram19_run0.bind (run row13231Orientation.signs 32 0x6094904360524031649064806098438790b690a6b6a460945084907465b374838073b043904370436052a97140316480638086407084508465b354b384738073605263a7b38743877084508465b354b3b8a374838473)) = box13231_4_gram19_run32 := by decide +kernel

private def box13231_4_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram19_run32.bind (run row13231Orientation.signs 11 0x6094904360524031649064806098438790b690a6b6a4))).map Grid.toRows)
private def box13231_4_gram19_run64 : Option (Grid 12) := box13231_4_gram19_run64Rows.map Grid.ofRows
private theorem box13231_4_gram19_run64_eq : (box13231_4_gram19_run32.bind (run row13231Orientation.signs 11 0x6094904360524031649064806098438790b690a6b6a4)) = box13231_4_gram19_run64 := by decide +kernel

private theorem box13231_4_gram19_run : box13231_4_gram18_left.bind (run row13231Orientation.signs 75 0x6094904360524031649064806098438790b690a6b6a460945084907465b374838073b043904370436052a97140316480638086407084508465b354b384738073605263a7b38743877084508465b354b3b8a374838473804370439041403163b9a9b7a3b7b3a763a7b3874387a3b4b8a4b6a4ba749174b8a37483847354b7a3b7b3a7b0a764974387a3b4a0847084ba74937484737043) = box13231_4_gram19_run64 :=
  run_from_eq row13231Orientation.signs 32 43 0x6094904360524031649064806098438790b690a6b6a460945084907465b374838073b043904370436052a97140316480638086407084508465b354b384738073605263a7b38743877084508465b354b3b8a374838473804370439041403163b9a9b7a3b7b3a763a7b3874387a3b4b8a4b6a4ba749174b8a37483847354b7a3b7b3a7b0a764974387a3b4a0847084ba74937484737043 box13231_4_gram19_run0_eq (run_from_eq row13231Orientation.signs 32 11 0x6094904360524031649064806098438790b690a6b6a460945084907465b374838073b043904370436052a97140316480638086407084508465b354b384738073605263a7b38743877084508465b354b3b8a374838473 box13231_4_gram19_run32_eq (box13231_4_gram19_run64_eq))

def box13231_4_gram19 : Tree 12 := .close 75 0x6094904360524031649064806098438790b690a6b6a460945084907465b374838073b043904370436052a97140316480638086407084508465b354b384738073605263a7b38743877084508465b354b3b8a374838473804370439041403163b9a9b7a3b7b3a763a7b3874387a3b4b8a4b6a4ba749174b8a37483847354b7a3b7b3a7b0a764974387a3b4a0847084ba74937484737043
private theorem box13231_4_gram19_checked : box13231_4_gram19.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram18_left = true :=
  Tree.checkToFrom_close_eq box13231_4_gram19_run (by decide +kernel)

private def box13231_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram18_right.bind (run row13231Orientation.signs 5 0xb041a9b754b7b1a7ba74))).map Grid.toRows)
private def box13231_4_gram20_run0 : Option (Grid 12) := box13231_4_gram20_run0Rows.map Grid.ofRows
private theorem box13231_4_gram20_run0_eq : (box13231_4_gram18_right.bind (run row13231Orientation.signs 5 0xb041a9b754b7b1a7ba74)) = box13231_4_gram20_run0 := by decide +kernel

private theorem box13231_4_gram20_run : box13231_4_gram18_right.bind (run row13231Orientation.signs 5 0xb041a9b754b7b1a7ba74) = box13231_4_gram20_run0 :=
  box13231_4_gram20_run0_eq

private def box13231_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram20_run0 0 0 3 4 (88303735957384) false).map Grid.toRows)
private def box13231_4_gram20_left : Option (Grid 12) := box13231_4_gram20_leftRows.map Grid.ofRows
private theorem box13231_4_gram20_left_eq : splitChild? row13231Orientation.signs box13231_4_gram20_run0 0 0 3 4 (88303735957384) false = box13231_4_gram20_left := by decide +kernel

private def box13231_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram20_run0 0 0 3 4 (88303735957384) true).map Grid.toRows)
private def box13231_4_gram20_right : Option (Grid 12) := box13231_4_gram20_rightRows.map Grid.ofRows
private theorem box13231_4_gram20_right_eq : splitChild? row13231Orientation.signs box13231_4_gram20_run0 0 0 3 4 (88303735957384) true = box13231_4_gram20_right := by decide +kernel

private def box13231_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram20_left.bind (run row13231Orientation.signs 6 0x8043421054b38473b0434031))).map Grid.toRows)
private def box13231_4_gram21_run0 : Option (Grid 12) := box13231_4_gram21_run0Rows.map Grid.ofRows
private theorem box13231_4_gram21_run0_eq : (box13231_4_gram20_left.bind (run row13231Orientation.signs 6 0x8043421054b38473b0434031)) = box13231_4_gram21_run0 := by decide +kernel

private theorem box13231_4_gram21_run : box13231_4_gram20_left.bind (run row13231Orientation.signs 6 0x8043421054b38473b0434031) = box13231_4_gram21_run0 :=
  box13231_4_gram21_run0_eq

private def box13231_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram21_run0 0 0 4 7 (-115490134553971) false).map Grid.toRows)
private def box13231_4_gram21_left : Option (Grid 12) := box13231_4_gram21_leftRows.map Grid.ofRows
private theorem box13231_4_gram21_left_eq : splitChild? row13231Orientation.signs box13231_4_gram21_run0 0 0 4 7 (-115490134553971) false = box13231_4_gram21_left := by decide +kernel

private def box13231_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_4_gram21_run0 0 0 4 7 (-115490134553971) true).map Grid.toRows)
private def box13231_4_gram21_right : Option (Grid 12) := box13231_4_gram21_rightRows.map Grid.ofRows
private theorem box13231_4_gram21_right_eq : splitChild? row13231Orientation.signs box13231_4_gram21_run0 0 0 4 7 (-115490134553971) true = box13231_4_gram21_right := by decide +kernel

private def box13231_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram21_left.bind (run row13231Orientation.signs 20 0xa296a2b392b3b2533240b3874296b8a34253324092a642a6a2306497a3b4a0b4b9a4b8a4ba74a974))).map Grid.toRows)
private def box13231_4_gram22_run0 : Option (Grid 12) := box13231_4_gram22_run0Rows.map Grid.ofRows
private theorem box13231_4_gram22_run0_eq : (box13231_4_gram21_left.bind (run row13231Orientation.signs 20 0xa296a2b392b3b2533240b3874296b8a34253324092a642a6a2306497a3b4a0b4b9a4b8a4ba74a974)) = box13231_4_gram22_run0 := by decide +kernel

private theorem box13231_4_gram22_run : box13231_4_gram21_left.bind (run row13231Orientation.signs 20 0xa296a2b392b3b2533240b3874296b8a34253324092a642a6a2306497a3b4a0b4b9a4b8a4ba74a974) = box13231_4_gram22_run0 :=
  box13231_4_gram22_run0_eq

def box13231_4_gram22 : Tree 12 := .close 20 0xa296a2b392b3b2533240b3874296b8a34253324092a642a6a2306497a3b4a0b4b9a4b8a4ba74a974
private theorem box13231_4_gram22_checked : box13231_4_gram22.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram21_left = true :=
  Tree.checkToFrom_close_eq box13231_4_gram22_run (by decide +kernel)

private def box13231_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram21_right.bind (run row13231Orientation.signs 20 0xa296a29492b3b2534253324042b992a6b285b9a482a0b840a230a9b7a296a3b4a0b4b9a4ba74a974))).map Grid.toRows)
private def box13231_4_gram23_run0 : Option (Grid 12) := box13231_4_gram23_run0Rows.map Grid.ofRows
private theorem box13231_4_gram23_run0_eq : (box13231_4_gram21_right.bind (run row13231Orientation.signs 20 0xa296a29492b3b2534253324042b992a6b285b9a482a0b840a230a9b7a296a3b4a0b4b9a4ba74a974)) = box13231_4_gram23_run0 := by decide +kernel

private theorem box13231_4_gram23_run : box13231_4_gram21_right.bind (run row13231Orientation.signs 20 0xa296a29492b3b2534253324042b992a6b285b9a482a0b840a230a9b7a296a3b4a0b4b9a4ba74a974) = box13231_4_gram23_run0 :=
  box13231_4_gram23_run0_eq

def box13231_4_gram23 : Tree 12 := .close 20 0xa296a29492b3b2534253324042b992a6b285b9a482a0b840a230a9b7a296a3b4a0b4b9a4ba74a974
private theorem box13231_4_gram23_checked : box13231_4_gram23.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box13231_4_gram23_run (by decide +kernel)

def box13231_4_gram21 : Tree 12 := .split 6 0x8043421054b38473b0434031 4 7 (-115490134553971) box13231_4_gram22 box13231_4_gram23
private theorem box13231_4_gram21_checked : box13231_4_gram21.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram20_left = true :=
  Tree.checkToFrom_split_eq box13231_4_gram21_run box13231_4_gram21_left_eq box13231_4_gram21_right_eq box13231_4_gram22_checked box13231_4_gram23_checked

private def box13231_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram20_right.bind (run row13231Orientation.signs 32 0x312021a83298a8b792a682b5a1b4ba747483b143b290b8408240a2304210b1a7b38792a642a6a3b4a1b4a0b4b1438143b043904380434031b840b140a2304310a3b4a0b4ba74907474838473b043704390414031431093744031))).map Grid.toRows)
private def box13231_4_gram24_run0 : Option (Grid 12) := box13231_4_gram24_run0Rows.map Grid.ofRows
private theorem box13231_4_gram24_run0_eq : (box13231_4_gram20_right.bind (run row13231Orientation.signs 32 0x312021a83298a8b792a682b5a1b4ba747483b143b290b8408240a2304210b1a7b38792a642a6a3b4a1b4a0b4b1438143b043904380434031b840b140a2304310a3b4a0b4ba74907474838473b043704390414031431093744031)) = box13231_4_gram24_run0 := by decide +kernel

private def box13231_4_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_4_gram24_run0.bind (run row13231Orientation.signs 13 0x312021a83298a8b792a682b5a1b4ba747483b143b290b8408240))).map Grid.toRows)
private def box13231_4_gram24_run32 : Option (Grid 12) := box13231_4_gram24_run32Rows.map Grid.ofRows
private theorem box13231_4_gram24_run32_eq : (box13231_4_gram24_run0.bind (run row13231Orientation.signs 13 0x312021a83298a8b792a682b5a1b4ba747483b143b290b8408240)) = box13231_4_gram24_run32 := by decide +kernel

private theorem box13231_4_gram24_run : box13231_4_gram20_right.bind (run row13231Orientation.signs 45 0x312021a83298a8b792a682b5a1b4ba747483b143b290b8408240a2304210b1a7b38792a642a6a3b4a1b4a0b4b1438143b043904380434031b840b140a2304310a3b4a0b4ba74907474838473b043704390414031431093744031) = box13231_4_gram24_run32 :=
  run_from_eq row13231Orientation.signs 32 13 0x312021a83298a8b792a682b5a1b4ba747483b143b290b8408240a2304210b1a7b38792a642a6a3b4a1b4a0b4b1438143b043904380434031b840b140a2304310a3b4a0b4ba74907474838473b043704390414031431093744031 box13231_4_gram24_run0_eq (box13231_4_gram24_run32_eq)

def box13231_4_gram24 : Tree 12 := .close 45 0x312021a83298a8b792a682b5a1b4ba747483b143b290b8408240a2304210b1a7b38792a642a6a3b4a1b4a0b4b1438143b043904380434031b840b140a2304310a3b4a0b4ba74907474838473b043704390414031431093744031
private theorem box13231_4_gram24_checked : box13231_4_gram24.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram20_right = true :=
  Tree.checkToFrom_close_eq box13231_4_gram24_run (by decide +kernel)

def box13231_4_gram20 : Tree 12 := .split 5 0xb041a9b754b7b1a7ba74 3 4 (88303735957384) box13231_4_gram21 box13231_4_gram24
private theorem box13231_4_gram20_checked : box13231_4_gram20.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram18_right = true :=
  Tree.checkToFrom_split_eq box13231_4_gram20_run box13231_4_gram20_left_eq box13231_4_gram20_right_eq box13231_4_gram21_checked box13231_4_gram24_checked

def box13231_4_gram18 : Tree 12 := .split 3 0x7483a0414031 4 7 (-127288159026692) box13231_4_gram19 box13231_4_gram20
private theorem box13231_4_gram18_checked : box13231_4_gram18.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box13231_4_gram18_run box13231_4_gram18_left_eq box13231_4_gram18_right_eq box13231_4_gram19_checked box13231_4_gram20_checked

def box13231_4_gram2 : Tree 12 := .split 2 0x64977584 3 4 (64837470614226) box13231_4_gram3 box13231_4_gram18
theorem box13231_4_gram2_checked : box13231_4_gram2.checkToFrom row13231Orientation.signs (fun _ => false) box13231_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box13231_4_gram2_run box13231_4_gram2_left_eq box13231_4_gram2_right_eq box13231_4_gram3_checked box13231_4_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
