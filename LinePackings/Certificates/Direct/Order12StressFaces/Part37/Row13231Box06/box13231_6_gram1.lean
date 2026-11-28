module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box06.Bounds

/-! # Gram checks for row 13231 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13231_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram0_left.bind (run row13231Orientation.signs 2 0x64974371))).map Grid.toRows)
private def box13231_6_gram1_run0 : Option (Grid 12) := box13231_6_gram1_run0Rows.map Grid.ofRows
private theorem box13231_6_gram1_run0_eq : (box13231_6_gram0_left.bind (run row13231Orientation.signs 2 0x64974371)) = box13231_6_gram1_run0 := by decide +kernel

private theorem box13231_6_gram1_run : box13231_6_gram0_left.bind (run row13231Orientation.signs 2 0x64974371) = box13231_6_gram1_run0 :=
  box13231_6_gram1_run0_eq

private def box13231_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram1_run0 0 0 3 4 (77997531248709) false).map Grid.toRows)
private def box13231_6_gram1_left : Option (Grid 12) := box13231_6_gram1_leftRows.map Grid.ofRows
private theorem box13231_6_gram1_left_eq : splitChild? row13231Orientation.signs box13231_6_gram1_run0 0 0 3 4 (77997531248709) false = box13231_6_gram1_left := by decide +kernel

private def box13231_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram1_run0 0 0 3 4 (77997531248709) true).map Grid.toRows)
private def box13231_6_gram1_right : Option (Grid 12) := box13231_6_gram1_rightRows.map Grid.ofRows
private theorem box13231_6_gram1_right_eq : splitChild? row13231Orientation.signs box13231_6_gram1_run0 0 0 3 4 (77997531248709) true = box13231_6_gram1_right := by decide +kernel

private def box13231_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram1_left.bind (run row13231Orientation.signs 2 0x54b37483))).map Grid.toRows)
private def box13231_6_gram2_run0 : Option (Grid 12) := box13231_6_gram2_run0Rows.map Grid.ofRows
private theorem box13231_6_gram2_run0_eq : (box13231_6_gram1_left.bind (run row13231Orientation.signs 2 0x54b37483)) = box13231_6_gram2_run0 := by decide +kernel

private theorem box13231_6_gram2_run : box13231_6_gram1_left.bind (run row13231Orientation.signs 2 0x54b37483) = box13231_6_gram2_run0 :=
  box13231_6_gram2_run0_eq

private def box13231_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram2_run0 0 0 4 7 (-144439986085921) false).map Grid.toRows)
private def box13231_6_gram2_left : Option (Grid 12) := box13231_6_gram2_leftRows.map Grid.ofRows
private theorem box13231_6_gram2_left_eq : splitChild? row13231Orientation.signs box13231_6_gram2_run0 0 0 4 7 (-144439986085921) false = box13231_6_gram2_left := by decide +kernel

private def box13231_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram2_run0 0 0 4 7 (-144439986085921) true).map Grid.toRows)
private def box13231_6_gram2_right : Option (Grid 12) := box13231_6_gram2_rightRows.map Grid.ofRows
private theorem box13231_6_gram2_right_eq : splitChild? row13231Orientation.signs box13231_6_gram2_run0 0 0 4 7 (-144439986085921) true = box13231_6_gram2_right := by decide +kernel

private def box13231_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram2_left.bind (run row13231Orientation.signs 10 0x76a46194a5b36497a5b4a3b4ba74937491748174))).map Grid.toRows)
private def box13231_6_gram3_run0 : Option (Grid 12) := box13231_6_gram3_run0Rows.map Grid.ofRows
private theorem box13231_6_gram3_run0_eq : (box13231_6_gram2_left.bind (run row13231Orientation.signs 10 0x76a46194a5b36497a5b4a3b4ba74937491748174)) = box13231_6_gram3_run0 := by decide +kernel

private theorem box13231_6_gram3_run : box13231_6_gram2_left.bind (run row13231Orientation.signs 10 0x76a46194a5b36497a5b4a3b4ba74937491748174) = box13231_6_gram3_run0 :=
  box13231_6_gram3_run0_eq

private def box13231_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram3_run0 0 0 3 4 (49030819667343) false).map Grid.toRows)
private def box13231_6_gram3_left : Option (Grid 12) := box13231_6_gram3_leftRows.map Grid.ofRows
private theorem box13231_6_gram3_left_eq : splitChild? row13231Orientation.signs box13231_6_gram3_run0 0 0 3 4 (49030819667343) false = box13231_6_gram3_left := by decide +kernel

private def box13231_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram3_run0 0 0 3 4 (49030819667343) true).map Grid.toRows)
private def box13231_6_gram3_right : Option (Grid 12) := box13231_6_gram3_rightRows.map Grid.ofRows
private theorem box13231_6_gram3_right_eq : splitChild? row13231Orientation.signs box13231_6_gram3_run0 0 0 3 4 (49030819667343) true = box13231_6_gram3_right := by decide +kernel

private def box13231_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram3_left.bind (run row13231Orientation.signs 32 0x806480736052409170618690769064906170864086b7b6a764a761976097907665a4a5b3605276a16170619765a45384a5b354b35043605276a16170b38765a453847084a5b354b37183b84381438043504360529031a3b4b8a465a4a584a38493845384ba7454b37483847350434031))).map Grid.toRows)
private def box13231_6_gram4_run0 : Option (Grid 12) := box13231_6_gram4_run0Rows.map Grid.ofRows
private theorem box13231_6_gram4_run0_eq : (box13231_6_gram3_left.bind (run row13231Orientation.signs 32 0x806480736052409170618690769064906170864086b7b6a764a761976097907665a4a5b3605276a16170619765a45384a5b354b35043605276a16170b38765a453847084a5b354b37183b84381438043504360529031a3b4b8a465a4a584a38493845384ba7454b37483847350434031)) = box13231_6_gram4_run0 := by decide +kernel

private def box13231_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram4_run0.bind (run row13231Orientation.signs 24 0x806480736052409170618690769064906170864086b7b6a764a761976097907665a4a5b3605276a16170619765a45384))).map Grid.toRows)
private def box13231_6_gram4_run32 : Option (Grid 12) := box13231_6_gram4_run32Rows.map Grid.ofRows
private theorem box13231_6_gram4_run32_eq : (box13231_6_gram4_run0.bind (run row13231Orientation.signs 24 0x806480736052409170618690769064906170864086b7b6a764a761976097907665a4a5b3605276a16170619765a45384)) = box13231_6_gram4_run32 := by decide +kernel

private theorem box13231_6_gram4_run : box13231_6_gram3_left.bind (run row13231Orientation.signs 56 0x806480736052409170618690769064906170864086b7b6a764a761976097907665a4a5b3605276a16170619765a45384a5b354b35043605276a16170b38765a453847084a5b354b37183b84381438043504360529031a3b4b8a465a4a584a38493845384ba7454b37483847350434031) = box13231_6_gram4_run32 :=
  run_from_eq row13231Orientation.signs 32 24 0x806480736052409170618690769064906170864086b7b6a764a761976097907665a4a5b3605276a16170619765a45384a5b354b35043605276a16170b38765a453847084a5b354b37183b84381438043504360529031a3b4b8a465a4a584a38493845384ba7454b37483847350434031 box13231_6_gram4_run0_eq (box13231_6_gram4_run32_eq)

def box13231_6_gram4 : Tree 12 := .close 56 0x806480736052409170618690769064906170864086b7b6a764a761976097907665a4a5b3605276a16170619765a45384a5b354b35043605276a16170b38765a453847084a5b354b37183b84381438043504360529031a3b4b8a465a4a584a38493845384ba7454b37483847350434031
private theorem box13231_6_gram4_checked : box13231_6_gram4.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box13231_6_gram4_run (by decide +kernel)

private def box13231_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram3_right.bind (run row13231Orientation.signs 1 0x8374))).map Grid.toRows)
private def box13231_6_gram5_run0 : Option (Grid 12) := box13231_6_gram5_run0Rows.map Grid.ofRows
private theorem box13231_6_gram5_run0_eq : (box13231_6_gram3_right.bind (run row13231Orientation.signs 1 0x8374)) = box13231_6_gram5_run0 := by decide +kernel

private theorem box13231_6_gram5_run : box13231_6_gram3_right.bind (run row13231Orientation.signs 1 0x8374) = box13231_6_gram5_run0 :=
  box13231_6_gram5_run0_eq

def box13231_6_gram5 : Tree 12 := .close 1 0x8374
private theorem box13231_6_gram5_checked : box13231_6_gram5.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box13231_6_gram5_run (by decide +kernel)

def box13231_6_gram3 : Tree 12 := .split 10 0x76a46194a5b36497a5b4a3b4ba74937491748174 3 4 (49030819667343) box13231_6_gram4 box13231_6_gram5
private theorem box13231_6_gram3_checked : box13231_6_gram3.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box13231_6_gram3_run box13231_6_gram3_left_eq box13231_6_gram3_right_eq box13231_6_gram4_checked box13231_6_gram5_checked

private def box13231_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram2_right.bind (run row13231Orientation.signs 1 0xba74))).map Grid.toRows)
private def box13231_6_gram6_run0 : Option (Grid 12) := box13231_6_gram6_run0Rows.map Grid.ofRows
private theorem box13231_6_gram6_run0_eq : (box13231_6_gram2_right.bind (run row13231Orientation.signs 1 0xba74)) = box13231_6_gram6_run0 := by decide +kernel

private theorem box13231_6_gram6_run : box13231_6_gram2_right.bind (run row13231Orientation.signs 1 0xba74) = box13231_6_gram6_run0 :=
  box13231_6_gram6_run0_eq

private def box13231_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram6_run0 0 0 3 4 (49030819667343) false).map Grid.toRows)
private def box13231_6_gram6_left : Option (Grid 12) := box13231_6_gram6_leftRows.map Grid.ofRows
private theorem box13231_6_gram6_left_eq : splitChild? row13231Orientation.signs box13231_6_gram6_run0 0 0 3 4 (49030819667343) false = box13231_6_gram6_left := by decide +kernel

private def box13231_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram6_run0 0 0 3 4 (49030819667343) true).map Grid.toRows)
private def box13231_6_gram6_right : Option (Grid 12) := box13231_6_gram6_rightRows.map Grid.ofRows
private theorem box13231_6_gram6_right_eq : splitChild? row13231Orientation.signs box13231_6_gram6_run0 0 0 3 4 (49030819667343) true = box13231_6_gram6_right := by decide +kernel

private def box13231_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram6_left.bind (run row13231Orientation.signs 7 0xb054a0735043a3b454b390414031))).map Grid.toRows)
private def box13231_6_gram7_run0 : Option (Grid 12) := box13231_6_gram7_run0Rows.map Grid.ofRows
private theorem box13231_6_gram7_run0_eq : (box13231_6_gram6_left.bind (run row13231Orientation.signs 7 0xb054a0735043a3b454b390414031)) = box13231_6_gram7_run0 := by decide +kernel

private theorem box13231_6_gram7_run : box13231_6_gram6_left.bind (run row13231Orientation.signs 7 0xb054a0735043a3b454b390414031) = box13231_6_gram7_run0 :=
  box13231_6_gram7_run0_eq

private def box13231_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram7_run0 0 0 4 7 (-128829503686216) false).map Grid.toRows)
private def box13231_6_gram7_left : Option (Grid 12) := box13231_6_gram7_leftRows.map Grid.ofRows
private theorem box13231_6_gram7_left_eq : splitChild? row13231Orientation.signs box13231_6_gram7_run0 0 0 4 7 (-128829503686216) false = box13231_6_gram7_left := by decide +kernel

private def box13231_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram7_run0 0 0 4 7 (-128829503686216) true).map Grid.toRows)
private def box13231_6_gram7_right : Option (Grid 12) := box13231_6_gram7_rightRows.map Grid.ofRows
private theorem box13231_6_gram7_right_eq : splitChild? row13231Orientation.signs box13231_6_gram7_run0 0 0 4 7 (-128829503686216) true = box13231_6_gram7_right := by decide +kernel

private def box13231_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram7_left.bind (run row13231Orientation.signs 9 0xb6a476a46194a9b76497a3b4ba7491748473))).map Grid.toRows)
private def box13231_6_gram8_run0 : Option (Grid 12) := box13231_6_gram8_run0Rows.map Grid.ofRows
private theorem box13231_6_gram8_run0_eq : (box13231_6_gram7_left.bind (run row13231Orientation.signs 9 0xb6a476a46194a9b76497a3b4ba7491748473)) = box13231_6_gram8_run0 := by decide +kernel

private theorem box13231_6_gram8_run : box13231_6_gram7_left.bind (run row13231Orientation.signs 9 0xb6a476a46194a9b76497a3b4ba7491748473) = box13231_6_gram8_run0 :=
  box13231_6_gram8_run0_eq

private def box13231_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram8_run0 0 0 3 4 (34547463876660) false).map Grid.toRows)
private def box13231_6_gram8_left : Option (Grid 12) := box13231_6_gram8_leftRows.map Grid.ofRows
private theorem box13231_6_gram8_left_eq : splitChild? row13231Orientation.signs box13231_6_gram8_run0 0 0 3 4 (34547463876660) false = box13231_6_gram8_left := by decide +kernel

private def box13231_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram8_run0 0 0 3 4 (34547463876660) true).map Grid.toRows)
private def box13231_6_gram8_right : Option (Grid 12) := box13231_6_gram8_rightRows.map Grid.ofRows
private theorem box13231_6_gram8_right_eq : splitChild? row13231Orientation.signs box13231_6_gram8_run0 0 0 3 4 (34547463876660) true = box13231_6_gram8_right := by decide +kernel

private def box13231_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram8_left.bind (run row13231Orientation.signs 25 0x76a476906490647090a6a09470436052a97165a4a08454b370b3b0435043a5b7b3a775b4a584a37454b38473754390414031))).map Grid.toRows)
private def box13231_6_gram9_run0 : Option (Grid 12) := box13231_6_gram9_run0Rows.map Grid.ofRows
private theorem box13231_6_gram9_run0_eq : (box13231_6_gram8_left.bind (run row13231Orientation.signs 25 0x76a476906490647090a6a09470436052a97165a4a08454b370b3b0435043a5b7b3a775b4a584a37454b38473754390414031)) = box13231_6_gram9_run0 := by decide +kernel

private theorem box13231_6_gram9_run : box13231_6_gram8_left.bind (run row13231Orientation.signs 25 0x76a476906490647090a6a09470436052a97165a4a08454b370b3b0435043a5b7b3a775b4a584a37454b38473754390414031) = box13231_6_gram9_run0 :=
  box13231_6_gram9_run0_eq

def box13231_6_gram9 : Tree 12 := .close 25 0x76a476906490647090a6a09470436052a97165a4a08454b370b3b0435043a5b7b3a775b4a584a37454b38473754390414031
private theorem box13231_6_gram9_checked : box13231_6_gram9.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box13231_6_gram9_run (by decide +kernel)

private def box13231_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram8_right.bind (run row13231Orientation.signs 30 0x6490643090b690a6b0436052a9719071607165a4a084a5b365b354b371838143704363b9b3a763a7a5b4a3b4a5847084a37493748473804350434031))).map Grid.toRows)
private def box13231_6_gram10_run0 : Option (Grid 12) := box13231_6_gram10_run0Rows.map Grid.ofRows
private theorem box13231_6_gram10_run0_eq : (box13231_6_gram8_right.bind (run row13231Orientation.signs 30 0x6490643090b690a6b0436052a9719071607165a4a084a5b365b354b371838143704363b9b3a763a7a5b4a3b4a5847084a37493748473804350434031)) = box13231_6_gram10_run0 := by decide +kernel

private theorem box13231_6_gram10_run : box13231_6_gram8_right.bind (run row13231Orientation.signs 30 0x6490643090b690a6b0436052a9719071607165a4a084a5b365b354b371838143704363b9b3a763a7a5b4a3b4a5847084a37493748473804350434031) = box13231_6_gram10_run0 :=
  box13231_6_gram10_run0_eq

def box13231_6_gram10 : Tree 12 := .close 30 0x6490643090b690a6b0436052a9719071607165a4a084a5b365b354b371838143704363b9b3a763a7a5b4a3b4a5847084a37493748473804350434031
private theorem box13231_6_gram10_checked : box13231_6_gram10.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box13231_6_gram10_run (by decide +kernel)

def box13231_6_gram8 : Tree 12 := .split 9 0xb6a476a46194a9b76497a3b4ba7491748473 3 4 (34547463876660) box13231_6_gram9 box13231_6_gram10
private theorem box13231_6_gram8_checked : box13231_6_gram8.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram7_left = true :=
  Tree.checkToFrom_split_eq box13231_6_gram8_run box13231_6_gram8_left_eq box13231_6_gram8_right_eq box13231_6_gram9_checked box13231_6_gram10_checked

private def box13231_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram7_right.bind (run row13231Orientation.signs 32 0x4053504350626071407170617031716076106197609790a6917665a454b3605276a1a071907164706170a5b7b3a775b4a3b465a454b3a073754370435043605276a16120a5b7b3a775b4a3b465a454b370b37543b04350436052a5b7b3a775b4a3b465a454b3a9b7a5b7b3a776a46194ba74a37491747543))).map Grid.toRows)
private def box13231_6_gram11_run0 : Option (Grid 12) := box13231_6_gram11_run0Rows.map Grid.ofRows
private theorem box13231_6_gram11_run0_eq : (box13231_6_gram7_right.bind (run row13231Orientation.signs 32 0x4053504350626071407170617031716076106197609790a6917665a454b3605276a1a071907164706170a5b7b3a775b4a3b465a454b3a073754370435043605276a16120a5b7b3a775b4a3b465a454b370b37543b04350436052a5b7b3a775b4a3b465a454b3a9b7a5b7b3a776a46194ba74a37491747543)) = box13231_6_gram11_run0 := by decide +kernel

private def box13231_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram11_run0.bind (run row13231Orientation.signs 28 0x4053504350626071407170617031716076106197609790a6917665a454b3605276a1a071907164706170a5b7b3a775b4a3b465a454b3a073))).map Grid.toRows)
private def box13231_6_gram11_run32 : Option (Grid 12) := box13231_6_gram11_run32Rows.map Grid.ofRows
private theorem box13231_6_gram11_run32_eq : (box13231_6_gram11_run0.bind (run row13231Orientation.signs 28 0x4053504350626071407170617031716076106197609790a6917665a454b3605276a1a071907164706170a5b7b3a775b4a3b465a454b3a073)) = box13231_6_gram11_run32 := by decide +kernel

private theorem box13231_6_gram11_run : box13231_6_gram7_right.bind (run row13231Orientation.signs 60 0x4053504350626071407170617031716076106197609790a6917665a454b3605276a1a071907164706170a5b7b3a775b4a3b465a454b3a073754370435043605276a16120a5b7b3a775b4a3b465a454b370b37543b04350436052a5b7b3a775b4a3b465a454b3a9b7a5b7b3a776a46194ba74a37491747543) = box13231_6_gram11_run32 :=
  run_from_eq row13231Orientation.signs 32 28 0x4053504350626071407170617031716076106197609790a6917665a454b3605276a1a071907164706170a5b7b3a775b4a3b465a454b3a073754370435043605276a16120a5b7b3a775b4a3b465a454b370b37543b04350436052a5b7b3a775b4a3b465a454b3a9b7a5b7b3a776a46194ba74a37491747543 box13231_6_gram11_run0_eq (box13231_6_gram11_run32_eq)

def box13231_6_gram11 : Tree 12 := .close 60 0x4053504350626071407170617031716076106197609790a6917665a454b3605276a1a071907164706170a5b7b3a775b4a3b465a454b3a073754370435043605276a16120a5b7b3a775b4a3b465a454b370b37543b04350436052a5b7b3a775b4a3b465a454b3a9b7a5b7b3a776a46194ba74a37491747543
private theorem box13231_6_gram11_checked : box13231_6_gram11.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box13231_6_gram11_run (by decide +kernel)

def box13231_6_gram7 : Tree 12 := .split 7 0xb054a0735043a3b454b390414031 4 7 (-128829503686216) box13231_6_gram8 box13231_6_gram11
private theorem box13231_6_gram7_checked : box13231_6_gram7.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box13231_6_gram7_run box13231_6_gram7_left_eq box13231_6_gram7_right_eq box13231_6_gram8_checked box13231_6_gram11_checked

private def box13231_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram6_right.bind (run row13231Orientation.signs 7 0x708380439374b054847350434031))).map Grid.toRows)
private def box13231_6_gram12_run0 : Option (Grid 12) := box13231_6_gram12_run0Rows.map Grid.ofRows
private theorem box13231_6_gram12_run0_eq : (box13231_6_gram6_right.bind (run row13231Orientation.signs 7 0x708380439374b054847350434031)) = box13231_6_gram12_run0 := by decide +kernel

private theorem box13231_6_gram12_run : box13231_6_gram6_right.bind (run row13231Orientation.signs 7 0x708380439374b054847350434031) = box13231_6_gram12_run0 :=
  box13231_6_gram12_run0_eq

private def box13231_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram12_run0 0 0 4 7 (-128829503686216) false).map Grid.toRows)
private def box13231_6_gram12_left : Option (Grid 12) := box13231_6_gram12_leftRows.map Grid.ofRows
private theorem box13231_6_gram12_left_eq : splitChild? row13231Orientation.signs box13231_6_gram12_run0 0 0 4 7 (-128829503686216) false = box13231_6_gram12_left := by decide +kernel

private def box13231_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram12_run0 0 0 4 7 (-128829503686216) true).map Grid.toRows)
private def box13231_6_gram12_right : Option (Grid 12) := box13231_6_gram12_rightRows.map Grid.ofRows
private theorem box13231_6_gram12_right_eq : splitChild? row13231Orientation.signs box13231_6_gram12_run0 0 0 4 7 (-128829503686216) true = box13231_6_gram12_right := by decide +kernel

private def box13231_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram12_left.bind (run row13231Orientation.signs 32 0x4096907690746052907160717061603164806380618071608640609886b7619765b3605276a163806170864063986098b6a476a46194508465b354b360526480638086405043605263a7b387508465b354b3b8a3907163b9a3b7b3a763a7b387a3b4b6a47084b8a37183814380439031a3b7b3a76497a3b4b8a4ba7493749174817484737043))).map Grid.toRows)
private def box13231_6_gram13_run0 : Option (Grid 12) := box13231_6_gram13_run0Rows.map Grid.ofRows
private theorem box13231_6_gram13_run0_eq : (box13231_6_gram12_left.bind (run row13231Orientation.signs 32 0x4096907690746052907160717061603164806380618071608640609886b7619765b3605276a163806170864063986098b6a476a46194508465b354b360526480638086405043605263a7b387508465b354b3b8a3907163b9a3b7b3a763a7b387a3b4b6a47084b8a37183814380439031a3b7b3a76497a3b4b8a4ba7493749174817484737043)) = box13231_6_gram13_run0 := by decide +kernel

private def box13231_6_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram13_run0.bind (run row13231Orientation.signs 32 0x4096907690746052907160717061603164806380618071608640609886b7619765b3605276a163806170864063986098b6a476a46194508465b354b360526480638086405043))).map Grid.toRows)
private def box13231_6_gram13_run32 : Option (Grid 12) := box13231_6_gram13_run32Rows.map Grid.ofRows
private theorem box13231_6_gram13_run32_eq : (box13231_6_gram13_run0.bind (run row13231Orientation.signs 32 0x4096907690746052907160717061603164806380618071608640609886b7619765b3605276a163806170864063986098b6a476a46194508465b354b360526480638086405043)) = box13231_6_gram13_run32 := by decide +kernel

private def box13231_6_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram13_run32.bind (run row13231Orientation.signs 3 0x409690769074))).map Grid.toRows)
private def box13231_6_gram13_run64 : Option (Grid 12) := box13231_6_gram13_run64Rows.map Grid.ofRows
private theorem box13231_6_gram13_run64_eq : (box13231_6_gram13_run32.bind (run row13231Orientation.signs 3 0x409690769074)) = box13231_6_gram13_run64 := by decide +kernel

private theorem box13231_6_gram13_run : box13231_6_gram12_left.bind (run row13231Orientation.signs 67 0x4096907690746052907160717061603164806380618071608640609886b7619765b3605276a163806170864063986098b6a476a46194508465b354b360526480638086405043605263a7b387508465b354b3b8a3907163b9a3b7b3a763a7b387a3b4b6a47084b8a37183814380439031a3b7b3a76497a3b4b8a4ba7493749174817484737043) = box13231_6_gram13_run64 :=
  run_from_eq row13231Orientation.signs 32 35 0x4096907690746052907160717061603164806380618071608640609886b7619765b3605276a163806170864063986098b6a476a46194508465b354b360526480638086405043605263a7b387508465b354b3b8a3907163b9a3b7b3a763a7b387a3b4b6a47084b8a37183814380439031a3b7b3a76497a3b4b8a4ba7493749174817484737043 box13231_6_gram13_run0_eq (run_from_eq row13231Orientation.signs 32 3 0x4096907690746052907160717061603164806380618071608640609886b7619765b3605276a163806170864063986098b6a476a46194508465b354b360526480638086405043 box13231_6_gram13_run32_eq (box13231_6_gram13_run64_eq))

def box13231_6_gram13 : Tree 12 := .close 67 0x4096907690746052907160717061603164806380618071608640609886b7619765b3605276a163806170864063986098b6a476a46194508465b354b360526480638086405043605263a7b387508465b354b3b8a3907163b9a3b7b3a763a7b387a3b4b6a47084b8a37183814380439031a3b7b3a76497a3b4b8a4ba7493749174817484737043
private theorem box13231_6_gram13_checked : box13231_6_gram13.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box13231_6_gram13_run (by decide +kernel)

private def box13231_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram12_right.bind (run row13231Orientation.signs 6 0xb6a476a46194ba74a9749174))).map Grid.toRows)
private def box13231_6_gram14_run0 : Option (Grid 12) := box13231_6_gram14_run0Rows.map Grid.ofRows
private theorem box13231_6_gram14_run0_eq : (box13231_6_gram12_right.bind (run row13231Orientation.signs 6 0xb6a476a46194ba74a9749174)) = box13231_6_gram14_run0 := by decide +kernel

private theorem box13231_6_gram14_run : box13231_6_gram12_right.bind (run row13231Orientation.signs 6 0xb6a476a46194ba74a9749174) = box13231_6_gram14_run0 :=
  box13231_6_gram14_run0_eq

private def box13231_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram14_run0 0 0 3 4 (63514175458026) false).map Grid.toRows)
private def box13231_6_gram14_left : Option (Grid 12) := box13231_6_gram14_leftRows.map Grid.ofRows
private theorem box13231_6_gram14_left_eq : splitChild? row13231Orientation.signs box13231_6_gram14_run0 0 0 3 4 (63514175458026) false = box13231_6_gram14_left := by decide +kernel

private def box13231_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram14_run0 0 0 3 4 (63514175458026) true).map Grid.toRows)
private def box13231_6_gram14_right : Option (Grid 12) := box13231_6_gram14_rightRows.map Grid.ofRows
private theorem box13231_6_gram14_right_eq : splitChild? row13231Orientation.signs box13231_6_gram14_run0 0 0 3 4 (63514175458026) true = box13231_6_gram14_right := by decide +kernel

private def box13231_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram14_left.bind (run row13231Orientation.signs 32 0x6094906464536052907163b0638086406540652090b690a6b6a46074605276a16470612065b35043605263a0a3b4a1b4a0b4607465b354b3b143b043605276a1a97163b9b3a763a7a1b4a3747183b143814380435043b140b1a7a3b4b374b07454b38473704390414031))).map Grid.toRows)
private def box13231_6_gram15_run0 : Option (Grid 12) := box13231_6_gram15_run0Rows.map Grid.ofRows
private theorem box13231_6_gram15_run0_eq : (box13231_6_gram14_left.bind (run row13231Orientation.signs 32 0x6094906464536052907163b0638086406540652090b690a6b6a46074605276a16470612065b35043605263a0a3b4a1b4a0b4607465b354b3b143b043605276a1a97163b9b3a763a7a1b4a3747183b143814380435043b140b1a7a3b4b374b07454b38473704390414031)) = box13231_6_gram15_run0 := by decide +kernel

private def box13231_6_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram15_run0.bind (run row13231Orientation.signs 21 0x6094906464536052907163b0638086406540652090b690a6b6a46074605276a16470612065b350436052))).map Grid.toRows)
private def box13231_6_gram15_run32 : Option (Grid 12) := box13231_6_gram15_run32Rows.map Grid.ofRows
private theorem box13231_6_gram15_run32_eq : (box13231_6_gram15_run0.bind (run row13231Orientation.signs 21 0x6094906464536052907163b0638086406540652090b690a6b6a46074605276a16470612065b350436052)) = box13231_6_gram15_run32 := by decide +kernel

private theorem box13231_6_gram15_run : box13231_6_gram14_left.bind (run row13231Orientation.signs 53 0x6094906464536052907163b0638086406540652090b690a6b6a46074605276a16470612065b35043605263a0a3b4a1b4a0b4607465b354b3b143b043605276a1a97163b9b3a763a7a1b4a3747183b143814380435043b140b1a7a3b4b374b07454b38473704390414031) = box13231_6_gram15_run32 :=
  run_from_eq row13231Orientation.signs 32 21 0x6094906464536052907163b0638086406540652090b690a6b6a46074605276a16470612065b35043605263a0a3b4a1b4a0b4607465b354b3b143b043605276a1a97163b9b3a763a7a1b4a3747183b143814380435043b140b1a7a3b4b374b07454b38473704390414031 box13231_6_gram15_run0_eq (box13231_6_gram15_run32_eq)

def box13231_6_gram15 : Tree 12 := .close 53 0x6094906464536052907163b0638086406540652090b690a6b6a46074605276a16470612065b35043605263a0a3b4a1b4a0b4607465b354b3b143b043605276a1a97163b9b3a763a7a1b4a3747183b143814380435043b140b1a7a3b4b374b07454b38473704390414031
private theorem box13231_6_gram15_checked : box13231_6_gram15.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box13231_6_gram15_run (by decide +kernel)

private def box13231_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram14_right.bind (run row13231Orientation.signs 32 0x432032b9429892a6a296a2b392b3b2538243a97142b082403240b38742a6a2b3b25342533240b285a3b4a1b4b8a454b34253b14382403240a8b7b1a7b38742a6b840b140a2304210a3b4a0b48473b04380434031))).map Grid.toRows)
private def box13231_6_gram16_run0 : Option (Grid 12) := box13231_6_gram16_run0Rows.map Grid.ofRows
private theorem box13231_6_gram16_run0_eq : (box13231_6_gram14_right.bind (run row13231Orientation.signs 32 0x432032b9429892a6a296a2b392b3b2538243a97142b082403240b38742a6a2b3b25342533240b285a3b4a1b4b8a454b34253b14382403240a8b7b1a7b38742a6b840b140a2304210a3b4a0b48473b04380434031)) = box13231_6_gram16_run0 := by decide +kernel

private def box13231_6_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram16_run0.bind (run row13231Orientation.signs 10 0x432032b9429892a6a296a2b392b3b2538243a971))).map Grid.toRows)
private def box13231_6_gram16_run32 : Option (Grid 12) := box13231_6_gram16_run32Rows.map Grid.ofRows
private theorem box13231_6_gram16_run32_eq : (box13231_6_gram16_run0.bind (run row13231Orientation.signs 10 0x432032b9429892a6a296a2b392b3b2538243a971)) = box13231_6_gram16_run32 := by decide +kernel

private theorem box13231_6_gram16_run : box13231_6_gram14_right.bind (run row13231Orientation.signs 42 0x432032b9429892a6a296a2b392b3b2538243a97142b082403240b38742a6a2b3b25342533240b285a3b4a1b4b8a454b34253b14382403240a8b7b1a7b38742a6b840b140a2304210a3b4a0b48473b04380434031) = box13231_6_gram16_run32 :=
  run_from_eq row13231Orientation.signs 32 10 0x432032b9429892a6a296a2b392b3b2538243a97142b082403240b38742a6a2b3b25342533240b285a3b4a1b4b8a454b34253b14382403240a8b7b1a7b38742a6b840b140a2304210a3b4a0b48473b04380434031 box13231_6_gram16_run0_eq (box13231_6_gram16_run32_eq)

def box13231_6_gram16 : Tree 12 := .close 42 0x432032b9429892a6a296a2b392b3b2538243a97142b082403240b38742a6a2b3b25342533240b285a3b4a1b4b8a454b34253b14382403240a8b7b1a7b38742a6b840b140a2304210a3b4a0b48473b04380434031
private theorem box13231_6_gram16_checked : box13231_6_gram16.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box13231_6_gram16_run (by decide +kernel)

def box13231_6_gram14 : Tree 12 := .split 6 0xb6a476a46194ba74a9749174 3 4 (63514175458026) box13231_6_gram15 box13231_6_gram16
private theorem box13231_6_gram14_checked : box13231_6_gram14.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box13231_6_gram14_run box13231_6_gram14_left_eq box13231_6_gram14_right_eq box13231_6_gram15_checked box13231_6_gram16_checked

def box13231_6_gram12 : Tree 12 := .split 7 0x708380439374b054847350434031 4 7 (-128829503686216) box13231_6_gram13 box13231_6_gram14
private theorem box13231_6_gram12_checked : box13231_6_gram12.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box13231_6_gram12_run box13231_6_gram12_left_eq box13231_6_gram12_right_eq box13231_6_gram13_checked box13231_6_gram14_checked

def box13231_6_gram6 : Tree 12 := .split 1 0xba74 3 4 (49030819667343) box13231_6_gram7 box13231_6_gram12
private theorem box13231_6_gram6_checked : box13231_6_gram6.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box13231_6_gram6_run box13231_6_gram6_left_eq box13231_6_gram6_right_eq box13231_6_gram7_checked box13231_6_gram12_checked

def box13231_6_gram2 : Tree 12 := .split 2 0x54b37483 4 7 (-144439986085921) box13231_6_gram3 box13231_6_gram6
private theorem box13231_6_gram2_checked : box13231_6_gram2.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box13231_6_gram2_run box13231_6_gram2_left_eq box13231_6_gram2_right_eq box13231_6_gram3_checked box13231_6_gram6_checked

private def box13231_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram1_right.bind (run row13231Orientation.signs 32 0xa8b7b1a7b387b8a4ba748473b04380434031b8404310a8b7b387b187748384738143b04380434031b84043108473b04340314310b0a8b0a7a0b4b8a4a0847084ba7474838473b043804370439041403143108473403143109374a0414031))).map Grid.toRows)
private def box13231_6_gram17_run0 : Option (Grid 12) := box13231_6_gram17_run0Rows.map Grid.ofRows
private theorem box13231_6_gram17_run0_eq : (box13231_6_gram1_right.bind (run row13231Orientation.signs 32 0xa8b7b1a7b387b8a4ba748473b04380434031b8404310a8b7b387b187748384738143b04380434031b84043108473b04340314310b0a8b0a7a0b4b8a4a0847084ba7474838473b043804370439041403143108473403143109374a0414031)) = box13231_6_gram17_run0 := by decide +kernel

private def box13231_6_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram17_run0.bind (run row13231Orientation.signs 15 0xa8b7b1a7b387b8a4ba748473b04380434031b8404310a8b7b387b1877483))).map Grid.toRows)
private def box13231_6_gram17_run32 : Option (Grid 12) := box13231_6_gram17_run32Rows.map Grid.ofRows
private theorem box13231_6_gram17_run32_eq : (box13231_6_gram17_run0.bind (run row13231Orientation.signs 15 0xa8b7b1a7b387b8a4ba748473b04380434031b8404310a8b7b387b1877483)) = box13231_6_gram17_run32 := by decide +kernel

private theorem box13231_6_gram17_run : box13231_6_gram1_right.bind (run row13231Orientation.signs 47 0xa8b7b1a7b387b8a4ba748473b04380434031b8404310a8b7b387b187748384738143b04380434031b84043108473b04340314310b0a8b0a7a0b4b8a4a0847084ba7474838473b043804370439041403143108473403143109374a0414031) = box13231_6_gram17_run32 :=
  run_from_eq row13231Orientation.signs 32 15 0xa8b7b1a7b387b8a4ba748473b04380434031b8404310a8b7b387b187748384738143b04380434031b84043108473b04340314310b0a8b0a7a0b4b8a4a0847084ba7474838473b043804370439041403143108473403143109374a0414031 box13231_6_gram17_run0_eq (box13231_6_gram17_run32_eq)

private def box13231_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram17_run32 0 0 3 4 (93503638642021) false).map Grid.toRows)
private def box13231_6_gram17_left : Option (Grid 12) := box13231_6_gram17_leftRows.map Grid.ofRows
private theorem box13231_6_gram17_left_eq : splitChild? row13231Orientation.signs box13231_6_gram17_run32 0 0 3 4 (93503638642021) false = box13231_6_gram17_left := by decide +kernel

private def box13231_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram17_run32 0 0 3 4 (93503638642021) true).map Grid.toRows)
private def box13231_6_gram17_right : Option (Grid 12) := box13231_6_gram17_rightRows.map Grid.ofRows
private theorem box13231_6_gram17_right_eq : splitChild? row13231Orientation.signs box13231_6_gram17_run32 0 0 3 4 (93503638642021) true = box13231_6_gram17_right := by decide +kernel

private def box13231_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram17_left.bind (run row13231Orientation.signs 32 0xb052b29092a6508454b3a2b3b253b04390b2a971b2903240a3b7b38792a642a6b285a1b4b8a4b143b043a97182a0b840a23071304210a8b7b387a3b4a1b4a0b4b8a4ba7491749074748370838473b143b0439043804370434031b840))).map Grid.toRows)
private def box13231_6_gram18_run0 : Option (Grid 12) := box13231_6_gram18_run0Rows.map Grid.ofRows
private theorem box13231_6_gram18_run0_eq : (box13231_6_gram17_left.bind (run row13231Orientation.signs 32 0xb052b29092a6508454b3a2b3b253b04390b2a971b2903240a3b7b38792a642a6b285a1b4b8a4b143b043a97182a0b840a23071304210a8b7b387a3b4a1b4a0b4b8a4ba7491749074748370838473b143b0439043804370434031b840)) = box13231_6_gram18_run0 := by decide +kernel

private def box13231_6_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram18_run0.bind (run row13231Orientation.signs 14 0xb052b29092a6508454b3a2b3b253b04390b2a971b2903240a3b7b387))).map Grid.toRows)
private def box13231_6_gram18_run32 : Option (Grid 12) := box13231_6_gram18_run32Rows.map Grid.ofRows
private theorem box13231_6_gram18_run32_eq : (box13231_6_gram18_run0.bind (run row13231Orientation.signs 14 0xb052b29092a6508454b3a2b3b253b04390b2a971b2903240a3b7b387)) = box13231_6_gram18_run32 := by decide +kernel

private theorem box13231_6_gram18_run : box13231_6_gram17_left.bind (run row13231Orientation.signs 46 0xb052b29092a6508454b3a2b3b253b04390b2a971b2903240a3b7b38792a642a6b285a1b4b8a4b143b043a97182a0b840a23071304210a8b7b387a3b4a1b4a0b4b8a4ba7491749074748370838473b143b0439043804370434031b840) = box13231_6_gram18_run32 :=
  run_from_eq row13231Orientation.signs 32 14 0xb052b29092a6508454b3a2b3b253b04390b2a971b2903240a3b7b38792a642a6b285a1b4b8a4b143b043a97182a0b840a23071304210a8b7b387a3b4a1b4a0b4b8a4ba7491749074748370838473b143b0439043804370434031b840 box13231_6_gram18_run0_eq (box13231_6_gram18_run32_eq)

def box13231_6_gram18 : Tree 12 := .close 46 0xb052b29092a6508454b3a2b3b253b04390b2a971b2903240a3b7b38792a642a6b285a1b4b8a4b143b043a97182a0b840a23071304210a8b7b387a3b4a1b4a0b4b8a4ba7491749074748370838473b143b0439043804370434031b840
private theorem box13231_6_gram18_checked : box13231_6_gram18.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box13231_6_gram18_run (by decide +kernel)

private def box13231_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram17_right.bind (run row13231Orientation.signs 1 0x7043))).map Grid.toRows)
private def box13231_6_gram19_run0 : Option (Grid 12) := box13231_6_gram19_run0Rows.map Grid.ofRows
private theorem box13231_6_gram19_run0_eq : (box13231_6_gram17_right.bind (run row13231Orientation.signs 1 0x7043)) = box13231_6_gram19_run0 := by decide +kernel

private theorem box13231_6_gram19_run : box13231_6_gram17_right.bind (run row13231Orientation.signs 1 0x7043) = box13231_6_gram19_run0 :=
  box13231_6_gram19_run0_eq

def box13231_6_gram19 : Tree 12 := .close 1 0x7043
private theorem box13231_6_gram19_checked : box13231_6_gram19.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box13231_6_gram19_run (by decide +kernel)

def box13231_6_gram17 : Tree 12 := .split 47 0xa8b7b1a7b387b8a4ba748473b04380434031b8404310a8b7b387b187748384738143b04380434031b84043108473b04340314310b0a8b0a7a0b4b8a4a0847084ba7474838473b043804370439041403143108473403143109374a0414031 3 4 (93503638642021) box13231_6_gram18 box13231_6_gram19
private theorem box13231_6_gram17_checked : box13231_6_gram17.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box13231_6_gram17_run box13231_6_gram17_left_eq box13231_6_gram17_right_eq box13231_6_gram18_checked box13231_6_gram19_checked

def box13231_6_gram1 : Tree 12 := .split 2 0x64974371 3 4 (77997531248709) box13231_6_gram2 box13231_6_gram17
theorem box13231_6_gram1_checked : box13231_6_gram1.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box13231_6_gram1_run box13231_6_gram1_left_eq box13231_6_gram1_right_eq box13231_6_gram2_checked box13231_6_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
