module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box10.Bounds

/-! # Gram checks for row 13231 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13231_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram0_left.bind (run row13231Orientation.signs 4 0x54b7649775844371))).map Grid.toRows)
private def box13231_10_gram1_run0 : Option (Grid 12) := box13231_10_gram1_run0Rows.map Grid.ofRows
private theorem box13231_10_gram1_run0_eq : (box13231_10_gram0_left.bind (run row13231Orientation.signs 4 0x54b7649775844371)) = box13231_10_gram1_run0 := by decide +kernel

private theorem box13231_10_gram1_run : box13231_10_gram0_left.bind (run row13231Orientation.signs 4 0x54b7649775844371) = box13231_10_gram1_run0 :=
  box13231_10_gram1_run0_eq

private def box13231_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram1_run0 0 0 3 4 (78116079406900) false).map Grid.toRows)
private def box13231_10_gram1_left : Option (Grid 12) := box13231_10_gram1_leftRows.map Grid.ofRows
private theorem box13231_10_gram1_left_eq : splitChild? row13231Orientation.signs box13231_10_gram1_run0 0 0 3 4 (78116079406900) false = box13231_10_gram1_left := by decide +kernel

private def box13231_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram1_run0 0 0 3 4 (78116079406900) true).map Grid.toRows)
private def box13231_10_gram1_right : Option (Grid 12) := box13231_10_gram1_rightRows.map Grid.ofRows
private theorem box13231_10_gram1_right_eq : splitChild? row13231Orientation.signs box13231_10_gram1_run0 0 0 3 4 (78116079406900) true = box13231_10_gram1_right := by decide +kernel

private def box13231_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram1_left.bind (run row13231Orientation.signs 1 0x54b3))).map Grid.toRows)
private def box13231_10_gram2_run0 : Option (Grid 12) := box13231_10_gram2_run0Rows.map Grid.ofRows
private theorem box13231_10_gram2_run0_eq : (box13231_10_gram1_left.bind (run row13231Orientation.signs 1 0x54b3)) = box13231_10_gram2_run0 := by decide +kernel

private theorem box13231_10_gram2_run : box13231_10_gram1_left.bind (run row13231Orientation.signs 1 0x54b3) = box13231_10_gram2_run0 :=
  box13231_10_gram2_run0_eq

private def box13231_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram2_run0 0 0 3 4 (51260899135575) false).map Grid.toRows)
private def box13231_10_gram2_left : Option (Grid 12) := box13231_10_gram2_leftRows.map Grid.ofRows
private theorem box13231_10_gram2_left_eq : splitChild? row13231Orientation.signs box13231_10_gram2_run0 0 0 3 4 (51260899135575) false = box13231_10_gram2_left := by decide +kernel

private def box13231_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram2_run0 0 0 3 4 (51260899135575) true).map Grid.toRows)
private def box13231_10_gram2_right : Option (Grid 12) := box13231_10_gram2_rightRows.map Grid.ofRows
private theorem box13231_10_gram2_right_eq : splitChild? row13231Orientation.signs box13231_10_gram2_run0 0 0 3 4 (51260899135575) true = box13231_10_gram2_right := by decide +kernel

private def box13231_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram2_left.bind (run row13231Orientation.signs 2 0x74834031))).map Grid.toRows)
private def box13231_10_gram3_run0 : Option (Grid 12) := box13231_10_gram3_run0Rows.map Grid.ofRows
private theorem box13231_10_gram3_run0_eq : (box13231_10_gram2_left.bind (run row13231Orientation.signs 2 0x74834031)) = box13231_10_gram3_run0 := by decide +kernel

private theorem box13231_10_gram3_run : box13231_10_gram2_left.bind (run row13231Orientation.signs 2 0x74834031) = box13231_10_gram3_run0 :=
  box13231_10_gram3_run0_eq

private def box13231_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram3_run0 0 0 4 7 (-138300343445248) false).map Grid.toRows)
private def box13231_10_gram3_left : Option (Grid 12) := box13231_10_gram3_leftRows.map Grid.ofRows
private theorem box13231_10_gram3_left_eq : splitChild? row13231Orientation.signs box13231_10_gram3_run0 0 0 4 7 (-138300343445248) false = box13231_10_gram3_left := by decide +kernel

private def box13231_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram3_run0 0 0 4 7 (-138300343445248) true).map Grid.toRows)
private def box13231_10_gram3_right : Option (Grid 12) := box13231_10_gram3_rightRows.map Grid.ofRows
private theorem box13231_10_gram3_right_eq : splitChild? row13231Orientation.signs box13231_10_gram3_run0 0 0 4 7 (-138300343445248) true = box13231_10_gram3_right := by decide +kernel

private def box13231_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram3_left.bind (run row13231Orientation.signs 20 0x5043b38765a4a5b354b3b843b38776a46194b8436497a5b4a3b4b8a4a584a384ba74937491748473))).map Grid.toRows)
private def box13231_10_gram4_run0 : Option (Grid 12) := box13231_10_gram4_run0Rows.map Grid.ofRows
private theorem box13231_10_gram4_run0_eq : (box13231_10_gram3_left.bind (run row13231Orientation.signs 20 0x5043b38765a4a5b354b3b843b38776a46194b8436497a5b4a3b4b8a4a584a384ba74937491748473)) = box13231_10_gram4_run0 := by decide +kernel

private theorem box13231_10_gram4_run : box13231_10_gram3_left.bind (run row13231Orientation.signs 20 0x5043b38765a4a5b354b3b843b38776a46194b8436497a5b4a3b4b8a4a584a384ba74937491748473) = box13231_10_gram4_run0 :=
  box13231_10_gram4_run0_eq

private def box13231_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram4_run0 0 0 3 4 (37833308999912) false).map Grid.toRows)
private def box13231_10_gram4_left : Option (Grid 12) := box13231_10_gram4_leftRows.map Grid.ofRows
private theorem box13231_10_gram4_left_eq : splitChild? row13231Orientation.signs box13231_10_gram4_run0 0 0 3 4 (37833308999912) false = box13231_10_gram4_left := by decide +kernel

private def box13231_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram4_run0 0 0 3 4 (37833308999912) true).map Grid.toRows)
private def box13231_10_gram4_right : Option (Grid 12) := box13231_10_gram4_rightRows.map Grid.ofRows
private theorem box13231_10_gram4_right_eq : splitChild? row13231Orientation.signs box13231_10_gram4_run0 0 0 3 4 (37833308999912) true = box13231_10_gram4_right := by decide +kernel

private def box13231_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram4_left.bind (run row13231Orientation.signs 32 0x807686a476a460528690649086b76097907665a47084a5b380435043605276a190316170b6a465a4a5845384708454b3748371838473814380435043605293414031))).map Grid.toRows)
private def box13231_10_gram5_run0 : Option (Grid 12) := box13231_10_gram5_run0Rows.map Grid.ofRows
private theorem box13231_10_gram5_run0_eq : (box13231_10_gram4_left.bind (run row13231Orientation.signs 32 0x807686a476a460528690649086b76097907665a47084a5b380435043605276a190316170b6a465a4a5845384708454b3748371838473814380435043605293414031)) = box13231_10_gram5_run0 := by decide +kernel

private def box13231_10_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram5_run0.bind (run row13231Orientation.signs 1 0x8076))).map Grid.toRows)
private def box13231_10_gram5_run32 : Option (Grid 12) := box13231_10_gram5_run32Rows.map Grid.ofRows
private theorem box13231_10_gram5_run32_eq : (box13231_10_gram5_run0.bind (run row13231Orientation.signs 1 0x8076)) = box13231_10_gram5_run32 := by decide +kernel

private theorem box13231_10_gram5_run : box13231_10_gram4_left.bind (run row13231Orientation.signs 33 0x807686a476a460528690649086b76097907665a47084a5b380435043605276a190316170b6a465a4a5845384708454b3748371838473814380435043605293414031) = box13231_10_gram5_run32 :=
  run_from_eq row13231Orientation.signs 32 1 0x807686a476a460528690649086b76097907665a47084a5b380435043605276a190316170b6a465a4a5845384708454b3748371838473814380435043605293414031 box13231_10_gram5_run0_eq (box13231_10_gram5_run32_eq)

def box13231_10_gram5 : Tree 12 := .close 33 0x807686a476a460528690649086b76097907665a47084a5b380435043605276a190316170b6a465a4a5845384708454b3748371838473814380435043605293414031
private theorem box13231_10_gram5_checked : box13231_10_gram5.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box13231_10_gram5_run (by decide +kernel)

private def box13231_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram4_right.bind (run row13231Orientation.signs 17 0x409690766094708470436052903176a465a4a5849384508454b37483847380434031))).map Grid.toRows)
private def box13231_10_gram6_run0 : Option (Grid 12) := box13231_10_gram6_run0Rows.map Grid.ofRows
private theorem box13231_10_gram6_run0_eq : (box13231_10_gram4_right.bind (run row13231Orientation.signs 17 0x409690766094708470436052903176a465a4a5849384508454b37483847380434031)) = box13231_10_gram6_run0 := by decide +kernel

private theorem box13231_10_gram6_run : box13231_10_gram4_right.bind (run row13231Orientation.signs 17 0x409690766094708470436052903176a465a4a5849384508454b37483847380434031) = box13231_10_gram6_run0 :=
  box13231_10_gram6_run0_eq

def box13231_10_gram6 : Tree 12 := .close 17 0x409690766094708470436052903176a465a4a5849384508454b37483847380434031
private theorem box13231_10_gram6_checked : box13231_10_gram6.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box13231_10_gram6_run (by decide +kernel)

def box13231_10_gram4 : Tree 12 := .split 20 0x5043b38765a4a5b354b3b843b38776a46194b8436497a5b4a3b4b8a4a584a384ba74937491748473 3 4 (37833308999912) box13231_10_gram5 box13231_10_gram6
private theorem box13231_10_gram4_checked : box13231_10_gram4.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box13231_10_gram4_run box13231_10_gram4_left_eq box13231_10_gram4_right_eq box13231_10_gram5_checked box13231_10_gram6_checked

private def box13231_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram3_right.bind (run row13231Orientation.signs 5 0xa3b476a46194ba749174))).map Grid.toRows)
private def box13231_10_gram7_run0 : Option (Grid 12) := box13231_10_gram7_run0Rows.map Grid.ofRows
private theorem box13231_10_gram7_run0_eq : (box13231_10_gram3_right.bind (run row13231Orientation.signs 5 0xa3b476a46194ba749174)) = box13231_10_gram7_run0 := by decide +kernel

private theorem box13231_10_gram7_run : box13231_10_gram3_right.bind (run row13231Orientation.signs 5 0xa3b476a46194ba749174) = box13231_10_gram7_run0 :=
  box13231_10_gram7_run0_eq

private def box13231_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram7_run0 0 0 3 4 (37833308999912) false).map Grid.toRows)
private def box13231_10_gram7_left : Option (Grid 12) := box13231_10_gram7_leftRows.map Grid.ofRows
private theorem box13231_10_gram7_left_eq : splitChild? row13231Orientation.signs box13231_10_gram7_run0 0 0 3 4 (37833308999912) false = box13231_10_gram7_left := by decide +kernel

private def box13231_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram7_run0 0 0 3 4 (37833308999912) true).map Grid.toRows)
private def box13231_10_gram7_right : Option (Grid 12) := box13231_10_gram7_rightRows.map Grid.ofRows
private theorem box13231_10_gram7_right_eq : splitChild? row13231Orientation.signs box13231_10_gram7_run0 0 0 3 4 (37833308999912) true = box13231_10_gram7_right := by decide +kernel

private def box13231_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram7_left.bind (run row13231Orientation.signs 32 0x641064a761a7609770964096907671838143605276a165a19071a5617690849097806470917061706520a5b76197609770969176907675b45062605276a165a161705120a5b76197609790a654b3754351435043605276a165a1607161705120a5b7b3a7619775b4a3b454b37543514376a160716170b3a7a3b4605276a1a07190716170b3a7a3b465a4704350436052a971a5b7b3a775b4a3b4a0b465a454b370b3718375438143b0435043a5b7b3a7a584a374b05454b384737543504390414031))).map Grid.toRows)
private def box13231_10_gram8_run0 : Option (Grid 12) := box13231_10_gram8_run0Rows.map Grid.ofRows
private theorem box13231_10_gram8_run0_eq : (box13231_10_gram7_left.bind (run row13231Orientation.signs 32 0x641064a761a7609770964096907671838143605276a165a19071a5617690849097806470917061706520a5b76197609770969176907675b45062605276a165a161705120a5b76197609790a654b3754351435043605276a165a1607161705120a5b7b3a7619775b4a3b454b37543514376a160716170b3a7a3b4605276a1a07190716170b3a7a3b465a4704350436052a971a5b7b3a775b4a3b4a0b465a454b370b3718375438143b0435043a5b7b3a7a584a374b05454b384737543504390414031)) = box13231_10_gram8_run0 := by decide +kernel

private def box13231_10_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram8_run0.bind (run row13231Orientation.signs 32 0x641064a761a7609770964096907671838143605276a165a19071a5617690849097806470917061706520a5b76197609770969176907675b45062605276a165a161705120a5b76197609790a654b3754351435043605276a165a1607161705120a5b7b3a7619775b4a3b454b37543514376a160716170b3a7a3b4605276a1a0719071))).map Grid.toRows)
private def box13231_10_gram8_run32 : Option (Grid 12) := box13231_10_gram8_run32Rows.map Grid.ofRows
private theorem box13231_10_gram8_run32_eq : (box13231_10_gram8_run0.bind (run row13231Orientation.signs 32 0x641064a761a7609770964096907671838143605276a165a19071a5617690849097806470917061706520a5b76197609770969176907675b45062605276a165a161705120a5b76197609790a654b3754351435043605276a165a1607161705120a5b7b3a7619775b4a3b454b37543514376a160716170b3a7a3b4605276a1a0719071)) = box13231_10_gram8_run32 := by decide +kernel

private def box13231_10_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram8_run32.bind (run row13231Orientation.signs 32 0x641064a761a7609770964096907671838143605276a165a19071a5617690849097806470917061706520a5b76197609770969176907675b45062605276a165a16170))).map Grid.toRows)
private def box13231_10_gram8_run64 : Option (Grid 12) := box13231_10_gram8_run64Rows.map Grid.ofRows
private theorem box13231_10_gram8_run64_eq : (box13231_10_gram8_run32.bind (run row13231Orientation.signs 32 0x641064a761a7609770964096907671838143605276a165a19071a5617690849097806470917061706520a5b76197609770969176907675b45062605276a165a16170)) = box13231_10_gram8_run64 := by decide +kernel

private def box13231_10_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram8_run64.bind (run row13231Orientation.signs 1 0x6410))).map Grid.toRows)
private def box13231_10_gram8_run96 : Option (Grid 12) := box13231_10_gram8_run96Rows.map Grid.ofRows
private theorem box13231_10_gram8_run96_eq : (box13231_10_gram8_run64.bind (run row13231Orientation.signs 1 0x6410)) = box13231_10_gram8_run96 := by decide +kernel

private theorem box13231_10_gram8_run : box13231_10_gram7_left.bind (run row13231Orientation.signs 97 0x641064a761a7609770964096907671838143605276a165a19071a5617690849097806470917061706520a5b76197609770969176907675b45062605276a165a161705120a5b76197609790a654b3754351435043605276a165a1607161705120a5b7b3a7619775b4a3b454b37543514376a160716170b3a7a3b4605276a1a07190716170b3a7a3b465a4704350436052a971a5b7b3a775b4a3b4a0b465a454b370b3718375438143b0435043a5b7b3a7a584a374b05454b384737543504390414031) = box13231_10_gram8_run96 :=
  run_from_eq row13231Orientation.signs 32 65 0x641064a761a7609770964096907671838143605276a165a19071a5617690849097806470917061706520a5b76197609770969176907675b45062605276a165a161705120a5b76197609790a654b3754351435043605276a165a1607161705120a5b7b3a7619775b4a3b454b37543514376a160716170b3a7a3b4605276a1a07190716170b3a7a3b465a4704350436052a971a5b7b3a775b4a3b4a0b465a454b370b3718375438143b0435043a5b7b3a7a584a374b05454b384737543504390414031 box13231_10_gram8_run0_eq (run_from_eq row13231Orientation.signs 32 33 0x641064a761a7609770964096907671838143605276a165a19071a5617690849097806470917061706520a5b76197609770969176907675b45062605276a165a161705120a5b76197609790a654b3754351435043605276a165a1607161705120a5b7b3a7619775b4a3b454b37543514376a160716170b3a7a3b4605276a1a0719071 box13231_10_gram8_run32_eq (run_from_eq row13231Orientation.signs 32 1 0x641064a761a7609770964096907671838143605276a165a19071a5617690849097806470917061706520a5b76197609770969176907675b45062605276a165a16170 box13231_10_gram8_run64_eq (box13231_10_gram8_run96_eq)))

def box13231_10_gram8 : Tree 12 := .close 97 0x641064a761a7609770964096907671838143605276a165a19071a5617690849097806470917061706520a5b76197609770969176907675b45062605276a165a161705120a5b76197609790a654b3754351435043605276a165a1607161705120a5b7b3a7619775b4a3b454b37543514376a160716170b3a7a3b4605276a1a07190716170b3a7a3b465a4704350436052a971a5b7b3a775b4a3b4a0b465a454b370b3718375438143b0435043a5b7b3a7a584a374b05454b384737543504390414031
private theorem box13231_10_gram8_checked : box13231_10_gram8.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box13231_10_gram8_run (by decide +kernel)

private def box13231_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram7_right.bind (run row13231Orientation.signs 13 0x6052514051435043b1a754b37183708381438043847390414031))).map Grid.toRows)
private def box13231_10_gram9_run0 : Option (Grid 12) := box13231_10_gram9_run0Rows.map Grid.ofRows
private theorem box13231_10_gram9_run0_eq : (box13231_10_gram7_right.bind (run row13231Orientation.signs 13 0x6052514051435043b1a754b37183708381438043847390414031)) = box13231_10_gram9_run0 := by decide +kernel

private theorem box13231_10_gram9_run : box13231_10_gram7_right.bind (run row13231Orientation.signs 13 0x6052514051435043b1a754b37183708381438043847390414031) = box13231_10_gram9_run0 :=
  box13231_10_gram9_run0_eq

private def box13231_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram9_run0 0 0 4 7 (-127214520967380) false).map Grid.toRows)
private def box13231_10_gram9_left : Option (Grid 12) := box13231_10_gram9_leftRows.map Grid.ofRows
private theorem box13231_10_gram9_left_eq : splitChild? row13231Orientation.signs box13231_10_gram9_run0 0 0 4 7 (-127214520967380) false = box13231_10_gram9_left := by decide +kernel

private def box13231_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram9_run0 0 0 4 7 (-127214520967380) true).map Grid.toRows)
private def box13231_10_gram9_right : Option (Grid 12) := box13231_10_gram9_rightRows.map Grid.ofRows
private theorem box13231_10_gram9_right_eq : splitChild? row13231Orientation.signs box13231_10_gram9_run0 0 0 4 7 (-127214520967380) true = box13231_10_gram9_right := by decide +kernel

private def box13231_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram9_left.bind (run row13231Orientation.signs 26 0x40969076605276a190716071a1b476a465a46194b174a5b354b371838143a5b7b3a7b1a76497a3b4a584ba74a374917484737043))).map Grid.toRows)
private def box13231_10_gram10_run0 : Option (Grid 12) := box13231_10_gram10_run0Rows.map Grid.ofRows
private theorem box13231_10_gram10_run0_eq : (box13231_10_gram9_left.bind (run row13231Orientation.signs 26 0x40969076605276a190716071a1b476a465a46194b174a5b354b371838143a5b7b3a7b1a76497a3b4a584ba74a374917484737043)) = box13231_10_gram10_run0 := by decide +kernel

private theorem box13231_10_gram10_run : box13231_10_gram9_left.bind (run row13231Orientation.signs 26 0x40969076605276a190716071a1b476a465a46194b174a5b354b371838143a5b7b3a7b1a76497a3b4a584ba74a374917484737043) = box13231_10_gram10_run0 :=
  box13231_10_gram10_run0_eq

def box13231_10_gram10 : Tree 12 := .close 26 0x40969076605276a190716071a1b476a465a46194b174a5b354b371838143a5b7b3a7b1a76497a3b4a584ba74a374917484737043
private theorem box13231_10_gram10_checked : box13231_10_gram10.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box13231_10_gram10_run (by decide +kernel)

private def box13231_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram9_right.bind (run row13231Orientation.signs 20 0x409890766074605276a165a190716170a5b7a1b476a46194ba74b174917460748473754371437043))).map Grid.toRows)
private def box13231_10_gram11_run0 : Option (Grid 12) := box13231_10_gram11_run0Rows.map Grid.ofRows
private theorem box13231_10_gram11_run0_eq : (box13231_10_gram9_right.bind (run row13231Orientation.signs 20 0x409890766074605276a165a190716170a5b7a1b476a46194ba74b174917460748473754371437043)) = box13231_10_gram11_run0 := by decide +kernel

private theorem box13231_10_gram11_run : box13231_10_gram9_right.bind (run row13231Orientation.signs 20 0x409890766074605276a165a190716170a5b7a1b476a46194ba74b174917460748473754371437043) = box13231_10_gram11_run0 :=
  box13231_10_gram11_run0_eq

def box13231_10_gram11 : Tree 12 := .close 20 0x409890766074605276a165a190716170a5b7a1b476a46194ba74b174917460748473754371437043
private theorem box13231_10_gram11_checked : box13231_10_gram11.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box13231_10_gram11_run (by decide +kernel)

def box13231_10_gram9 : Tree 12 := .split 13 0x6052514051435043b1a754b37183708381438043847390414031 4 7 (-127214520967380) box13231_10_gram10 box13231_10_gram11
private theorem box13231_10_gram9_checked : box13231_10_gram9.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box13231_10_gram9_run box13231_10_gram9_left_eq box13231_10_gram9_right_eq box13231_10_gram10_checked box13231_10_gram11_checked

def box13231_10_gram7 : Tree 12 := .split 5 0xa3b476a46194ba749174 3 4 (37833308999912) box13231_10_gram8 box13231_10_gram9
private theorem box13231_10_gram7_checked : box13231_10_gram7.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box13231_10_gram7_run box13231_10_gram7_left_eq box13231_10_gram7_right_eq box13231_10_gram8_checked box13231_10_gram9_checked

def box13231_10_gram3 : Tree 12 := .split 2 0x74834031 4 7 (-138300343445248) box13231_10_gram4 box13231_10_gram7
private theorem box13231_10_gram3_checked : box13231_10_gram3.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box13231_10_gram3_run box13231_10_gram3_left_eq box13231_10_gram3_right_eq box13231_10_gram4_checked box13231_10_gram7_checked

private def box13231_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram2_right.bind (run row13231Orientation.signs 8 0x708380439374b0547483847350434031))).map Grid.toRows)
private def box13231_10_gram12_run0 : Option (Grid 12) := box13231_10_gram12_run0Rows.map Grid.ofRows
private theorem box13231_10_gram12_run0_eq : (box13231_10_gram2_right.bind (run row13231Orientation.signs 8 0x708380439374b0547483847350434031)) = box13231_10_gram12_run0 := by decide +kernel

private theorem box13231_10_gram12_run : box13231_10_gram2_right.bind (run row13231Orientation.signs 8 0x708380439374b0547483847350434031) = box13231_10_gram12_run0 :=
  box13231_10_gram12_run0_eq

private def box13231_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram12_run0 0 0 4 7 (-131533555329853) false).map Grid.toRows)
private def box13231_10_gram12_left : Option (Grid 12) := box13231_10_gram12_leftRows.map Grid.ofRows
private theorem box13231_10_gram12_left_eq : splitChild? row13231Orientation.signs box13231_10_gram12_run0 0 0 4 7 (-131533555329853) false = box13231_10_gram12_left := by decide +kernel

private def box13231_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram12_run0 0 0 4 7 (-131533555329853) true).map Grid.toRows)
private def box13231_10_gram12_right : Option (Grid 12) := box13231_10_gram12_rightRows.map Grid.ofRows
private theorem box13231_10_gram12_right_eq : splitChild? row13231Orientation.signs box13231_10_gram12_run0 0 0 4 7 (-131533555329853) true = box13231_10_gram12_right := by decide +kernel

private def box13231_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram12_left.bind (run row13231Orientation.signs 32 0x409690766094605276a164806170864086b790b6508465b354b3605276a19071b387b6a47084508465b354b3b8a371838143b0438043903163b9b3a763a76497a3b4b8a4b6a476a46194a384ba749374917481748473))).map Grid.toRows)
private def box13231_10_gram13_run0 : Option (Grid 12) := box13231_10_gram13_run0Rows.map Grid.ofRows
private theorem box13231_10_gram13_run0_eq : (box13231_10_gram12_left.bind (run row13231Orientation.signs 32 0x409690766094605276a164806170864086b790b6508465b354b3605276a19071b387b6a47084508465b354b3b8a371838143b0438043903163b9b3a763a76497a3b4b8a4b6a476a46194a384ba749374917481748473)) = box13231_10_gram13_run0 := by decide +kernel

private def box13231_10_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram13_run0.bind (run row13231Orientation.signs 11 0x409690766094605276a164806170864086b790b65084))).map Grid.toRows)
private def box13231_10_gram13_run32 : Option (Grid 12) := box13231_10_gram13_run32Rows.map Grid.ofRows
private theorem box13231_10_gram13_run32_eq : (box13231_10_gram13_run0.bind (run row13231Orientation.signs 11 0x409690766094605276a164806170864086b790b65084)) = box13231_10_gram13_run32 := by decide +kernel

private theorem box13231_10_gram13_run : box13231_10_gram12_left.bind (run row13231Orientation.signs 43 0x409690766094605276a164806170864086b790b6508465b354b3605276a19071b387b6a47084508465b354b3b8a371838143b0438043903163b9b3a763a76497a3b4b8a4b6a476a46194a384ba749374917481748473) = box13231_10_gram13_run32 :=
  run_from_eq row13231Orientation.signs 32 11 0x409690766094605276a164806170864086b790b6508465b354b3605276a19071b387b6a47084508465b354b3b8a371838143b0438043903163b9b3a763a76497a3b4b8a4b6a476a46194a384ba749374917481748473 box13231_10_gram13_run0_eq (box13231_10_gram13_run32_eq)

def box13231_10_gram13 : Tree 12 := .close 43 0x409690766094605276a164806170864086b790b6508465b354b3605276a19071b387b6a47084508465b354b3b8a371838143b0438043903163b9b3a763a76497a3b4b8a4b6a476a46194a384ba749374917481748473
private theorem box13231_10_gram13_checked : box13231_10_gram13.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box13231_10_gram13_run (by decide +kernel)

private def box13231_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram12_right.bind (run row13231Orientation.signs 7 0xa9b7a5b7b6a476a46194ba749174))).map Grid.toRows)
private def box13231_10_gram14_run0 : Option (Grid 12) := box13231_10_gram14_run0Rows.map Grid.ofRows
private theorem box13231_10_gram14_run0_eq : (box13231_10_gram12_right.bind (run row13231Orientation.signs 7 0xa9b7a5b7b6a476a46194ba749174)) = box13231_10_gram14_run0 := by decide +kernel

private theorem box13231_10_gram14_run : box13231_10_gram12_right.bind (run row13231Orientation.signs 7 0xa9b7a5b7b6a476a46194ba749174) = box13231_10_gram14_run0 :=
  box13231_10_gram14_run0_eq

private def box13231_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram14_run0 0 0 3 4 (64688489271237) false).map Grid.toRows)
private def box13231_10_gram14_left : Option (Grid 12) := box13231_10_gram14_leftRows.map Grid.ofRows
private theorem box13231_10_gram14_left_eq : splitChild? row13231Orientation.signs box13231_10_gram14_run0 0 0 3 4 (64688489271237) false = box13231_10_gram14_left := by decide +kernel

private def box13231_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram14_run0 0 0 3 4 (64688489271237) true).map Grid.toRows)
private def box13231_10_gram14_right : Option (Grid 12) := box13231_10_gram14_rightRows.map Grid.ofRows
private theorem box13231_10_gram14_right_eq : splitChild? row13231Orientation.signs box13231_10_gram14_run0 0 0 3 4 (64688489271237) true = box13231_10_gram14_right := by decide +kernel

private def box13231_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram14_left.bind (run row13231Orientation.signs 32 0x80548043506265a160717061849061707610619760979076a5b35143605276a16170b38790a66194607465b3605264806380b840864086b763a765b3605263a0607465b35043605276a163a0a3b4a1b4a0b4b8a4607465b354b3b143605276a163a0a8b765b3b0435043605263a063a7b387a3b4a1b4a0b4b8a4607465b354b3b143b0435043605276a1b84063b9a8b763a7b387a3b4a1b465b354b3b143b0435043b84063b9b387b17471838143b043904380439071b840b140514063a7a3b4b8a4a5849384b374b07454b38473b0438043704390414031))).map Grid.toRows)
private def box13231_10_gram15_run0 : Option (Grid 12) := box13231_10_gram15_run0Rows.map Grid.ofRows
private theorem box13231_10_gram15_run0_eq : (box13231_10_gram14_left.bind (run row13231Orientation.signs 32 0x80548043506265a160717061849061707610619760979076a5b35143605276a16170b38790a66194607465b3605264806380b840864086b763a765b3605263a0607465b35043605276a163a0a3b4a1b4a0b4b8a4607465b354b3b143605276a163a0a8b765b3b0435043605263a063a7b387a3b4a1b4a0b4b8a4607465b354b3b143b0435043605276a1b84063b9a8b763a7b387a3b4a1b465b354b3b143b0435043b84063b9b387b17471838143b043904380439071b840b140514063a7a3b4b8a4a5849384b374b07454b38473b0438043704390414031)) = box13231_10_gram15_run0 := by decide +kernel

private def box13231_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram15_run0.bind (run row13231Orientation.signs 32 0x80548043506265a160717061849061707610619760979076a5b35143605276a16170b38790a66194607465b3605264806380b840864086b763a765b3605263a0607465b35043605276a163a0a3b4a1b4a0b4b8a4607465b354b3b143605276a163a0a8b765b3b0435043605263a063a7b387a3b4a1b4a0b4b8a4607465b354b3b143b0435043605276a1b84063b9a8b763a7b387a3b4a1b4))).map Grid.toRows)
private def box13231_10_gram15_run32 : Option (Grid 12) := box13231_10_gram15_run32Rows.map Grid.ofRows
private theorem box13231_10_gram15_run32_eq : (box13231_10_gram15_run0.bind (run row13231Orientation.signs 32 0x80548043506265a160717061849061707610619760979076a5b35143605276a16170b38790a66194607465b3605264806380b840864086b763a765b3605263a0607465b35043605276a163a0a3b4a1b4a0b4b8a4607465b354b3b143605276a163a0a8b765b3b0435043605263a063a7b387a3b4a1b4a0b4b8a4607465b354b3b143b0435043605276a1b84063b9a8b763a7b387a3b4a1b4)) = box13231_10_gram15_run32 := by decide +kernel

private def box13231_10_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram15_run32.bind (run row13231Orientation.signs 32 0x80548043506265a160717061849061707610619760979076a5b35143605276a16170b38790a66194607465b3605264806380b840864086b763a765b3605263a0607465b35043605276a163a0a3b4a1b4a0b4b8a4607465b3))).map Grid.toRows)
private def box13231_10_gram15_run64 : Option (Grid 12) := box13231_10_gram15_run64Rows.map Grid.ofRows
private theorem box13231_10_gram15_run64_eq : (box13231_10_gram15_run32.bind (run row13231Orientation.signs 32 0x80548043506265a160717061849061707610619760979076a5b35143605276a16170b38790a66194607465b3605264806380b840864086b763a765b3605263a0607465b35043605276a163a0a3b4a1b4a0b4b8a4607465b3)) = box13231_10_gram15_run64 := by decide +kernel

private def box13231_10_gram15_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram15_run64.bind (run row13231Orientation.signs 12 0x80548043506265a160717061849061707610619760979076))).map Grid.toRows)
private def box13231_10_gram15_run96 : Option (Grid 12) := box13231_10_gram15_run96Rows.map Grid.ofRows
private theorem box13231_10_gram15_run96_eq : (box13231_10_gram15_run64.bind (run row13231Orientation.signs 12 0x80548043506265a160717061849061707610619760979076)) = box13231_10_gram15_run96 := by decide +kernel

private theorem box13231_10_gram15_run : box13231_10_gram14_left.bind (run row13231Orientation.signs 108 0x80548043506265a160717061849061707610619760979076a5b35143605276a16170b38790a66194607465b3605264806380b840864086b763a765b3605263a0607465b35043605276a163a0a3b4a1b4a0b4b8a4607465b354b3b143605276a163a0a8b765b3b0435043605263a063a7b387a3b4a1b4a0b4b8a4607465b354b3b143b0435043605276a1b84063b9a8b763a7b387a3b4a1b465b354b3b143b0435043b84063b9b387b17471838143b043904380439071b840b140514063a7a3b4b8a4a5849384b374b07454b38473b0438043704390414031) = box13231_10_gram15_run96 :=
  run_from_eq row13231Orientation.signs 32 76 0x80548043506265a160717061849061707610619760979076a5b35143605276a16170b38790a66194607465b3605264806380b840864086b763a765b3605263a0607465b35043605276a163a0a3b4a1b4a0b4b8a4607465b354b3b143605276a163a0a8b765b3b0435043605263a063a7b387a3b4a1b4a0b4b8a4607465b354b3b143b0435043605276a1b84063b9a8b763a7b387a3b4a1b465b354b3b143b0435043b84063b9b387b17471838143b043904380439071b840b140514063a7a3b4b8a4a5849384b374b07454b38473b0438043704390414031 box13231_10_gram15_run0_eq (run_from_eq row13231Orientation.signs 32 44 0x80548043506265a160717061849061707610619760979076a5b35143605276a16170b38790a66194607465b3605264806380b840864086b763a765b3605263a0607465b35043605276a163a0a3b4a1b4a0b4b8a4607465b354b3b143605276a163a0a8b765b3b0435043605263a063a7b387a3b4a1b4a0b4b8a4607465b354b3b143b0435043605276a1b84063b9a8b763a7b387a3b4a1b4 box13231_10_gram15_run32_eq (run_from_eq row13231Orientation.signs 32 12 0x80548043506265a160717061849061707610619760979076a5b35143605276a16170b38790a66194607465b3605264806380b840864086b763a765b3605263a0607465b35043605276a163a0a3b4a1b4a0b4b8a4607465b3 box13231_10_gram15_run64_eq (box13231_10_gram15_run96_eq)))

def box13231_10_gram15 : Tree 12 := .close 108 0x80548043506265a160717061849061707610619760979076a5b35143605276a16170b38790a66194607465b3605264806380b840864086b763a765b3605263a0607465b35043605276a163a0a3b4a1b4a0b4b8a4607465b354b3b143605276a163a0a8b765b3b0435043605263a063a7b387a3b4a1b4a0b4b8a4607465b354b3b143b0435043605276a1b84063b9a8b763a7b387a3b4a1b465b354b3b143b0435043b84063b9b387b17471838143b043904380439071b840b140514063a7a3b4b8a4a5849384b374b07454b38473b0438043704390414031
private theorem box13231_10_gram15_checked : box13231_10_gram15.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box13231_10_gram15_run (by decide +kernel)

private def box13231_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram14_right.bind (run row13231Orientation.signs 32 0x4096609460526480864086b790b690a6508465b354b3b043605276a163a063a7b387a3b4a1b4a0b4b8a4a384508465b354b3b1436052b84063b9a8b7b1a7b387609465b37183814390438043b840b14063b963a7a384938493748473b04390414031))).map Grid.toRows)
private def box13231_10_gram16_run0 : Option (Grid 12) := box13231_10_gram16_run0Rows.map Grid.ofRows
private theorem box13231_10_gram16_run0_eq : (box13231_10_gram14_right.bind (run row13231Orientation.signs 32 0x4096609460526480864086b790b690a6508465b354b3b043605276a163a063a7b387a3b4a1b4a0b4b8a4a384508465b354b3b1436052b84063b9a8b7b1a7b387609465b37183814390438043b840b14063b963a7a384938493748473b04390414031)) = box13231_10_gram16_run0 := by decide +kernel

private def box13231_10_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram16_run0.bind (run row13231Orientation.signs 17 0x4096609460526480864086b790b690a6508465b354b3b043605276a163a063a7b387))).map Grid.toRows)
private def box13231_10_gram16_run32 : Option (Grid 12) := box13231_10_gram16_run32Rows.map Grid.ofRows
private theorem box13231_10_gram16_run32_eq : (box13231_10_gram16_run0.bind (run row13231Orientation.signs 17 0x4096609460526480864086b790b690a6508465b354b3b043605276a163a063a7b387)) = box13231_10_gram16_run32 := by decide +kernel

private theorem box13231_10_gram16_run : box13231_10_gram14_right.bind (run row13231Orientation.signs 49 0x4096609460526480864086b790b690a6508465b354b3b043605276a163a063a7b387a3b4a1b4a0b4b8a4a384508465b354b3b1436052b84063b9a8b7b1a7b387609465b37183814390438043b840b14063b963a7a384938493748473b04390414031) = box13231_10_gram16_run32 :=
  run_from_eq row13231Orientation.signs 32 17 0x4096609460526480864086b790b690a6508465b354b3b043605276a163a063a7b387a3b4a1b4a0b4b8a4a384508465b354b3b1436052b84063b9a8b7b1a7b387609465b37183814390438043b840b14063b963a7a384938493748473b04390414031 box13231_10_gram16_run0_eq (box13231_10_gram16_run32_eq)

def box13231_10_gram16 : Tree 12 := .close 49 0x4096609460526480864086b790b690a6508465b354b3b043605276a163a063a7b387a3b4a1b4a0b4b8a4a384508465b354b3b1436052b84063b9a8b7b1a7b387609465b37183814390438043b840b14063b963a7a384938493748473b04390414031
private theorem box13231_10_gram16_checked : box13231_10_gram16.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box13231_10_gram16_run (by decide +kernel)

def box13231_10_gram14 : Tree 12 := .split 7 0xa9b7a5b7b6a476a46194ba749174 3 4 (64688489271237) box13231_10_gram15 box13231_10_gram16
private theorem box13231_10_gram14_checked : box13231_10_gram14.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box13231_10_gram14_run box13231_10_gram14_left_eq box13231_10_gram14_right_eq box13231_10_gram15_checked box13231_10_gram16_checked

def box13231_10_gram12 : Tree 12 := .split 8 0x708380439374b0547483847350434031 4 7 (-131533555329853) box13231_10_gram13 box13231_10_gram14
private theorem box13231_10_gram12_checked : box13231_10_gram12.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box13231_10_gram12_run box13231_10_gram12_left_eq box13231_10_gram12_right_eq box13231_10_gram13_checked box13231_10_gram14_checked

def box13231_10_gram2 : Tree 12 := .split 1 0x54b3 3 4 (51260899135575) box13231_10_gram3 box13231_10_gram12
private theorem box13231_10_gram2_checked : box13231_10_gram2.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box13231_10_gram2_run box13231_10_gram2_left_eq box13231_10_gram2_right_eq box13231_10_gram3_checked box13231_10_gram12_checked

private def box13231_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram1_right.bind (run row13231Orientation.signs 32 0x409660949043605240316480864086b7438790b6b8a45084ba74b07465b354b3748384738073605276a1403163b0713053a8a8b7a3b763a7b387438770845084ba74a5b365b354b3748384738073b043704360524031b84063b953a8a8b7a3b763a7b3874387a3b4a1b4b8a4b6a476a461946094a58470845084ba749074a5b365b354b374838473b143b04390438043b84063b9a8b7a3b763a7b1a7b3874387b1877483847380738143b04370434031b840b0a8a3b7b0a74387a3b4a0b4b8a4b6a4a0847084ba74917474838473b04380434031a5b754b74387937474838473b041a04190414031))).map Grid.toRows)
private def box13231_10_gram17_run0 : Option (Grid 12) := box13231_10_gram17_run0Rows.map Grid.ofRows
private theorem box13231_10_gram17_run0_eq : (box13231_10_gram1_right.bind (run row13231Orientation.signs 32 0x409660949043605240316480864086b7438790b6b8a45084ba74b07465b354b3748384738073605276a1403163b0713053a8a8b7a3b763a7b387438770845084ba74a5b365b354b3748384738073b043704360524031b84063b953a8a8b7a3b763a7b3874387a3b4a1b4b8a4b6a476a461946094a58470845084ba749074a5b365b354b374838473b143b04390438043b84063b9a8b7a3b763a7b1a7b3874387b1877483847380738143b04370434031b840b0a8a3b7b0a74387a3b4a0b4b8a4b6a4a0847084ba74917474838473b04380434031a5b754b74387937474838473b041a04190414031)) = box13231_10_gram17_run0 := by decide +kernel

private def box13231_10_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram17_run0.bind (run row13231Orientation.signs 32 0x409660949043605240316480864086b7438790b6b8a45084ba74b07465b354b3748384738073605276a1403163b0713053a8a8b7a3b763a7b387438770845084ba74a5b365b354b3748384738073b043704360524031b84063b953a8a8b7a3b763a7b3874387a3b4a1b4b8a4b6a476a461946094a58470845084ba749074a5b365b354b374838473b143b04390438043b84063b9a8b7a3b763a7b1a7b3874387b187748384738073))).map Grid.toRows)
private def box13231_10_gram17_run32 : Option (Grid 12) := box13231_10_gram17_run32Rows.map Grid.ofRows
private theorem box13231_10_gram17_run32_eq : (box13231_10_gram17_run0.bind (run row13231Orientation.signs 32 0x409660949043605240316480864086b7438790b6b8a45084ba74b07465b354b3748384738073605276a1403163b0713053a8a8b7a3b763a7b387438770845084ba74a5b365b354b3748384738073b043704360524031b84063b953a8a8b7a3b763a7b3874387a3b4a1b4b8a4b6a476a461946094a58470845084ba749074a5b365b354b374838473b143b04390438043b84063b9a8b7a3b763a7b1a7b3874387b187748384738073)) = box13231_10_gram17_run32 := by decide +kernel

private def box13231_10_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram17_run32.bind (run row13231Orientation.signs 32 0x409660949043605240316480864086b7438790b6b8a45084ba74b07465b354b3748384738073605276a1403163b0713053a8a8b7a3b763a7b387438770845084ba74a5b365b354b3748384738073b043704360524031b84063b953a8a8b7a3b763a7b3874387a3b4))).map Grid.toRows)
private def box13231_10_gram17_run64 : Option (Grid 12) := box13231_10_gram17_run64Rows.map Grid.ofRows
private theorem box13231_10_gram17_run64_eq : (box13231_10_gram17_run32.bind (run row13231Orientation.signs 32 0x409660949043605240316480864086b7438790b6b8a45084ba74b07465b354b3748384738073605276a1403163b0713053a8a8b7a3b763a7b387438770845084ba74a5b365b354b3748384738073b043704360524031b84063b953a8a8b7a3b763a7b3874387a3b4)) = box13231_10_gram17_run64 := by decide +kernel

private def box13231_10_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram17_run64.bind (run row13231Orientation.signs 20 0x409660949043605240316480864086b7438790b6b8a45084ba74b07465b354b37483847380736052))).map Grid.toRows)
private def box13231_10_gram17_run96 : Option (Grid 12) := box13231_10_gram17_run96Rows.map Grid.ofRows
private theorem box13231_10_gram17_run96_eq : (box13231_10_gram17_run64.bind (run row13231Orientation.signs 20 0x409660949043605240316480864086b7438790b6b8a45084ba74b07465b354b37483847380736052)) = box13231_10_gram17_run96 := by decide +kernel

private theorem box13231_10_gram17_run : box13231_10_gram1_right.bind (run row13231Orientation.signs 116 0x409660949043605240316480864086b7438790b6b8a45084ba74b07465b354b3748384738073605276a1403163b0713053a8a8b7a3b763a7b387438770845084ba74a5b365b354b3748384738073b043704360524031b84063b953a8a8b7a3b763a7b3874387a3b4a1b4b8a4b6a476a461946094a58470845084ba749074a5b365b354b374838473b143b04390438043b84063b9a8b7a3b763a7b1a7b3874387b1877483847380738143b04370434031b840b0a8a3b7b0a74387a3b4a0b4b8a4b6a4a0847084ba74917474838473b04380434031a5b754b74387937474838473b041a04190414031) = box13231_10_gram17_run96 :=
  run_from_eq row13231Orientation.signs 32 84 0x409660949043605240316480864086b7438790b6b8a45084ba74b07465b354b3748384738073605276a1403163b0713053a8a8b7a3b763a7b387438770845084ba74a5b365b354b3748384738073b043704360524031b84063b953a8a8b7a3b763a7b3874387a3b4a1b4b8a4b6a476a461946094a58470845084ba749074a5b365b354b374838473b143b04390438043b84063b9a8b7a3b763a7b1a7b3874387b1877483847380738143b04370434031b840b0a8a3b7b0a74387a3b4a0b4b8a4b6a4a0847084ba74917474838473b04380434031a5b754b74387937474838473b041a04190414031 box13231_10_gram17_run0_eq (run_from_eq row13231Orientation.signs 32 52 0x409660949043605240316480864086b7438790b6b8a45084ba74b07465b354b3748384738073605276a1403163b0713053a8a8b7a3b763a7b387438770845084ba74a5b365b354b3748384738073b043704360524031b84063b953a8a8b7a3b763a7b3874387a3b4a1b4b8a4b6a476a461946094a58470845084ba749074a5b365b354b374838473b143b04390438043b84063b9a8b7a3b763a7b1a7b3874387b187748384738073 box13231_10_gram17_run32_eq (run_from_eq row13231Orientation.signs 32 20 0x409660949043605240316480864086b7438790b6b8a45084ba74b07465b354b3748384738073605276a1403163b0713053a8a8b7a3b763a7b387438770845084ba74a5b365b354b3748384738073b043704360524031b84063b953a8a8b7a3b763a7b3874387a3b4 box13231_10_gram17_run64_eq (box13231_10_gram17_run96_eq)))

def box13231_10_gram17 : Tree 12 := .close 116 0x409660949043605240316480864086b7438790b6b8a45084ba74b07465b354b3748384738073605276a1403163b0713053a8a8b7a3b763a7b387438770845084ba74a5b365b354b3748384738073b043704360524031b84063b953a8a8b7a3b763a7b3874387a3b4a1b4b8a4b6a476a461946094a58470845084ba749074a5b365b354b374838473b143b04390438043b84063b9a8b7a3b763a7b1a7b3874387b1877483847380738143b04370434031b840b0a8a3b7b0a74387a3b4a0b4b8a4b6a4a0847084ba74917474838473b04380434031a5b754b74387937474838473b041a04190414031
private theorem box13231_10_gram17_checked : box13231_10_gram17.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box13231_10_gram17_run (by decide +kernel)

def box13231_10_gram1 : Tree 12 := .split 4 0x54b7649775844371 3 4 (78116079406900) box13231_10_gram2 box13231_10_gram17
theorem box13231_10_gram1_checked : box13231_10_gram1.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box13231_10_gram1_run box13231_10_gram1_left_eq box13231_10_gram1_right_eq box13231_10_gram2_checked box13231_10_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
