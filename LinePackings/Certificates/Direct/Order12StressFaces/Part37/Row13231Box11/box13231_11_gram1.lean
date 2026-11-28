module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box11.Bounds

/-! # Gram checks for row 13231 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13231_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram0_left.bind (run row13231Orientation.signs 4 0x54b7649775844371))).map Grid.toRows)
private def box13231_11_gram1_run0 : Option (Grid 12) := box13231_11_gram1_run0Rows.map Grid.ofRows
private theorem box13231_11_gram1_run0_eq : (box13231_11_gram0_left.bind (run row13231Orientation.signs 4 0x54b7649775844371)) = box13231_11_gram1_run0 := by decide +kernel

private theorem box13231_11_gram1_run : box13231_11_gram0_left.bind (run row13231Orientation.signs 4 0x54b7649775844371) = box13231_11_gram1_run0 :=
  box13231_11_gram1_run0_eq

private def box13231_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram1_run0 0 0 3 4 (78518029622678) false).map Grid.toRows)
private def box13231_11_gram1_left : Option (Grid 12) := box13231_11_gram1_leftRows.map Grid.ofRows
private theorem box13231_11_gram1_left_eq : splitChild? row13231Orientation.signs box13231_11_gram1_run0 0 0 3 4 (78518029622678) false = box13231_11_gram1_left := by decide +kernel

private def box13231_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram1_run0 0 0 3 4 (78518029622678) true).map Grid.toRows)
private def box13231_11_gram1_right : Option (Grid 12) := box13231_11_gram1_rightRows.map Grid.ofRows
private theorem box13231_11_gram1_right_eq : splitChild? row13231Orientation.signs box13231_11_gram1_run0 0 0 3 4 (78518029622678) true = box13231_11_gram1_right := by decide +kernel

private def box13231_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram1_left.bind (run row13231Orientation.signs 1 0x54b3))).map Grid.toRows)
private def box13231_11_gram2_run0 : Option (Grid 12) := box13231_11_gram2_run0Rows.map Grid.ofRows
private theorem box13231_11_gram2_run0_eq : (box13231_11_gram1_left.bind (run row13231Orientation.signs 1 0x54b3)) = box13231_11_gram2_run0 := by decide +kernel

private theorem box13231_11_gram2_run : box13231_11_gram1_left.bind (run row13231Orientation.signs 1 0x54b3) = box13231_11_gram2_run0 :=
  box13231_11_gram2_run0_eq

private def box13231_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram2_run0 0 0 3 4 (52007000013888) false).map Grid.toRows)
private def box13231_11_gram2_left : Option (Grid 12) := box13231_11_gram2_leftRows.map Grid.ofRows
private theorem box13231_11_gram2_left_eq : splitChild? row13231Orientation.signs box13231_11_gram2_run0 0 0 3 4 (52007000013888) false = box13231_11_gram2_left := by decide +kernel

private def box13231_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram2_run0 0 0 3 4 (52007000013888) true).map Grid.toRows)
private def box13231_11_gram2_right : Option (Grid 12) := box13231_11_gram2_rightRows.map Grid.ofRows
private theorem box13231_11_gram2_right_eq : splitChild? row13231Orientation.signs box13231_11_gram2_run0 0 0 3 4 (52007000013888) true = box13231_11_gram2_right := by decide +kernel

private def box13231_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram2_left.bind (run row13231Orientation.signs 1 0x7483))).map Grid.toRows)
private def box13231_11_gram3_run0 : Option (Grid 12) := box13231_11_gram3_run0Rows.map Grid.ofRows
private theorem box13231_11_gram3_run0_eq : (box13231_11_gram2_left.bind (run row13231Orientation.signs 1 0x7483)) = box13231_11_gram3_run0 := by decide +kernel

private theorem box13231_11_gram3_run : box13231_11_gram2_left.bind (run row13231Orientation.signs 1 0x7483) = box13231_11_gram3_run0 :=
  box13231_11_gram3_run0_eq

private def box13231_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram3_run0 0 0 4 7 (-137503825536934) false).map Grid.toRows)
private def box13231_11_gram3_left : Option (Grid 12) := box13231_11_gram3_leftRows.map Grid.ofRows
private theorem box13231_11_gram3_left_eq : splitChild? row13231Orientation.signs box13231_11_gram3_run0 0 0 4 7 (-137503825536934) false = box13231_11_gram3_left := by decide +kernel

private def box13231_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram3_run0 0 0 4 7 (-137503825536934) true).map Grid.toRows)
private def box13231_11_gram3_right : Option (Grid 12) := box13231_11_gram3_rightRows.map Grid.ofRows
private theorem box13231_11_gram3_right_eq : splitChild? row13231Orientation.signs box13231_11_gram3_run0 0 0 4 7 (-137503825536934) true = box13231_11_gram3_right := by decide +kernel

private def box13231_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram3_left.bind (run row13231Orientation.signs 15 0xb38754b3b843b3876194b8436497a5b4a3b4b8a47584ba74937491748473))).map Grid.toRows)
private def box13231_11_gram4_run0 : Option (Grid 12) := box13231_11_gram4_run0Rows.map Grid.ofRows
private theorem box13231_11_gram4_run0_eq : (box13231_11_gram3_left.bind (run row13231Orientation.signs 15 0xb38754b3b843b3876194b8436497a5b4a3b4b8a47584ba74937491748473)) = box13231_11_gram4_run0 := by decide +kernel

private theorem box13231_11_gram4_run : box13231_11_gram3_left.bind (run row13231Orientation.signs 15 0xb38754b3b843b3876194b8436497a5b4a3b4b8a47584ba74937491748473) = box13231_11_gram4_run0 :=
  box13231_11_gram4_run0_eq

private def box13231_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram4_run0 0 0 3 4 (38751485209493) false).map Grid.toRows)
private def box13231_11_gram4_left : Option (Grid 12) := box13231_11_gram4_leftRows.map Grid.ofRows
private theorem box13231_11_gram4_left_eq : splitChild? row13231Orientation.signs box13231_11_gram4_run0 0 0 3 4 (38751485209493) false = box13231_11_gram4_left := by decide +kernel

private def box13231_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram4_run0 0 0 3 4 (38751485209493) true).map Grid.toRows)
private def box13231_11_gram4_right : Option (Grid 12) := box13231_11_gram4_rightRows.map Grid.ofRows
private theorem box13231_11_gram4_right_eq : splitChild? row13231Orientation.signs box13231_11_gram4_run0 0 0 3 4 (38751485209493) true = box13231_11_gram4_right := by decide +kernel

private def box13231_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram4_left.bind (run row13231Orientation.signs 31 0x40969076605276a1617065a47084a5b354b3718381438043504360529031b387a3b476a465a4a584a3845384ba74a5b354b374838473b843504393414031))).map Grid.toRows)
private def box13231_11_gram5_run0 : Option (Grid 12) := box13231_11_gram5_run0Rows.map Grid.ofRows
private theorem box13231_11_gram5_run0_eq : (box13231_11_gram4_left.bind (run row13231Orientation.signs 31 0x40969076605276a1617065a47084a5b354b3718381438043504360529031b387a3b476a465a4a584a3845384ba74a5b354b374838473b843504393414031)) = box13231_11_gram5_run0 := by decide +kernel

private theorem box13231_11_gram5_run : box13231_11_gram4_left.bind (run row13231Orientation.signs 31 0x40969076605276a1617065a47084a5b354b3718381438043504360529031b387a3b476a465a4a584a3845384ba74a5b354b374838473b843504393414031) = box13231_11_gram5_run0 :=
  box13231_11_gram5_run0_eq

def box13231_11_gram5 : Tree 12 := .close 31 0x40969076605276a1617065a47084a5b354b3718381438043504360529031b387a3b476a465a4a584a3845384ba74a5b354b374838473b843504393414031
private theorem box13231_11_gram5_checked : box13231_11_gram5.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box13231_11_gram5_run (by decide +kernel)

private def box13231_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram4_right.bind (run row13231Orientation.signs 23 0x4096907660947084605265a190315140a5b775b476a4a58493845084ba74937454b3748384735143804370414031))).map Grid.toRows)
private def box13231_11_gram6_run0 : Option (Grid 12) := box13231_11_gram6_run0Rows.map Grid.ofRows
private theorem box13231_11_gram6_run0_eq : (box13231_11_gram4_right.bind (run row13231Orientation.signs 23 0x4096907660947084605265a190315140a5b775b476a4a58493845084ba74937454b3748384735143804370414031)) = box13231_11_gram6_run0 := by decide +kernel

private theorem box13231_11_gram6_run : box13231_11_gram4_right.bind (run row13231Orientation.signs 23 0x4096907660947084605265a190315140a5b775b476a4a58493845084ba74937454b3748384735143804370414031) = box13231_11_gram6_run0 :=
  box13231_11_gram6_run0_eq

def box13231_11_gram6 : Tree 12 := .close 23 0x4096907660947084605265a190315140a5b775b476a4a58493845084ba74937454b3748384735143804370414031
private theorem box13231_11_gram6_checked : box13231_11_gram6.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box13231_11_gram6_run (by decide +kernel)

def box13231_11_gram4 : Tree 12 := .split 15 0xb38754b3b843b3876194b8436497a5b4a3b4b8a47584ba74937491748473 3 4 (38751485209493) box13231_11_gram5 box13231_11_gram6
private theorem box13231_11_gram4_checked : box13231_11_gram4.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box13231_11_gram4_run box13231_11_gram4_left_eq box13231_11_gram4_right_eq box13231_11_gram5_checked box13231_11_gram6_checked

private def box13231_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram3_right.bind (run row13231Orientation.signs 6 0xa3b476a46194ba74a9749174))).map Grid.toRows)
private def box13231_11_gram7_run0 : Option (Grid 12) := box13231_11_gram7_run0Rows.map Grid.ofRows
private theorem box13231_11_gram7_run0_eq : (box13231_11_gram3_right.bind (run row13231Orientation.signs 6 0xa3b476a46194ba74a9749174)) = box13231_11_gram7_run0 := by decide +kernel

private theorem box13231_11_gram7_run : box13231_11_gram3_right.bind (run row13231Orientation.signs 6 0xa3b476a46194ba74a9749174) = box13231_11_gram7_run0 :=
  box13231_11_gram7_run0_eq

private def box13231_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram7_run0 0 0 3 4 (38751485209493) false).map Grid.toRows)
private def box13231_11_gram7_left : Option (Grid 12) := box13231_11_gram7_leftRows.map Grid.ofRows
private theorem box13231_11_gram7_left_eq : splitChild? row13231Orientation.signs box13231_11_gram7_run0 0 0 3 4 (38751485209493) false = box13231_11_gram7_left := by decide +kernel

private def box13231_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram7_run0 0 0 3 4 (38751485209493) true).map Grid.toRows)
private def box13231_11_gram7_right : Option (Grid 12) := box13231_11_gram7_rightRows.map Grid.ofRows
private theorem box13231_11_gram7_right_eq : splitChild? row13231Orientation.signs box13231_11_gram7_run0 0 0 3 4 (38751485209493) true = box13231_11_gram7_right := by decide +kernel

private def box13231_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram7_left.bind (run row13231Orientation.signs 32 0xa5b7b3a761976097907675b4605276a165a191706170619760975043605276a165a1907191706170619760979076a3b454b35143605276a165a1607161705120a5b7b3a7619790a675b4a3b454b3754351435043605276a165a1607161705120a5b7b3a7619775b4a3b454b35043605276a165a16071617061975143605276a165a160716170b3a76197605276a165a1607161705120a5b7619775b4a3b454b3754351435043605276a16170b3a7a3b465a454b3605276a1a07190716170a074704350436052a971a5b7b3a775b4a3b4a0b465a454b370b3718375438143b043a5b7b3a7a584a374b05454b384737543504390414031))).map Grid.toRows)
private def box13231_11_gram8_run0 : Option (Grid 12) := box13231_11_gram8_run0Rows.map Grid.ofRows
private theorem box13231_11_gram8_run0_eq : (box13231_11_gram7_left.bind (run row13231Orientation.signs 32 0xa5b7b3a761976097907675b4605276a165a191706170619760975043605276a165a1907191706170619760979076a3b454b35143605276a165a1607161705120a5b7b3a7619790a675b4a3b454b3754351435043605276a165a1607161705120a5b7b3a7619775b4a3b454b35043605276a165a16071617061975143605276a165a160716170b3a76197605276a165a1607161705120a5b7619775b4a3b454b3754351435043605276a16170b3a7a3b465a454b3605276a1a07190716170a074704350436052a971a5b7b3a775b4a3b4a0b465a454b370b3718375438143b043a5b7b3a7a584a374b05454b384737543504390414031)) = box13231_11_gram8_run0 := by decide +kernel

private def box13231_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram8_run0.bind (run row13231Orientation.signs 32 0xa5b7b3a761976097907675b4605276a165a191706170619760975043605276a165a1907191706170619760979076a3b454b35143605276a165a1607161705120a5b7b3a7619790a675b4a3b454b3754351435043605276a165a1607161705120a5b7b3a7619775b4a3b454b35043605276a165a16071617061975143605276a165a160716170b3a76197605276a165a1607161705120a5b7619775b4a3b454b3754351435043605276a16170b3a7a3b465a454b36052))).map Grid.toRows)
private def box13231_11_gram8_run32 : Option (Grid 12) := box13231_11_gram8_run32Rows.map Grid.ofRows
private theorem box13231_11_gram8_run32_eq : (box13231_11_gram8_run0.bind (run row13231Orientation.signs 32 0xa5b7b3a761976097907675b4605276a165a191706170619760975043605276a165a1907191706170619760979076a3b454b35143605276a165a1607161705120a5b7b3a7619790a675b4a3b454b3754351435043605276a165a1607161705120a5b7b3a7619775b4a3b454b35043605276a165a16071617061975143605276a165a160716170b3a76197605276a165a1607161705120a5b7619775b4a3b454b3754351435043605276a16170b3a7a3b465a454b36052)) = box13231_11_gram8_run32 := by decide +kernel

private def box13231_11_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram8_run32.bind (run row13231Orientation.signs 32 0xa5b7b3a761976097907675b4605276a165a191706170619760975043605276a165a1907191706170619760979076a3b454b35143605276a165a1607161705120a5b7b3a7619790a675b4a3b454b3754351435043605276a165a1607161705120a5b7b3a7619775b4a3b454b35043605276a165a16071))).map Grid.toRows)
private def box13231_11_gram8_run64 : Option (Grid 12) := box13231_11_gram8_run64Rows.map Grid.ofRows
private theorem box13231_11_gram8_run64_eq : (box13231_11_gram8_run32.bind (run row13231Orientation.signs 32 0xa5b7b3a761976097907675b4605276a165a191706170619760975043605276a165a1907191706170619760979076a3b454b35143605276a165a1607161705120a5b7b3a7619790a675b4a3b454b3754351435043605276a165a1607161705120a5b7b3a7619775b4a3b454b35043605276a165a16071)) = box13231_11_gram8_run64 := by decide +kernel

private def box13231_11_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram8_run64.bind (run row13231Orientation.signs 27 0xa5b7b3a761976097907675b4605276a165a191706170619760975043605276a165a1907191706170619760979076a3b454b351436052))).map Grid.toRows)
private def box13231_11_gram8_run96 : Option (Grid 12) := box13231_11_gram8_run96Rows.map Grid.ofRows
private theorem box13231_11_gram8_run96_eq : (box13231_11_gram8_run64.bind (run row13231Orientation.signs 27 0xa5b7b3a761976097907675b4605276a165a191706170619760975043605276a165a1907191706170619760979076a3b454b351436052)) = box13231_11_gram8_run96 := by decide +kernel

private theorem box13231_11_gram8_run : box13231_11_gram7_left.bind (run row13231Orientation.signs 123 0xa5b7b3a761976097907675b4605276a165a191706170619760975043605276a165a1907191706170619760979076a3b454b35143605276a165a1607161705120a5b7b3a7619790a675b4a3b454b3754351435043605276a165a1607161705120a5b7b3a7619775b4a3b454b35043605276a165a16071617061975143605276a165a160716170b3a76197605276a165a1607161705120a5b7619775b4a3b454b3754351435043605276a16170b3a7a3b465a454b3605276a1a07190716170a074704350436052a971a5b7b3a775b4a3b4a0b465a454b370b3718375438143b043a5b7b3a7a584a374b05454b384737543504390414031) = box13231_11_gram8_run96 :=
  run_from_eq row13231Orientation.signs 32 91 0xa5b7b3a761976097907675b4605276a165a191706170619760975043605276a165a1907191706170619760979076a3b454b35143605276a165a1607161705120a5b7b3a7619790a675b4a3b454b3754351435043605276a165a1607161705120a5b7b3a7619775b4a3b454b35043605276a165a16071617061975143605276a165a160716170b3a76197605276a165a1607161705120a5b7619775b4a3b454b3754351435043605276a16170b3a7a3b465a454b3605276a1a07190716170a074704350436052a971a5b7b3a775b4a3b4a0b465a454b370b3718375438143b043a5b7b3a7a584a374b05454b384737543504390414031 box13231_11_gram8_run0_eq (run_from_eq row13231Orientation.signs 32 59 0xa5b7b3a761976097907675b4605276a165a191706170619760975043605276a165a1907191706170619760979076a3b454b35143605276a165a1607161705120a5b7b3a7619790a675b4a3b454b3754351435043605276a165a1607161705120a5b7b3a7619775b4a3b454b35043605276a165a16071617061975143605276a165a160716170b3a76197605276a165a1607161705120a5b7619775b4a3b454b3754351435043605276a16170b3a7a3b465a454b36052 box13231_11_gram8_run32_eq (run_from_eq row13231Orientation.signs 32 27 0xa5b7b3a761976097907675b4605276a165a191706170619760975043605276a165a1907191706170619760979076a3b454b35143605276a165a1607161705120a5b7b3a7619790a675b4a3b454b3754351435043605276a165a1607161705120a5b7b3a7619775b4a3b454b35043605276a165a16071 box13231_11_gram8_run64_eq (box13231_11_gram8_run96_eq)))

private def box13231_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram8_run96 0 0 4 7 (-126765235802761) false).map Grid.toRows)
private def box13231_11_gram8_left : Option (Grid 12) := box13231_11_gram8_leftRows.map Grid.ofRows
private theorem box13231_11_gram8_left_eq : splitChild? row13231Orientation.signs box13231_11_gram8_run96 0 0 4 7 (-126765235802761) false = box13231_11_gram8_left := by decide +kernel

private def box13231_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram8_run96 0 0 4 7 (-126765235802761) true).map Grid.toRows)
private def box13231_11_gram8_right : Option (Grid 12) := box13231_11_gram8_rightRows.map Grid.ofRows
private theorem box13231_11_gram8_right_eq : splitChild? row13231Orientation.signs box13231_11_gram8_run96 0 0 4 7 (-126765235802761) true = box13231_11_gram8_right := by decide +kernel

private def box13231_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram8_left.bind (run row13231Orientation.signs 32 0x9870971070969076718381438043605276a165a1907197806170a5b761976097907675b4ba74917454b3718384737543814351437043605276a165a1907184909780917061705120))).map Grid.toRows)
private def box13231_11_gram9_run0 : Option (Grid 12) := box13231_11_gram9_run0Rows.map Grid.ofRows
private theorem box13231_11_gram9_run0_eq : (box13231_11_gram8_left.bind (run row13231Orientation.signs 32 0x9870971070969076718381438043605276a165a1907197806170a5b761976097907675b4ba74917454b3718384737543814351437043605276a165a1907184909780917061705120)) = box13231_11_gram9_run0 := by decide +kernel

private def box13231_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram9_run0.bind (run row13231Orientation.signs 4 0x9870971070969076))).map Grid.toRows)
private def box13231_11_gram9_run32 : Option (Grid 12) := box13231_11_gram9_run32Rows.map Grid.ofRows
private theorem box13231_11_gram9_run32_eq : (box13231_11_gram9_run0.bind (run row13231Orientation.signs 4 0x9870971070969076)) = box13231_11_gram9_run32 := by decide +kernel

private theorem box13231_11_gram9_run : box13231_11_gram8_left.bind (run row13231Orientation.signs 36 0x9870971070969076718381438043605276a165a1907197806170a5b761976097907675b4ba74917454b3718384737543814351437043605276a165a1907184909780917061705120) = box13231_11_gram9_run32 :=
  run_from_eq row13231Orientation.signs 32 4 0x9870971070969076718381438043605276a165a1907197806170a5b761976097907675b4ba74917454b3718384737543814351437043605276a165a1907184909780917061705120 box13231_11_gram9_run0_eq (box13231_11_gram9_run32_eq)

def box13231_11_gram9 : Tree 12 := .close 36 0x9870971070969076718381438043605276a165a1907197806170a5b761976097907675b4ba74917454b3718384737543814351437043605276a165a1907184909780917061705120
private theorem box13231_11_gram9_checked : box13231_11_gram9.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box13231_11_gram9_run (by decide +kernel)

private def box13231_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram8_right.bind (run row13231Orientation.signs 28 0x97107096907671838143605276a165a1907176908490978091706170a5b761976097907675b4ba747183754381437043605265a184909780))).map Grid.toRows)
private def box13231_11_gram10_run0 : Option (Grid 12) := box13231_11_gram10_run0Rows.map Grid.ofRows
private theorem box13231_11_gram10_run0_eq : (box13231_11_gram8_right.bind (run row13231Orientation.signs 28 0x97107096907671838143605276a165a1907176908490978091706170a5b761976097907675b4ba747183754381437043605265a184909780)) = box13231_11_gram10_run0 := by decide +kernel

private theorem box13231_11_gram10_run : box13231_11_gram8_right.bind (run row13231Orientation.signs 28 0x97107096907671838143605276a165a1907176908490978091706170a5b761976097907675b4ba747183754381437043605265a184909780) = box13231_11_gram10_run0 :=
  box13231_11_gram10_run0_eq

def box13231_11_gram10 : Tree 12 := .close 28 0x97107096907671838143605276a165a1907176908490978091706170a5b761976097907675b4ba747183754381437043605265a184909780
private theorem box13231_11_gram10_checked : box13231_11_gram10.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box13231_11_gram10_run (by decide +kernel)

def box13231_11_gram8 : Tree 12 := .split 123 0xa5b7b3a761976097907675b4605276a165a191706170619760975043605276a165a1907191706170619760979076a3b454b35143605276a165a1607161705120a5b7b3a7619790a675b4a3b454b3754351435043605276a165a1607161705120a5b7b3a7619775b4a3b454b35043605276a165a16071617061975143605276a165a160716170b3a76197605276a165a1607161705120a5b7619775b4a3b454b3754351435043605276a16170b3a7a3b465a454b3605276a1a07190716170a074704350436052a971a5b7b3a775b4a3b4a0b465a454b370b3718375438143b043a5b7b3a7a584a374b05454b384737543504390414031 4 7 (-126765235802761) box13231_11_gram9 box13231_11_gram10
private theorem box13231_11_gram8_checked : box13231_11_gram8.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram7_left = true :=
  Tree.checkToFrom_split_eq box13231_11_gram8_run box13231_11_gram8_left_eq box13231_11_gram8_right_eq box13231_11_gram9_checked box13231_11_gram10_checked

private def box13231_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram7_right.bind (run row13231Orientation.signs 13 0x6052514051435043b1a754b37183708381438043847390414031))).map Grid.toRows)
private def box13231_11_gram11_run0 : Option (Grid 12) := box13231_11_gram11_run0Rows.map Grid.ofRows
private theorem box13231_11_gram11_run0_eq : (box13231_11_gram7_right.bind (run row13231Orientation.signs 13 0x6052514051435043b1a754b37183708381438043847390414031)) = box13231_11_gram11_run0 := by decide +kernel

private theorem box13231_11_gram11_run : box13231_11_gram7_right.bind (run row13231Orientation.signs 13 0x6052514051435043b1a754b37183708381438043847390414031) = box13231_11_gram11_run0 :=
  box13231_11_gram11_run0_eq

private def box13231_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram11_run0 0 0 4 7 (-126765235802761) false).map Grid.toRows)
private def box13231_11_gram11_left : Option (Grid 12) := box13231_11_gram11_leftRows.map Grid.ofRows
private theorem box13231_11_gram11_left_eq : splitChild? row13231Orientation.signs box13231_11_gram11_run0 0 0 4 7 (-126765235802761) false = box13231_11_gram11_left := by decide +kernel

private def box13231_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram11_run0 0 0 4 7 (-126765235802761) true).map Grid.toRows)
private def box13231_11_gram11_right : Option (Grid 12) := box13231_11_gram11_rightRows.map Grid.ofRows
private theorem box13231_11_gram11_right_eq : splitChild? row13231Orientation.signs box13231_11_gram11_run0 0 0 4 7 (-126765235802761) true = box13231_11_gram11_right := by decide +kernel

private def box13231_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram11_left.bind (run row13231Orientation.signs 25 0x40969076605276a190716071a1b476a465a46194b174a5b354b371838143a5b7b3a7b1a76497a584ba74a374917484737043))).map Grid.toRows)
private def box13231_11_gram12_run0 : Option (Grid 12) := box13231_11_gram12_run0Rows.map Grid.ofRows
private theorem box13231_11_gram12_run0_eq : (box13231_11_gram11_left.bind (run row13231Orientation.signs 25 0x40969076605276a190716071a1b476a465a46194b174a5b354b371838143a5b7b3a7b1a76497a584ba74a374917484737043)) = box13231_11_gram12_run0 := by decide +kernel

private theorem box13231_11_gram12_run : box13231_11_gram11_left.bind (run row13231Orientation.signs 25 0x40969076605276a190716071a1b476a465a46194b174a5b354b371838143a5b7b3a7b1a76497a584ba74a374917484737043) = box13231_11_gram12_run0 :=
  box13231_11_gram12_run0_eq

def box13231_11_gram12 : Tree 12 := .close 25 0x40969076605276a190716071a1b476a465a46194b174a5b354b371838143a5b7b3a7b1a76497a584ba74a374917484737043
private theorem box13231_11_gram12_checked : box13231_11_gram12.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box13231_11_gram12_run (by decide +kernel)

private def box13231_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram11_right.bind (run row13231Orientation.signs 30 0x605265a16071a56161706520619760979076a1b4a5b3b143605276a165a190716170a5b7b3a7a3b4a1b476a4ba74b374a374b1746074754371437043))).map Grid.toRows)
private def box13231_11_gram13_run0 : Option (Grid 12) := box13231_11_gram13_run0Rows.map Grid.ofRows
private theorem box13231_11_gram13_run0_eq : (box13231_11_gram11_right.bind (run row13231Orientation.signs 30 0x605265a16071a56161706520619760979076a1b4a5b3b143605276a165a190716170a5b7b3a7a3b4a1b476a4ba74b374a374b1746074754371437043)) = box13231_11_gram13_run0 := by decide +kernel

private theorem box13231_11_gram13_run : box13231_11_gram11_right.bind (run row13231Orientation.signs 30 0x605265a16071a56161706520619760979076a1b4a5b3b143605276a165a190716170a5b7b3a7a3b4a1b476a4ba74b374a374b1746074754371437043) = box13231_11_gram13_run0 :=
  box13231_11_gram13_run0_eq

def box13231_11_gram13 : Tree 12 := .close 30 0x605265a16071a56161706520619760979076a1b4a5b3b143605276a165a190716170a5b7b3a7a3b4a1b476a4ba74b374a374b1746074754371437043
private theorem box13231_11_gram13_checked : box13231_11_gram13.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box13231_11_gram13_run (by decide +kernel)

def box13231_11_gram11 : Tree 12 := .split 13 0x6052514051435043b1a754b37183708381438043847390414031 4 7 (-126765235802761) box13231_11_gram12 box13231_11_gram13
private theorem box13231_11_gram11_checked : box13231_11_gram11.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box13231_11_gram11_run box13231_11_gram11_left_eq box13231_11_gram11_right_eq box13231_11_gram12_checked box13231_11_gram13_checked

def box13231_11_gram7 : Tree 12 := .split 6 0xa3b476a46194ba74a9749174 3 4 (38751485209493) box13231_11_gram8 box13231_11_gram11
private theorem box13231_11_gram7_checked : box13231_11_gram7.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box13231_11_gram7_run box13231_11_gram7_left_eq box13231_11_gram7_right_eq box13231_11_gram8_checked box13231_11_gram11_checked

def box13231_11_gram3 : Tree 12 := .split 1 0x7483 4 7 (-137503825536934) box13231_11_gram4 box13231_11_gram7
private theorem box13231_11_gram3_checked : box13231_11_gram3.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box13231_11_gram3_run box13231_11_gram3_left_eq box13231_11_gram3_right_eq box13231_11_gram4_checked box13231_11_gram7_checked

private def box13231_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram2_right.bind (run row13231Orientation.signs 8 0x708380439374b0547483847350434031))).map Grid.toRows)
private def box13231_11_gram14_run0 : Option (Grid 12) := box13231_11_gram14_run0Rows.map Grid.ofRows
private theorem box13231_11_gram14_run0_eq : (box13231_11_gram2_right.bind (run row13231Orientation.signs 8 0x708380439374b0547483847350434031)) = box13231_11_gram14_run0 := by decide +kernel

private theorem box13231_11_gram14_run : box13231_11_gram2_right.bind (run row13231Orientation.signs 8 0x708380439374b0547483847350434031) = box13231_11_gram14_run0 :=
  box13231_11_gram14_run0_eq

private def box13231_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram14_run0 0 0 4 7 (-130793562020414) false).map Grid.toRows)
private def box13231_11_gram14_left : Option (Grid 12) := box13231_11_gram14_leftRows.map Grid.ofRows
private theorem box13231_11_gram14_left_eq : splitChild? row13231Orientation.signs box13231_11_gram14_run0 0 0 4 7 (-130793562020414) false = box13231_11_gram14_left := by decide +kernel

private def box13231_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram14_run0 0 0 4 7 (-130793562020414) true).map Grid.toRows)
private def box13231_11_gram14_right : Option (Grid 12) := box13231_11_gram14_rightRows.map Grid.ofRows
private theorem box13231_11_gram14_right_eq : splitChild? row13231Orientation.signs box13231_11_gram14_run0 0 0 4 7 (-130793562020414) true = box13231_11_gram14_right := by decide +kernel

private def box13231_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram14_left.bind (run row13231Orientation.signs 32 0x4087709690766094605276a164806170864086b790b6a1b4508465b354b3b143b043605276a1907163b9b387b187b6a476a46194a1847084508465b354b3b8a3718381438043903163b963a76497a3b4b8a4b6a4a384ba7493749174817484737043))).map Grid.toRows)
private def box13231_11_gram15_run0 : Option (Grid 12) := box13231_11_gram15_run0Rows.map Grid.ofRows
private theorem box13231_11_gram15_run0_eq : (box13231_11_gram14_left.bind (run row13231Orientation.signs 32 0x4087709690766094605276a164806170864086b790b6a1b4508465b354b3b143b043605276a1907163b9b387b187b6a476a46194a1847084508465b354b3b8a3718381438043903163b963a76497a3b4b8a4b6a4a384ba7493749174817484737043)) = box13231_11_gram15_run0 := by decide +kernel

private def box13231_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram15_run0.bind (run row13231Orientation.signs 17 0x4087709690766094605276a164806170864086b790b6a1b4508465b354b3b143b043))).map Grid.toRows)
private def box13231_11_gram15_run32 : Option (Grid 12) := box13231_11_gram15_run32Rows.map Grid.ofRows
private theorem box13231_11_gram15_run32_eq : (box13231_11_gram15_run0.bind (run row13231Orientation.signs 17 0x4087709690766094605276a164806170864086b790b6a1b4508465b354b3b143b043)) = box13231_11_gram15_run32 := by decide +kernel

private theorem box13231_11_gram15_run : box13231_11_gram14_left.bind (run row13231Orientation.signs 49 0x4087709690766094605276a164806170864086b790b6a1b4508465b354b3b143b043605276a1907163b9b387b187b6a476a46194a1847084508465b354b3b8a3718381438043903163b963a76497a3b4b8a4b6a4a384ba7493749174817484737043) = box13231_11_gram15_run32 :=
  run_from_eq row13231Orientation.signs 32 17 0x4087709690766094605276a164806170864086b790b6a1b4508465b354b3b143b043605276a1907163b9b387b187b6a476a46194a1847084508465b354b3b8a3718381438043903163b963a76497a3b4b8a4b6a4a384ba7493749174817484737043 box13231_11_gram15_run0_eq (box13231_11_gram15_run32_eq)

def box13231_11_gram15 : Tree 12 := .close 49 0x4087709690766094605276a164806170864086b790b6a1b4508465b354b3b143b043605276a1907163b9b387b187b6a476a46194a1847084508465b354b3b8a3718381438043903163b963a76497a3b4b8a4b6a4a384ba7493749174817484737043
private theorem box13231_11_gram15_checked : box13231_11_gram15.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box13231_11_gram15_run (by decide +kernel)

private def box13231_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram14_right.bind (run row13231Orientation.signs 6 0xa5b7b6a476a46194ba749174))).map Grid.toRows)
private def box13231_11_gram16_run0 : Option (Grid 12) := box13231_11_gram16_run0Rows.map Grid.ofRows
private theorem box13231_11_gram16_run0_eq : (box13231_11_gram14_right.bind (run row13231Orientation.signs 6 0xa5b7b6a476a46194ba749174)) = box13231_11_gram16_run0 := by decide +kernel

private theorem box13231_11_gram16_run : box13231_11_gram14_right.bind (run row13231Orientation.signs 6 0xa5b7b6a476a46194ba749174) = box13231_11_gram16_run0 :=
  box13231_11_gram16_run0_eq

private def box13231_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram16_run0 0 0 3 4 (65262514818283) false).map Grid.toRows)
private def box13231_11_gram16_left : Option (Grid 12) := box13231_11_gram16_leftRows.map Grid.ofRows
private theorem box13231_11_gram16_left_eq : splitChild? row13231Orientation.signs box13231_11_gram16_run0 0 0 3 4 (65262514818283) false = box13231_11_gram16_left := by decide +kernel

private def box13231_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram16_run0 0 0 3 4 (65262514818283) true).map Grid.toRows)
private def box13231_11_gram16_right : Option (Grid 12) := box13231_11_gram16_rightRows.map Grid.ofRows
private theorem box13231_11_gram16_right_eq : splitChild? row13231Orientation.signs box13231_11_gram16_run0 0 0 3 4 (65262514818283) true = box13231_11_gram16_right := by decide +kernel

private def box13231_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram16_left.bind (run row13231Orientation.signs 32 0x605265a16071a5617061617071606520761061975062605276a165a16071617061975143605276a161705043605276a1a1b46074a5b365b354b3b14376a163a063a7b387a3b4a1b4a0b46074b143b0435043605276a1b840b387a1b4b8a465b354b3b143b0435043b84063b9a8b7b387b17454b371838143b0438043b840b140514063a7a3b4b8a4a5849384b374b0748473b043804370434031))).map Grid.toRows)
private def box13231_11_gram17_run0 : Option (Grid 12) := box13231_11_gram17_run0Rows.map Grid.ofRows
private theorem box13231_11_gram17_run0_eq : (box13231_11_gram16_left.bind (run row13231Orientation.signs 32 0x605265a16071a5617061617071606520761061975062605276a165a16071617061975143605276a161705043605276a1a1b46074a5b365b354b3b14376a163a063a7b387a3b4a1b4a0b46074b143b0435043605276a1b840b387a1b4b8a465b354b3b143b0435043b84063b9a8b7b387b17454b371838143b0438043b840b140514063a7a3b4b8a4a5849384b374b0748473b043804370434031)) = box13231_11_gram17_run0 := by decide +kernel

private def box13231_11_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram17_run0.bind (run row13231Orientation.signs 32 0x605265a16071a5617061617071606520761061975062605276a165a16071617061975143605276a161705043605276a1a1b46074a5b365b354b3b14376a163a063a7b387a3b4a1b4a0b46074b143b0435043605276a1b840b387))).map Grid.toRows)
private def box13231_11_gram17_run32 : Option (Grid 12) := box13231_11_gram17_run32Rows.map Grid.ofRows
private theorem box13231_11_gram17_run32_eq : (box13231_11_gram17_run0.bind (run row13231Orientation.signs 32 0x605265a16071a5617061617071606520761061975062605276a165a16071617061975143605276a161705043605276a1a1b46074a5b365b354b3b14376a163a063a7b387a3b4a1b4a0b46074b143b0435043605276a1b840b387)) = box13231_11_gram17_run32 := by decide +kernel

private def box13231_11_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram17_run32.bind (run row13231Orientation.signs 13 0x605265a16071a5617061617071606520761061975062605276a1))).map Grid.toRows)
private def box13231_11_gram17_run64 : Option (Grid 12) := box13231_11_gram17_run64Rows.map Grid.ofRows
private theorem box13231_11_gram17_run64_eq : (box13231_11_gram17_run32.bind (run row13231Orientation.signs 13 0x605265a16071a5617061617071606520761061975062605276a1)) = box13231_11_gram17_run64 := by decide +kernel

private theorem box13231_11_gram17_run : box13231_11_gram16_left.bind (run row13231Orientation.signs 77 0x605265a16071a5617061617071606520761061975062605276a165a16071617061975143605276a161705043605276a1a1b46074a5b365b354b3b14376a163a063a7b387a3b4a1b4a0b46074b143b0435043605276a1b840b387a1b4b8a465b354b3b143b0435043b84063b9a8b7b387b17454b371838143b0438043b840b140514063a7a3b4b8a4a5849384b374b0748473b043804370434031) = box13231_11_gram17_run64 :=
  run_from_eq row13231Orientation.signs 32 45 0x605265a16071a5617061617071606520761061975062605276a165a16071617061975143605276a161705043605276a1a1b46074a5b365b354b3b14376a163a063a7b387a3b4a1b4a0b46074b143b0435043605276a1b840b387a1b4b8a465b354b3b143b0435043b84063b9a8b7b387b17454b371838143b0438043b840b140514063a7a3b4b8a4a5849384b374b0748473b043804370434031 box13231_11_gram17_run0_eq (run_from_eq row13231Orientation.signs 32 13 0x605265a16071a5617061617071606520761061975062605276a165a16071617061975143605276a161705043605276a1a1b46074a5b365b354b3b14376a163a063a7b387a3b4a1b4a0b46074b143b0435043605276a1b840b387 box13231_11_gram17_run32_eq (box13231_11_gram17_run64_eq))

def box13231_11_gram17 : Tree 12 := .close 77 0x605265a16071a5617061617071606520761061975062605276a165a16071617061975143605276a161705043605276a1a1b46074a5b365b354b3b14376a163a063a7b387a3b4a1b4a0b46074b143b0435043605276a1b840b387a1b4b8a465b354b3b143b0435043b84063b9a8b7b387b17454b371838143b0438043b840b140514063a7a3b4b8a4a5849384b374b0748473b043804370434031
private theorem box13231_11_gram17_checked : box13231_11_gram17.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box13231_11_gram17_run (by decide +kernel)

private def box13231_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram16_right.bind (run row13231Orientation.signs 32 0x409690766094605276a1648061708640612086b790b6508465b354b3605276a163a0213063a7b387a3b4a1b4b8a4a384508465b354b3b1436052b84063b9a8b7b1a7b387609465b37183708381439043804332a0b84063a7a0b4b8a46394a384938493748473b04390414031))).map Grid.toRows)
private def box13231_11_gram18_run0 : Option (Grid 12) := box13231_11_gram18_run0Rows.map Grid.ofRows
private theorem box13231_11_gram18_run0_eq : (box13231_11_gram16_right.bind (run row13231Orientation.signs 32 0x409690766094605276a1648061708640612086b790b6508465b354b3605276a163a0213063a7b387a3b4a1b4b8a4a384508465b354b3b1436052b84063b9a8b7b1a7b387609465b37183708381439043804332a0b84063a7a0b4b8a46394a384938493748473b04390414031)) = box13231_11_gram18_run0 := by decide +kernel

private def box13231_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram18_run0.bind (run row13231Orientation.signs 22 0x409690766094605276a1648061708640612086b790b6508465b354b3605276a163a0213063a7b387a3b4a1b4))).map Grid.toRows)
private def box13231_11_gram18_run32 : Option (Grid 12) := box13231_11_gram18_run32Rows.map Grid.ofRows
private theorem box13231_11_gram18_run32_eq : (box13231_11_gram18_run0.bind (run row13231Orientation.signs 22 0x409690766094605276a1648061708640612086b790b6508465b354b3605276a163a0213063a7b387a3b4a1b4)) = box13231_11_gram18_run32 := by decide +kernel

private theorem box13231_11_gram18_run : box13231_11_gram16_right.bind (run row13231Orientation.signs 54 0x409690766094605276a1648061708640612086b790b6508465b354b3605276a163a0213063a7b387a3b4a1b4b8a4a384508465b354b3b1436052b84063b9a8b7b1a7b387609465b37183708381439043804332a0b84063a7a0b4b8a46394a384938493748473b04390414031) = box13231_11_gram18_run32 :=
  run_from_eq row13231Orientation.signs 32 22 0x409690766094605276a1648061708640612086b790b6508465b354b3605276a163a0213063a7b387a3b4a1b4b8a4a384508465b354b3b1436052b84063b9a8b7b1a7b387609465b37183708381439043804332a0b84063a7a0b4b8a46394a384938493748473b04390414031 box13231_11_gram18_run0_eq (box13231_11_gram18_run32_eq)

def box13231_11_gram18 : Tree 12 := .close 54 0x409690766094605276a1648061708640612086b790b6508465b354b3605276a163a0213063a7b387a3b4a1b4b8a4a384508465b354b3b1436052b84063b9a8b7b1a7b387609465b37183708381439043804332a0b84063a7a0b4b8a46394a384938493748473b04390414031
private theorem box13231_11_gram18_checked : box13231_11_gram18.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box13231_11_gram18_run (by decide +kernel)

def box13231_11_gram16 : Tree 12 := .split 6 0xa5b7b6a476a46194ba749174 3 4 (65262514818283) box13231_11_gram17 box13231_11_gram18
private theorem box13231_11_gram16_checked : box13231_11_gram16.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box13231_11_gram16_run box13231_11_gram16_left_eq box13231_11_gram16_right_eq box13231_11_gram17_checked box13231_11_gram18_checked

def box13231_11_gram14 : Tree 12 := .split 8 0x708380439374b0547483847350434031 4 7 (-130793562020414) box13231_11_gram15 box13231_11_gram16
private theorem box13231_11_gram14_checked : box13231_11_gram14.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box13231_11_gram14_run box13231_11_gram14_left_eq box13231_11_gram14_right_eq box13231_11_gram15_checked box13231_11_gram16_checked

def box13231_11_gram2 : Tree 12 := .split 1 0x54b3 3 4 (52007000013888) box13231_11_gram3 box13231_11_gram14
private theorem box13231_11_gram2_checked : box13231_11_gram2.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box13231_11_gram2_run box13231_11_gram2_left_eq box13231_11_gram2_right_eq box13231_11_gram3_checked box13231_11_gram14_checked

private def box13231_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram1_right.bind (run row13231Orientation.signs 32 0xb092b05292b0b290b940b08790b692a6b285b9a4b8a470845084ba74b07454b3a2b3748384738073b253b043904370436052a971403132a0b8408240a230713053a8a8b7a3b7b3a7b0a7b3874387b08742a6b285a3b4a1b4a0b4b8a4a584918470845084ba749174b074a5b365b354b3748384738073b1438143b04370434031b840a230421063b953a8a8b7a3b7b0a7b3874387b187a3b4a0b4b8a4b6a4a5847084ba74b874a5b3748384738143b0438043403163a7b1a7b0a7b3874387b8a374838473a3b74387a5b4a3b4a0b4b8a4a0847084ba74937474838473b0437043a04190414031))).map Grid.toRows)
private def box13231_11_gram19_run0 : Option (Grid 12) := box13231_11_gram19_run0Rows.map Grid.ofRows
private theorem box13231_11_gram19_run0_eq : (box13231_11_gram1_right.bind (run row13231Orientation.signs 32 0xb092b05292b0b290b940b08790b692a6b285b9a4b8a470845084ba74b07454b3a2b3748384738073b253b043904370436052a971403132a0b8408240a230713053a8a8b7a3b7b3a7b0a7b3874387b08742a6b285a3b4a1b4a0b4b8a4a584918470845084ba749174b074a5b365b354b3748384738073b1438143b04370434031b840a230421063b953a8a8b7a3b7b0a7b3874387b187a3b4a0b4b8a4b6a4a5847084ba74b874a5b3748384738143b0438043403163a7b1a7b0a7b3874387b8a374838473a3b74387a5b4a3b4a0b4b8a4a0847084ba74937474838473b0437043a04190414031)) = box13231_11_gram19_run0 := by decide +kernel

private def box13231_11_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram19_run0.bind (run row13231Orientation.signs 32 0xb092b05292b0b290b940b08790b692a6b285b9a4b8a470845084ba74b07454b3a2b3748384738073b253b043904370436052a971403132a0b8408240a230713053a8a8b7a3b7b3a7b0a7b3874387b08742a6b285a3b4a1b4a0b4b8a4a584918470845084ba749174b074a5b365b354b3748384738073b1438143b04370434031b840a230421063b953a8a8b7a3b7b0a7b3874387b187a3b4a0b4b8a4b6a4a5847084ba74b874))).map Grid.toRows)
private def box13231_11_gram19_run32 : Option (Grid 12) := box13231_11_gram19_run32Rows.map Grid.ofRows
private theorem box13231_11_gram19_run32_eq : (box13231_11_gram19_run0.bind (run row13231Orientation.signs 32 0xb092b05292b0b290b940b08790b692a6b285b9a4b8a470845084ba74b07454b3a2b3748384738073b253b043904370436052a971403132a0b8408240a230713053a8a8b7a3b7b3a7b0a7b3874387b08742a6b285a3b4a1b4a0b4b8a4a584918470845084ba749174b074a5b365b354b3748384738073b1438143b04370434031b840a230421063b953a8a8b7a3b7b0a7b3874387b187a3b4a0b4b8a4b6a4a5847084ba74b874)) = box13231_11_gram19_run32 := by decide +kernel

private def box13231_11_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram19_run32.bind (run row13231Orientation.signs 32 0xb092b05292b0b290b940b08790b692a6b285b9a4b8a470845084ba74b07454b3a2b3748384738073b253b043904370436052a971403132a0b8408240a230713053a8a8b7a3b7b3a7b0a7b3874387b08742a6b285a3b4a1b4a0b4b8a4a584918470845084ba74))).map Grid.toRows)
private def box13231_11_gram19_run64 : Option (Grid 12) := box13231_11_gram19_run64Rows.map Grid.ofRows
private theorem box13231_11_gram19_run64_eq : (box13231_11_gram19_run32.bind (run row13231Orientation.signs 32 0xb092b05292b0b290b940b08790b692a6b285b9a4b8a470845084ba74b07454b3a2b3748384738073b253b043904370436052a971403132a0b8408240a230713053a8a8b7a3b7b3a7b0a7b3874387b08742a6b285a3b4a1b4a0b4b8a4a584918470845084ba74)) = box13231_11_gram19_run64 := by decide +kernel

private def box13231_11_gram19_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram19_run64.bind (run row13231Orientation.signs 19 0xb092b05292b0b290b940b08790b692a6b285b9a4b8a470845084ba74b07454b3a2b374838473))).map Grid.toRows)
private def box13231_11_gram19_run96 : Option (Grid 12) := box13231_11_gram19_run96Rows.map Grid.ofRows
private theorem box13231_11_gram19_run96_eq : (box13231_11_gram19_run64.bind (run row13231Orientation.signs 19 0xb092b05292b0b290b940b08790b692a6b285b9a4b8a470845084ba74b07454b3a2b374838473)) = box13231_11_gram19_run96 := by decide +kernel

private theorem box13231_11_gram19_run : box13231_11_gram1_right.bind (run row13231Orientation.signs 115 0xb092b05292b0b290b940b08790b692a6b285b9a4b8a470845084ba74b07454b3a2b3748384738073b253b043904370436052a971403132a0b8408240a230713053a8a8b7a3b7b3a7b0a7b3874387b08742a6b285a3b4a1b4a0b4b8a4a584918470845084ba749174b074a5b365b354b3748384738073b1438143b04370434031b840a230421063b953a8a8b7a3b7b0a7b3874387b187a3b4a0b4b8a4b6a4a5847084ba74b874a5b3748384738143b0438043403163a7b1a7b0a7b3874387b8a374838473a3b74387a5b4a3b4a0b4b8a4a0847084ba74937474838473b0437043a04190414031) = box13231_11_gram19_run96 :=
  run_from_eq row13231Orientation.signs 32 83 0xb092b05292b0b290b940b08790b692a6b285b9a4b8a470845084ba74b07454b3a2b3748384738073b253b043904370436052a971403132a0b8408240a230713053a8a8b7a3b7b3a7b0a7b3874387b08742a6b285a3b4a1b4a0b4b8a4a584918470845084ba749174b074a5b365b354b3748384738073b1438143b04370434031b840a230421063b953a8a8b7a3b7b0a7b3874387b187a3b4a0b4b8a4b6a4a5847084ba74b874a5b3748384738143b0438043403163a7b1a7b0a7b3874387b8a374838473a3b74387a5b4a3b4a0b4b8a4a0847084ba74937474838473b0437043a04190414031 box13231_11_gram19_run0_eq (run_from_eq row13231Orientation.signs 32 51 0xb092b05292b0b290b940b08790b692a6b285b9a4b8a470845084ba74b07454b3a2b3748384738073b253b043904370436052a971403132a0b8408240a230713053a8a8b7a3b7b3a7b0a7b3874387b08742a6b285a3b4a1b4a0b4b8a4a584918470845084ba749174b074a5b365b354b3748384738073b1438143b04370434031b840a230421063b953a8a8b7a3b7b0a7b3874387b187a3b4a0b4b8a4b6a4a5847084ba74b874 box13231_11_gram19_run32_eq (run_from_eq row13231Orientation.signs 32 19 0xb092b05292b0b290b940b08790b692a6b285b9a4b8a470845084ba74b07454b3a2b3748384738073b253b043904370436052a971403132a0b8408240a230713053a8a8b7a3b7b3a7b0a7b3874387b08742a6b285a3b4a1b4a0b4b8a4a584918470845084ba74 box13231_11_gram19_run64_eq (box13231_11_gram19_run96_eq)))

def box13231_11_gram19 : Tree 12 := .close 115 0xb092b05292b0b290b940b08790b692a6b285b9a4b8a470845084ba74b07454b3a2b3748384738073b253b043904370436052a971403132a0b8408240a230713053a8a8b7a3b7b3a7b0a7b3874387b08742a6b285a3b4a1b4a0b4b8a4a584918470845084ba749174b074a5b365b354b3748384738073b1438143b04370434031b840a230421063b953a8a8b7a3b7b0a7b3874387b187a3b4a0b4b8a4b6a4a5847084ba74b874a5b3748384738143b0438043403163a7b1a7b0a7b3874387b8a374838473a3b74387a5b4a3b4a0b4b8a4a0847084ba74937474838473b0437043a04190414031
private theorem box13231_11_gram19_checked : box13231_11_gram19.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box13231_11_gram19_run (by decide +kernel)

def box13231_11_gram1 : Tree 12 := .split 4 0x54b7649775844371 3 4 (78518029622678) box13231_11_gram2 box13231_11_gram19
theorem box13231_11_gram1_checked : box13231_11_gram1.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box13231_11_gram1_run box13231_11_gram1_left_eq box13231_11_gram1_right_eq box13231_11_gram2_checked box13231_11_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
