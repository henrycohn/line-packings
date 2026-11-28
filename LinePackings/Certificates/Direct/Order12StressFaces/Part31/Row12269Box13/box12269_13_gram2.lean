module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box13.Bounds

/-! # Gram checks for row 12269 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12269_13_gram2_run : box12269_13_gram1_left.bind (run row12269Orientation.signs 0 0x0) = box12269_13_gram1_left :=
  run_from_zero row12269Orientation.signs 0 box12269_13_gram1_left

private def box12269_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram1_left 0 0 2 8 (-91611540559708) false).map Grid.toRows)
private def box12269_13_gram2_left : Option (Grid 12) := box12269_13_gram2_leftRows.map Grid.ofRows
private theorem box12269_13_gram2_left_eq : splitChild? row12269Orientation.signs box12269_13_gram1_left 0 0 2 8 (-91611540559708) false = box12269_13_gram2_left := by decide +kernel

private def box12269_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram1_left 0 0 2 8 (-91611540559708) true).map Grid.toRows)
private def box12269_13_gram2_right : Option (Grid 12) := box12269_13_gram2_rightRows.map Grid.ofRows
private theorem box12269_13_gram2_right_eq : splitChild? row12269Orientation.signs box12269_13_gram1_left 0 0 2 8 (-91611540559708) true = box12269_13_gram2_right := by decide +kernel

private def box12269_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram2_left.bind (run row12269Orientation.signs 12 0x82b5b2856582a2b582b5b28582b5b28582b5b28582b5b285))).map Grid.toRows)
private def box12269_13_gram3_run0 : Option (Grid 12) := box12269_13_gram3_run0Rows.map Grid.ofRows
private theorem box12269_13_gram3_run0_eq : (box12269_13_gram2_left.bind (run row12269Orientation.signs 12 0x82b5b2856582a2b582b5b28582b5b28582b5b28582b5b285)) = box12269_13_gram3_run0 := by decide +kernel

private theorem box12269_13_gram3_run : box12269_13_gram2_left.bind (run row12269Orientation.signs 12 0x82b5b2856582a2b582b5b28582b5b28582b5b28582b5b285) = box12269_13_gram3_run0 :=
  box12269_13_gram3_run0_eq

private def box12269_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram3_run0 0 0 3 6 (73001715535639) false).map Grid.toRows)
private def box12269_13_gram3_left : Option (Grid 12) := box12269_13_gram3_leftRows.map Grid.ofRows
private theorem box12269_13_gram3_left_eq : splitChild? row12269Orientation.signs box12269_13_gram3_run0 0 0 3 6 (73001715535639) false = box12269_13_gram3_left := by decide +kernel

private def box12269_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram3_run0 0 0 3 6 (73001715535639) true).map Grid.toRows)
private def box12269_13_gram3_right : Option (Grid 12) := box12269_13_gram3_rightRows.map Grid.ofRows
private theorem box12269_13_gram3_right_eq : splitChild? row12269Orientation.signs box12269_13_gram3_run0 0 0 3 6 (73001715535639) true = box12269_13_gram3_right := by decide +kernel

private def box12269_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram3_left.bind (run row12269Orientation.signs 1 0x6173))).map Grid.toRows)
private def box12269_13_gram4_run0 : Option (Grid 12) := box12269_13_gram4_run0Rows.map Grid.ofRows
private theorem box12269_13_gram4_run0_eq : (box12269_13_gram3_left.bind (run row12269Orientation.signs 1 0x6173)) = box12269_13_gram4_run0 := by decide +kernel

private theorem box12269_13_gram4_run : box12269_13_gram3_left.bind (run row12269Orientation.signs 1 0x6173) = box12269_13_gram4_run0 :=
  box12269_13_gram4_run0_eq

private def box12269_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram4_run0 0 0 2 3 (59646916486862) false).map Grid.toRows)
private def box12269_13_gram4_left : Option (Grid 12) := box12269_13_gram4_leftRows.map Grid.ofRows
private theorem box12269_13_gram4_left_eq : splitChild? row12269Orientation.signs box12269_13_gram4_run0 0 0 2 3 (59646916486862) false = box12269_13_gram4_left := by decide +kernel

private def box12269_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram4_run0 0 0 2 3 (59646916486862) true).map Grid.toRows)
private def box12269_13_gram4_right : Option (Grid 12) := box12269_13_gram4_rightRows.map Grid.ofRows
private theorem box12269_13_gram4_right_eq : splitChild? row12269Orientation.signs box12269_13_gram4_run0 0 0 2 3 (59646916486862) true = box12269_13_gram4_right := by decide +kernel

private def box12269_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram4_left.bind (run row12269Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12269_13_gram5_run0 : Option (Grid 12) := box12269_13_gram5_run0Rows.map Grid.ofRows
private theorem box12269_13_gram5_run0_eq : (box12269_13_gram4_left.bind (run row12269Orientation.signs 3 0x865286326532)) = box12269_13_gram5_run0 := by decide +kernel

private theorem box12269_13_gram5_run : box12269_13_gram4_left.bind (run row12269Orientation.signs 3 0x865286326532) = box12269_13_gram5_run0 :=
  box12269_13_gram5_run0_eq

def box12269_13_gram5 : Tree 12 := .close 3 0x865286326532
private theorem box12269_13_gram5_checked : box12269_13_gram5.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box12269_13_gram5_run (by decide +kernel)

private def box12269_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram4_right.bind (run row12269Orientation.signs 2 0x65322130))).map Grid.toRows)
private def box12269_13_gram6_run0 : Option (Grid 12) := box12269_13_gram6_run0Rows.map Grid.ofRows
private theorem box12269_13_gram6_run0_eq : (box12269_13_gram4_right.bind (run row12269Orientation.signs 2 0x65322130)) = box12269_13_gram6_run0 := by decide +kernel

private theorem box12269_13_gram6_run : box12269_13_gram4_right.bind (run row12269Orientation.signs 2 0x65322130) = box12269_13_gram6_run0 :=
  box12269_13_gram6_run0_eq

private def box12269_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram6_run0 0 0 3 6 (50342003818983) false).map Grid.toRows)
private def box12269_13_gram6_left : Option (Grid 12) := box12269_13_gram6_leftRows.map Grid.ofRows
private theorem box12269_13_gram6_left_eq : splitChild? row12269Orientation.signs box12269_13_gram6_run0 0 0 3 6 (50342003818983) false = box12269_13_gram6_left := by decide +kernel

private def box12269_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram6_run0 0 0 3 6 (50342003818983) true).map Grid.toRows)
private def box12269_13_gram6_right : Option (Grid 12) := box12269_13_gram6_rightRows.map Grid.ofRows
private theorem box12269_13_gram6_right_eq : splitChild? row12269Orientation.signs box12269_13_gram6_run0 0 0 3 6 (50342003818983) true = box12269_13_gram6_right := by decide +kernel

private def box12269_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram6_left.bind (run row12269Orientation.signs 8 0x5120a276b052a6717263506361326032))).map Grid.toRows)
private def box12269_13_gram7_run0 : Option (Grid 12) := box12269_13_gram7_run0Rows.map Grid.ofRows
private theorem box12269_13_gram7_run0_eq : (box12269_13_gram6_left.bind (run row12269Orientation.signs 8 0x5120a276b052a6717263506361326032)) = box12269_13_gram7_run0 := by decide +kernel

private theorem box12269_13_gram7_run : box12269_13_gram6_left.bind (run row12269Orientation.signs 8 0x5120a276b052a6717263506361326032) = box12269_13_gram7_run0 :=
  box12269_13_gram7_run0_eq

private def box12269_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram7_run0 0 0 2 3 (75629228679129) false).map Grid.toRows)
private def box12269_13_gram7_left : Option (Grid 12) := box12269_13_gram7_leftRows.map Grid.ofRows
private theorem box12269_13_gram7_left_eq : splitChild? row12269Orientation.signs box12269_13_gram7_run0 0 0 2 3 (75629228679129) false = box12269_13_gram7_left := by decide +kernel

private def box12269_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram7_run0 0 0 2 3 (75629228679129) true).map Grid.toRows)
private def box12269_13_gram7_right : Option (Grid 12) := box12269_13_gram7_rightRows.map Grid.ofRows
private theorem box12269_13_gram7_right_eq : splitChild? row12269Orientation.signs box12269_13_gram7_run0 0 0 2 3 (75629228679129) true = box12269_13_gram7_right := by decide +kernel

private def box12269_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram7_left.bind (run row12269Orientation.signs 25 0xa3b2a241a32142969286a1b28632b132a2b064b9a2769276a07672637063a0b2b3826382b082b6528652b152653280322130))).map Grid.toRows)
private def box12269_13_gram8_run0 : Option (Grid 12) := box12269_13_gram8_run0Rows.map Grid.ofRows
private theorem box12269_13_gram8_run0_eq : (box12269_13_gram7_left.bind (run row12269Orientation.signs 25 0xa3b2a241a32142969286a1b28632b132a2b064b9a2769276a07672637063a0b2b3826382b082b6528652b152653280322130)) = box12269_13_gram8_run0 := by decide +kernel

private theorem box12269_13_gram8_run : box12269_13_gram7_left.bind (run row12269Orientation.signs 25 0xa3b2a241a32142969286a1b28632b132a2b064b9a2769276a07672637063a0b2b3826382b082b6528652b152653280322130) = box12269_13_gram8_run0 :=
  box12269_13_gram8_run0_eq

def box12269_13_gram8 : Tree 12 := .close 25 0xa3b2a241a32142969286a1b28632b132a2b064b9a2769276a07672637063a0b2b3826382b082b6528652b152653280322130
private theorem box12269_13_gram8_checked : box12269_13_gram8.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box12269_13_gram8_run (by decide +kernel)

private def box12269_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram7_right.bind (run row12269Orientation.signs 17 0xb6a7a19491b2b132a671b72164b992767263b382b182b652b1528132613251322130))).map Grid.toRows)
private def box12269_13_gram9_run0 : Option (Grid 12) := box12269_13_gram9_run0Rows.map Grid.ofRows
private theorem box12269_13_gram9_run0_eq : (box12269_13_gram7_right.bind (run row12269Orientation.signs 17 0xb6a7a19491b2b132a671b72164b992767263b382b182b652b1528132613251322130)) = box12269_13_gram9_run0 := by decide +kernel

private theorem box12269_13_gram9_run : box12269_13_gram7_right.bind (run row12269Orientation.signs 17 0xb6a7a19491b2b132a671b72164b992767263b382b182b652b1528132613251322130) = box12269_13_gram9_run0 :=
  box12269_13_gram9_run0_eq

private def box12269_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram9_run0 0 0 3 6 (39012147960655) false).map Grid.toRows)
private def box12269_13_gram9_left : Option (Grid 12) := box12269_13_gram9_leftRows.map Grid.ofRows
private theorem box12269_13_gram9_left_eq : splitChild? row12269Orientation.signs box12269_13_gram9_run0 0 0 3 6 (39012147960655) false = box12269_13_gram9_left := by decide +kernel

private def box12269_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram9_run0 0 0 3 6 (39012147960655) true).map Grid.toRows)
private def box12269_13_gram9_right : Option (Grid 12) := box12269_13_gram9_rightRows.map Grid.ofRows
private theorem box12269_13_gram9_right_eq : splitChild? row12269Orientation.signs box12269_13_gram9_run0 0 0 3 6 (39012147960655) true = box12269_13_gram9_right := by decide +kernel

private def box12269_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram9_left.bind (run row12269Orientation.signs 32 0x429692b14391403191b2b13292b1439191b2b3629362b13292b1b6a7b362b721b6a7b132b721b362b132b6a7b762b6a7b762b362b6a7a671b7219276976372636132))).map Grid.toRows)
private def box12269_13_gram10_run0 : Option (Grid 12) := box12269_13_gram10_run0Rows.map Grid.ofRows
private theorem box12269_13_gram10_run0_eq : (box12269_13_gram9_left.bind (run row12269Orientation.signs 32 0x429692b14391403191b2b13292b1439191b2b3629362b13292b1b6a7b362b721b6a7b132b721b362b132b6a7b762b6a7b762b362b6a7a671b7219276976372636132)) = box12269_13_gram10_run0 := by decide +kernel

private def box12269_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram10_run0.bind (run row12269Orientation.signs 1 0x4296))).map Grid.toRows)
private def box12269_13_gram10_run32 : Option (Grid 12) := box12269_13_gram10_run32Rows.map Grid.ofRows
private theorem box12269_13_gram10_run32_eq : (box12269_13_gram10_run0.bind (run row12269Orientation.signs 1 0x4296)) = box12269_13_gram10_run32 := by decide +kernel

private theorem box12269_13_gram10_run : box12269_13_gram9_left.bind (run row12269Orientation.signs 33 0x429692b14391403191b2b13292b1439191b2b3629362b13292b1b6a7b362b721b6a7b132b721b362b132b6a7b762b6a7b762b362b6a7a671b7219276976372636132) = box12269_13_gram10_run32 :=
  run_from_eq row12269Orientation.signs 32 1 0x429692b14391403191b2b13292b1439191b2b3629362b13292b1b6a7b362b721b6a7b132b721b362b132b6a7b762b6a7b762b362b6a7a671b7219276976372636132 box12269_13_gram10_run0_eq (box12269_13_gram10_run32_eq)

private def box12269_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram10_run32 0 0 2 3 (83620384775263) false).map Grid.toRows)
private def box12269_13_gram10_left : Option (Grid 12) := box12269_13_gram10_leftRows.map Grid.ofRows
private theorem box12269_13_gram10_left_eq : splitChild? row12269Orientation.signs box12269_13_gram10_run32 0 0 2 3 (83620384775263) false = box12269_13_gram10_left := by decide +kernel

private def box12269_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram10_run32 0 0 2 3 (83620384775263) true).map Grid.toRows)
private def box12269_13_gram10_right : Option (Grid 12) := box12269_13_gram10_rightRows.map Grid.ofRows
private theorem box12269_13_gram10_right_eq : splitChild? row12269Orientation.signs box12269_13_gram10_run32 0 0 2 3 (83620384775263) true = box12269_13_gram10_right := by decide +kernel

private def box12269_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram10_left.bind (run row12269Orientation.signs 18 0xb1a2a142b132421042baa276a6b3b4637263b382b362b65265324031a321432121304210))).map Grid.toRows)
private def box12269_13_gram11_run0 : Option (Grid 12) := box12269_13_gram11_run0Rows.map Grid.ofRows
private theorem box12269_13_gram11_run0_eq : (box12269_13_gram10_left.bind (run row12269Orientation.signs 18 0xb1a2a142b132421042baa276a6b3b4637263b382b362b65265324031a321432121304210)) = box12269_13_gram11_run0 := by decide +kernel

private theorem box12269_13_gram11_run : box12269_13_gram10_left.bind (run row12269Orientation.signs 18 0xb1a2a142b132421042baa276a6b3b4637263b382b362b65265324031a321432121304210) = box12269_13_gram11_run0 :=
  box12269_13_gram11_run0_eq

def box12269_13_gram11 : Tree 12 := .close 18 0xb1a2a142b132421042baa276a6b3b4637263b382b362b65265324031a321432121304210
private theorem box12269_13_gram11_checked : box12269_13_gram11.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box12269_13_gram11_run (by decide +kernel)

private def box12269_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram10_right.bind (run row12269Orientation.signs 7 0x6194643061326032432121304210))).map Grid.toRows)
private def box12269_13_gram12_run0 : Option (Grid 12) := box12269_13_gram12_run0Rows.map Grid.ofRows
private theorem box12269_13_gram12_run0_eq : (box12269_13_gram10_right.bind (run row12269Orientation.signs 7 0x6194643061326032432121304210)) = box12269_13_gram12_run0 := by decide +kernel

private theorem box12269_13_gram12_run : box12269_13_gram10_right.bind (run row12269Orientation.signs 7 0x6194643061326032432121304210) = box12269_13_gram12_run0 :=
  box12269_13_gram12_run0_eq

def box12269_13_gram12 : Tree 12 := .close 7 0x6194643061326032432121304210
private theorem box12269_13_gram12_checked : box12269_13_gram12.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box12269_13_gram12_run (by decide +kernel)

def box12269_13_gram10 : Tree 12 := .split 33 0x429692b14391403191b2b13292b1439191b2b3629362b13292b1b6a7b362b721b6a7b132b721b362b132b6a7b762b6a7b762b362b6a7a671b7219276976372636132 2 3 (83620384775263) box12269_13_gram11 box12269_13_gram12
private theorem box12269_13_gram10_checked : box12269_13_gram10.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box12269_13_gram10_run box12269_13_gram10_left_eq box12269_13_gram10_right_eq box12269_13_gram11_checked box12269_13_gram12_checked

private def box12269_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram9_right.bind (run row12269Orientation.signs 32 0xb1a2b192b982b962916292b1a241421061b9b6a74296b1969286a1b486b2a1b2b1a2b762a251a5b8b6a7a276a194a8b291b2b1a292b1a671a271a941b721a276a8b5a194a5b2a1b291b2b1a2b1327132a671a27192b6a27692767263b362b652865265326132))).map Grid.toRows)
private def box12269_13_gram13_run0 : Option (Grid 12) := box12269_13_gram13_run0Rows.map Grid.ofRows
private theorem box12269_13_gram13_run0_eq : (box12269_13_gram9_right.bind (run row12269Orientation.signs 32 0xb1a2b192b982b962916292b1a241421061b9b6a74296b1969286a1b486b2a1b2b1a2b762a251a5b8b6a7a276a194a8b291b2b1a292b1a671a271a941b721a276a8b5a194a5b2a1b291b2b1a2b1327132a671a27192b6a27692767263b362b652865265326132)) = box12269_13_gram13_run0 := by decide +kernel

private def box12269_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram13_run0.bind (run row12269Orientation.signs 19 0xb1a2b192b982b962916292b1a241421061b9b6a74296b1969286a1b486b2a1b2b1a2b762a251))).map Grid.toRows)
private def box12269_13_gram13_run32 : Option (Grid 12) := box12269_13_gram13_run32Rows.map Grid.ofRows
private theorem box12269_13_gram13_run32_eq : (box12269_13_gram13_run0.bind (run row12269Orientation.signs 19 0xb1a2b192b982b962916292b1a241421061b9b6a74296b1969286a1b486b2a1b2b1a2b762a251)) = box12269_13_gram13_run32 := by decide +kernel

private theorem box12269_13_gram13_run : box12269_13_gram9_right.bind (run row12269Orientation.signs 51 0xb1a2b192b982b962916292b1a241421061b9b6a74296b1969286a1b486b2a1b2b1a2b762a251a5b8b6a7a276a194a8b291b2b1a292b1a671a271a941b721a276a8b5a194a5b2a1b291b2b1a2b1327132a671a27192b6a27692767263b362b652865265326132) = box12269_13_gram13_run32 :=
  run_from_eq row12269Orientation.signs 32 19 0xb1a2b192b982b962916292b1a241421061b9b6a74296b1969286a1b486b2a1b2b1a2b762a251a5b8b6a7a276a194a8b291b2b1a292b1a671a271a941b721a276a8b5a194a5b2a1b291b2b1a2b1327132a671a27192b6a27692767263b362b652865265326132 box12269_13_gram13_run0_eq (box12269_13_gram13_run32_eq)

def box12269_13_gram13 : Tree 12 := .close 51 0xb1a2b192b982b962916292b1a241421061b9b6a74296b1969286a1b486b2a1b2b1a2b762a251a5b8b6a7a276a194a8b291b2b1a292b1a671a271a941b721a276a8b5a194a5b2a1b291b2b1a2b1327132a671a27192b6a27692767263b362b652865265326132
private theorem box12269_13_gram13_checked : box12269_13_gram13.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box12269_13_gram13_run (by decide +kernel)

def box12269_13_gram9 : Tree 12 := .split 17 0xb6a7a19491b2b132a671b72164b992767263b382b182b652b1528132613251322130 3 6 (39012147960655) box12269_13_gram10 box12269_13_gram13
private theorem box12269_13_gram9_checked : box12269_13_gram9.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box12269_13_gram9_run box12269_13_gram9_left_eq box12269_13_gram9_right_eq box12269_13_gram10_checked box12269_13_gram13_checked

def box12269_13_gram7 : Tree 12 := .split 8 0x5120a276b052a6717263506361326032 2 3 (75629228679129) box12269_13_gram8 box12269_13_gram9
private theorem box12269_13_gram7_checked : box12269_13_gram7.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box12269_13_gram7_run box12269_13_gram7_left_eq box12269_13_gram7_right_eq box12269_13_gram8_checked box12269_13_gram9_checked

private def box12269_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram6_right.bind (run row12269Orientation.signs 32 0xb6a7b362a671b721b6a7a276a1b2b132a671b721a276a1b2b362b132a671b6a7b721a1b2b362b132b6a7a276b721b120b182b082b052a6717263816350635162653261326032))).map Grid.toRows)
private def box12269_13_gram14_run0 : Option (Grid 12) := box12269_13_gram14_run0Rows.map Grid.ofRows
private theorem box12269_13_gram14_run0_eq : (box12269_13_gram6_right.bind (run row12269Orientation.signs 32 0xb6a7b362a671b721b6a7a276a1b2b132a671b721a276a1b2b362b132a671b6a7b721a1b2b362b132b6a7a276b721b120b182b082b052a6717263816350635162653261326032)) = box12269_13_gram14_run0 := by decide +kernel

private def box12269_13_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram14_run0.bind (run row12269Orientation.signs 3 0xb6a7b362a671))).map Grid.toRows)
private def box12269_13_gram14_run32 : Option (Grid 12) := box12269_13_gram14_run32Rows.map Grid.ofRows
private theorem box12269_13_gram14_run32_eq : (box12269_13_gram14_run0.bind (run row12269Orientation.signs 3 0xb6a7b362a671)) = box12269_13_gram14_run32 := by decide +kernel

private theorem box12269_13_gram14_run : box12269_13_gram6_right.bind (run row12269Orientation.signs 35 0xb6a7b362a671b721b6a7a276a1b2b132a671b721a276a1b2b362b132a671b6a7b721a1b2b362b132b6a7a276b721b120b182b082b052a6717263816350635162653261326032) = box12269_13_gram14_run32 :=
  run_from_eq row12269Orientation.signs 32 3 0xb6a7b362a671b721b6a7a276a1b2b132a671b721a276a1b2b362b132a671b6a7b721a1b2b362b132b6a7a276b721b120b182b082b052a6717263816350635162653261326032 box12269_13_gram14_run0_eq (box12269_13_gram14_run32_eq)

private def box12269_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram14_run32 0 0 2 3 (75629228679129) false).map Grid.toRows)
private def box12269_13_gram14_left : Option (Grid 12) := box12269_13_gram14_leftRows.map Grid.ofRows
private theorem box12269_13_gram14_left_eq : splitChild? row12269Orientation.signs box12269_13_gram14_run32 0 0 2 3 (75629228679129) false = box12269_13_gram14_left := by decide +kernel

private def box12269_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram14_run32 0 0 2 3 (75629228679129) true).map Grid.toRows)
private def box12269_13_gram14_right : Option (Grid 12) := box12269_13_gram14_rightRows.map Grid.ofRows
private theorem box12269_13_gram14_right_eq : splitChild? row12269Orientation.signs box12269_13_gram14_run32 0 0 2 3 (75629228679129) true = box12269_13_gram14_right := by decide +kernel

private def box12269_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram14_left.bind (run row12269Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12269_13_gram15_run0 : Option (Grid 12) := box12269_13_gram15_run0Rows.map Grid.ofRows
private theorem box12269_13_gram15_run0_eq : (box12269_13_gram14_left.bind (run row12269Orientation.signs 3 0x865286326532)) = box12269_13_gram15_run0 := by decide +kernel

private theorem box12269_13_gram15_run : box12269_13_gram14_left.bind (run row12269Orientation.signs 3 0x865286326532) = box12269_13_gram15_run0 :=
  box12269_13_gram15_run0_eq

def box12269_13_gram15 : Tree 12 := .close 3 0x865286326532
private theorem box12269_13_gram15_checked : box12269_13_gram15.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box12269_13_gram15_run (by decide +kernel)

private def box12269_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram14_right.bind (run row12269Orientation.signs 23 0x82b5b283b382b362b6a7a671b721a1b2b1327132a271a276a1947263a1b291b2b362b152b1327132613251322130))).map Grid.toRows)
private def box12269_13_gram16_run0 : Option (Grid 12) := box12269_13_gram16_run0Rows.map Grid.ofRows
private theorem box12269_13_gram16_run0_eq : (box12269_13_gram14_right.bind (run row12269Orientation.signs 23 0x82b5b283b382b362b6a7a671b721a1b2b1327132a271a276a1947263a1b291b2b362b152b1327132613251322130)) = box12269_13_gram16_run0 := by decide +kernel

private theorem box12269_13_gram16_run : box12269_13_gram14_right.bind (run row12269Orientation.signs 23 0x82b5b283b382b362b6a7a671b721a1b2b1327132a271a276a1947263a1b291b2b362b152b1327132613251322130) = box12269_13_gram16_run0 :=
  box12269_13_gram16_run0_eq

def box12269_13_gram16 : Tree 12 := .close 23 0x82b5b283b382b362b6a7a671b721a1b2b1327132a271a276a1947263a1b291b2b362b152b1327132613251322130
private theorem box12269_13_gram16_checked : box12269_13_gram16.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box12269_13_gram16_run (by decide +kernel)

def box12269_13_gram14 : Tree 12 := .split 35 0xb6a7b362a671b721b6a7a276a1b2b132a671b721a276a1b2b362b132a671b6a7b721a1b2b362b132b6a7a276b721b120b182b082b052a6717263816350635162653261326032 2 3 (75629228679129) box12269_13_gram15 box12269_13_gram16
private theorem box12269_13_gram14_checked : box12269_13_gram14.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box12269_13_gram14_run box12269_13_gram14_left_eq box12269_13_gram14_right_eq box12269_13_gram15_checked box12269_13_gram16_checked

def box12269_13_gram6 : Tree 12 := .split 2 0x65322130 3 6 (50342003818983) box12269_13_gram7 box12269_13_gram14
private theorem box12269_13_gram6_checked : box12269_13_gram6.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box12269_13_gram6_run box12269_13_gram6_left_eq box12269_13_gram6_right_eq box12269_13_gram7_checked box12269_13_gram14_checked

def box12269_13_gram4 : Tree 12 := .split 1 0x6173 2 3 (59646916486862) box12269_13_gram5 box12269_13_gram6
private theorem box12269_13_gram4_checked : box12269_13_gram4.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box12269_13_gram4_run box12269_13_gram4_left_eq box12269_13_gram4_right_eq box12269_13_gram5_checked box12269_13_gram6_checked

private def box12269_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram3_right.bind (run row12269Orientation.signs 3 0x613065828632))).map Grid.toRows)
private def box12269_13_gram17_run0 : Option (Grid 12) := box12269_13_gram17_run0Rows.map Grid.ofRows
private theorem box12269_13_gram17_run0_eq : (box12269_13_gram3_right.bind (run row12269Orientation.signs 3 0x613065828632)) = box12269_13_gram17_run0 := by decide +kernel

private theorem box12269_13_gram17_run : box12269_13_gram3_right.bind (run row12269Orientation.signs 3 0x613065828632) = box12269_13_gram17_run0 :=
  box12269_13_gram17_run0_eq

private def box12269_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram17_run0 0 0 2 3 (59646916486862) false).map Grid.toRows)
private def box12269_13_gram17_left : Option (Grid 12) := box12269_13_gram17_leftRows.map Grid.ofRows
private theorem box12269_13_gram17_left_eq : splitChild? row12269Orientation.signs box12269_13_gram17_run0 0 0 2 3 (59646916486862) false = box12269_13_gram17_left := by decide +kernel

private def box12269_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram17_run0 0 0 2 3 (59646916486862) true).map Grid.toRows)
private def box12269_13_gram17_right : Option (Grid 12) := box12269_13_gram17_rightRows.map Grid.ofRows
private theorem box12269_13_gram17_right_eq : splitChild? row12269Orientation.signs box12269_13_gram17_run0 0 0 2 3 (59646916486862) true = box12269_13_gram17_right := by decide +kernel

private def box12269_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram17_left.bind (run row12269Orientation.signs 6 0x63b2b682b382b65286326532))).map Grid.toRows)
private def box12269_13_gram18_run0 : Option (Grid 12) := box12269_13_gram18_run0Rows.map Grid.ofRows
private theorem box12269_13_gram18_run0_eq : (box12269_13_gram17_left.bind (run row12269Orientation.signs 6 0x63b2b682b382b65286326532)) = box12269_13_gram18_run0 := by decide +kernel

private theorem box12269_13_gram18_run : box12269_13_gram17_left.bind (run row12269Orientation.signs 6 0x63b2b682b382b65286326532) = box12269_13_gram18_run0 :=
  box12269_13_gram18_run0_eq

def box12269_13_gram18 : Tree 12 := .close 6 0x63b2b682b382b65286326532
private theorem box12269_13_gram18_checked : box12269_13_gram18.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box12269_13_gram18_run (by decide +kernel)

private def box12269_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram17_right.bind (run row12269Orientation.signs 9 0xb132b183b3868162b6528652653261322130))).map Grid.toRows)
private def box12269_13_gram19_run0 : Option (Grid 12) := box12269_13_gram19_run0Rows.map Grid.ofRows
private theorem box12269_13_gram19_run0_eq : (box12269_13_gram17_right.bind (run row12269Orientation.signs 9 0xb132b183b3868162b6528652653261322130)) = box12269_13_gram19_run0 := by decide +kernel

private theorem box12269_13_gram19_run : box12269_13_gram17_right.bind (run row12269Orientation.signs 9 0xb132b183b3868162b6528652653261322130) = box12269_13_gram19_run0 :=
  box12269_13_gram19_run0_eq

private def box12269_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram19_run0 0 0 3 6 (95661427252294) false).map Grid.toRows)
private def box12269_13_gram19_left : Option (Grid 12) := box12269_13_gram19_leftRows.map Grid.ofRows
private theorem box12269_13_gram19_left_eq : splitChild? row12269Orientation.signs box12269_13_gram19_run0 0 0 3 6 (95661427252294) false = box12269_13_gram19_left := by decide +kernel

private def box12269_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram19_run0 0 0 3 6 (95661427252294) true).map Grid.toRows)
private def box12269_13_gram19_right : Option (Grid 12) := box12269_13_gram19_rightRows.map Grid.ofRows
private theorem box12269_13_gram19_right_eq : splitChild? row12269Orientation.signs box12269_13_gram19_run0 0 0 3 6 (95661427252294) true = box12269_13_gram19_right := by decide +kernel

private def box12269_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram19_left.bind (run row12269Orientation.signs 12 0x32b6b376b673b362b632b321b6a7b172a671b72172636132))).map Grid.toRows)
private def box12269_13_gram20_run0 : Option (Grid 12) := box12269_13_gram20_run0Rows.map Grid.ofRows
private theorem box12269_13_gram20_run0_eq : (box12269_13_gram19_left.bind (run row12269Orientation.signs 12 0x32b6b376b673b362b632b321b6a7b172a671b72172636132)) = box12269_13_gram20_run0 := by decide +kernel

private theorem box12269_13_gram20_run : box12269_13_gram19_left.bind (run row12269Orientation.signs 12 0x32b6b376b673b362b632b321b6a7b172a671b72172636132) = box12269_13_gram20_run0 :=
  box12269_13_gram20_run0_eq

def box12269_13_gram20 : Tree 12 := .close 12 0x32b6b376b673b362b632b321b6a7b172a671b72172636132
private theorem box12269_13_gram20_checked : box12269_13_gram20.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram19_left = true :=
  Tree.checkToFrom_close_eq box12269_13_gram20_run (by decide +kernel)

private def box12269_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram19_right.bind (run row12269Orientation.signs 6 0x31b2b372b172b721b3867263))).map Grid.toRows)
private def box12269_13_gram21_run0 : Option (Grid 12) := box12269_13_gram21_run0Rows.map Grid.ofRows
private theorem box12269_13_gram21_run0_eq : (box12269_13_gram19_right.bind (run row12269Orientation.signs 6 0x31b2b372b172b721b3867263)) = box12269_13_gram21_run0 := by decide +kernel

private theorem box12269_13_gram21_run : box12269_13_gram19_right.bind (run row12269Orientation.signs 6 0x31b2b372b172b721b3867263) = box12269_13_gram21_run0 :=
  box12269_13_gram21_run0_eq

def box12269_13_gram21 : Tree 12 := .close 6 0x31b2b372b172b721b3867263
private theorem box12269_13_gram21_checked : box12269_13_gram21.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box12269_13_gram21_run (by decide +kernel)

def box12269_13_gram19 : Tree 12 := .split 9 0xb132b183b3868162b6528652653261322130 3 6 (95661427252294) box12269_13_gram20 box12269_13_gram21
private theorem box12269_13_gram19_checked : box12269_13_gram19.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box12269_13_gram19_run box12269_13_gram19_left_eq box12269_13_gram19_right_eq box12269_13_gram20_checked box12269_13_gram21_checked

def box12269_13_gram17 : Tree 12 := .split 3 0x613065828632 2 3 (59646916486862) box12269_13_gram18 box12269_13_gram19
private theorem box12269_13_gram17_checked : box12269_13_gram17.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box12269_13_gram17_run box12269_13_gram17_left_eq box12269_13_gram17_right_eq box12269_13_gram18_checked box12269_13_gram19_checked

def box12269_13_gram3 : Tree 12 := .split 12 0x82b5b2856582a2b582b5b28582b5b28582b5b28582b5b285 3 6 (73001715535639) box12269_13_gram4 box12269_13_gram17
private theorem box12269_13_gram3_checked : box12269_13_gram3.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box12269_13_gram3_run box12269_13_gram3_left_eq box12269_13_gram3_right_eq box12269_13_gram4_checked box12269_13_gram17_checked

private theorem box12269_13_gram22_run : box12269_13_gram2_right.bind (run row12269Orientation.signs 0 0x0) = box12269_13_gram2_right :=
  run_from_zero row12269Orientation.signs 0 box12269_13_gram2_right

private def box12269_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram2_right 0 0 3 6 (73001715535639) false).map Grid.toRows)
private def box12269_13_gram22_left : Option (Grid 12) := box12269_13_gram22_leftRows.map Grid.ofRows
private theorem box12269_13_gram22_left_eq : splitChild? row12269Orientation.signs box12269_13_gram2_right 0 0 3 6 (73001715535639) false = box12269_13_gram22_left := by decide +kernel

private def box12269_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram2_right 0 0 3 6 (73001715535639) true).map Grid.toRows)
private def box12269_13_gram22_right : Option (Grid 12) := box12269_13_gram22_rightRows.map Grid.ofRows
private theorem box12269_13_gram22_right_eq : splitChild? row12269Orientation.signs box12269_13_gram2_right 0 0 3 6 (73001715535639) true = box12269_13_gram22_right := by decide +kernel

private def box12269_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram22_left.bind (run row12269Orientation.signs 1 0x6173))).map Grid.toRows)
private def box12269_13_gram23_run0 : Option (Grid 12) := box12269_13_gram23_run0Rows.map Grid.ofRows
private theorem box12269_13_gram23_run0_eq : (box12269_13_gram22_left.bind (run row12269Orientation.signs 1 0x6173)) = box12269_13_gram23_run0 := by decide +kernel

private theorem box12269_13_gram23_run : box12269_13_gram22_left.bind (run row12269Orientation.signs 1 0x6173) = box12269_13_gram23_run0 :=
  box12269_13_gram23_run0_eq

private def box12269_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram23_run0 0 0 2 3 (59646916486862) false).map Grid.toRows)
private def box12269_13_gram23_left : Option (Grid 12) := box12269_13_gram23_leftRows.map Grid.ofRows
private theorem box12269_13_gram23_left_eq : splitChild? row12269Orientation.signs box12269_13_gram23_run0 0 0 2 3 (59646916486862) false = box12269_13_gram23_left := by decide +kernel

private def box12269_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram23_run0 0 0 2 3 (59646916486862) true).map Grid.toRows)
private def box12269_13_gram23_right : Option (Grid 12) := box12269_13_gram23_rightRows.map Grid.ofRows
private theorem box12269_13_gram23_right_eq : splitChild? row12269Orientation.signs box12269_13_gram23_run0 0 0 2 3 (59646916486862) true = box12269_13_gram23_right := by decide +kernel

private def box12269_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram23_left.bind (run row12269Orientation.signs 4 0x8362865286326532))).map Grid.toRows)
private def box12269_13_gram24_run0 : Option (Grid 12) := box12269_13_gram24_run0Rows.map Grid.ofRows
private theorem box12269_13_gram24_run0_eq : (box12269_13_gram23_left.bind (run row12269Orientation.signs 4 0x8362865286326532)) = box12269_13_gram24_run0 := by decide +kernel

private theorem box12269_13_gram24_run : box12269_13_gram23_left.bind (run row12269Orientation.signs 4 0x8362865286326532) = box12269_13_gram24_run0 :=
  box12269_13_gram24_run0_eq

def box12269_13_gram24 : Tree 12 := .close 4 0x8362865286326532
private theorem box12269_13_gram24_checked : box12269_13_gram24.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box12269_13_gram24_run (by decide +kernel)

private def box12269_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram23_right.bind (run row12269Orientation.signs 2 0x61322130))).map Grid.toRows)
private def box12269_13_gram25_run0 : Option (Grid 12) := box12269_13_gram25_run0Rows.map Grid.ofRows
private theorem box12269_13_gram25_run0_eq : (box12269_13_gram23_right.bind (run row12269Orientation.signs 2 0x61322130)) = box12269_13_gram25_run0 := by decide +kernel

private theorem box12269_13_gram25_run : box12269_13_gram23_right.bind (run row12269Orientation.signs 2 0x61322130) = box12269_13_gram25_run0 :=
  box12269_13_gram25_run0_eq

private def box12269_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram25_run0 0 0 2 8 (-59646916331018) false).map Grid.toRows)
private def box12269_13_gram25_left : Option (Grid 12) := box12269_13_gram25_leftRows.map Grid.ofRows
private theorem box12269_13_gram25_left_eq : splitChild? row12269Orientation.signs box12269_13_gram25_run0 0 0 2 8 (-59646916331018) false = box12269_13_gram25_left := by decide +kernel

private def box12269_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram25_run0 0 0 2 8 (-59646916331018) true).map Grid.toRows)
private def box12269_13_gram25_right : Option (Grid 12) := box12269_13_gram25_rightRows.map Grid.ofRows
private theorem box12269_13_gram25_right_eq : splitChild? row12269Orientation.signs box12269_13_gram25_run0 0 0 2 8 (-59646916331018) true = box12269_13_gram25_right := by decide +kernel

private def box12269_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram25_left.bind (run row12269Orientation.signs 1 0xb285))).map Grid.toRows)
private def box12269_13_gram26_run0 : Option (Grid 12) := box12269_13_gram26_run0Rows.map Grid.ofRows
private theorem box12269_13_gram26_run0_eq : (box12269_13_gram25_left.bind (run row12269Orientation.signs 1 0xb285)) = box12269_13_gram26_run0 := by decide +kernel

private theorem box12269_13_gram26_run : box12269_13_gram25_left.bind (run row12269Orientation.signs 1 0xb285) = box12269_13_gram26_run0 :=
  box12269_13_gram26_run0_eq

private def box12269_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram26_run0 0 0 3 6 (50342003818983) false).map Grid.toRows)
private def box12269_13_gram26_left : Option (Grid 12) := box12269_13_gram26_leftRows.map Grid.ofRows
private theorem box12269_13_gram26_left_eq : splitChild? row12269Orientation.signs box12269_13_gram26_run0 0 0 3 6 (50342003818983) false = box12269_13_gram26_left := by decide +kernel

private def box12269_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram26_run0 0 0 3 6 (50342003818983) true).map Grid.toRows)
private def box12269_13_gram26_right : Option (Grid 12) := box12269_13_gram26_rightRows.map Grid.ofRows
private theorem box12269_13_gram26_right_eq : splitChild? row12269Orientation.signs box12269_13_gram26_run0 0 0 3 6 (50342003818983) true = box12269_13_gram26_right := by decide +kernel

private def box12269_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram26_left.bind (run row12269Orientation.signs 5 0x50635162653261326032))).map Grid.toRows)
private def box12269_13_gram27_run0 : Option (Grid 12) := box12269_13_gram27_run0Rows.map Grid.ofRows
private theorem box12269_13_gram27_run0_eq : (box12269_13_gram26_left.bind (run row12269Orientation.signs 5 0x50635162653261326032)) = box12269_13_gram27_run0 := by decide +kernel

private theorem box12269_13_gram27_run : box12269_13_gram26_left.bind (run row12269Orientation.signs 5 0x50635162653261326032) = box12269_13_gram27_run0 :=
  box12269_13_gram27_run0_eq

private def box12269_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram27_run0 0 0 2 3 (75629228679129) false).map Grid.toRows)
private def box12269_13_gram27_left : Option (Grid 12) := box12269_13_gram27_leftRows.map Grid.ofRows
private theorem box12269_13_gram27_left_eq : splitChild? row12269Orientation.signs box12269_13_gram27_run0 0 0 2 3 (75629228679129) false = box12269_13_gram27_left := by decide +kernel

private def box12269_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram27_run0 0 0 2 3 (75629228679129) true).map Grid.toRows)
private def box12269_13_gram27_right : Option (Grid 12) := box12269_13_gram27_rightRows.map Grid.ofRows
private theorem box12269_13_gram27_right_eq : splitChild? row12269Orientation.signs box12269_13_gram27_run0 0 0 2 3 (75629228679129) true = box12269_13_gram27_right := by decide +kernel

private def box12269_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram27_left.bind (run row12269Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12269_13_gram28_run0 : Option (Grid 12) := box12269_13_gram28_run0Rows.map Grid.ofRows
private theorem box12269_13_gram28_run0_eq : (box12269_13_gram27_left.bind (run row12269Orientation.signs 3 0x865286326532)) = box12269_13_gram28_run0 := by decide +kernel

private theorem box12269_13_gram28_run : box12269_13_gram27_left.bind (run row12269Orientation.signs 3 0x865286326532) = box12269_13_gram28_run0 :=
  box12269_13_gram28_run0_eq

def box12269_13_gram28 : Tree 12 := .close 3 0x865286326532
private theorem box12269_13_gram28_checked : box12269_13_gram28.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram27_left = true :=
  Tree.checkToFrom_close_eq box12269_13_gram28_run (by decide +kernel)

private def box12269_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram27_right.bind (run row12269Orientation.signs 10 0xa276a671726370638652b152b052613260322130))).map Grid.toRows)
private def box12269_13_gram29_run0 : Option (Grid 12) := box12269_13_gram29_run0Rows.map Grid.ofRows
private theorem box12269_13_gram29_run0_eq : (box12269_13_gram27_right.bind (run row12269Orientation.signs 10 0xa276a671726370638652b152b052613260322130)) = box12269_13_gram29_run0 := by decide +kernel

private theorem box12269_13_gram29_run : box12269_13_gram27_right.bind (run row12269Orientation.signs 10 0xa276a671726370638652b152b052613260322130) = box12269_13_gram29_run0 :=
  box12269_13_gram29_run0_eq

private def box12269_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram29_run0 0 0 2 8 (-75629228445363) false).map Grid.toRows)
private def box12269_13_gram29_left : Option (Grid 12) := box12269_13_gram29_leftRows.map Grid.ofRows
private theorem box12269_13_gram29_left_eq : splitChild? row12269Orientation.signs box12269_13_gram29_run0 0 0 2 8 (-75629228445363) false = box12269_13_gram29_left := by decide +kernel

private def box12269_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram29_run0 0 0 2 8 (-75629228445363) true).map Grid.toRows)
private def box12269_13_gram29_right : Option (Grid 12) := box12269_13_gram29_rightRows.map Grid.ofRows
private theorem box12269_13_gram29_right_eq : splitChild? row12269Orientation.signs box12269_13_gram29_run0 0 0 2 8 (-75629228445363) true = box12269_13_gram29_right := by decide +kernel

private def box12269_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram29_left.bind (run row12269Orientation.signs 25 0x63baa3b7b6a7a6b3b762b632a321a6b0b6a77296b3869286a076a0b2b682b382b0828632b7218621b685b285b18281328032))).map Grid.toRows)
private def box12269_13_gram30_run0 : Option (Grid 12) := box12269_13_gram30_run0Rows.map Grid.ofRows
private theorem box12269_13_gram30_run0_eq : (box12269_13_gram29_left.bind (run row12269Orientation.signs 25 0x63baa3b7b6a7a6b3b762b632a321a6b0b6a77296b3869286a076a0b2b682b382b0828632b7218621b685b285b18281328032)) = box12269_13_gram30_run0 := by decide +kernel

private theorem box12269_13_gram30_run : box12269_13_gram29_left.bind (run row12269Orientation.signs 25 0x63baa3b7b6a7a6b3b762b632a321a6b0b6a77296b3869286a076a0b2b682b382b0828632b7218621b685b285b18281328032) = box12269_13_gram30_run0 :=
  box12269_13_gram30_run0_eq

def box12269_13_gram30 : Tree 12 := .close 25 0x63baa3b7b6a7a6b3b762b632a321a6b0b6a77296b3869286a076a0b2b682b382b0828632b7218621b685b285b18281328032
private theorem box12269_13_gram30_checked : box12269_13_gram30.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box12269_13_gram30_run (by decide +kernel)

private def box12269_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram29_right.bind (run row12269Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12269_13_gram31_run0 : Option (Grid 12) := box12269_13_gram31_run0Rows.map Grid.ofRows
private theorem box12269_13_gram31_run0_eq : (box12269_13_gram29_right.bind (run row12269Orientation.signs 1 0x8632)) = box12269_13_gram31_run0 := by decide +kernel

private theorem box12269_13_gram31_run : box12269_13_gram29_right.bind (run row12269Orientation.signs 1 0x8632) = box12269_13_gram31_run0 :=
  box12269_13_gram31_run0_eq

def box12269_13_gram31 : Tree 12 := .close 1 0x8632
private theorem box12269_13_gram31_checked : box12269_13_gram31.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box12269_13_gram31_run (by decide +kernel)

def box12269_13_gram29 : Tree 12 := .split 10 0xa276a671726370638652b152b052613260322130 2 8 (-75629228445363) box12269_13_gram30 box12269_13_gram31
private theorem box12269_13_gram29_checked : box12269_13_gram29.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram27_right = true :=
  Tree.checkToFrom_split_eq box12269_13_gram29_run box12269_13_gram29_left_eq box12269_13_gram29_right_eq box12269_13_gram30_checked box12269_13_gram31_checked

def box12269_13_gram27 : Tree 12 := .split 5 0x50635162653261326032 2 3 (75629228679129) box12269_13_gram28 box12269_13_gram29
private theorem box12269_13_gram27_checked : box12269_13_gram27.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram26_left = true :=
  Tree.checkToFrom_split_eq box12269_13_gram27_run box12269_13_gram27_left_eq box12269_13_gram27_right_eq box12269_13_gram28_checked box12269_13_gram29_checked

private def box12269_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram26_right.bind (run row12269Orientation.signs 8 0xa6716130726360825162865265326032))).map Grid.toRows)
private def box12269_13_gram32_run0 : Option (Grid 12) := box12269_13_gram32_run0Rows.map Grid.ofRows
private theorem box12269_13_gram32_run0_eq : (box12269_13_gram26_right.bind (run row12269Orientation.signs 8 0xa6716130726360825162865265326032)) = box12269_13_gram32_run0 := by decide +kernel

private theorem box12269_13_gram32_run : box12269_13_gram26_right.bind (run row12269Orientation.signs 8 0xa6716130726360825162865265326032) = box12269_13_gram32_run0 :=
  box12269_13_gram32_run0_eq

private def box12269_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram32_run0 0 0 2 3 (75629228679129) false).map Grid.toRows)
private def box12269_13_gram32_left : Option (Grid 12) := box12269_13_gram32_leftRows.map Grid.ofRows
private theorem box12269_13_gram32_left_eq : splitChild? row12269Orientation.signs box12269_13_gram32_run0 0 0 2 3 (75629228679129) false = box12269_13_gram32_left := by decide +kernel

private def box12269_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram32_run0 0 0 2 3 (75629228679129) true).map Grid.toRows)
private def box12269_13_gram32_right : Option (Grid 12) := box12269_13_gram32_rightRows.map Grid.ofRows
private theorem box12269_13_gram32_right_eq : splitChild? row12269Orientation.signs box12269_13_gram32_run0 0 0 2 3 (75629228679129) true = box12269_13_gram32_right := by decide +kernel

private def box12269_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram32_left.bind (run row12269Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12269_13_gram33_run0 : Option (Grid 12) := box12269_13_gram33_run0Rows.map Grid.ofRows
private theorem box12269_13_gram33_run0_eq : (box12269_13_gram32_left.bind (run row12269Orientation.signs 3 0x865286326532)) = box12269_13_gram33_run0 := by decide +kernel

private theorem box12269_13_gram33_run : box12269_13_gram32_left.bind (run row12269Orientation.signs 3 0x865286326532) = box12269_13_gram33_run0 :=
  box12269_13_gram33_run0_eq

def box12269_13_gram33 : Tree 12 := .close 3 0x865286326532
private theorem box12269_13_gram33_checked : box12269_13_gram33.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box12269_13_gram33_run (by decide +kernel)

private def box12269_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram32_right.bind (run row12269Orientation.signs 32 0x946264b192b142b1b4a1b46192b6b68591a4a1946183a1b291b261b2b18286526532b132813292b1a2712130421042ba64b932b8b6a7a276a1b2b362a671a271b721b6a7a194a1b291b2b132a671a271b721a276a194a1b291b2b362b132a671a271b6a7a276a1b2b362b132a671a271b721b6a7a276a1b2b362b132a671a271b721b6a7a276a1b2b362b162a671a271b6a7a276a1b2a671a271b721a276a1b2b1827132a671a2719286a276b685726381638652b15265327132613251322130))).map Grid.toRows)
private def box12269_13_gram34_run0 : Option (Grid 12) := box12269_13_gram34_run0Rows.map Grid.ofRows
private theorem box12269_13_gram34_run0_eq : (box12269_13_gram32_right.bind (run row12269Orientation.signs 32 0x946264b192b142b1b4a1b46192b6b68591a4a1946183a1b291b261b2b18286526532b132813292b1a2712130421042ba64b932b8b6a7a276a1b2b362a671a271b721b6a7a194a1b291b2b132a671a271b721a276a194a1b291b2b362b132a671a271b6a7a276a1b2b362b132a671a271b721b6a7a276a1b2b362b132a671a271b721b6a7a276a1b2b362b162a671a271b6a7a276a1b2a671a271b721a276a1b2b1827132a671a2719286a276b685726381638652b15265327132613251322130)) = box12269_13_gram34_run0 := by decide +kernel

private def box12269_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram34_run0.bind (run row12269Orientation.signs 32 0x946264b192b142b1b4a1b46192b6b68591a4a1946183a1b291b261b2b18286526532b132813292b1a2712130421042ba64b932b8b6a7a276a1b2b362a671a271b721b6a7a194a1b291b2b132a671a271b721a276a194a1b291b2b362b132a671a271b6a7a276a1b2b362b132a671a271b721b6a7a276a1b2b362b132a671a271))).map Grid.toRows)
private def box12269_13_gram34_run32 : Option (Grid 12) := box12269_13_gram34_run32Rows.map Grid.ofRows
private theorem box12269_13_gram34_run32_eq : (box12269_13_gram34_run0.bind (run row12269Orientation.signs 32 0x946264b192b142b1b4a1b46192b6b68591a4a1946183a1b291b261b2b18286526532b132813292b1a2712130421042ba64b932b8b6a7a276a1b2b362a671a271b721b6a7a194a1b291b2b132a671a271b721a276a194a1b291b2b362b132a671a271b6a7a276a1b2b362b132a671a271b721b6a7a276a1b2b362b132a671a271)) = box12269_13_gram34_run32 := by decide +kernel

private def box12269_13_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram34_run32.bind (run row12269Orientation.signs 32 0x946264b192b142b1b4a1b46192b6b68591a4a1946183a1b291b261b2b18286526532b132813292b1a2712130421042ba64b932b8b6a7a276a1b2b362a671a271))).map Grid.toRows)
private def box12269_13_gram34_run64 : Option (Grid 12) := box12269_13_gram34_run64Rows.map Grid.ofRows
private theorem box12269_13_gram34_run64_eq : (box12269_13_gram34_run32.bind (run row12269Orientation.signs 32 0x946264b192b142b1b4a1b46192b6b68591a4a1946183a1b291b261b2b18286526532b132813292b1a2712130421042ba64b932b8b6a7a276a1b2b362a671a271)) = box12269_13_gram34_run64 := by decide +kernel

private theorem box12269_13_gram34_run : box12269_13_gram32_right.bind (run row12269Orientation.signs 96 0x946264b192b142b1b4a1b46192b6b68591a4a1946183a1b291b261b2b18286526532b132813292b1a2712130421042ba64b932b8b6a7a276a1b2b362a671a271b721b6a7a194a1b291b2b132a671a271b721a276a194a1b291b2b362b132a671a271b6a7a276a1b2b362b132a671a271b721b6a7a276a1b2b362b132a671a271b721b6a7a276a1b2b362b162a671a271b6a7a276a1b2a671a271b721a276a1b2b1827132a671a2719286a276b685726381638652b15265327132613251322130) = box12269_13_gram34_run64 :=
  run_from_eq row12269Orientation.signs 32 64 0x946264b192b142b1b4a1b46192b6b68591a4a1946183a1b291b261b2b18286526532b132813292b1a2712130421042ba64b932b8b6a7a276a1b2b362a671a271b721b6a7a194a1b291b2b132a671a271b721a276a194a1b291b2b362b132a671a271b6a7a276a1b2b362b132a671a271b721b6a7a276a1b2b362b132a671a271b721b6a7a276a1b2b362b162a671a271b6a7a276a1b2a671a271b721a276a1b2b1827132a671a2719286a276b685726381638652b15265327132613251322130 box12269_13_gram34_run0_eq (run_from_eq row12269Orientation.signs 32 32 0x946264b192b142b1b4a1b46192b6b68591a4a1946183a1b291b261b2b18286526532b132813292b1a2712130421042ba64b932b8b6a7a276a1b2b362a671a271b721b6a7a194a1b291b2b132a671a271b721a276a194a1b291b2b362b132a671a271b6a7a276a1b2b362b132a671a271b721b6a7a276a1b2b362b132a671a271 box12269_13_gram34_run32_eq (box12269_13_gram34_run64_eq))

def box12269_13_gram34 : Tree 12 := .close 96 0x946264b192b142b1b4a1b46192b6b68591a4a1946183a1b291b261b2b18286526532b132813292b1a2712130421042ba64b932b8b6a7a276a1b2b362a671a271b721b6a7a194a1b291b2b132a671a271b721a276a194a1b291b2b362b132a671a271b6a7a276a1b2b362b132a671a271b721b6a7a276a1b2b362b132a671a271b721b6a7a276a1b2b362b162a671a271b6a7a276a1b2a671a271b721a276a1b2b1827132a671a2719286a276b685726381638652b15265327132613251322130
private theorem box12269_13_gram34_checked : box12269_13_gram34.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box12269_13_gram34_run (by decide +kernel)

def box12269_13_gram32 : Tree 12 := .split 8 0xa6716130726360825162865265326032 2 3 (75629228679129) box12269_13_gram33 box12269_13_gram34
private theorem box12269_13_gram32_checked : box12269_13_gram32.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram26_right = true :=
  Tree.checkToFrom_split_eq box12269_13_gram32_run box12269_13_gram32_left_eq box12269_13_gram32_right_eq box12269_13_gram33_checked box12269_13_gram34_checked

def box12269_13_gram26 : Tree 12 := .split 1 0xb285 3 6 (50342003818983) box12269_13_gram27 box12269_13_gram32
private theorem box12269_13_gram26_checked : box12269_13_gram26.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram25_left = true :=
  Tree.checkToFrom_split_eq box12269_13_gram26_run box12269_13_gram26_left_eq box12269_13_gram26_right_eq box12269_13_gram27_checked box12269_13_gram32_checked

private def box12269_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram25_right.bind (run row12269Orientation.signs 5 0x86318621618386328132))).map Grid.toRows)
private def box12269_13_gram35_run0 : Option (Grid 12) := box12269_13_gram35_run0Rows.map Grid.ofRows
private theorem box12269_13_gram35_run0_eq : (box12269_13_gram25_right.bind (run row12269Orientation.signs 5 0x86318621618386328132)) = box12269_13_gram35_run0 := by decide +kernel

private theorem box12269_13_gram35_run : box12269_13_gram25_right.bind (run row12269Orientation.signs 5 0x86318621618386328132) = box12269_13_gram35_run0 :=
  box12269_13_gram35_run0_eq

def box12269_13_gram35 : Tree 12 := .close 5 0x86318621618386328132
private theorem box12269_13_gram35_checked : box12269_13_gram35.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box12269_13_gram35_run (by decide +kernel)

def box12269_13_gram25 : Tree 12 := .split 2 0x61322130 2 8 (-59646916331018) box12269_13_gram26 box12269_13_gram35
private theorem box12269_13_gram25_checked : box12269_13_gram25.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram23_right = true :=
  Tree.checkToFrom_split_eq box12269_13_gram25_run box12269_13_gram25_left_eq box12269_13_gram25_right_eq box12269_13_gram26_checked box12269_13_gram35_checked

def box12269_13_gram23 : Tree 12 := .split 1 0x6173 2 3 (59646916486862) box12269_13_gram24 box12269_13_gram25
private theorem box12269_13_gram23_checked : box12269_13_gram23.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram22_left = true :=
  Tree.checkToFrom_split_eq box12269_13_gram23_run box12269_13_gram23_left_eq box12269_13_gram23_right_eq box12269_13_gram24_checked box12269_13_gram25_checked

private def box12269_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram22_right.bind (run row12269Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12269_13_gram36_run0 : Option (Grid 12) := box12269_13_gram36_run0Rows.map Grid.ofRows
private theorem box12269_13_gram36_run0_eq : (box12269_13_gram22_right.bind (run row12269Orientation.signs 1 0x6130)) = box12269_13_gram36_run0 := by decide +kernel

private theorem box12269_13_gram36_run : box12269_13_gram22_right.bind (run row12269Orientation.signs 1 0x6130) = box12269_13_gram36_run0 :=
  box12269_13_gram36_run0_eq

private def box12269_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram36_run0 0 0 2 3 (59646916486862) false).map Grid.toRows)
private def box12269_13_gram36_left : Option (Grid 12) := box12269_13_gram36_leftRows.map Grid.ofRows
private theorem box12269_13_gram36_left_eq : splitChild? row12269Orientation.signs box12269_13_gram36_run0 0 0 2 3 (59646916486862) false = box12269_13_gram36_left := by decide +kernel

private def box12269_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram36_run0 0 0 2 3 (59646916486862) true).map Grid.toRows)
private def box12269_13_gram36_right : Option (Grid 12) := box12269_13_gram36_rightRows.map Grid.ofRows
private theorem box12269_13_gram36_right_eq : splitChild? row12269Orientation.signs box12269_13_gram36_run0 0 0 2 3 (59646916486862) true = box12269_13_gram36_right := by decide +kernel

private def box12269_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram36_left.bind (run row12269Orientation.signs 3 0x726360322130))).map Grid.toRows)
private def box12269_13_gram37_run0 : Option (Grid 12) := box12269_13_gram37_run0Rows.map Grid.ofRows
private theorem box12269_13_gram37_run0_eq : (box12269_13_gram36_left.bind (run row12269Orientation.signs 3 0x726360322130)) = box12269_13_gram37_run0 := by decide +kernel

private theorem box12269_13_gram37_run : box12269_13_gram36_left.bind (run row12269Orientation.signs 3 0x726360322130) = box12269_13_gram37_run0 :=
  box12269_13_gram37_run0_eq

private def box12269_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram37_run0 0 0 2 8 (-59646916331018) false).map Grid.toRows)
private def box12269_13_gram37_left : Option (Grid 12) := box12269_13_gram37_leftRows.map Grid.ofRows
private theorem box12269_13_gram37_left_eq : splitChild? row12269Orientation.signs box12269_13_gram37_run0 0 0 2 8 (-59646916331018) false = box12269_13_gram37_left := by decide +kernel

private def box12269_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram37_run0 0 0 2 8 (-59646916331018) true).map Grid.toRows)
private def box12269_13_gram37_right : Option (Grid 12) := box12269_13_gram37_rightRows.map Grid.ofRows
private theorem box12269_13_gram37_right_eq : splitChild? row12269Orientation.signs box12269_13_gram37_run0 0 0 2 8 (-59646916331018) true = box12269_13_gram37_right := by decide +kernel

private def box12269_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram37_left.bind (run row12269Orientation.signs 7 0x32b6b683b382b652b28565828632))).map Grid.toRows)
private def box12269_13_gram38_run0 : Option (Grid 12) := box12269_13_gram38_run0Rows.map Grid.ofRows
private theorem box12269_13_gram38_run0_eq : (box12269_13_gram37_left.bind (run row12269Orientation.signs 7 0x32b6b683b382b652b28565828632)) = box12269_13_gram38_run0 := by decide +kernel

private theorem box12269_13_gram38_run : box12269_13_gram37_left.bind (run row12269Orientation.signs 7 0x32b6b683b382b652b28565828632) = box12269_13_gram38_run0 :=
  box12269_13_gram38_run0_eq

def box12269_13_gram38 : Tree 12 := .close 7 0x32b6b683b382b652b28565828632
private theorem box12269_13_gram38_checked : box12269_13_gram38.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram37_left = true :=
  Tree.checkToFrom_close_eq box12269_13_gram38_run (by decide +kernel)

private def box12269_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram37_right.bind (run row12269Orientation.signs 5 0x31202183817287628620))).map Grid.toRows)
private def box12269_13_gram39_run0 : Option (Grid 12) := box12269_13_gram39_run0Rows.map Grid.ofRows
private theorem box12269_13_gram39_run0_eq : (box12269_13_gram37_right.bind (run row12269Orientation.signs 5 0x31202183817287628620)) = box12269_13_gram39_run0 := by decide +kernel

private theorem box12269_13_gram39_run : box12269_13_gram37_right.bind (run row12269Orientation.signs 5 0x31202183817287628620) = box12269_13_gram39_run0 :=
  box12269_13_gram39_run0_eq

def box12269_13_gram39 : Tree 12 := .close 5 0x31202183817287628620
private theorem box12269_13_gram39_checked : box12269_13_gram39.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram37_right = true :=
  Tree.checkToFrom_close_eq box12269_13_gram39_run (by decide +kernel)

def box12269_13_gram37 : Tree 12 := .split 3 0x726360322130 2 8 (-59646916331018) box12269_13_gram38 box12269_13_gram39
private theorem box12269_13_gram37_checked : box12269_13_gram37.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram36_left = true :=
  Tree.checkToFrom_split_eq box12269_13_gram37_run box12269_13_gram37_left_eq box12269_13_gram37_right_eq box12269_13_gram38_checked box12269_13_gram39_checked

private def box12269_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram36_right.bind (run row12269Orientation.signs 2 0x61322130))).map Grid.toRows)
private def box12269_13_gram40_run0 : Option (Grid 12) := box12269_13_gram40_run0Rows.map Grid.ofRows
private theorem box12269_13_gram40_run0_eq : (box12269_13_gram36_right.bind (run row12269Orientation.signs 2 0x61322130)) = box12269_13_gram40_run0 := by decide +kernel

private theorem box12269_13_gram40_run : box12269_13_gram36_right.bind (run row12269Orientation.signs 2 0x61322130) = box12269_13_gram40_run0 :=
  box12269_13_gram40_run0_eq

private def box12269_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram40_run0 0 0 2 8 (-59646916331018) false).map Grid.toRows)
private def box12269_13_gram40_left : Option (Grid 12) := box12269_13_gram40_leftRows.map Grid.ofRows
private theorem box12269_13_gram40_left_eq : splitChild? row12269Orientation.signs box12269_13_gram40_run0 0 0 2 8 (-59646916331018) false = box12269_13_gram40_left := by decide +kernel

private def box12269_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram40_run0 0 0 2 8 (-59646916331018) true).map Grid.toRows)
private def box12269_13_gram40_right : Option (Grid 12) := box12269_13_gram40_rightRows.map Grid.ofRows
private theorem box12269_13_gram40_right_eq : splitChild? row12269Orientation.signs box12269_13_gram40_run0 0 0 2 8 (-59646916331018) true = box12269_13_gram40_right := by decide +kernel

private def box12269_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram40_left.bind (run row12269Orientation.signs 1 0xb285))).map Grid.toRows)
private def box12269_13_gram41_run0 : Option (Grid 12) := box12269_13_gram41_run0Rows.map Grid.ofRows
private theorem box12269_13_gram41_run0_eq : (box12269_13_gram40_left.bind (run row12269Orientation.signs 1 0xb285)) = box12269_13_gram41_run0 := by decide +kernel

private theorem box12269_13_gram41_run : box12269_13_gram40_left.bind (run row12269Orientation.signs 1 0xb285) = box12269_13_gram41_run0 :=
  box12269_13_gram41_run0_eq

private def box12269_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram41_run0 0 0 3 6 (95661427252294) false).map Grid.toRows)
private def box12269_13_gram41_left : Option (Grid 12) := box12269_13_gram41_leftRows.map Grid.ofRows
private theorem box12269_13_gram41_left_eq : splitChild? row12269Orientation.signs box12269_13_gram41_run0 0 0 3 6 (95661427252294) false = box12269_13_gram41_left := by decide +kernel

private def box12269_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram41_run0 0 0 3 6 (95661427252294) true).map Grid.toRows)
private def box12269_13_gram41_right : Option (Grid 12) := box12269_13_gram41_rightRows.map Grid.ofRows
private theorem box12269_13_gram41_right_eq : splitChild? row12269Orientation.signs box12269_13_gram41_run0 0 0 3 6 (95661427252294) true = box12269_13_gram41_right := by decide +kernel

private theorem box12269_13_gram42_run : box12269_13_gram41_left.bind (run row12269Orientation.signs 0 0x0) = box12269_13_gram41_left :=
  run_from_zero row12269Orientation.signs 0 box12269_13_gram41_left

private def box12269_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram41_left 0 0 2 3 (75629228679129) false).map Grid.toRows)
private def box12269_13_gram42_left : Option (Grid 12) := box12269_13_gram42_leftRows.map Grid.ofRows
private theorem box12269_13_gram42_left_eq : splitChild? row12269Orientation.signs box12269_13_gram41_left 0 0 2 3 (75629228679129) false = box12269_13_gram42_left := by decide +kernel

private def box12269_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_13_gram41_left 0 0 2 3 (75629228679129) true).map Grid.toRows)
private def box12269_13_gram42_right : Option (Grid 12) := box12269_13_gram42_rightRows.map Grid.ofRows
private theorem box12269_13_gram42_right_eq : splitChild? row12269Orientation.signs box12269_13_gram41_left 0 0 2 3 (75629228679129) true = box12269_13_gram42_right := by decide +kernel

private def box12269_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram42_left.bind (run row12269Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12269_13_gram43_run0 : Option (Grid 12) := box12269_13_gram43_run0Rows.map Grid.ofRows
private theorem box12269_13_gram43_run0_eq : (box12269_13_gram42_left.bind (run row12269Orientation.signs 3 0x865286326532)) = box12269_13_gram43_run0 := by decide +kernel

private theorem box12269_13_gram43_run : box12269_13_gram42_left.bind (run row12269Orientation.signs 3 0x865286326532) = box12269_13_gram43_run0 :=
  box12269_13_gram43_run0_eq

def box12269_13_gram43 : Tree 12 := .close 3 0x865286326532
private theorem box12269_13_gram43_checked : box12269_13_gram43.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram42_left = true :=
  Tree.checkToFrom_close_eq box12269_13_gram43_run (by decide +kernel)

private def box12269_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram42_right.bind (run row12269Orientation.signs 11 0x81628652653281328231218381636582863261322130))).map Grid.toRows)
private def box12269_13_gram44_run0 : Option (Grid 12) := box12269_13_gram44_run0Rows.map Grid.ofRows
private theorem box12269_13_gram44_run0_eq : (box12269_13_gram42_right.bind (run row12269Orientation.signs 11 0x81628652653281328231218381636582863261322130)) = box12269_13_gram44_run0 := by decide +kernel

private theorem box12269_13_gram44_run : box12269_13_gram42_right.bind (run row12269Orientation.signs 11 0x81628652653281328231218381636582863261322130) = box12269_13_gram44_run0 :=
  box12269_13_gram44_run0_eq

def box12269_13_gram44 : Tree 12 := .close 11 0x81628652653281328231218381636582863261322130
private theorem box12269_13_gram44_checked : box12269_13_gram44.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram42_right = true :=
  Tree.checkToFrom_close_eq box12269_13_gram44_run (by decide +kernel)

def box12269_13_gram42 : Tree 12 := .split 0 0x0 2 3 (75629228679129) box12269_13_gram43 box12269_13_gram44
private theorem box12269_13_gram42_checked : box12269_13_gram42.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram41_left = true :=
  Tree.checkToFrom_split_eq box12269_13_gram42_run box12269_13_gram42_left_eq box12269_13_gram42_right_eq box12269_13_gram43_checked box12269_13_gram44_checked

private def box12269_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram41_right.bind (run row12269Orientation.signs 18 0x80328231328082308130213032b8b386b685806286526532658286738721726381636032))).map Grid.toRows)
private def box12269_13_gram45_run0 : Option (Grid 12) := box12269_13_gram45_run0Rows.map Grid.ofRows
private theorem box12269_13_gram45_run0_eq : (box12269_13_gram41_right.bind (run row12269Orientation.signs 18 0x80328231328082308130213032b8b386b685806286526532658286738721726381636032)) = box12269_13_gram45_run0 := by decide +kernel

private theorem box12269_13_gram45_run : box12269_13_gram41_right.bind (run row12269Orientation.signs 18 0x80328231328082308130213032b8b386b685806286526532658286738721726381636032) = box12269_13_gram45_run0 :=
  box12269_13_gram45_run0_eq

def box12269_13_gram45 : Tree 12 := .close 18 0x80328231328082308130213032b8b386b685806286526532658286738721726381636032
private theorem box12269_13_gram45_checked : box12269_13_gram45.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram41_right = true :=
  Tree.checkToFrom_close_eq box12269_13_gram45_run (by decide +kernel)

def box12269_13_gram41 : Tree 12 := .split 1 0xb285 3 6 (95661427252294) box12269_13_gram42 box12269_13_gram45
private theorem box12269_13_gram41_checked : box12269_13_gram41.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram40_left = true :=
  Tree.checkToFrom_split_eq box12269_13_gram41_run box12269_13_gram41_left_eq box12269_13_gram41_right_eq box12269_13_gram42_checked box12269_13_gram45_checked

private def box12269_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_13_gram40_right.bind (run row12269Orientation.signs 4 0x8163618286328132))).map Grid.toRows)
private def box12269_13_gram46_run0 : Option (Grid 12) := box12269_13_gram46_run0Rows.map Grid.ofRows
private theorem box12269_13_gram46_run0_eq : (box12269_13_gram40_right.bind (run row12269Orientation.signs 4 0x8163618286328132)) = box12269_13_gram46_run0 := by decide +kernel

private theorem box12269_13_gram46_run : box12269_13_gram40_right.bind (run row12269Orientation.signs 4 0x8163618286328132) = box12269_13_gram46_run0 :=
  box12269_13_gram46_run0_eq

def box12269_13_gram46 : Tree 12 := .close 4 0x8163618286328132
private theorem box12269_13_gram46_checked : box12269_13_gram46.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram40_right = true :=
  Tree.checkToFrom_close_eq box12269_13_gram46_run (by decide +kernel)

def box12269_13_gram40 : Tree 12 := .split 2 0x61322130 2 8 (-59646916331018) box12269_13_gram41 box12269_13_gram46
private theorem box12269_13_gram40_checked : box12269_13_gram40.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram36_right = true :=
  Tree.checkToFrom_split_eq box12269_13_gram40_run box12269_13_gram40_left_eq box12269_13_gram40_right_eq box12269_13_gram41_checked box12269_13_gram46_checked

def box12269_13_gram36 : Tree 12 := .split 1 0x6130 2 3 (59646916486862) box12269_13_gram37 box12269_13_gram40
private theorem box12269_13_gram36_checked : box12269_13_gram36.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box12269_13_gram36_run box12269_13_gram36_left_eq box12269_13_gram36_right_eq box12269_13_gram37_checked box12269_13_gram40_checked

def box12269_13_gram22 : Tree 12 := .split 0 0x0 3 6 (73001715535639) box12269_13_gram23 box12269_13_gram36
private theorem box12269_13_gram22_checked : box12269_13_gram22.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box12269_13_gram22_run box12269_13_gram22_left_eq box12269_13_gram22_right_eq box12269_13_gram23_checked box12269_13_gram36_checked

def box12269_13_gram2 : Tree 12 := .split 0 0x0 2 8 (-91611540559708) box12269_13_gram3 box12269_13_gram22
theorem box12269_13_gram2_checked : box12269_13_gram2.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box12269_13_gram2_run box12269_13_gram2_left_eq box12269_13_gram2_right_eq box12269_13_gram3_checked box12269_13_gram22_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
