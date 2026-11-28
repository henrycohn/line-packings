module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.Bounds

/-! # Gram checks for row 12112 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_11_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram125_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132))).map Grid.toRows)
private def box12112_11_gram143_run0 : Option (Grid 12) := box12112_11_gram143_run0Rows.map Grid.ofRows
private theorem box12112_11_gram143_run0_eq : (box12112_11_gram125_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132)) = box12112_11_gram143_run0 := by decide +kernel

private theorem box12112_11_gram143_run : box12112_11_gram125_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132) = box12112_11_gram143_run0 :=
  box12112_11_gram143_run0_eq

private def box12112_11_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram143_run0 0 0 2 8 (-182694384847536) false).map Grid.toRows)
private def box12112_11_gram143_left : Option (Grid 12) := box12112_11_gram143_leftRows.map Grid.ofRows
private theorem box12112_11_gram143_left_eq : splitChild? row12112Orientation.signs box12112_11_gram143_run0 0 0 2 8 (-182694384847536) false = box12112_11_gram143_left := by decide +kernel

private def box12112_11_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram143_run0 0 0 2 8 (-182694384847536) true).map Grid.toRows)
private def box12112_11_gram143_right : Option (Grid 12) := box12112_11_gram143_rightRows.map Grid.ofRows
private theorem box12112_11_gram143_right_eq : splitChild? row12112Orientation.signs box12112_11_gram143_run0 0 0 2 8 (-182694384847536) true = box12112_11_gram143_right := by decide +kernel

private def box12112_11_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram143_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_11_gram144_run0 : Option (Grid 12) := box12112_11_gram144_run0Rows.map Grid.ofRows
private theorem box12112_11_gram144_run0_eq : (box12112_11_gram143_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_11_gram144_run0 := by decide +kernel

private theorem box12112_11_gram144_run : box12112_11_gram143_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_11_gram144_run0 :=
  box12112_11_gram144_run0_eq

def box12112_11_gram144 : Tree 12 := .close 1 0x8120
private theorem box12112_11_gram144_checked : box12112_11_gram144.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram143_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram144_run (by decide +kernel)

private def box12112_11_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram143_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_11_gram145_run0 : Option (Grid 12) := box12112_11_gram145_run0Rows.map Grid.ofRows
private theorem box12112_11_gram145_run0_eq : (box12112_11_gram143_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_11_gram145_run0 := by decide +kernel

private theorem box12112_11_gram145_run : box12112_11_gram143_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_11_gram145_run0 :=
  box12112_11_gram145_run0_eq

private def box12112_11_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram145_run0 0 0 2 3 (33659454462044) false).map Grid.toRows)
private def box12112_11_gram145_left : Option (Grid 12) := box12112_11_gram145_leftRows.map Grid.ofRows
private theorem box12112_11_gram145_left_eq : splitChild? row12112Orientation.signs box12112_11_gram145_run0 0 0 2 3 (33659454462044) false = box12112_11_gram145_left := by decide +kernel

private def box12112_11_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram145_run0 0 0 2 3 (33659454462044) true).map Grid.toRows)
private def box12112_11_gram145_right : Option (Grid 12) := box12112_11_gram145_rightRows.map Grid.ofRows
private theorem box12112_11_gram145_right_eq : splitChild? row12112Orientation.signs box12112_11_gram145_run0 0 0 2 3 (33659454462044) true = box12112_11_gram145_right := by decide +kernel

private def box12112_11_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram145_left.bind (run row12112Orientation.signs 7 0x7532728575324210728351322130))).map Grid.toRows)
private def box12112_11_gram146_run0 : Option (Grid 12) := box12112_11_gram146_run0Rows.map Grid.ofRows
private theorem box12112_11_gram146_run0_eq : (box12112_11_gram145_left.bind (run row12112Orientation.signs 7 0x7532728575324210728351322130)) = box12112_11_gram146_run0 := by decide +kernel

private theorem box12112_11_gram146_run : box12112_11_gram145_left.bind (run row12112Orientation.signs 7 0x7532728575324210728351322130) = box12112_11_gram146_run0 :=
  box12112_11_gram146_run0_eq

private def box12112_11_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram146_run0 0 0 3 6 (1871769474066) false).map Grid.toRows)
private def box12112_11_gram146_left : Option (Grid 12) := box12112_11_gram146_leftRows.map Grid.ofRows
private theorem box12112_11_gram146_left_eq : splitChild? row12112Orientation.signs box12112_11_gram146_run0 0 0 3 6 (1871769474066) false = box12112_11_gram146_left := by decide +kernel

private def box12112_11_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram146_run0 0 0 3 6 (1871769474066) true).map Grid.toRows)
private def box12112_11_gram146_right : Option (Grid 12) := box12112_11_gram146_rightRows.map Grid.ofRows
private theorem box12112_11_gram146_right_eq : splitChild? row12112Orientation.signs box12112_11_gram146_run0 0 0 3 6 (1871769474066) true = box12112_11_gram146_right := by decide +kernel

private def box12112_11_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram146_left.bind (run row12112Orientation.signs 13 0xb263b387b863b387b863b387b863516350628632653261326032))).map Grid.toRows)
private def box12112_11_gram147_run0 : Option (Grid 12) := box12112_11_gram147_run0Rows.map Grid.ofRows
private theorem box12112_11_gram147_run0_eq : (box12112_11_gram146_left.bind (run row12112Orientation.signs 13 0xb263b387b863b387b863b387b863516350628632653261326032)) = box12112_11_gram147_run0 := by decide +kernel

private theorem box12112_11_gram147_run : box12112_11_gram146_left.bind (run row12112Orientation.signs 13 0xb263b387b863b387b863b387b863516350628632653261326032) = box12112_11_gram147_run0 :=
  box12112_11_gram147_run0_eq

private def box12112_11_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram147_run0 0 0 2 8 (-171039327981249) false).map Grid.toRows)
private def box12112_11_gram147_left : Option (Grid 12) := box12112_11_gram147_leftRows.map Grid.ofRows
private theorem box12112_11_gram147_left_eq : splitChild? row12112Orientation.signs box12112_11_gram147_run0 0 0 2 8 (-171039327981249) false = box12112_11_gram147_left := by decide +kernel

private def box12112_11_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram147_run0 0 0 2 8 (-171039327981249) true).map Grid.toRows)
private def box12112_11_gram147_right : Option (Grid 12) := box12112_11_gram147_rightRows.map Grid.ofRows
private theorem box12112_11_gram147_right_eq : splitChild? row12112Orientation.signs box12112_11_gram147_run0 0 0 2 8 (-171039327981249) true = box12112_11_gram147_right := by decide +kernel

private def box12112_11_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram147_left.bind (run row12112Orientation.signs 32 0xba32a2b1a251a321a150215051baa0b8a2b7a3b6a8b5a285b1a4a1949183b563b263b063a653b372b832a632b432b1324251a051a721a150a310431054baa0b8a3b7a2b7a8b5a2859365b563b263b0639582b372b832b43292714251a0514051a721a150431054baa0b8a0b7a8b5a285a1949183b863b563b263b063b082b372a0514051a72154baa8b5a2859365a1949183b863b563b2639582b3729271a8b59365b863b563b263b1639582b372b2637082b372917271327032927172857563b2635163917265327132b38792867285768375837283b863816386535382508286328032))).map Grid.toRows)
private def box12112_11_gram148_run0 : Option (Grid 12) := box12112_11_gram148_run0Rows.map Grid.ofRows
private theorem box12112_11_gram148_run0_eq : (box12112_11_gram147_left.bind (run row12112Orientation.signs 32 0xba32a2b1a251a321a150215051baa0b8a2b7a3b6a8b5a285b1a4a1949183b563b263b063a653b372b832a632b432b1324251a051a721a150a310431054baa0b8a3b7a2b7a8b5a2859365b563b263b0639582b372b832b43292714251a0514051a721a150431054baa0b8a0b7a8b5a285a1949183b863b563b263b063b082b372a0514051a72154baa8b5a2859365a1949183b863b563b2639582b3729271a8b59365b863b563b263b1639582b372b2637082b372917271327032927172857563b2635163917265327132b38792867285768375837283b863816386535382508286328032)) = box12112_11_gram148_run0 := by decide +kernel

private def box12112_11_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram148_run0.bind (run row12112Orientation.signs 32 0xba32a2b1a251a321a150215051baa0b8a2b7a3b6a8b5a285b1a4a1949183b563b263b063a653b372b832a632b432b1324251a051a721a150a310431054baa0b8a3b7a2b7a8b5a2859365b563b263b0639582b372b832b43292714251a0514051a721a150431054baa0b8a0b7a8b5a285a1949183b863b563b263b063b082b372a0514051a72154baa8b5a2859365a1949183b863b563b2639582b3729271a8b59365b863))).map Grid.toRows)
private def box12112_11_gram148_run32 : Option (Grid 12) := box12112_11_gram148_run32Rows.map Grid.ofRows
private theorem box12112_11_gram148_run32_eq : (box12112_11_gram148_run0.bind (run row12112Orientation.signs 32 0xba32a2b1a251a321a150215051baa0b8a2b7a3b6a8b5a285b1a4a1949183b563b263b063a653b372b832a632b432b1324251a051a721a150a310431054baa0b8a3b7a2b7a8b5a2859365b563b263b0639582b372b832b43292714251a0514051a721a150431054baa0b8a0b7a8b5a285a1949183b863b563b263b063b082b372a0514051a72154baa8b5a2859365a1949183b863b563b2639582b3729271a8b59365b863)) = box12112_11_gram148_run32 := by decide +kernel

private def box12112_11_gram148_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram148_run32.bind (run row12112Orientation.signs 32 0xba32a2b1a251a321a150215051baa0b8a2b7a3b6a8b5a285b1a4a1949183b563b263b063a653b372b832a632b432b1324251a051a721a150a310431054baa0b8a3b7a2b7a8b5a2859365b563b263b0639582b372b832b43292714251a0514051a721a150))).map Grid.toRows)
private def box12112_11_gram148_run64 : Option (Grid 12) := box12112_11_gram148_run64Rows.map Grid.ofRows
private theorem box12112_11_gram148_run64_eq : (box12112_11_gram148_run32.bind (run row12112Orientation.signs 32 0xba32a2b1a251a321a150215051baa0b8a2b7a3b6a8b5a285b1a4a1949183b563b263b063a653b372b832a632b432b1324251a051a721a150a310431054baa0b8a3b7a2b7a8b5a2859365b563b263b0639582b372b832b43292714251a0514051a721a150)) = box12112_11_gram148_run64 := by decide +kernel

private def box12112_11_gram148_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram148_run64.bind (run row12112Orientation.signs 18 0xba32a2b1a251a321a150215051baa0b8a2b7a3b6a8b5a285b1a4a1949183b563b263b063))).map Grid.toRows)
private def box12112_11_gram148_run96 : Option (Grid 12) := box12112_11_gram148_run96Rows.map Grid.ofRows
private theorem box12112_11_gram148_run96_eq : (box12112_11_gram148_run64.bind (run row12112Orientation.signs 18 0xba32a2b1a251a321a150215051baa0b8a2b7a3b6a8b5a285b1a4a1949183b563b263b063)) = box12112_11_gram148_run96 := by decide +kernel

private theorem box12112_11_gram148_run : box12112_11_gram147_left.bind (run row12112Orientation.signs 114 0xba32a2b1a251a321a150215051baa0b8a2b7a3b6a8b5a285b1a4a1949183b563b263b063a653b372b832a632b432b1324251a051a721a150a310431054baa0b8a3b7a2b7a8b5a2859365b563b263b0639582b372b832b43292714251a0514051a721a150431054baa0b8a0b7a8b5a285a1949183b863b563b263b063b082b372a0514051a72154baa8b5a2859365a1949183b863b563b2639582b3729271a8b59365b863b563b263b1639582b372b2637082b372917271327032927172857563b2635163917265327132b38792867285768375837283b863816386535382508286328032) = box12112_11_gram148_run96 :=
  run_from_eq row12112Orientation.signs 32 82 0xba32a2b1a251a321a150215051baa0b8a2b7a3b6a8b5a285b1a4a1949183b563b263b063a653b372b832a632b432b1324251a051a721a150a310431054baa0b8a3b7a2b7a8b5a2859365b563b263b0639582b372b832b43292714251a0514051a721a150431054baa0b8a0b7a8b5a285a1949183b863b563b263b063b082b372a0514051a72154baa8b5a2859365a1949183b863b563b2639582b3729271a8b59365b863b563b263b1639582b372b2637082b372917271327032927172857563b2635163917265327132b38792867285768375837283b863816386535382508286328032 box12112_11_gram148_run0_eq (run_from_eq row12112Orientation.signs 32 50 0xba32a2b1a251a321a150215051baa0b8a2b7a3b6a8b5a285b1a4a1949183b563b263b063a653b372b832a632b432b1324251a051a721a150a310431054baa0b8a3b7a2b7a8b5a2859365b563b263b0639582b372b832b43292714251a0514051a721a150431054baa0b8a0b7a8b5a285a1949183b863b563b263b063b082b372a0514051a72154baa8b5a2859365a1949183b863b563b2639582b3729271a8b59365b863 box12112_11_gram148_run32_eq (run_from_eq row12112Orientation.signs 32 18 0xba32a2b1a251a321a150215051baa0b8a2b7a3b6a8b5a285b1a4a1949183b563b263b063a653b372b832a632b432b1324251a051a721a150a310431054baa0b8a3b7a2b7a8b5a2859365b563b263b0639582b372b832b43292714251a0514051a721a150 box12112_11_gram148_run64_eq (box12112_11_gram148_run96_eq)))

def box12112_11_gram148 : Tree 12 := .close 114 0xba32a2b1a251a321a150215051baa0b8a2b7a3b6a8b5a285b1a4a1949183b563b263b063a653b372b832a632b432b1324251a051a721a150a310431054baa0b8a3b7a2b7a8b5a2859365b563b263b0639582b372b832b43292714251a0514051a721a150431054baa0b8a0b7a8b5a285a1949183b863b563b263b063b082b372a0514051a72154baa8b5a2859365a1949183b863b563b2639582b3729271a8b59365b863b563b263b1639582b372b2637082b372917271327032927172857563b2635163917265327132b38792867285768375837283b863816386535382508286328032
private theorem box12112_11_gram148_checked : box12112_11_gram148.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram147_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram148_run (by decide +kernel)

private def box12112_11_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram147_right.bind (run row12112Orientation.signs 32 0xa254a2b35463b2634263a341634164314231431054ba43656194a1546453b43242314031431054baa3b643b2b43242514031431054ba43b2b43242514051431054bab372b43242514051431054bab563b263b372405154bab563b263b37291727285b263b372b263b37275327285b263b37275327285b263b3727532713272855082))).map Grid.toRows)
private def box12112_11_gram149_run0 : Option (Grid 12) := box12112_11_gram149_run0Rows.map Grid.ofRows
private theorem box12112_11_gram149_run0_eq : (box12112_11_gram147_right.bind (run row12112Orientation.signs 32 0xa254a2b35463b2634263a341634164314231431054ba43656194a1546453b43242314031431054baa3b643b2b43242514031431054ba43b2b43242514051431054bab372b43242514051431054bab563b263b372405154bab563b263b37291727285b263b372b263b37275327285b263b37275327285b263b3727532713272855082)) = box12112_11_gram149_run0 := by decide +kernel

private def box12112_11_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram149_run0.bind (run row12112Orientation.signs 32 0xa254a2b35463b2634263a341634164314231431054ba43656194a1546453b43242314031431054baa3b643b2b43242514031431054ba43b2b43242514051431054ba))).map Grid.toRows)
private def box12112_11_gram149_run32 : Option (Grid 12) := box12112_11_gram149_run32Rows.map Grid.ofRows
private theorem box12112_11_gram149_run32_eq : (box12112_11_gram149_run0.bind (run row12112Orientation.signs 32 0xa254a2b35463b2634263a341634164314231431054ba43656194a1546453b43242314031431054baa3b643b2b43242514031431054ba43b2b43242514051431054ba)) = box12112_11_gram149_run32 := by decide +kernel

private def box12112_11_gram149_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram149_run32.bind (run row12112Orientation.signs 1 0xa254))).map Grid.toRows)
private def box12112_11_gram149_run64 : Option (Grid 12) := box12112_11_gram149_run64Rows.map Grid.ofRows
private theorem box12112_11_gram149_run64_eq : (box12112_11_gram149_run32.bind (run row12112Orientation.signs 1 0xa254)) = box12112_11_gram149_run64 := by decide +kernel

private theorem box12112_11_gram149_run : box12112_11_gram147_right.bind (run row12112Orientation.signs 65 0xa254a2b35463b2634263a341634164314231431054ba43656194a1546453b43242314031431054baa3b643b2b43242514031431054ba43b2b43242514051431054bab372b43242514051431054bab563b263b372405154bab563b263b37291727285b263b372b263b37275327285b263b37275327285b263b3727532713272855082) = box12112_11_gram149_run64 :=
  run_from_eq row12112Orientation.signs 32 33 0xa254a2b35463b2634263a341634164314231431054ba43656194a1546453b43242314031431054baa3b643b2b43242514031431054ba43b2b43242514051431054bab372b43242514051431054bab563b263b372405154bab563b263b37291727285b263b372b263b37275327285b263b37275327285b263b3727532713272855082 box12112_11_gram149_run0_eq (run_from_eq row12112Orientation.signs 32 1 0xa254a2b35463b2634263a341634164314231431054ba43656194a1546453b43242314031431054baa3b643b2b43242514031431054ba43b2b43242514051431054ba box12112_11_gram149_run32_eq (box12112_11_gram149_run64_eq))

def box12112_11_gram149 : Tree 12 := .close 65 0xa254a2b35463b2634263a341634164314231431054ba43656194a1546453b43242314031431054baa3b643b2b43242514031431054ba43b2b43242514051431054bab372b43242514051431054bab563b263b372405154bab563b263b37291727285b263b372b263b37275327285b263b37275327285b263b3727532713272855082
private theorem box12112_11_gram149_checked : box12112_11_gram149.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram147_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram149_run (by decide +kernel)

def box12112_11_gram147 : Tree 12 := .split 13 0xb263b387b863b387b863b387b863516350628632653261326032 2 8 (-171039327981249) box12112_11_gram148 box12112_11_gram149
private theorem box12112_11_gram147_checked : box12112_11_gram147.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram146_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram147_run box12112_11_gram147_left_eq box12112_11_gram147_right_eq box12112_11_gram148_checked box12112_11_gram149_checked

private def box12112_11_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram146_right.bind (run row12112Orientation.signs 14 0xb263b372b263b163b372b263b372b263b372b2635163506265326132))).map Grid.toRows)
private def box12112_11_gram150_run0 : Option (Grid 12) := box12112_11_gram150_run0Rows.map Grid.ofRows
private theorem box12112_11_gram150_run0_eq : (box12112_11_gram146_right.bind (run row12112Orientation.signs 14 0xb263b372b263b163b372b263b372b263b372b2635163506265326132)) = box12112_11_gram150_run0 := by decide +kernel

private theorem box12112_11_gram150_run : box12112_11_gram146_right.bind (run row12112Orientation.signs 14 0xb263b372b263b163b372b263b372b263b372b2635163506265326132) = box12112_11_gram150_run0 :=
  box12112_11_gram150_run0_eq

private def box12112_11_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram150_run0 0 0 2 8 (-171039327981249) false).map Grid.toRows)
private def box12112_11_gram150_left : Option (Grid 12) := box12112_11_gram150_leftRows.map Grid.ofRows
private theorem box12112_11_gram150_left_eq : splitChild? row12112Orientation.signs box12112_11_gram150_run0 0 0 2 8 (-171039327981249) false = box12112_11_gram150_left := by decide +kernel

private def box12112_11_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram150_run0 0 0 2 8 (-171039327981249) true).map Grid.toRows)
private def box12112_11_gram150_right : Option (Grid 12) := box12112_11_gram150_rightRows.map Grid.ofRows
private theorem box12112_11_gram150_right_eq : splitChild? row12112Orientation.signs box12112_11_gram150_run0 0 0 2 8 (-171039327981249) true = box12112_11_gram150_right := by decide +kernel

private def box12112_11_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram150_left.bind (run row12112Orientation.signs 32 0x541054ba51bab496b1a4a194b563b453645343b2b972b372a1729172b132927142514051a721431054baa2b8a8b5a7b5b563b263b372a172b832b432713242514051431054baa2857285b5637563b263b372405154ba9286a8b57285768375837283b5635163865353825082b8328632))).map Grid.toRows)
private def box12112_11_gram151_run0 : Option (Grid 12) := box12112_11_gram151_run0Rows.map Grid.ofRows
private theorem box12112_11_gram151_run0_eq : (box12112_11_gram150_left.bind (run row12112Orientation.signs 32 0x541054ba51bab496b1a4a194b563b453645343b2b972b372a1729172b132927142514051a721431054baa2b8a8b5a7b5b563b263b372a172b832b432713242514051431054baa2857285b5637563b263b372405154ba9286a8b57285768375837283b5635163865353825082b8328632)) = box12112_11_gram151_run0 := by decide +kernel

private def box12112_11_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram151_run0.bind (run row12112Orientation.signs 24 0x541054ba51bab496b1a4a194b563b453645343b2b972b372a1729172b132927142514051a721431054baa2b8a8b5a7b5))).map Grid.toRows)
private def box12112_11_gram151_run32 : Option (Grid 12) := box12112_11_gram151_run32Rows.map Grid.ofRows
private theorem box12112_11_gram151_run32_eq : (box12112_11_gram151_run0.bind (run row12112Orientation.signs 24 0x541054ba51bab496b1a4a194b563b453645343b2b972b372a1729172b132927142514051a721431054baa2b8a8b5a7b5)) = box12112_11_gram151_run32 := by decide +kernel

private theorem box12112_11_gram151_run : box12112_11_gram150_left.bind (run row12112Orientation.signs 56 0x541054ba51bab496b1a4a194b563b453645343b2b972b372a1729172b132927142514051a721431054baa2b8a8b5a7b5b563b263b372a172b832b432713242514051431054baa2857285b5637563b263b372405154ba9286a8b57285768375837283b5635163865353825082b8328632) = box12112_11_gram151_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0x541054ba51bab496b1a4a194b563b453645343b2b972b372a1729172b132927142514051a721431054baa2b8a8b5a7b5b563b263b372a172b832b432713242514051431054baa2857285b5637563b263b372405154ba9286a8b57285768375837283b5635163865353825082b8328632 box12112_11_gram151_run0_eq (box12112_11_gram151_run32_eq)

def box12112_11_gram151 : Tree 12 := .close 56 0x541054ba51bab496b1a4a194b563b453645343b2b972b372a1729172b132927142514051a721431054baa2b8a8b5a7b5b563b263b372a172b832b432713242514051431054baa2857285b5637563b263b372405154ba9286a8b57285768375837283b5635163865353825082b8328632
private theorem box12112_11_gram151_checked : box12112_11_gram151.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram150_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram151_run (by decide +kernel)

private def box12112_11_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram150_right.bind (run row12112Orientation.signs 29 0xb1a4a154b432431054bab432b13242314031431043b2b3724251405154bab4324251431054bab563b263b372405154ba7285b563b2635082b372))).map Grid.toRows)
private def box12112_11_gram152_run0 : Option (Grid 12) := box12112_11_gram152_run0Rows.map Grid.ofRows
private theorem box12112_11_gram152_run0_eq : (box12112_11_gram150_right.bind (run row12112Orientation.signs 29 0xb1a4a154b432431054bab432b13242314031431043b2b3724251405154bab4324251431054bab563b263b372405154ba7285b563b2635082b372)) = box12112_11_gram152_run0 := by decide +kernel

private theorem box12112_11_gram152_run : box12112_11_gram150_right.bind (run row12112Orientation.signs 29 0xb1a4a154b432431054bab432b13242314031431043b2b3724251405154bab4324251431054bab563b263b372405154ba7285b563b2635082b372) = box12112_11_gram152_run0 :=
  box12112_11_gram152_run0_eq

def box12112_11_gram152 : Tree 12 := .close 29 0xb1a4a154b432431054bab432b13242314031431043b2b3724251405154bab4324251431054bab563b263b372405154ba7285b563b2635082b372
private theorem box12112_11_gram152_checked : box12112_11_gram152.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram150_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram152_run (by decide +kernel)

def box12112_11_gram150 : Tree 12 := .split 14 0xb263b372b263b163b372b263b372b263b372b2635163506265326132 2 8 (-171039327981249) box12112_11_gram151 box12112_11_gram152
private theorem box12112_11_gram150_checked : box12112_11_gram150.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram146_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram150_run box12112_11_gram150_left_eq box12112_11_gram150_right_eq box12112_11_gram151_checked box12112_11_gram152_checked

def box12112_11_gram146 : Tree 12 := .split 7 0x7532728575324210728351322130 3 6 (1871769474066) box12112_11_gram147 box12112_11_gram150
private theorem box12112_11_gram146_checked : box12112_11_gram146.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram145_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram146_run box12112_11_gram146_left_eq box12112_11_gram146_right_eq box12112_11_gram147_checked box12112_11_gram150_checked

private def box12112_11_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram145_right.bind (run row12112Orientation.signs 30 0x819661946481869064804081907140318052703250328491439190317285728391837183506386539362815286327532813261325132603292712130))).map Grid.toRows)
private def box12112_11_gram153_run0 : Option (Grid 12) := box12112_11_gram153_run0Rows.map Grid.ofRows
private theorem box12112_11_gram153_run0_eq : (box12112_11_gram145_right.bind (run row12112Orientation.signs 30 0x819661946481869064804081907140318052703250328491439190317285728391837183506386539362815286327532813261325132603292712130)) = box12112_11_gram153_run0 := by decide +kernel

private theorem box12112_11_gram153_run : box12112_11_gram145_right.bind (run row12112Orientation.signs 30 0x819661946481869064804081907140318052703250328491439190317285728391837183506386539362815286327532813261325132603292712130) = box12112_11_gram153_run0 :=
  box12112_11_gram153_run0_eq

def box12112_11_gram153 : Tree 12 := .close 30 0x819661946481869064804081907140318052703250328491439190317285728391837183506386539362815286327532813261325132603292712130
private theorem box12112_11_gram153_checked : box12112_11_gram153.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram145_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram153_run (by decide +kernel)

def box12112_11_gram145 : Tree 12 := .split 1 0x7285 2 3 (33659454462044) box12112_11_gram146 box12112_11_gram153
private theorem box12112_11_gram145_checked : box12112_11_gram145.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram143_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram145_run box12112_11_gram145_left_eq box12112_11_gram145_right_eq box12112_11_gram146_checked box12112_11_gram153_checked

def box12112_11_gram143 : Tree 12 := .split 6 0x756376835163516265326132 2 8 (-182694384847536) box12112_11_gram144 box12112_11_gram145
theorem box12112_11_gram143_checked : box12112_11_gram143.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram125_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram143_run box12112_11_gram143_left_eq box12112_11_gram143_right_eq box12112_11_gram144_checked box12112_11_gram145_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
