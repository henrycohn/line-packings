module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box12.Bounds

/-! # Gram checks for row 20987 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box20987_12_gram52_run : box20987_12_gram42_right.bind (run row20987Orientation.signs 0 0x0) = box20987_12_gram42_right :=
  run_from_zero row20987Orientation.signs 0 box20987_12_gram42_right

private def box20987_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_12_gram42_right 0 0 0 7 (104855823406825) false).map Grid.toRows)
private def box20987_12_gram52_left : Option (Grid 12) := box20987_12_gram52_leftRows.map Grid.ofRows
private theorem box20987_12_gram52_left_eq : splitChild? row20987Orientation.signs box20987_12_gram42_right 0 0 0 7 (104855823406825) false = box20987_12_gram52_left := by decide +kernel

private def box20987_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_12_gram42_right 0 0 0 7 (104855823406825) true).map Grid.toRows)
private def box20987_12_gram52_right : Option (Grid 12) := box20987_12_gram52_rightRows.map Grid.ofRows
private theorem box20987_12_gram52_right_eq : splitChild? row20987Orientation.signs box20987_12_gram42_right 0 0 0 7 (104855823406825) true = box20987_12_gram52_right := by decide +kernel

private def box20987_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_12_gram52_left.bind (run row20987Orientation.signs 8 0x754050b7507450735471754171407130))).map Grid.toRows)
private def box20987_12_gram53_run0 : Option (Grid 12) := box20987_12_gram53_run0Rows.map Grid.ofRows
private theorem box20987_12_gram53_run0_eq : (box20987_12_gram52_left.bind (run row20987Orientation.signs 8 0x754050b7507450735471754171407130)) = box20987_12_gram53_run0 := by decide +kernel

private theorem box20987_12_gram53_run : box20987_12_gram52_left.bind (run row20987Orientation.signs 8 0x754050b7507450735471754171407130) = box20987_12_gram53_run0 :=
  box20987_12_gram53_run0_eq

def box20987_12_gram53 : Tree 12 := .close 8 0x754050b7507450735471754171407130
private theorem box20987_12_gram53_checked : box20987_12_gram53.checkToFrom row20987Orientation.signs (fun _ => false) box20987_12_gram52_left = true :=
  Tree.checkToFrom_close_eq box20987_12_gram53_run (by decide +kernel)

private def box20987_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_12_gram52_right.bind (run row20987Orientation.signs 25 0xb27071402130b375753270325021327021302153703232707032327073647032327063408473807360727032327076407320))).map Grid.toRows)
private def box20987_12_gram54_run0 : Option (Grid 12) := box20987_12_gram54_run0Rows.map Grid.ofRows
private theorem box20987_12_gram54_run0_eq : (box20987_12_gram52_right.bind (run row20987Orientation.signs 25 0xb27071402130b375753270325021327021302153703232707032327073647032327063408473807360727032327076407320)) = box20987_12_gram54_run0 := by decide +kernel

private theorem box20987_12_gram54_run : box20987_12_gram52_right.bind (run row20987Orientation.signs 25 0xb27071402130b375753270325021327021302153703232707032327073647032327063408473807360727032327076407320) = box20987_12_gram54_run0 :=
  box20987_12_gram54_run0_eq

private def box20987_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_12_gram54_run0 0 0 0 11 (191518635646251) false).map Grid.toRows)
private def box20987_12_gram54_left : Option (Grid 12) := box20987_12_gram54_leftRows.map Grid.ofRows
private theorem box20987_12_gram54_left_eq : splitChild? row20987Orientation.signs box20987_12_gram54_run0 0 0 0 11 (191518635646251) false = box20987_12_gram54_left := by decide +kernel

private def box20987_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_12_gram54_run0 0 0 0 11 (191518635646251) true).map Grid.toRows)
private def box20987_12_gram54_right : Option (Grid 12) := box20987_12_gram54_rightRows.map Grid.ofRows
private theorem box20987_12_gram54_right_eq : splitChild? row20987Orientation.signs box20987_12_gram54_run0 0 0 0 11 (191518635646251) true = box20987_12_gram54_right := by decide +kernel

private def box20987_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_12_gram54_left.bind (run row20987Orientation.signs 32 0x93b891b8982132b0b270b230b130213093b782b780b7917380739753925393b8b38793b697b592b5b6727532703287b182b1987132b0b230b130b38797b591b5917587b1b130b520b32087b082b0b270))).map Grid.toRows)
private def box20987_12_gram55_run0 : Option (Grid 12) := box20987_12_gram55_run0Rows.map Grid.ofRows
private theorem box20987_12_gram55_run0_eq : (box20987_12_gram54_left.bind (run row20987Orientation.signs 32 0x93b891b8982132b0b270b230b130213093b782b780b7917380739753925393b8b38793b697b592b5b6727532703287b182b1987132b0b230b130b38797b591b5917587b1b130b520b32087b082b0b270)) = box20987_12_gram55_run0 := by decide +kernel

private def box20987_12_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_12_gram55_run0.bind (run row20987Orientation.signs 8 0x93b891b8982132b0b270b230b1302130))).map Grid.toRows)
private def box20987_12_gram55_run32 : Option (Grid 12) := box20987_12_gram55_run32Rows.map Grid.ofRows
private theorem box20987_12_gram55_run32_eq : (box20987_12_gram55_run0.bind (run row20987Orientation.signs 8 0x93b891b8982132b0b270b230b1302130)) = box20987_12_gram55_run32 := by decide +kernel

private theorem box20987_12_gram55_run : box20987_12_gram54_left.bind (run row20987Orientation.signs 40 0x93b891b8982132b0b270b230b130213093b782b780b7917380739753925393b8b38793b697b592b5b6727532703287b182b1987132b0b230b130b38797b591b5917587b1b130b520b32087b082b0b270) = box20987_12_gram55_run32 :=
  run_from_eq row20987Orientation.signs 32 8 0x93b891b8982132b0b270b230b130213093b782b780b7917380739753925393b8b38793b697b592b5b6727532703287b182b1987132b0b230b130b38797b591b5917587b1b130b520b32087b082b0b270 box20987_12_gram55_run0_eq (box20987_12_gram55_run32_eq)

private def box20987_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_12_gram55_run32 0 0 0 7 (116464818711172) false).map Grid.toRows)
private def box20987_12_gram55_left : Option (Grid 12) := box20987_12_gram55_leftRows.map Grid.ofRows
private theorem box20987_12_gram55_left_eq : splitChild? row20987Orientation.signs box20987_12_gram55_run32 0 0 0 7 (116464818711172) false = box20987_12_gram55_left := by decide +kernel

private def box20987_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_12_gram55_run32 0 0 0 7 (116464818711172) true).map Grid.toRows)
private def box20987_12_gram55_right : Option (Grid 12) := box20987_12_gram55_rightRows.map Grid.ofRows
private theorem box20987_12_gram55_right_eq : splitChild? row20987Orientation.signs box20987_12_gram55_run32 0 0 0 7 (116464818711172) true = box20987_12_gram55_right := by decide +kernel

private def box20987_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_12_gram55_left.bind (run row20987Orientation.signs 32 0x81a6a195a584a573857391738173a7639753753287b186b184b1b670b47054707640634061408430b13085b9a3b893b873b880b750b7a48697b5a795b17584738173807397536072753287b186b1b571b47154715371b670b370327076407340714084307130))).map Grid.toRows)
private def box20987_12_gram56_run0 : Option (Grid 12) := box20987_12_gram56_run0Rows.map Grid.ofRows
private theorem box20987_12_gram56_run0_eq : (box20987_12_gram55_left.bind (run row20987Orientation.signs 32 0x81a6a195a584a573857391738173a7639753753287b186b184b1b670b47054707640634061408430b13085b9a3b893b873b880b750b7a48697b5a795b17584738173807397536072753287b186b1b571b47154715371b670b370327076407340714084307130)) = box20987_12_gram56_run0 := by decide +kernel

private def box20987_12_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_12_gram56_run0.bind (run row20987Orientation.signs 19 0x81a6a195a584a573857391738173a7639753753287b186b184b1b670b4705470764063406140))).map Grid.toRows)
private def box20987_12_gram56_run32 : Option (Grid 12) := box20987_12_gram56_run32Rows.map Grid.ofRows
private theorem box20987_12_gram56_run32_eq : (box20987_12_gram56_run0.bind (run row20987Orientation.signs 19 0x81a6a195a584a573857391738173a7639753753287b186b184b1b670b4705470764063406140)) = box20987_12_gram56_run32 := by decide +kernel

private theorem box20987_12_gram56_run : box20987_12_gram55_left.bind (run row20987Orientation.signs 51 0x81a6a195a584a573857391738173a7639753753287b186b184b1b670b47054707640634061408430b13085b9a3b893b873b880b750b7a48697b5a795b17584738173807397536072753287b186b1b571b47154715371b670b370327076407340714084307130) = box20987_12_gram56_run32 :=
  run_from_eq row20987Orientation.signs 32 19 0x81a6a195a584a573857391738173a7639753753287b186b184b1b670b47054707640634061408430b13085b9a3b893b873b880b750b7a48697b5a795b17584738173807397536072753287b186b1b571b47154715371b670b370327076407340714084307130 box20987_12_gram56_run0_eq (box20987_12_gram56_run32_eq)

def box20987_12_gram56 : Tree 12 := .close 51 0x81a6a195a584a573857391738173a7639753753287b186b184b1b670b47054707640634061408430b13085b9a3b893b873b880b750b7a48697b5a795b17584738173807397536072753287b186b1b571b47154715371b670b370327076407340714084307130
private theorem box20987_12_gram56_checked : box20987_12_gram56.checkToFrom row20987Orientation.signs (fun _ => false) box20987_12_gram55_left = true :=
  Tree.checkToFrom_close_eq box20987_12_gram56_run (by decide +kernel)

private def box20987_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_12_gram55_right.bind (run row20987Orientation.signs 32 0xa176a195a785a584857384739173a7629732753287b15471537193217640714061408430b130b320321085b993b8a29882b780b7b387b287a48697b591b58473827381732173807392536072b5327532703287b186b15371982132707640714061408430b230b1302130321093b882b780b7b3879173817321738073975392537143b672607298327532703287b182b19321b370b270327076407140b13071302130b3207320))).map Grid.toRows)
private def box20987_12_gram57_run0 : Option (Grid 12) := box20987_12_gram57_run0Rows.map Grid.ofRows
private theorem box20987_12_gram57_run0_eq : (box20987_12_gram55_right.bind (run row20987Orientation.signs 32 0xa176a195a785a584857384739173a7629732753287b15471537193217640714061408430b130b320321085b993b8a29882b780b7b387b287a48697b591b58473827381732173807392536072b5327532703287b186b15371982132707640714061408430b230b1302130321093b882b780b7b3879173817321738073975392537143b672607298327532703287b182b19321b370b270327076407140b13071302130b3207320)) = box20987_12_gram57_run0 := by decide +kernel

private def box20987_12_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_12_gram57_run0.bind (run row20987Orientation.signs 32 0xa176a195a785a584857384739173a7629732753287b15471537193217640714061408430b130b320321085b993b8a29882b780b7b387b287a48697b591b58473827381732173807392536072b5327532703287b186b15371982132707640714061408430b230))).map Grid.toRows)
private def box20987_12_gram57_run32 : Option (Grid 12) := box20987_12_gram57_run32Rows.map Grid.ofRows
private theorem box20987_12_gram57_run32_eq : (box20987_12_gram57_run0.bind (run row20987Orientation.signs 32 0xa176a195a785a584857384739173a7629732753287b15471537193217640714061408430b130b320321085b993b8a29882b780b7b387b287a48697b591b58473827381732173807392536072b5327532703287b186b15371982132707640714061408430b230)) = box20987_12_gram57_run32 := by decide +kernel

private def box20987_12_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_12_gram57_run32.bind (run row20987Orientation.signs 19 0xa176a195a785a584857384739173a7629732753287b15471537193217640714061408430b130))).map Grid.toRows)
private def box20987_12_gram57_run64 : Option (Grid 12) := box20987_12_gram57_run64Rows.map Grid.ofRows
private theorem box20987_12_gram57_run64_eq : (box20987_12_gram57_run32.bind (run row20987Orientation.signs 19 0xa176a195a785a584857384739173a7629732753287b15471537193217640714061408430b130)) = box20987_12_gram57_run64 := by decide +kernel

private theorem box20987_12_gram57_run : box20987_12_gram55_right.bind (run row20987Orientation.signs 83 0xa176a195a785a584857384739173a7629732753287b15471537193217640714061408430b130b320321085b993b8a29882b780b7b387b287a48697b591b58473827381732173807392536072b5327532703287b186b15371982132707640714061408430b230b1302130321093b882b780b7b3879173817321738073975392537143b672607298327532703287b182b19321b370b270327076407140b13071302130b3207320) = box20987_12_gram57_run64 :=
  run_from_eq row20987Orientation.signs 32 51 0xa176a195a785a584857384739173a7629732753287b15471537193217640714061408430b130b320321085b993b8a29882b780b7b387b287a48697b591b58473827381732173807392536072b5327532703287b186b15371982132707640714061408430b230b1302130321093b882b780b7b3879173817321738073975392537143b672607298327532703287b182b19321b370b270327076407140b13071302130b3207320 box20987_12_gram57_run0_eq (run_from_eq row20987Orientation.signs 32 19 0xa176a195a785a584857384739173a7629732753287b15471537193217640714061408430b130b320321085b993b8a29882b780b7b387b287a48697b591b58473827381732173807392536072b5327532703287b186b15371982132707640714061408430b230 box20987_12_gram57_run32_eq (box20987_12_gram57_run64_eq))

def box20987_12_gram57 : Tree 12 := .close 83 0xa176a195a785a584857384739173a7629732753287b15471537193217640714061408430b130b320321085b993b8a29882b780b7b387b287a48697b591b58473827381732173807392536072b5327532703287b186b15371982132707640714061408430b230b1302130321093b882b780b7b3879173817321738073975392537143b672607298327532703287b182b19321b370b270327076407140b13071302130b3207320
private theorem box20987_12_gram57_checked : box20987_12_gram57.checkToFrom row20987Orientation.signs (fun _ => false) box20987_12_gram55_right = true :=
  Tree.checkToFrom_close_eq box20987_12_gram57_run (by decide +kernel)

def box20987_12_gram55 : Tree 12 := .split 40 0x93b891b8982132b0b270b230b130213093b782b780b7917380739753925393b8b38793b697b592b5b6727532703287b182b1987132b0b230b130b38797b591b5917587b1b130b520b32087b082b0b270 0 7 (116464818711172) box20987_12_gram56 box20987_12_gram57
private theorem box20987_12_gram55_checked : box20987_12_gram55.checkToFrom row20987Orientation.signs (fun _ => false) box20987_12_gram54_left = true :=
  Tree.checkToFrom_split_eq box20987_12_gram55_run box20987_12_gram55_left_eq box20987_12_gram55_right_eq box20987_12_gram56_checked box20987_12_gram57_checked

private def box20987_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_12_gram54_right.bind (run row20987Orientation.signs 32 0x21b882b781b7b28787b571b582738173b15287327532713285b182b1b2517140b230b1302130b520b320321085b982b7b38787b521b57532703285b1b2515021b230b1302130b520b320321085b9b38787b521b5753285b1b2515021b230b1302130b520321085b9b38721b587b15021b230b1302130b520b3203210b38721b5857387b1b57187b082b0b270b230b130b320))).map Grid.toRows)
private def box20987_12_gram58_run0 : Option (Grid 12) := box20987_12_gram58_run0Rows.map Grid.ofRows
private theorem box20987_12_gram58_run0_eq : (box20987_12_gram54_right.bind (run row20987Orientation.signs 32 0x21b882b781b7b28787b571b582738173b15287327532713285b182b1b2517140b230b1302130b520b320321085b982b7b38787b521b57532703285b1b2515021b230b1302130b520b320321085b9b38787b521b5753285b1b2515021b230b1302130b520321085b9b38721b587b15021b230b1302130b520b3203210b38721b5857387b1b57187b082b0b270b230b130b320)) = box20987_12_gram58_run0 := by decide +kernel

private def box20987_12_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_12_gram58_run0.bind (run row20987Orientation.signs 32 0x21b882b781b7b28787b571b582738173b15287327532713285b182b1b2517140b230b1302130b520b320321085b982b7b38787b521b57532703285b1b2515021b230b1302130b520b320321085b9b38787b5))).map Grid.toRows)
private def box20987_12_gram58_run32 : Option (Grid 12) := box20987_12_gram58_run32Rows.map Grid.ofRows
private theorem box20987_12_gram58_run32_eq : (box20987_12_gram58_run0.bind (run row20987Orientation.signs 32 0x21b882b781b7b28787b571b582738173b15287327532713285b182b1b2517140b230b1302130b520b320321085b982b7b38787b521b57532703285b1b2515021b230b1302130b520b320321085b9b38787b5)) = box20987_12_gram58_run32 := by decide +kernel

private def box20987_12_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_12_gram58_run32.bind (run row20987Orientation.signs 9 0x21b882b781b7b28787b571b582738173b152))).map Grid.toRows)
private def box20987_12_gram58_run64 : Option (Grid 12) := box20987_12_gram58_run64Rows.map Grid.ofRows
private theorem box20987_12_gram58_run64_eq : (box20987_12_gram58_run32.bind (run row20987Orientation.signs 9 0x21b882b781b7b28787b571b582738173b152)) = box20987_12_gram58_run64 := by decide +kernel

private theorem box20987_12_gram58_run : box20987_12_gram54_right.bind (run row20987Orientation.signs 73 0x21b882b781b7b28787b571b582738173b15287327532713285b182b1b2517140b230b1302130b520b320321085b982b7b38787b521b57532703285b1b2515021b230b1302130b520b320321085b9b38787b521b5753285b1b2515021b230b1302130b520321085b9b38721b587b15021b230b1302130b520b3203210b38721b5857387b1b57187b082b0b270b230b130b320) = box20987_12_gram58_run64 :=
  run_from_eq row20987Orientation.signs 32 41 0x21b882b781b7b28787b571b582738173b15287327532713285b182b1b2517140b230b1302130b520b320321085b982b7b38787b521b57532703285b1b2515021b230b1302130b520b320321085b9b38787b521b5753285b1b2515021b230b1302130b520321085b9b38721b587b15021b230b1302130b520b3203210b38721b5857387b1b57187b082b0b270b230b130b320 box20987_12_gram58_run0_eq (run_from_eq row20987Orientation.signs 32 9 0x21b882b781b7b28787b571b582738173b15287327532713285b182b1b2517140b230b1302130b520b320321085b982b7b38787b521b57532703285b1b2515021b230b1302130b520b320321085b9b38787b5 box20987_12_gram58_run32_eq (box20987_12_gram58_run64_eq))

def box20987_12_gram58 : Tree 12 := .close 73 0x21b882b781b7b28787b571b582738173b15287327532713285b182b1b2517140b230b1302130b520b320321085b982b7b38787b521b57532703285b1b2515021b230b1302130b520b320321085b9b38787b521b5753285b1b2515021b230b1302130b520321085b9b38721b587b15021b230b1302130b520b3203210b38721b5857387b1b57187b082b0b270b230b130b320
private theorem box20987_12_gram58_checked : box20987_12_gram58.checkToFrom row20987Orientation.signs (fun _ => false) box20987_12_gram54_right = true :=
  Tree.checkToFrom_close_eq box20987_12_gram58_run (by decide +kernel)

def box20987_12_gram54 : Tree 12 := .split 25 0xb27071402130b375753270325021327021302153703232707032327073647032327063408473807360727032327076407320 0 11 (191518635646251) box20987_12_gram55 box20987_12_gram58
private theorem box20987_12_gram54_checked : box20987_12_gram54.checkToFrom row20987Orientation.signs (fun _ => false) box20987_12_gram52_right = true :=
  Tree.checkToFrom_split_eq box20987_12_gram54_run box20987_12_gram54_left_eq box20987_12_gram54_right_eq box20987_12_gram55_checked box20987_12_gram58_checked

def box20987_12_gram52 : Tree 12 := .split 0 0x0 0 7 (104855823406825) box20987_12_gram53 box20987_12_gram54
theorem box20987_12_gram52_checked : box20987_12_gram52.checkToFrom row20987Orientation.signs (fun _ => false) box20987_12_gram42_right = true :=
  Tree.checkToFrom_split_eq box20987_12_gram52_run box20987_12_gram52_left_eq box20987_12_gram52_right_eq box20987_12_gram53_checked box20987_12_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
