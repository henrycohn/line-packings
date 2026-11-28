module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box11.Bounds

/-! # Gram checks for row 20987 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box20987_11_gram50_run : box20987_11_gram40_right.bind (run row20987Orientation.signs 0 0x0) = box20987_11_gram40_right :=
  run_from_zero row20987Orientation.signs 0 box20987_11_gram40_right

private def box20987_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_11_gram40_right 0 0 0 7 (104899333702129) false).map Grid.toRows)
private def box20987_11_gram50_left : Option (Grid 12) := box20987_11_gram50_leftRows.map Grid.ofRows
private theorem box20987_11_gram50_left_eq : splitChild? row20987Orientation.signs box20987_11_gram40_right 0 0 0 7 (104899333702129) false = box20987_11_gram50_left := by decide +kernel

private def box20987_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_11_gram40_right 0 0 0 7 (104899333702129) true).map Grid.toRows)
private def box20987_11_gram50_right : Option (Grid 12) := box20987_11_gram50_rightRows.map Grid.ofRows
private theorem box20987_11_gram50_right_eq : splitChild? row20987Orientation.signs box20987_11_gram40_right 0 0 0 7 (104899333702129) true = box20987_11_gram50_right := by decide +kernel

private def box20987_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_11_gram50_left.bind (run row20987Orientation.signs 8 0x50415470541050b75071754171407130))).map Grid.toRows)
private def box20987_11_gram51_run0 : Option (Grid 12) := box20987_11_gram51_run0Rows.map Grid.ofRows
private theorem box20987_11_gram51_run0_eq : (box20987_11_gram50_left.bind (run row20987Orientation.signs 8 0x50415470541050b75071754171407130)) = box20987_11_gram51_run0 := by decide +kernel

private theorem box20987_11_gram51_run : box20987_11_gram50_left.bind (run row20987Orientation.signs 8 0x50415470541050b75071754171407130) = box20987_11_gram51_run0 :=
  box20987_11_gram51_run0_eq

def box20987_11_gram51 : Tree 12 := .close 8 0x50415470541050b75071754171407130
private theorem box20987_11_gram51_checked : box20987_11_gram51.checkToFrom row20987Orientation.signs (fun _ => false) box20987_11_gram50_left = true :=
  Tree.checkToFrom_close_eq box20987_11_gram51_run (by decide +kernel)

private def box20987_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_11_gram50_right.bind (run row20987Orientation.signs 20 0x71402130b375753270325021b370b270327073648073215370323270634021306072703232707640))).map Grid.toRows)
private def box20987_11_gram52_run0 : Option (Grid 12) := box20987_11_gram52_run0Rows.map Grid.ofRows
private theorem box20987_11_gram52_run0_eq : (box20987_11_gram50_right.bind (run row20987Orientation.signs 20 0x71402130b375753270325021b370b270327073648073215370323270634021306072703232707640)) = box20987_11_gram52_run0 := by decide +kernel

private theorem box20987_11_gram52_run : box20987_11_gram50_right.bind (run row20987Orientation.signs 20 0x71402130b375753270325021b370b270327073648073215370323270634021306072703232707640) = box20987_11_gram52_run0 :=
  box20987_11_gram52_run0_eq

private def box20987_11_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_11_gram52_run0 0 0 0 11 (190941129387035) false).map Grid.toRows)
private def box20987_11_gram52_left : Option (Grid 12) := box20987_11_gram52_leftRows.map Grid.ofRows
private theorem box20987_11_gram52_left_eq : splitChild? row20987Orientation.signs box20987_11_gram52_run0 0 0 0 11 (190941129387035) false = box20987_11_gram52_left := by decide +kernel

private def box20987_11_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_11_gram52_run0 0 0 0 11 (190941129387035) true).map Grid.toRows)
private def box20987_11_gram52_right : Option (Grid 12) := box20987_11_gram52_rightRows.map Grid.ofRows
private theorem box20987_11_gram52_right_eq : splitChild? row20987Orientation.signs box20987_11_gram52_run0 0 0 0 11 (190941129387035) true = box20987_11_gram52_right := by decide +kernel

private def box20987_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_11_gram52_left.bind (run row20987Orientation.signs 32 0x93b898327032932132b0b23093b8b3879253983287b182b19321b130213093b782b797b591b591739253b520b32093b893b79871502132b0b2707140b38797b592b591b5917521537532703287b132b0b230b130b520b38787b1b230b130b320b38787b187b082b0b270b130))).map Grid.toRows)
private def box20987_11_gram53_run0 : Option (Grid 12) := box20987_11_gram53_run0Rows.map Grid.ofRows
private theorem box20987_11_gram53_run0_eq : (box20987_11_gram52_left.bind (run row20987Orientation.signs 32 0x93b898327032932132b0b23093b8b3879253983287b182b19321b130213093b782b797b591b591739253b520b32093b893b79871502132b0b2707140b38797b592b591b5917521537532703287b132b0b230b130b520b38787b1b230b130b320b38787b187b082b0b270b130)) = box20987_11_gram53_run0 := by decide +kernel

private def box20987_11_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_11_gram53_run0.bind (run row20987Orientation.signs 22 0x93b898327032932132b0b23093b8b3879253983287b182b19321b130213093b782b797b591b591739253b520))).map Grid.toRows)
private def box20987_11_gram53_run32 : Option (Grid 12) := box20987_11_gram53_run32Rows.map Grid.ofRows
private theorem box20987_11_gram53_run32_eq : (box20987_11_gram53_run0.bind (run row20987Orientation.signs 22 0x93b898327032932132b0b23093b8b3879253983287b182b19321b130213093b782b797b591b591739253b520)) = box20987_11_gram53_run32 := by decide +kernel

private theorem box20987_11_gram53_run : box20987_11_gram52_left.bind (run row20987Orientation.signs 54 0x93b898327032932132b0b23093b8b3879253983287b182b19321b130213093b782b797b591b591739253b520b32093b893b79871502132b0b2707140b38797b592b591b5917521537532703287b132b0b230b130b520b38787b1b230b130b320b38787b187b082b0b270b130) = box20987_11_gram53_run32 :=
  run_from_eq row20987Orientation.signs 32 22 0x93b898327032932132b0b23093b8b3879253983287b182b19321b130213093b782b797b591b591739253b520b32093b893b79871502132b0b2707140b38797b592b591b5917521537532703287b132b0b230b130b520b38787b1b230b130b320b38787b187b082b0b270b130 box20987_11_gram53_run0_eq (box20987_11_gram53_run32_eq)

private def box20987_11_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_11_gram53_run32 0 0 0 7 (116728715001690) false).map Grid.toRows)
private def box20987_11_gram53_left : Option (Grid 12) := box20987_11_gram53_leftRows.map Grid.ofRows
private theorem box20987_11_gram53_left_eq : splitChild? row20987Orientation.signs box20987_11_gram53_run32 0 0 0 7 (116728715001690) false = box20987_11_gram53_left := by decide +kernel

private def box20987_11_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_11_gram53_run32 0 0 0 7 (116728715001690) true).map Grid.toRows)
private def box20987_11_gram53_right : Option (Grid 12) := box20987_11_gram53_rightRows.map Grid.ofRows
private theorem box20987_11_gram53_right_eq : splitChild? row20987Orientation.signs box20987_11_gram53_run32 0 0 0 7 (116728715001690) true = box20987_11_gram53_right := by decide +kernel

private def box20987_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_11_gram53_left.bind (run row20987Orientation.signs 32 0x81a6a195a584a573857391738173a7639753753287b186b184b15371b670b4705470327076406340614087308430b13085b9a3b893b873b880b750b7b38791b5a795b175817380739753b67260729832753287b1b571b4715471b370b27032707640734071407130))).map Grid.toRows)
private def box20987_11_gram54_run0 : Option (Grid 12) := box20987_11_gram54_run0Rows.map Grid.ofRows
private theorem box20987_11_gram54_run0_eq : (box20987_11_gram53_left.bind (run row20987Orientation.signs 32 0x81a6a195a584a573857391738173a7639753753287b186b184b15371b670b4705470327076406340614087308430b13085b9a3b893b873b880b750b7b38791b5a795b175817380739753b67260729832753287b1b571b4715471b370b27032707640734071407130)) = box20987_11_gram54_run0 := by decide +kernel

private def box20987_11_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_11_gram54_run0.bind (run row20987Orientation.signs 20 0x81a6a195a584a573857391738173a7639753753287b186b184b15371b670b4705470327076406340))).map Grid.toRows)
private def box20987_11_gram54_run32 : Option (Grid 12) := box20987_11_gram54_run32Rows.map Grid.ofRows
private theorem box20987_11_gram54_run32_eq : (box20987_11_gram54_run0.bind (run row20987Orientation.signs 20 0x81a6a195a584a573857391738173a7639753753287b186b184b15371b670b4705470327076406340)) = box20987_11_gram54_run32 := by decide +kernel

private theorem box20987_11_gram54_run : box20987_11_gram53_left.bind (run row20987Orientation.signs 52 0x81a6a195a584a573857391738173a7639753753287b186b184b15371b670b4705470327076406340614087308430b13085b9a3b893b873b880b750b7b38791b5a795b175817380739753b67260729832753287b1b571b4715471b370b27032707640734071407130) = box20987_11_gram54_run32 :=
  run_from_eq row20987Orientation.signs 32 20 0x81a6a195a584a573857391738173a7639753753287b186b184b15371b670b4705470327076406340614087308430b13085b9a3b893b873b880b750b7b38791b5a795b175817380739753b67260729832753287b1b571b4715471b370b27032707640734071407130 box20987_11_gram54_run0_eq (box20987_11_gram54_run32_eq)

def box20987_11_gram54 : Tree 12 := .close 52 0x81a6a195a584a573857391738173a7639753753287b186b184b15371b670b4705470327076406340614087308430b13085b9a3b893b873b880b750b7b38791b5a795b175817380739753b67260729832753287b1b571b4715471b370b27032707640734071407130
private theorem box20987_11_gram54_checked : box20987_11_gram54.checkToFrom row20987Orientation.signs (fun _ => false) box20987_11_gram53_left = true :=
  Tree.checkToFrom_close_eq box20987_11_gram54_run (by decide +kernel)

private def box20987_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_11_gram53_right.bind (run row20987Orientation.signs 32 0x81a6a195a584a5738573847391738173a4639753753287b186b15471537132706340714061408430b13085b9a3b893b880b7b38797b591b5a7958173807397537143b6726072a7629832b5327532703287b1b370b270327076407140b13071307320))).map Grid.toRows)
private def box20987_11_gram55_run0 : Option (Grid 12) := box20987_11_gram55_run0Rows.map Grid.ofRows
private theorem box20987_11_gram55_run0_eq : (box20987_11_gram53_right.bind (run row20987Orientation.signs 32 0x81a6a195a584a5738573847391738173a4639753753287b186b15471537132706340714061408430b13085b9a3b893b880b7b38797b591b5a7958173807397537143b6726072a7629832b5327532703287b1b370b270327076407140b13071307320)) = box20987_11_gram55_run0 := by decide +kernel

private def box20987_11_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_11_gram55_run0.bind (run row20987Orientation.signs 17 0x81a6a195a584a5738573847391738173a4639753753287b186b15471537132706340))).map Grid.toRows)
private def box20987_11_gram55_run32 : Option (Grid 12) := box20987_11_gram55_run32Rows.map Grid.ofRows
private theorem box20987_11_gram55_run32_eq : (box20987_11_gram55_run0.bind (run row20987Orientation.signs 17 0x81a6a195a584a5738573847391738173a4639753753287b186b15471537132706340)) = box20987_11_gram55_run32 := by decide +kernel

private theorem box20987_11_gram55_run : box20987_11_gram53_right.bind (run row20987Orientation.signs 49 0x81a6a195a584a5738573847391738173a4639753753287b186b15471537132706340714061408430b13085b9a3b893b880b7b38797b591b5a7958173807397537143b6726072a7629832b5327532703287b1b370b270327076407140b13071307320) = box20987_11_gram55_run32 :=
  run_from_eq row20987Orientation.signs 32 17 0x81a6a195a584a5738573847391738173a4639753753287b186b15471537132706340714061408430b13085b9a3b893b880b7b38797b591b5a7958173807397537143b6726072a7629832b5327532703287b1b370b270327076407140b13071307320 box20987_11_gram55_run0_eq (box20987_11_gram55_run32_eq)

def box20987_11_gram55 : Tree 12 := .close 49 0x81a6a195a584a5738573847391738173a4639753753287b186b15471537132706340714061408430b13085b9a3b893b880b7b38797b591b5a7958173807397537143b6726072a7629832b5327532703287b1b370b270327076407140b13071307320
private theorem box20987_11_gram55_checked : box20987_11_gram55.checkToFrom row20987Orientation.signs (fun _ => false) box20987_11_gram53_right = true :=
  Tree.checkToFrom_close_eq box20987_11_gram55_run (by decide +kernel)

def box20987_11_gram53 : Tree 12 := .split 54 0x93b898327032932132b0b23093b8b3879253983287b182b19321b130213093b782b797b591b591739253b520b32093b893b79871502132b0b2707140b38797b592b591b5917521537532703287b132b0b230b130b520b38787b1b230b130b320b38787b187b082b0b270b130 0 7 (116728715001690) box20987_11_gram54 box20987_11_gram55
private theorem box20987_11_gram53_checked : box20987_11_gram53.checkToFrom row20987Orientation.signs (fun _ => false) box20987_11_gram52_left = true :=
  Tree.checkToFrom_split_eq box20987_11_gram53_run box20987_11_gram53_left_eq box20987_11_gram53_right_eq box20987_11_gram54_checked box20987_11_gram55_checked

private def box20987_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_11_gram52_right.bind (run row20987Orientation.signs 32 0x32b882b7b28787b58273b372873282b1b251b230b1302130b520321082b7b38787b521b5753285b1b230b1302130b520b320321085b9b38787b521b5753285b15021b270b230b1302130b520321085b9b38721b5703287b15021b230b1302130b5203210b38721b5857387b15021b230b130b520b320b38721b587b1b57187b082b0b270b230b130b320))).map Grid.toRows)
private def box20987_11_gram56_run0 : Option (Grid 12) := box20987_11_gram56_run0Rows.map Grid.ofRows
private theorem box20987_11_gram56_run0_eq : (box20987_11_gram52_right.bind (run row20987Orientation.signs 32 0x32b882b7b28787b58273b372873282b1b251b230b1302130b520321082b7b38787b521b5753285b1b230b1302130b520b320321085b9b38787b521b5753285b15021b270b230b1302130b520321085b9b38721b5703287b15021b230b1302130b5203210b38721b5857387b15021b230b130b520b320b38721b587b1b57187b082b0b270b230b130b320)) = box20987_11_gram56_run0 := by decide +kernel

private def box20987_11_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_11_gram56_run0.bind (run row20987Orientation.signs 32 0x32b882b7b28787b58273b372873282b1b251b230b1302130b520321082b7b38787b521b5753285b1b230b1302130b520b320321085b9b38787b521b5753285b15021b270b230b1302130))).map Grid.toRows)
private def box20987_11_gram56_run32 : Option (Grid 12) := box20987_11_gram56_run32Rows.map Grid.ofRows
private theorem box20987_11_gram56_run32_eq : (box20987_11_gram56_run0.bind (run row20987Orientation.signs 32 0x32b882b7b28787b58273b372873282b1b251b230b1302130b520321082b7b38787b521b5753285b1b230b1302130b520b320321085b9b38787b521b5753285b15021b270b230b1302130)) = box20987_11_gram56_run32 := by decide +kernel

private def box20987_11_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_11_gram56_run32.bind (run row20987Orientation.signs 5 0x32b882b7b28787b58273))).map Grid.toRows)
private def box20987_11_gram56_run64 : Option (Grid 12) := box20987_11_gram56_run64Rows.map Grid.ofRows
private theorem box20987_11_gram56_run64_eq : (box20987_11_gram56_run32.bind (run row20987Orientation.signs 5 0x32b882b7b28787b58273)) = box20987_11_gram56_run64 := by decide +kernel

private theorem box20987_11_gram56_run : box20987_11_gram52_right.bind (run row20987Orientation.signs 69 0x32b882b7b28787b58273b372873282b1b251b230b1302130b520321082b7b38787b521b5753285b1b230b1302130b520b320321085b9b38787b521b5753285b15021b270b230b1302130b520321085b9b38721b5703287b15021b230b1302130b5203210b38721b5857387b15021b230b130b520b320b38721b587b1b57187b082b0b270b230b130b320) = box20987_11_gram56_run64 :=
  run_from_eq row20987Orientation.signs 32 37 0x32b882b7b28787b58273b372873282b1b251b230b1302130b520321082b7b38787b521b5753285b1b230b1302130b520b320321085b9b38787b521b5753285b15021b270b230b1302130b520321085b9b38721b5703287b15021b230b1302130b5203210b38721b5857387b15021b230b130b520b320b38721b587b1b57187b082b0b270b230b130b320 box20987_11_gram56_run0_eq (run_from_eq row20987Orientation.signs 32 5 0x32b882b7b28787b58273b372873282b1b251b230b1302130b520321082b7b38787b521b5753285b1b230b1302130b520b320321085b9b38787b521b5753285b15021b270b230b1302130 box20987_11_gram56_run32_eq (box20987_11_gram56_run64_eq))

def box20987_11_gram56 : Tree 12 := .close 69 0x32b882b7b28787b58273b372873282b1b251b230b1302130b520321082b7b38787b521b5753285b1b230b1302130b520b320321085b9b38787b521b5753285b15021b270b230b1302130b520321085b9b38721b5703287b15021b230b1302130b5203210b38721b5857387b15021b230b130b520b320b38721b587b1b57187b082b0b270b230b130b320
private theorem box20987_11_gram56_checked : box20987_11_gram56.checkToFrom row20987Orientation.signs (fun _ => false) box20987_11_gram52_right = true :=
  Tree.checkToFrom_close_eq box20987_11_gram56_run (by decide +kernel)

def box20987_11_gram52 : Tree 12 := .split 20 0x71402130b375753270325021b370b270327073648073215370323270634021306072703232707640 0 11 (190941129387035) box20987_11_gram53 box20987_11_gram56
private theorem box20987_11_gram52_checked : box20987_11_gram52.checkToFrom row20987Orientation.signs (fun _ => false) box20987_11_gram50_right = true :=
  Tree.checkToFrom_split_eq box20987_11_gram52_run box20987_11_gram52_left_eq box20987_11_gram52_right_eq box20987_11_gram53_checked box20987_11_gram56_checked

def box20987_11_gram50 : Tree 12 := .split 0 0x0 0 7 (104899333702129) box20987_11_gram51 box20987_11_gram52
theorem box20987_11_gram50_checked : box20987_11_gram50.checkToFrom row20987Orientation.signs (fun _ => false) box20987_11_gram40_right = true :=
  Tree.checkToFrom_split_eq box20987_11_gram50_run box20987_11_gram50_left_eq box20987_11_gram50_right_eq box20987_11_gram51_checked box20987_11_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
