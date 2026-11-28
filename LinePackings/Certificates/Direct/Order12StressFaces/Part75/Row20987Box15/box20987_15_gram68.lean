module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box15.Bounds

/-! # Gram checks for row 20987 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box20987_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_15_gram56_right.bind (run row20987Orientation.signs 1 0xb640))).map Grid.toRows)
private def box20987_15_gram68_run0 : Option (Grid 12) := box20987_15_gram68_run0Rows.map Grid.ofRows
private theorem box20987_15_gram68_run0_eq : (box20987_15_gram56_right.bind (run row20987Orientation.signs 1 0xb640)) = box20987_15_gram68_run0 := by decide +kernel

private theorem box20987_15_gram68_run : box20987_15_gram56_right.bind (run row20987Orientation.signs 1 0xb640) = box20987_15_gram68_run0 :=
  box20987_15_gram68_run0_eq

private def box20987_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_15_gram68_run0 0 0 0 7 (104761215295874) false).map Grid.toRows)
private def box20987_15_gram68_left : Option (Grid 12) := box20987_15_gram68_leftRows.map Grid.ofRows
private theorem box20987_15_gram68_left_eq : splitChild? row20987Orientation.signs box20987_15_gram68_run0 0 0 0 7 (104761215295874) false = box20987_15_gram68_left := by decide +kernel

private def box20987_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_15_gram68_run0 0 0 0 7 (104761215295874) true).map Grid.toRows)
private def box20987_15_gram68_right : Option (Grid 12) := box20987_15_gram68_rightRows.map Grid.ofRows
private theorem box20987_15_gram68_right_eq : splitChild? row20987Orientation.signs box20987_15_gram68_run0 0 0 0 7 (104761215295874) true = box20987_15_gram68_right := by decide +kernel

private def box20987_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_15_gram68_left.bind (run row20987Orientation.signs 8 0x7540541050b750737541734071407130))).map Grid.toRows)
private def box20987_15_gram69_run0 : Option (Grid 12) := box20987_15_gram69_run0Rows.map Grid.ofRows
private theorem box20987_15_gram69_run0_eq : (box20987_15_gram68_left.bind (run row20987Orientation.signs 8 0x7540541050b750737541734071407130)) = box20987_15_gram69_run0 := by decide +kernel

private theorem box20987_15_gram69_run : box20987_15_gram68_left.bind (run row20987Orientation.signs 8 0x7540541050b750737541734071407130) = box20987_15_gram69_run0 :=
  box20987_15_gram69_run0_eq

def box20987_15_gram69 : Tree 12 := .close 8 0x7540541050b750737541734071407130
private theorem box20987_15_gram69_checked : box20987_15_gram69.checkToFrom row20987Orientation.signs (fun _ => false) box20987_15_gram68_left = true :=
  Tree.checkToFrom_close_eq box20987_15_gram69_run (by decide +kernel)

private def box20987_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_15_gram68_right.bind (run row20987Orientation.signs 25 0xb375b175917570325021b370b270327071402130753270323270736470323270634087532153b67260727032327076407320))).map Grid.toRows)
private def box20987_15_gram70_run0 : Option (Grid 12) := box20987_15_gram70_run0Rows.map Grid.ofRows
private theorem box20987_15_gram70_run0_eq : (box20987_15_gram68_right.bind (run row20987Orientation.signs 25 0xb375b175917570325021b370b270327071402130753270323270736470323270634087532153b67260727032327076407320)) = box20987_15_gram70_run0 := by decide +kernel

private theorem box20987_15_gram70_run : box20987_15_gram68_right.bind (run row20987Orientation.signs 25 0xb375b175917570325021b370b270327071402130753270323270736470323270634087532153b67260727032327076407320) = box20987_15_gram70_run0 :=
  box20987_15_gram70_run0_eq

private def box20987_15_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_15_gram70_run0 0 0 0 11 (193241383742949) false).map Grid.toRows)
private def box20987_15_gram70_left : Option (Grid 12) := box20987_15_gram70_leftRows.map Grid.ofRows
private theorem box20987_15_gram70_left_eq : splitChild? row20987Orientation.signs box20987_15_gram70_run0 0 0 0 11 (193241383742949) false = box20987_15_gram70_left := by decide +kernel

private def box20987_15_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_15_gram70_run0 0 0 0 11 (193241383742949) true).map Grid.toRows)
private def box20987_15_gram70_right : Option (Grid 12) := box20987_15_gram70_rightRows.map Grid.ofRows
private theorem box20987_15_gram70_right_eq : splitChild? row20987Orientation.signs box20987_15_gram70_run0 0 0 0 11 (193241383742949) true = box20987_15_gram70_right := by decide +kernel

private def box20987_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_15_gram70_left.bind (run row20987Orientation.signs 32 0x93b8b38797b521b57532703287b1b1302130b520b3203210b38721b55021b27071402130b5203210703287b198215021b2302130321082b7b38791b521b573649173925382b1b2706340b230b1302130b520b320321093b8b38797b521b5703287b19821502132b0b2707140b230b1302130b52082b7b38791b521b5925360727532703287b182b1502132b0b230b130b52093b8b38721b587b19871b230b130b520b38791b587b1b230b130b320b38793b697b592b587b196b182b0b370b270b130b520))).map Grid.toRows)
private def box20987_15_gram71_run0 : Option (Grid 12) := box20987_15_gram71_run0Rows.map Grid.ofRows
private theorem box20987_15_gram71_run0_eq : (box20987_15_gram70_left.bind (run row20987Orientation.signs 32 0x93b8b38797b521b57532703287b1b1302130b520b3203210b38721b55021b27071402130b5203210703287b198215021b2302130321082b7b38791b521b573649173925382b1b2706340b230b1302130b520b320321093b8b38797b521b5703287b19821502132b0b2707140b230b1302130b52082b7b38791b521b5925360727532703287b182b1502132b0b230b130b52093b8b38721b587b19871b230b130b520b38791b587b1b230b130b320b38793b697b592b587b196b182b0b370b270b130b520)) = box20987_15_gram71_run0 := by decide +kernel

private def box20987_15_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_15_gram71_run0.bind (run row20987Orientation.signs 32 0x93b8b38797b521b57532703287b1b1302130b520b3203210b38721b55021b27071402130b5203210703287b198215021b2302130321082b7b38791b521b573649173925382b1b2706340b230b1302130b520b320321093b8b38797b521b5703287b19821502132b0b2707140b230b1302130b52082b7b38791b521b59253607275327032))).map Grid.toRows)
private def box20987_15_gram71_run32 : Option (Grid 12) := box20987_15_gram71_run32Rows.map Grid.ofRows
private theorem box20987_15_gram71_run32_eq : (box20987_15_gram71_run0.bind (run row20987Orientation.signs 32 0x93b8b38797b521b57532703287b1b1302130b520b3203210b38721b55021b27071402130b5203210703287b198215021b2302130321082b7b38791b521b573649173925382b1b2706340b230b1302130b520b320321093b8b38797b521b5703287b19821502132b0b2707140b230b1302130b52082b7b38791b521b59253607275327032)) = box20987_15_gram71_run32 := by decide +kernel

private def box20987_15_gram71_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_15_gram71_run32.bind (run row20987Orientation.signs 32 0x93b8b38797b521b57532703287b1b1302130b520b3203210b38721b55021b27071402130b5203210703287b198215021b2302130321082b7b38791b521b5736491739253))).map Grid.toRows)
private def box20987_15_gram71_run64 : Option (Grid 12) := box20987_15_gram71_run64Rows.map Grid.ofRows
private theorem box20987_15_gram71_run64_eq : (box20987_15_gram71_run32.bind (run row20987Orientation.signs 32 0x93b8b38797b521b57532703287b1b1302130b520b3203210b38721b55021b27071402130b5203210703287b198215021b2302130321082b7b38791b521b5736491739253)) = box20987_15_gram71_run64 := by decide +kernel

private def box20987_15_gram71_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_15_gram71_run64.bind (run row20987Orientation.signs 2 0x93b8b387))).map Grid.toRows)
private def box20987_15_gram71_run96 : Option (Grid 12) := box20987_15_gram71_run96Rows.map Grid.ofRows
private theorem box20987_15_gram71_run96_eq : (box20987_15_gram71_run64.bind (run row20987Orientation.signs 2 0x93b8b387)) = box20987_15_gram71_run96 := by decide +kernel

private theorem box20987_15_gram71_run : box20987_15_gram70_left.bind (run row20987Orientation.signs 98 0x93b8b38797b521b57532703287b1b1302130b520b3203210b38721b55021b27071402130b5203210703287b198215021b2302130321082b7b38791b521b573649173925382b1b2706340b230b1302130b520b320321093b8b38797b521b5703287b19821502132b0b2707140b230b1302130b52082b7b38791b521b5925360727532703287b182b1502132b0b230b130b52093b8b38721b587b19871b230b130b520b38791b587b1b230b130b320b38793b697b592b587b196b182b0b370b270b130b520) = box20987_15_gram71_run96 :=
  run_from_eq row20987Orientation.signs 32 66 0x93b8b38797b521b57532703287b1b1302130b520b3203210b38721b55021b27071402130b5203210703287b198215021b2302130321082b7b38791b521b573649173925382b1b2706340b230b1302130b520b320321093b8b38797b521b5703287b19821502132b0b2707140b230b1302130b52082b7b38791b521b5925360727532703287b182b1502132b0b230b130b52093b8b38721b587b19871b230b130b520b38791b587b1b230b130b320b38793b697b592b587b196b182b0b370b270b130b520 box20987_15_gram71_run0_eq (run_from_eq row20987Orientation.signs 32 34 0x93b8b38797b521b57532703287b1b1302130b520b3203210b38721b55021b27071402130b5203210703287b198215021b2302130321082b7b38791b521b573649173925382b1b2706340b230b1302130b520b320321093b8b38797b521b5703287b19821502132b0b2707140b230b1302130b52082b7b38791b521b59253607275327032 box20987_15_gram71_run32_eq (run_from_eq row20987Orientation.signs 32 2 0x93b8b38797b521b57532703287b1b1302130b520b3203210b38721b55021b27071402130b5203210703287b198215021b2302130321082b7b38791b521b5736491739253 box20987_15_gram71_run64_eq (box20987_15_gram71_run96_eq)))

private def box20987_15_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_15_gram71_run96 0 0 0 7 (115573717561167) false).map Grid.toRows)
private def box20987_15_gram71_left : Option (Grid 12) := box20987_15_gram71_leftRows.map Grid.ofRows
private theorem box20987_15_gram71_left_eq : splitChild? row20987Orientation.signs box20987_15_gram71_run96 0 0 0 7 (115573717561167) false = box20987_15_gram71_left := by decide +kernel

private def box20987_15_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_15_gram71_run96 0 0 0 7 (115573717561167) true).map Grid.toRows)
private def box20987_15_gram71_right : Option (Grid 12) := box20987_15_gram71_rightRows.map Grid.ofRows
private theorem box20987_15_gram71_right_eq : splitChild? row20987Orientation.signs box20987_15_gram71_run96 0 0 0 7 (115573717561167) true = box20987_15_gram71_right := by decide +kernel

private def box20987_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_15_gram71_left.bind (run row20987Orientation.signs 16 0x807487b17140843070b880b78173807387b1b130b1758173b370734071407130))).map Grid.toRows)
private def box20987_15_gram72_run0 : Option (Grid 12) := box20987_15_gram72_run0Rows.map Grid.ofRows
private theorem box20987_15_gram72_run0_eq : (box20987_15_gram71_left.bind (run row20987Orientation.signs 16 0x807487b17140843070b880b78173807387b1b130b1758173b370734071407130)) = box20987_15_gram72_run0 := by decide +kernel

private theorem box20987_15_gram72_run : box20987_15_gram71_left.bind (run row20987Orientation.signs 16 0x807487b17140843070b880b78173807387b1b130b1758173b370734071407130) = box20987_15_gram72_run0 :=
  box20987_15_gram72_run0_eq

def box20987_15_gram72 : Tree 12 := .close 16 0x807487b17140843070b880b78173807387b1b130b1758173b370734071407130
private theorem box20987_15_gram72_checked : box20987_15_gram72.checkToFrom row20987Orientation.signs (fun _ => false) box20987_15_gram71_left = true :=
  Tree.checkToFrom_close_eq box20987_15_gram72_run (by decide +kernel)

private def box20987_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_15_gram71_right.bind (run row20987Orientation.signs 32 0x71a6a176a195a785a58487b385738473917397537182b3728732753287b1537171408430b230b1302130b3205410321085b993b8a79882b780b750b7b387b287a48697b5a79584738273817321738073a7639753b5327532703287b186b15371982193215021b670b370b270327086406340714061408430b230b13021303210a3b893b882b780b7b38791b5827391738173217380739753925371436072b5327532703287b1b370b270327076407140b230b1307130213073203210))).map Grid.toRows)
private def box20987_15_gram73_run0 : Option (Grid 12) := box20987_15_gram73_run0Rows.map Grid.ofRows
private theorem box20987_15_gram73_run0_eq : (box20987_15_gram71_right.bind (run row20987Orientation.signs 32 0x71a6a176a195a785a58487b385738473917397537182b3728732753287b1537171408430b230b1302130b3205410321085b993b8a79882b780b750b7b387b287a48697b5a79584738273817321738073a7639753b5327532703287b186b15371982193215021b670b370b270327086406340714061408430b230b13021303210a3b893b882b780b7b38791b5827391738173217380739753925371436072b5327532703287b1b370b270327076407140b230b1307130213073203210)) = box20987_15_gram73_run0 := by decide +kernel

private def box20987_15_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_15_gram73_run0.bind (run row20987Orientation.signs 32 0x71a6a176a195a785a58487b385738473917397537182b3728732753287b1537171408430b230b1302130b3205410321085b993b8a79882b780b750b7b387b287a48697b5a79584738273817321738073a7639753b5327532703287b186b15371982193215021b670b370b270327086406340714061408430b230b130))).map Grid.toRows)
private def box20987_15_gram73_run32 : Option (Grid 12) := box20987_15_gram73_run32Rows.map Grid.ofRows
private theorem box20987_15_gram73_run32_eq : (box20987_15_gram73_run0.bind (run row20987Orientation.signs 32 0x71a6a176a195a785a58487b385738473917397537182b3728732753287b1537171408430b230b1302130b3205410321085b993b8a79882b780b750b7b387b287a48697b5a79584738273817321738073a7639753b5327532703287b186b15371982193215021b670b370b270327086406340714061408430b230b130)) = box20987_15_gram73_run32 := by decide +kernel

private def box20987_15_gram73_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_15_gram73_run32.bind (run row20987Orientation.signs 30 0x71a6a176a195a785a58487b385738473917397537182b3728732753287b1537171408430b230b1302130b3205410321085b993b8a79882b780b750b7))).map Grid.toRows)
private def box20987_15_gram73_run64 : Option (Grid 12) := box20987_15_gram73_run64Rows.map Grid.ofRows
private theorem box20987_15_gram73_run64_eq : (box20987_15_gram73_run32.bind (run row20987Orientation.signs 30 0x71a6a176a195a785a58487b385738473917397537182b3728732753287b1537171408430b230b1302130b3205410321085b993b8a79882b780b750b7)) = box20987_15_gram73_run64 := by decide +kernel

private theorem box20987_15_gram73_run : box20987_15_gram71_right.bind (run row20987Orientation.signs 94 0x71a6a176a195a785a58487b385738473917397537182b3728732753287b1537171408430b230b1302130b3205410321085b993b8a79882b780b750b7b387b287a48697b5a79584738273817321738073a7639753b5327532703287b186b15371982193215021b670b370b270327086406340714061408430b230b13021303210a3b893b882b780b7b38791b5827391738173217380739753925371436072b5327532703287b1b370b270327076407140b230b1307130213073203210) = box20987_15_gram73_run64 :=
  run_from_eq row20987Orientation.signs 32 62 0x71a6a176a195a785a58487b385738473917397537182b3728732753287b1537171408430b230b1302130b3205410321085b993b8a79882b780b750b7b387b287a48697b5a79584738273817321738073a7639753b5327532703287b186b15371982193215021b670b370b270327086406340714061408430b230b13021303210a3b893b882b780b7b38791b5827391738173217380739753925371436072b5327532703287b1b370b270327076407140b230b1307130213073203210 box20987_15_gram73_run0_eq (run_from_eq row20987Orientation.signs 32 30 0x71a6a176a195a785a58487b385738473917397537182b3728732753287b1537171408430b230b1302130b3205410321085b993b8a79882b780b750b7b387b287a48697b5a79584738273817321738073a7639753b5327532703287b186b15371982193215021b670b370b270327086406340714061408430b230b130 box20987_15_gram73_run32_eq (box20987_15_gram73_run64_eq))

def box20987_15_gram73 : Tree 12 := .close 94 0x71a6a176a195a785a58487b385738473917397537182b3728732753287b1537171408430b230b1302130b3205410321085b993b8a79882b780b750b7b387b287a48697b5a79584738273817321738073a7639753b5327532703287b186b15371982193215021b670b370b270327086406340714061408430b230b13021303210a3b893b882b780b7b38791b5827391738173217380739753925371436072b5327532703287b1b370b270327076407140b230b1307130213073203210
private theorem box20987_15_gram73_checked : box20987_15_gram73.checkToFrom row20987Orientation.signs (fun _ => false) box20987_15_gram71_right = true :=
  Tree.checkToFrom_close_eq box20987_15_gram73_run (by decide +kernel)

def box20987_15_gram71 : Tree 12 := .split 98 0x93b8b38797b521b57532703287b1b1302130b520b3203210b38721b55021b27071402130b5203210703287b198215021b2302130321082b7b38791b521b573649173925382b1b2706340b230b1302130b520b320321093b8b38797b521b5703287b19821502132b0b2707140b230b1302130b52082b7b38791b521b5925360727532703287b182b1502132b0b230b130b52093b8b38721b587b19871b230b130b520b38791b587b1b230b130b320b38793b697b592b587b196b182b0b370b270b130b520 0 7 (115573717561167) box20987_15_gram72 box20987_15_gram73
private theorem box20987_15_gram71_checked : box20987_15_gram71.checkToFrom row20987Orientation.signs (fun _ => false) box20987_15_gram70_left = true :=
  Tree.checkToFrom_split_eq box20987_15_gram71_run box20987_15_gram71_left_eq box20987_15_gram71_right_eq box20987_15_gram72_checked box20987_15_gram73_checked

private def box20987_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_15_gram70_right.bind (run row20987Orientation.signs 28 0xb052b2515021b2302130b1203210b38787b521b5b152b532753285b1b251b521b2302130321085b9b38721b58573b53287b1b230b130b320))).map Grid.toRows)
private def box20987_15_gram74_run0 : Option (Grid 12) := box20987_15_gram74_run0Rows.map Grid.ofRows
private theorem box20987_15_gram74_run0_eq : (box20987_15_gram70_right.bind (run row20987Orientation.signs 28 0xb052b2515021b2302130b1203210b38787b521b5b152b532753285b1b251b521b2302130321085b9b38721b58573b53287b1b230b130b320)) = box20987_15_gram74_run0 := by decide +kernel

private theorem box20987_15_gram74_run : box20987_15_gram70_right.bind (run row20987Orientation.signs 28 0xb052b2515021b2302130b1203210b38787b521b5b152b532753285b1b251b521b2302130321085b9b38721b58573b53287b1b230b130b320) = box20987_15_gram74_run0 :=
  box20987_15_gram74_run0_eq

def box20987_15_gram74 : Tree 12 := .close 28 0xb052b2515021b2302130b1203210b38787b521b5b152b532753285b1b251b521b2302130321085b9b38721b58573b53287b1b230b130b320
private theorem box20987_15_gram74_checked : box20987_15_gram74.checkToFrom row20987Orientation.signs (fun _ => false) box20987_15_gram70_right = true :=
  Tree.checkToFrom_close_eq box20987_15_gram74_run (by decide +kernel)

def box20987_15_gram70 : Tree 12 := .split 25 0xb375b175917570325021b370b270327071402130753270323270736470323270634087532153b67260727032327076407320 0 11 (193241383742949) box20987_15_gram71 box20987_15_gram74
private theorem box20987_15_gram70_checked : box20987_15_gram70.checkToFrom row20987Orientation.signs (fun _ => false) box20987_15_gram68_right = true :=
  Tree.checkToFrom_split_eq box20987_15_gram70_run box20987_15_gram70_left_eq box20987_15_gram70_right_eq box20987_15_gram71_checked box20987_15_gram74_checked

def box20987_15_gram68 : Tree 12 := .split 1 0xb640 0 7 (104761215295874) box20987_15_gram69 box20987_15_gram70
theorem box20987_15_gram68_checked : box20987_15_gram68.checkToFrom row20987Orientation.signs (fun _ => false) box20987_15_gram56_right = true :=
  Tree.checkToFrom_split_eq box20987_15_gram68_run box20987_15_gram68_left_eq box20987_15_gram68_right_eq box20987_15_gram69_checked box20987_15_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
