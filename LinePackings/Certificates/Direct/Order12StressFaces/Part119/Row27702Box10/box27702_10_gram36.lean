module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box10.Bounds

/-! # Gram checks for row 27702 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27702_10_gram36_run : box27702_10_gram35_left.bind (run row27702Orientation.signs 0 0x0) = box27702_10_gram35_left :=
  run_from_zero row27702Orientation.signs 0 box27702_10_gram35_left

private def box27702_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram35_left 0 0 3 11 (-88190367631730) false).map Grid.toRows)
private def box27702_10_gram36_left : Option (Grid 12) := box27702_10_gram36_leftRows.map Grid.ofRows
private theorem box27702_10_gram36_left_eq : splitChild? row27702Orientation.signs box27702_10_gram35_left 0 0 3 11 (-88190367631730) false = box27702_10_gram36_left := by decide +kernel

private def box27702_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram35_left 0 0 3 11 (-88190367631730) true).map Grid.toRows)
private def box27702_10_gram36_right : Option (Grid 12) := box27702_10_gram36_rightRows.map Grid.ofRows
private theorem box27702_10_gram36_right_eq : splitChild? row27702Orientation.signs box27702_10_gram35_left 0 0 3 11 (-88190367631730) true = box27702_10_gram36_right := by decide +kernel

private def box27702_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram36_left.bind (run row27702Orientation.signs 3 0x63b9a3b8ba53))).map Grid.toRows)
private def box27702_10_gram37_run0 : Option (Grid 12) := box27702_10_gram37_run0Rows.map Grid.ofRows
private theorem box27702_10_gram37_run0_eq : (box27702_10_gram36_left.bind (run row27702Orientation.signs 3 0x63b9a3b8ba53)) = box27702_10_gram37_run0 := by decide +kernel

private theorem box27702_10_gram37_run : box27702_10_gram36_left.bind (run row27702Orientation.signs 3 0x63b9a3b8ba53) = box27702_10_gram37_run0 :=
  box27702_10_gram37_run0_eq

private def box27702_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram37_run0 0 0 1 11 (44918269715655) false).map Grid.toRows)
private def box27702_10_gram37_left : Option (Grid 12) := box27702_10_gram37_leftRows.map Grid.ofRows
private theorem box27702_10_gram37_left_eq : splitChild? row27702Orientation.signs box27702_10_gram37_run0 0 0 1 11 (44918269715655) false = box27702_10_gram37_left := by decide +kernel

private def box27702_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram37_run0 0 0 1 11 (44918269715655) true).map Grid.toRows)
private def box27702_10_gram37_right : Option (Grid 12) := box27702_10_gram37_rightRows.map Grid.ofRows
private theorem box27702_10_gram37_right_eq : splitChild? row27702Orientation.signs box27702_10_gram37_run0 0 0 1 11 (44918269715655) true = box27702_10_gram37_right := by decide +kernel

private def box27702_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram37_left.bind (run row27702Orientation.signs 5 0x321021b0b031b04343b1))).map Grid.toRows)
private def box27702_10_gram38_run0 : Option (Grid 12) := box27702_10_gram38_run0Rows.map Grid.ofRows
private theorem box27702_10_gram38_run0_eq : (box27702_10_gram37_left.bind (run row27702Orientation.signs 5 0x321021b0b031b04343b1)) = box27702_10_gram38_run0 := by decide +kernel

private theorem box27702_10_gram38_run : box27702_10_gram37_left.bind (run row27702Orientation.signs 5 0x321021b0b031b04343b1) = box27702_10_gram38_run0 :=
  box27702_10_gram38_run0_eq

private def box27702_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram38_run0 0 0 3 11 (-108133919378904) false).map Grid.toRows)
private def box27702_10_gram38_left : Option (Grid 12) := box27702_10_gram38_leftRows.map Grid.ofRows
private theorem box27702_10_gram38_left_eq : splitChild? row27702Orientation.signs box27702_10_gram38_run0 0 0 3 11 (-108133919378904) false = box27702_10_gram38_left := by decide +kernel

private def box27702_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram38_run0 0 0 3 11 (-108133919378904) true).map Grid.toRows)
private def box27702_10_gram38_right : Option (Grid 12) := box27702_10_gram38_rightRows.map Grid.ofRows
private theorem box27702_10_gram38_right_eq : splitChild? row27702Orientation.signs box27702_10_gram38_run0 0 0 3 11 (-108133919378904) true = box27702_10_gram38_right := by decide +kernel

private def box27702_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram38_left.bind (run row27702Orientation.signs 32 0x943143212130321042a7a4b391b3a28343b282b142b132b1b261b32121303210613232b1b261213032108163613286b13261213032106132326121b082b661b38193b263b2613210619491b361b321b063b9a3b891b898b364b3ba53b031))).map Grid.toRows)
private def box27702_10_gram39_run0 : Option (Grid 12) := box27702_10_gram39_run0Rows.map Grid.ofRows
private theorem box27702_10_gram39_run0_eq : (box27702_10_gram38_left.bind (run row27702Orientation.signs 32 0x943143212130321042a7a4b391b3a28343b282b142b132b1b261b32121303210613232b1b261213032108163613286b13261213032106132326121b082b661b38193b263b2613210619491b361b321b063b9a3b891b898b364b3ba53b031)) = box27702_10_gram39_run0 := by decide +kernel

private def box27702_10_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram39_run0.bind (run row27702Orientation.signs 15 0x943143212130321042a7a4b391b3a28343b282b142b132b1b261b3212130))).map Grid.toRows)
private def box27702_10_gram39_run32 : Option (Grid 12) := box27702_10_gram39_run32Rows.map Grid.ofRows
private theorem box27702_10_gram39_run32_eq : (box27702_10_gram39_run0.bind (run row27702Orientation.signs 15 0x943143212130321042a7a4b391b3a28343b282b142b132b1b261b3212130)) = box27702_10_gram39_run32 := by decide +kernel

private theorem box27702_10_gram39_run : box27702_10_gram38_left.bind (run row27702Orientation.signs 47 0x943143212130321042a7a4b391b3a28343b282b142b132b1b261b32121303210613232b1b261213032108163613286b13261213032106132326121b082b661b38193b263b2613210619491b361b321b063b9a3b891b898b364b3ba53b031) = box27702_10_gram39_run32 :=
  run_from_eq row27702Orientation.signs 32 15 0x943143212130321042a7a4b391b3a28343b282b142b132b1b261b32121303210613232b1b261213032108163613286b13261213032106132326121b082b661b38193b263b2613210619491b361b321b063b9a3b891b898b364b3ba53b031 box27702_10_gram39_run0_eq (box27702_10_gram39_run32_eq)

def box27702_10_gram39 : Tree 12 := .close 47 0x943143212130321042a7a4b391b3a28343b282b142b132b1b261b32121303210613232b1b261213032108163613286b13261213032106132326121b082b661b38193b263b2613210619491b361b321b063b9a3b891b898b364b3ba53b031
private theorem box27702_10_gram39_checked : box27702_10_gram39.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram38_left = true :=
  Tree.checkToFrom_close_eq box27702_10_gram39_run (by decide +kernel)

private def box27702_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram38_right.bind (run row27702Orientation.signs 13 0x312032b6b263b26121b0b21063b9619464b391b3914343b1b031))).map Grid.toRows)
private def box27702_10_gram40_run0 : Option (Grid 12) := box27702_10_gram40_run0Rows.map Grid.ofRows
private theorem box27702_10_gram40_run0_eq : (box27702_10_gram38_right.bind (run row27702Orientation.signs 13 0x312032b6b263b26121b0b21063b9619464b391b3914343b1b031)) = box27702_10_gram40_run0 := by decide +kernel

private theorem box27702_10_gram40_run : box27702_10_gram38_right.bind (run row27702Orientation.signs 13 0x312032b6b263b26121b0b21063b9619464b391b3914343b1b031) = box27702_10_gram40_run0 :=
  box27702_10_gram40_run0_eq

def box27702_10_gram40 : Tree 12 := .close 13 0x312032b6b263b26121b0b21063b9619464b391b3914343b1b031
private theorem box27702_10_gram40_checked : box27702_10_gram40.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram38_right = true :=
  Tree.checkToFrom_close_eq box27702_10_gram40_run (by decide +kernel)

def box27702_10_gram38 : Tree 12 := .split 5 0x321021b0b031b04343b1 3 11 (-108133919378904) box27702_10_gram39 box27702_10_gram40
private theorem box27702_10_gram38_checked : box27702_10_gram38.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram37_left = true :=
  Tree.checkToFrom_split_eq box27702_10_gram38_run box27702_10_gram38_left_eq box27702_10_gram38_right_eq box27702_10_gram39_checked box27702_10_gram40_checked

private def box27702_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram37_right.bind (run row27702Orientation.signs 1 0xb041))).map Grid.toRows)
private def box27702_10_gram41_run0 : Option (Grid 12) := box27702_10_gram41_run0Rows.map Grid.ofRows
private theorem box27702_10_gram41_run0_eq : (box27702_10_gram37_right.bind (run row27702Orientation.signs 1 0xb041)) = box27702_10_gram41_run0 := by decide +kernel

private theorem box27702_10_gram41_run : box27702_10_gram37_right.bind (run row27702Orientation.signs 1 0xb041) = box27702_10_gram41_run0 :=
  box27702_10_gram41_run0_eq

private def box27702_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram41_run0 0 0 3 11 (-108133919378904) false).map Grid.toRows)
private def box27702_10_gram41_left : Option (Grid 12) := box27702_10_gram41_leftRows.map Grid.ofRows
private theorem box27702_10_gram41_left_eq : splitChild? row27702Orientation.signs box27702_10_gram41_run0 0 0 3 11 (-108133919378904) false = box27702_10_gram41_left := by decide +kernel

private def box27702_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram41_run0 0 0 3 11 (-108133919378904) true).map Grid.toRows)
private def box27702_10_gram41_right : Option (Grid 12) := box27702_10_gram41_rightRows.map Grid.ofRows
private theorem box27702_10_gram41_right_eq : splitChild? row27702Orientation.signs box27702_10_gram41_run0 0 0 3 11 (-108133919378904) true = box27702_10_gram41_right := by decide +kernel

private def box27702_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram41_left.bind (run row27702Orientation.signs 5 0x63b9a3b898b361b3ba53))).map Grid.toRows)
private def box27702_10_gram42_run0 : Option (Grid 12) := box27702_10_gram42_run0Rows.map Grid.ofRows
private theorem box27702_10_gram42_run0_eq : (box27702_10_gram41_left.bind (run row27702Orientation.signs 5 0x63b9a3b898b361b3ba53)) = box27702_10_gram42_run0 := by decide +kernel

private theorem box27702_10_gram42_run : box27702_10_gram41_left.bind (run row27702Orientation.signs 5 0x63b9a3b898b361b3ba53) = box27702_10_gram42_run0 :=
  box27702_10_gram42_run0_eq

private def box27702_10_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram42_run0 0 0 1 11 (55174545141358) false).map Grid.toRows)
private def box27702_10_gram42_left : Option (Grid 12) := box27702_10_gram42_leftRows.map Grid.ofRows
private theorem box27702_10_gram42_left_eq : splitChild? row27702Orientation.signs box27702_10_gram42_run0 0 0 1 11 (55174545141358) false = box27702_10_gram42_left := by decide +kernel

private def box27702_10_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram42_run0 0 0 1 11 (55174545141358) true).map Grid.toRows)
private def box27702_10_gram42_right : Option (Grid 12) := box27702_10_gram42_rightRows.map Grid.ofRows
private theorem box27702_10_gram42_right_eq : splitChild? row27702Orientation.signs box27702_10_gram42_run0 0 0 1 11 (55174545141358) true = box27702_10_gram42_right := by decide +kernel

private def box27702_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram42_left.bind (run row27702Orientation.signs 31 0x32a5a274a4b3ba53a47253b142b1532121b0321042a7a25352b1b261326152b021b061b3b263b261321061b991b321b0a4b891b8849384b143b150b1b031))).map Grid.toRows)
private def box27702_10_gram43_run0 : Option (Grid 12) := box27702_10_gram43_run0Rows.map Grid.ofRows
private theorem box27702_10_gram43_run0_eq : (box27702_10_gram42_left.bind (run row27702Orientation.signs 31 0x32a5a274a4b3ba53a47253b142b1532121b0321042a7a25352b1b261326152b021b061b3b263b261321061b991b321b0a4b891b8849384b143b150b1b031)) = box27702_10_gram43_run0 := by decide +kernel

private theorem box27702_10_gram43_run : box27702_10_gram42_left.bind (run row27702Orientation.signs 31 0x32a5a274a4b3ba53a47253b142b1532121b0321042a7a25352b1b261326152b021b061b3b263b261321061b991b321b0a4b891b8849384b143b150b1b031) = box27702_10_gram43_run0 :=
  box27702_10_gram43_run0_eq

def box27702_10_gram43 : Tree 12 := .close 31 0x32a5a274a4b3ba53a47253b142b1532121b0321042a7a25352b1b261326152b021b061b3b263b261321061b991b321b0a4b891b8849384b143b150b1b031
private theorem box27702_10_gram43_checked : box27702_10_gram43.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram42_left = true :=
  Tree.checkToFrom_close_eq box27702_10_gram43_run (by decide +kernel)

private def box27702_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram42_right.bind (run row27702Orientation.signs 1 0xb041))).map Grid.toRows)
private def box27702_10_gram44_run0 : Option (Grid 12) := box27702_10_gram44_run0Rows.map Grid.ofRows
private theorem box27702_10_gram44_run0_eq : (box27702_10_gram42_right.bind (run row27702Orientation.signs 1 0xb041)) = box27702_10_gram44_run0 := by decide +kernel

private theorem box27702_10_gram44_run : box27702_10_gram42_right.bind (run row27702Orientation.signs 1 0xb041) = box27702_10_gram44_run0 :=
  box27702_10_gram44_run0_eq

private def box27702_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram44_run0 0 0 3 11 (-118105695252491) false).map Grid.toRows)
private def box27702_10_gram44_left : Option (Grid 12) := box27702_10_gram44_leftRows.map Grid.ofRows
private theorem box27702_10_gram44_left_eq : splitChild? row27702Orientation.signs box27702_10_gram44_run0 0 0 3 11 (-118105695252491) false = box27702_10_gram44_left := by decide +kernel

private def box27702_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_10_gram44_run0 0 0 3 11 (-118105695252491) true).map Grid.toRows)
private def box27702_10_gram44_right : Option (Grid 12) := box27702_10_gram44_rightRows.map Grid.ofRows
private theorem box27702_10_gram44_right_eq : splitChild? row27702Orientation.signs box27702_10_gram44_run0 0 0 3 11 (-118105695252491) true = box27702_10_gram44_right := by decide +kernel

private def box27702_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram44_left.bind (run row27702Orientation.signs 32 0xa274a472a2b142b1b26121b0a4b842a7a4b3a2b361b38493b263ba5353b143b1b2615341b490321061b991b361b3908354b143b180b121b0549063b9a3b891b8a1b598b381b39083ba5380b150b1b031))).map Grid.toRows)
private def box27702_10_gram45_run0 : Option (Grid 12) := box27702_10_gram45_run0Rows.map Grid.ofRows
private theorem box27702_10_gram45_run0_eq : (box27702_10_gram44_left.bind (run row27702Orientation.signs 32 0xa274a472a2b142b1b26121b0a4b842a7a4b3a2b361b38493b263ba5353b143b1b2615341b490321061b991b361b3908354b143b180b121b0549063b9a3b891b8a1b598b381b39083ba5380b150b1b031)) = box27702_10_gram45_run0 := by decide +kernel

private def box27702_10_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram45_run0.bind (run row27702Orientation.signs 8 0xa274a472a2b142b1b26121b0a4b842a7))).map Grid.toRows)
private def box27702_10_gram45_run32 : Option (Grid 12) := box27702_10_gram45_run32Rows.map Grid.ofRows
private theorem box27702_10_gram45_run32_eq : (box27702_10_gram45_run0.bind (run row27702Orientation.signs 8 0xa274a472a2b142b1b26121b0a4b842a7)) = box27702_10_gram45_run32 := by decide +kernel

private theorem box27702_10_gram45_run : box27702_10_gram44_left.bind (run row27702Orientation.signs 40 0xa274a472a2b142b1b26121b0a4b842a7a4b3a2b361b38493b263ba5353b143b1b2615341b490321061b991b361b3908354b143b180b121b0549063b9a3b891b8a1b598b381b39083ba5380b150b1b031) = box27702_10_gram45_run32 :=
  run_from_eq row27702Orientation.signs 32 8 0xa274a472a2b142b1b26121b0a4b842a7a4b3a2b361b38493b263ba5353b143b1b2615341b490321061b991b361b3908354b143b180b121b0549063b9a3b891b8a1b598b381b39083ba5380b150b1b031 box27702_10_gram45_run0_eq (box27702_10_gram45_run32_eq)

def box27702_10_gram45 : Tree 12 := .close 40 0xa274a472a2b142b1b26121b0a4b842a7a4b3a2b361b38493b263ba5353b143b1b2615341b490321061b991b361b3908354b143b180b121b0549063b9a3b891b8a1b598b381b39083ba5380b150b1b031
private theorem box27702_10_gram45_checked : box27702_10_gram45.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram44_left = true :=
  Tree.checkToFrom_close_eq box27702_10_gram45_run (by decide +kernel)

private def box27702_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram44_right.bind (run row27702Orientation.signs 14 0xb42042a7a2b1b26121b0a1b561b565b3a4b3ba5353b143b140b1b031))).map Grid.toRows)
private def box27702_10_gram46_run0 : Option (Grid 12) := box27702_10_gram46_run0Rows.map Grid.ofRows
private theorem box27702_10_gram46_run0_eq : (box27702_10_gram44_right.bind (run row27702Orientation.signs 14 0xb42042a7a2b1b26121b0a1b561b565b3a4b3ba5353b143b140b1b031)) = box27702_10_gram46_run0 := by decide +kernel

private theorem box27702_10_gram46_run : box27702_10_gram44_right.bind (run row27702Orientation.signs 14 0xb42042a7a2b1b26121b0a1b561b565b3a4b3ba5353b143b140b1b031) = box27702_10_gram46_run0 :=
  box27702_10_gram46_run0_eq

def box27702_10_gram46 : Tree 12 := .close 14 0xb42042a7a2b1b26121b0a1b561b565b3a4b3ba5353b143b140b1b031
private theorem box27702_10_gram46_checked : box27702_10_gram46.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram44_right = true :=
  Tree.checkToFrom_close_eq box27702_10_gram46_run (by decide +kernel)

def box27702_10_gram44 : Tree 12 := .split 1 0xb041 3 11 (-118105695252491) box27702_10_gram45 box27702_10_gram46
private theorem box27702_10_gram44_checked : box27702_10_gram44.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram42_right = true :=
  Tree.checkToFrom_split_eq box27702_10_gram44_run box27702_10_gram44_left_eq box27702_10_gram44_right_eq box27702_10_gram45_checked box27702_10_gram46_checked

def box27702_10_gram42 : Tree 12 := .split 5 0x63b9a3b898b361b3ba53 1 11 (55174545141358) box27702_10_gram43 box27702_10_gram44
private theorem box27702_10_gram42_checked : box27702_10_gram42.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram41_left = true :=
  Tree.checkToFrom_split_eq box27702_10_gram42_run box27702_10_gram42_left_eq box27702_10_gram42_right_eq box27702_10_gram43_checked box27702_10_gram44_checked

private def box27702_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram41_right.bind (run row27702Orientation.signs 32 0x42a7a295a985a27498b395b3a4b39283856343b2a972a4729742ba3286b185b165b153b143b182b152b142b132b1b261b2319231b3212130321042a791b68163a253b132613252b132b15361b26121303210a4b8a295ba859283613286b185b184b182b152b1b261326121303210a9b88163613286b132612130321082635263816321635261326121b0321065b361b38563b26121b063b961b598b365b361b3a95353b1b031))).map Grid.toRows)
private def box27702_10_gram47_run0 : Option (Grid 12) := box27702_10_gram47_run0Rows.map Grid.ofRows
private theorem box27702_10_gram47_run0_eq : (box27702_10_gram41_right.bind (run row27702Orientation.signs 32 0x42a7a295a985a27498b395b3a4b39283856343b2a972a4729742ba3286b185b165b153b143b182b152b142b132b1b261b2319231b3212130321042a791b68163a253b132613252b132b15361b26121303210a4b8a295ba859283613286b185b184b182b152b1b261326121303210a9b88163613286b132612130321082635263816321635261326121b0321065b361b38563b26121b063b961b598b365b361b3a95353b1b031)) = box27702_10_gram47_run0 := by decide +kernel

private def box27702_10_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram47_run0.bind (run row27702Orientation.signs 32 0x42a7a295a985a27498b395b3a4b39283856343b2a972a4729742ba3286b185b165b153b143b182b152b142b132b1b261b2319231b3212130321042a791b68163a253b132613252b132b15361b26121303210a4b8a295ba859283613286b185b184b182b152b1))).map Grid.toRows)
private def box27702_10_gram47_run32 : Option (Grid 12) := box27702_10_gram47_run32Rows.map Grid.ofRows
private theorem box27702_10_gram47_run32_eq : (box27702_10_gram47_run0.bind (run row27702Orientation.signs 32 0x42a7a295a985a27498b395b3a4b39283856343b2a972a4729742ba3286b185b165b153b143b182b152b142b132b1b261b2319231b3212130321042a791b68163a253b132613252b132b15361b26121303210a4b8a295ba859283613286b185b184b182b152b1)) = box27702_10_gram47_run32 := by decide +kernel

private def box27702_10_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram47_run32.bind (run row27702Orientation.signs 19 0x42a7a295a985a27498b395b3a4b39283856343b2a972a4729742ba3286b185b165b153b143b1))).map Grid.toRows)
private def box27702_10_gram47_run64 : Option (Grid 12) := box27702_10_gram47_run64Rows.map Grid.ofRows
private theorem box27702_10_gram47_run64_eq : (box27702_10_gram47_run32.bind (run row27702Orientation.signs 19 0x42a7a295a985a27498b395b3a4b39283856343b2a972a4729742ba3286b185b165b153b143b1)) = box27702_10_gram47_run64 := by decide +kernel

private theorem box27702_10_gram47_run : box27702_10_gram41_right.bind (run row27702Orientation.signs 83 0x42a7a295a985a27498b395b3a4b39283856343b2a972a4729742ba3286b185b165b153b143b182b152b142b132b1b261b2319231b3212130321042a791b68163a253b132613252b132b15361b26121303210a4b8a295ba859283613286b185b184b182b152b1b261326121303210a9b88163613286b132612130321082635263816321635261326121b0321065b361b38563b26121b063b961b598b365b361b3a95353b1b031) = box27702_10_gram47_run64 :=
  run_from_eq row27702Orientation.signs 32 51 0x42a7a295a985a27498b395b3a4b39283856343b2a972a4729742ba3286b185b165b153b143b182b152b142b132b1b261b2319231b3212130321042a791b68163a253b132613252b132b15361b26121303210a4b8a295ba859283613286b185b184b182b152b1b261326121303210a9b88163613286b132612130321082635263816321635261326121b0321065b361b38563b26121b063b961b598b365b361b3a95353b1b031 box27702_10_gram47_run0_eq (run_from_eq row27702Orientation.signs 32 19 0x42a7a295a985a27498b395b3a4b39283856343b2a972a4729742ba3286b185b165b153b143b182b152b142b132b1b261b2319231b3212130321042a791b68163a253b132613252b132b15361b26121303210a4b8a295ba859283613286b185b184b182b152b1 box27702_10_gram47_run32_eq (box27702_10_gram47_run64_eq))

def box27702_10_gram47 : Tree 12 := .close 83 0x42a7a295a985a27498b395b3a4b39283856343b2a972a4729742ba3286b185b165b153b143b182b152b142b132b1b261b2319231b3212130321042a791b68163a253b132613252b132b15361b26121303210a4b8a295ba859283613286b185b184b182b152b1b261326121303210a9b88163613286b132612130321082635263816321635261326121b0321065b361b38563b26121b063b961b598b365b361b3a95353b1b031
private theorem box27702_10_gram47_checked : box27702_10_gram47.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram41_right = true :=
  Tree.checkToFrom_close_eq box27702_10_gram47_run (by decide +kernel)

def box27702_10_gram41 : Tree 12 := .split 1 0xb041 3 11 (-108133919378904) box27702_10_gram42 box27702_10_gram47
private theorem box27702_10_gram41_checked : box27702_10_gram41.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram37_right = true :=
  Tree.checkToFrom_split_eq box27702_10_gram41_run box27702_10_gram41_left_eq box27702_10_gram41_right_eq box27702_10_gram42_checked box27702_10_gram47_checked

def box27702_10_gram37 : Tree 12 := .split 3 0x63b9a3b8ba53 1 11 (44918269715655) box27702_10_gram38 box27702_10_gram41
private theorem box27702_10_gram37_checked : box27702_10_gram37.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram36_left = true :=
  Tree.checkToFrom_split_eq box27702_10_gram37_run box27702_10_gram37_left_eq box27702_10_gram37_right_eq box27702_10_gram38_checked box27702_10_gram41_checked

private def box27702_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram36_right.bind (run row27702Orientation.signs 32 0x21b992b6b26391b2913232b1b231b3212130321092b691b3b26332b1b2312130321063b9b386b26332b12130321063b9b386b26332b12130321086b963b932b6b296b38698b32130321063b992b632b6b38621b0b21086b963b9b386b09498b3b031403163b943b9b386b04343b1))).map Grid.toRows)
private def box27702_10_gram48_run0 : Option (Grid 12) := box27702_10_gram48_run0Rows.map Grid.ofRows
private theorem box27702_10_gram48_run0_eq : (box27702_10_gram36_right.bind (run row27702Orientation.signs 32 0x21b992b6b26391b2913232b1b231b3212130321092b691b3b26332b1b2312130321063b9b386b26332b12130321063b9b386b26332b12130321086b963b932b6b296b38698b32130321063b992b632b6b38621b0b21086b963b9b386b09498b3b031403163b943b9b386b04343b1)) = box27702_10_gram48_run0 := by decide +kernel

private def box27702_10_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_10_gram48_run0.bind (run row27702Orientation.signs 23 0x21b992b6b26391b2913232b1b231b3212130321092b691b3b26332b1b2312130321063b9b386b26332b121303210))).map Grid.toRows)
private def box27702_10_gram48_run32 : Option (Grid 12) := box27702_10_gram48_run32Rows.map Grid.ofRows
private theorem box27702_10_gram48_run32_eq : (box27702_10_gram48_run0.bind (run row27702Orientation.signs 23 0x21b992b6b26391b2913232b1b231b3212130321092b691b3b26332b1b2312130321063b9b386b26332b121303210)) = box27702_10_gram48_run32 := by decide +kernel

private theorem box27702_10_gram48_run : box27702_10_gram36_right.bind (run row27702Orientation.signs 55 0x21b992b6b26391b2913232b1b231b3212130321092b691b3b26332b1b2312130321063b9b386b26332b12130321063b9b386b26332b12130321086b963b932b6b296b38698b32130321063b992b632b6b38621b0b21086b963b9b386b09498b3b031403163b943b9b386b04343b1) = box27702_10_gram48_run32 :=
  run_from_eq row27702Orientation.signs 32 23 0x21b992b6b26391b2913232b1b231b3212130321092b691b3b26332b1b2312130321063b9b386b26332b12130321063b9b386b26332b12130321086b963b932b6b296b38698b32130321063b992b632b6b38621b0b21086b963b9b386b09498b3b031403163b943b9b386b04343b1 box27702_10_gram48_run0_eq (box27702_10_gram48_run32_eq)

def box27702_10_gram48 : Tree 12 := .close 55 0x21b992b6b26391b2913232b1b231b3212130321092b691b3b26332b1b2312130321063b9b386b26332b12130321063b9b386b26332b12130321086b963b932b6b296b38698b32130321063b992b632b6b38621b0b21086b963b9b386b09498b3b031403163b943b9b386b04343b1
private theorem box27702_10_gram48_checked : box27702_10_gram48.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram36_right = true :=
  Tree.checkToFrom_close_eq box27702_10_gram48_run (by decide +kernel)

def box27702_10_gram36 : Tree 12 := .split 0 0x0 3 11 (-88190367631730) box27702_10_gram37 box27702_10_gram48
theorem box27702_10_gram36_checked : box27702_10_gram36.checkToFrom row27702Orientation.signs (fun _ => false) box27702_10_gram35_left = true :=
  Tree.checkToFrom_split_eq box27702_10_gram36_run box27702_10_gram36_left_eq box27702_10_gram36_right_eq box27702_10_gram37_checked box27702_10_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
