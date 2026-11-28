module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box12.Bounds

/-! # Gram checks for row 27696 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27696_12_gram68_run : box27696_12_gram10_right.bind (run row27696Orientation.signs 0 0x0) = box27696_12_gram10_right :=
  run_from_zero row27696Orientation.signs 0 box27696_12_gram10_right

private def box27696_12_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram10_right 0 0 7 11 (-68680243777023) false).map Grid.toRows)
private def box27696_12_gram68_left : Option (Grid 12) := box27696_12_gram68_leftRows.map Grid.ofRows
private theorem box27696_12_gram68_left_eq : splitChild? row27696Orientation.signs box27696_12_gram10_right 0 0 7 11 (-68680243777023) false = box27696_12_gram68_left := by decide +kernel

private def box27696_12_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram10_right 0 0 7 11 (-68680243777023) true).map Grid.toRows)
private def box27696_12_gram68_right : Option (Grid 12) := box27696_12_gram68_rightRows.map Grid.ofRows
private theorem box27696_12_gram68_right_eq : splitChild? row27696Orientation.signs box27696_12_gram10_right 0 0 7 11 (-68680243777023) true = box27696_12_gram68_right := by decide +kernel

private def box27696_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram68_left.bind (run row27696Orientation.signs 2 0xb365b576))).map Grid.toRows)
private def box27696_12_gram69_run0 : Option (Grid 12) := box27696_12_gram69_run0Rows.map Grid.ofRows
private theorem box27696_12_gram69_run0_eq : (box27696_12_gram68_left.bind (run row27696Orientation.signs 2 0xb365b576)) = box27696_12_gram69_run0 := by decide +kernel

private theorem box27696_12_gram69_run : box27696_12_gram68_left.bind (run row27696Orientation.signs 2 0xb365b576) = box27696_12_gram69_run0 :=
  box27696_12_gram69_run0_eq

private def box27696_12_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram69_run0 0 0 6 7 (126846129273666) false).map Grid.toRows)
private def box27696_12_gram69_left : Option (Grid 12) := box27696_12_gram69_leftRows.map Grid.ofRows
private theorem box27696_12_gram69_left_eq : splitChild? row27696Orientation.signs box27696_12_gram69_run0 0 0 6 7 (126846129273666) false = box27696_12_gram69_left := by decide +kernel

private def box27696_12_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram69_run0 0 0 6 7 (126846129273666) true).map Grid.toRows)
private def box27696_12_gram69_right : Option (Grid 12) := box27696_12_gram69_rightRows.map Grid.ofRows
private theorem box27696_12_gram69_right_eq : splitChild? row27696Orientation.signs box27696_12_gram69_run0 0 0 6 7 (126846129273666) true = box27696_12_gram69_right := by decide +kernel

private def box27696_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram69_left.bind (run row27696Orientation.signs 2 0x75ba8576))).map Grid.toRows)
private def box27696_12_gram70_run0 : Option (Grid 12) := box27696_12_gram70_run0Rows.map Grid.ofRows
private theorem box27696_12_gram70_run0_eq : (box27696_12_gram69_left.bind (run row27696Orientation.signs 2 0x75ba8576)) = box27696_12_gram70_run0 := by decide +kernel

private theorem box27696_12_gram70_run : box27696_12_gram69_left.bind (run row27696Orientation.signs 2 0x75ba8576) = box27696_12_gram70_run0 :=
  box27696_12_gram70_run0_eq

private def box27696_12_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram70_run0 0 0 7 11 (-89179219614370) false).map Grid.toRows)
private def box27696_12_gram70_left : Option (Grid 12) := box27696_12_gram70_leftRows.map Grid.ofRows
private theorem box27696_12_gram70_left_eq : splitChild? row27696Orientation.signs box27696_12_gram70_run0 0 0 7 11 (-89179219614370) false = box27696_12_gram70_left := by decide +kernel

private def box27696_12_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram70_run0 0 0 7 11 (-89179219614370) true).map Grid.toRows)
private def box27696_12_gram70_right : Option (Grid 12) := box27696_12_gram70_rightRows.map Grid.ofRows
private theorem box27696_12_gram70_right_eq : splitChild? row27696Orientation.signs box27696_12_gram70_run0 0 0 7 11 (-89179219614370) true = box27696_12_gram70_right := by decide +kernel

private def box27696_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram70_left.bind (run row27696Orientation.signs 32 0x73b8b375321073b8b375213032102130321073b8b375b18461842130321084a7213032a9a4b7a3869276a695a3957385a47585ba75baa3b8a8b7a6b764b754b782b797b695b6b576))).map Grid.toRows)
private def box27696_12_gram71_run0 : Option (Grid 12) := box27696_12_gram71_run0Rows.map Grid.ofRows
private theorem box27696_12_gram71_run0_eq : (box27696_12_gram70_left.bind (run row27696Orientation.signs 32 0x73b8b375321073b8b375213032102130321073b8b375b18461842130321084a7213032a9a4b7a3869276a695a3957385a47585ba75baa3b8a8b7a6b764b754b782b797b695b6b576)) = box27696_12_gram71_run0 := by decide +kernel

private def box27696_12_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram71_run0.bind (run row27696Orientation.signs 4 0x73b8b375321073b8))).map Grid.toRows)
private def box27696_12_gram71_run32 : Option (Grid 12) := box27696_12_gram71_run32Rows.map Grid.ofRows
private theorem box27696_12_gram71_run32_eq : (box27696_12_gram71_run0.bind (run row27696Orientation.signs 4 0x73b8b375321073b8)) = box27696_12_gram71_run32 := by decide +kernel

private theorem box27696_12_gram71_run : box27696_12_gram70_left.bind (run row27696Orientation.signs 36 0x73b8b375321073b8b375213032102130321073b8b375b18461842130321084a7213032a9a4b7a3869276a695a3957385a47585ba75baa3b8a8b7a6b764b754b782b797b695b6b576) = box27696_12_gram71_run32 :=
  run_from_eq row27696Orientation.signs 32 4 0x73b8b375321073b8b375213032102130321073b8b375b18461842130321084a7213032a9a4b7a3869276a695a3957385a47585ba75baa3b8a8b7a6b764b754b782b797b695b6b576 box27696_12_gram71_run0_eq (box27696_12_gram71_run32_eq)

private def box27696_12_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram71_run32 0 0 6 7 (111650811434650) false).map Grid.toRows)
private def box27696_12_gram71_left : Option (Grid 12) := box27696_12_gram71_leftRows.map Grid.ofRows
private theorem box27696_12_gram71_left_eq : splitChild? row27696Orientation.signs box27696_12_gram71_run32 0 0 6 7 (111650811434650) false = box27696_12_gram71_left := by decide +kernel

private def box27696_12_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram71_run32 0 0 6 7 (111650811434650) true).map Grid.toRows)
private def box27696_12_gram71_right : Option (Grid 12) := box27696_12_gram71_rightRows.map Grid.ofRows
private theorem box27696_12_gram71_right_eq : splitChild? row27696Orientation.signs box27696_12_gram71_run32 0 0 6 7 (111650811434650) true = box27696_12_gram71_right := by decide +kernel

private def box27696_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram71_left.bind (run row27696Orientation.signs 32 0x321032b9b3a7a38692762176a3959753a9b2617286715371b2617351b3212130321063b932b9b3a7a287618771867162b2617351b3212130321032a982b7a287a3869276b176716282612130a6b797b63276))).map Grid.toRows)
private def box27696_12_gram72_run0 : Option (Grid 12) := box27696_12_gram72_run0Rows.map Grid.ofRows
private theorem box27696_12_gram72_run0_eq : (box27696_12_gram71_left.bind (run row27696Orientation.signs 32 0x321032b9b3a7a38692762176a3959753a9b2617286715371b2617351b3212130321063b932b9b3a7a287618771867162b2617351b3212130321032a982b7a287a3869276b176716282612130a6b797b63276)) = box27696_12_gram72_run0 := by decide +kernel

private def box27696_12_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram72_run0.bind (run row27696Orientation.signs 9 0x321032b9b3a7a38692762176a3959753a9b2))).map Grid.toRows)
private def box27696_12_gram72_run32 : Option (Grid 12) := box27696_12_gram72_run32Rows.map Grid.ofRows
private theorem box27696_12_gram72_run32_eq : (box27696_12_gram72_run0.bind (run row27696Orientation.signs 9 0x321032b9b3a7a38692762176a3959753a9b2)) = box27696_12_gram72_run32 := by decide +kernel

private theorem box27696_12_gram72_run : box27696_12_gram71_left.bind (run row27696Orientation.signs 41 0x321032b9b3a7a38692762176a3959753a9b2617286715371b2617351b3212130321063b932b9b3a7a287618771867162b2617351b3212130321032a982b7a287a3869276b176716282612130a6b797b63276) = box27696_12_gram72_run32 :=
  run_from_eq row27696Orientation.signs 32 9 0x321032b9b3a7a38692762176a3959753a9b2617286715371b2617351b3212130321063b932b9b3a7a287618771867162b2617351b3212130321032a982b7a287a3869276b176716282612130a6b797b63276 box27696_12_gram72_run0_eq (box27696_12_gram72_run32_eq)

def box27696_12_gram72 : Tree 12 := .close 41 0x321032b9b3a7a38692762176a3959753a9b2617286715371b2617351b3212130321063b932b9b3a7a287618771867162b2617351b3212130321032a982b7a287a3869276b176716282612130a6b797b63276
private theorem box27696_12_gram72_checked : box27696_12_gram72.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram71_left = true :=
  Tree.checkToFrom_close_eq box27696_12_gram72_run (by decide +kernel)

private def box27696_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram71_right.bind (run row27696Orientation.signs 1 0xb576))).map Grid.toRows)
private def box27696_12_gram73_run0 : Option (Grid 12) := box27696_12_gram73_run0Rows.map Grid.ofRows
private theorem box27696_12_gram73_run0_eq : (box27696_12_gram71_right.bind (run row27696Orientation.signs 1 0xb576)) = box27696_12_gram73_run0 := by decide +kernel

private theorem box27696_12_gram73_run : box27696_12_gram71_right.bind (run row27696Orientation.signs 1 0xb576) = box27696_12_gram73_run0 :=
  box27696_12_gram73_run0_eq

def box27696_12_gram73 : Tree 12 := .close 1 0xb576
private theorem box27696_12_gram73_checked : box27696_12_gram73.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram71_right = true :=
  Tree.checkToFrom_close_eq box27696_12_gram73_run (by decide +kernel)

def box27696_12_gram71 : Tree 12 := .split 36 0x73b8b375321073b8b375213032102130321073b8b375b18461842130321084a7213032a9a4b7a3869276a695a3957385a47585ba75baa3b8a8b7a6b764b754b782b797b695b6b576 6 7 (111650811434650) box27696_12_gram72 box27696_12_gram73
private theorem box27696_12_gram71_checked : box27696_12_gram71.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram70_left = true :=
  Tree.checkToFrom_split_eq box27696_12_gram71_run box27696_12_gram71_left_eq box27696_12_gram71_right_eq box27696_12_gram72_checked box27696_12_gram73_checked

private def box27696_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram70_right.bind (run row27696Orientation.signs 10 0x3210213032102130321021303276738585baa8b7))).map Grid.toRows)
private def box27696_12_gram74_run0 : Option (Grid 12) := box27696_12_gram74_run0Rows.map Grid.ofRows
private theorem box27696_12_gram74_run0_eq : (box27696_12_gram70_right.bind (run row27696Orientation.signs 10 0x3210213032102130321021303276738585baa8b7)) = box27696_12_gram74_run0 := by decide +kernel

private theorem box27696_12_gram74_run : box27696_12_gram70_right.bind (run row27696Orientation.signs 10 0x3210213032102130321021303276738585baa8b7) = box27696_12_gram74_run0 :=
  box27696_12_gram74_run0_eq

private def box27696_12_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram74_run0 0 0 6 7 (111650811434650) false).map Grid.toRows)
private def box27696_12_gram74_left : Option (Grid 12) := box27696_12_gram74_leftRows.map Grid.ofRows
private theorem box27696_12_gram74_left_eq : splitChild? row27696Orientation.signs box27696_12_gram74_run0 0 0 6 7 (111650811434650) false = box27696_12_gram74_left := by decide +kernel

private def box27696_12_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram74_run0 0 0 6 7 (111650811434650) true).map Grid.toRows)
private def box27696_12_gram74_right : Option (Grid 12) := box27696_12_gram74_rightRows.map Grid.ofRows
private theorem box27696_12_gram74_right_eq : splitChild? row27696Orientation.signs box27696_12_gram74_run0 0 0 6 7 (111650811434650) true = box27696_12_gram74_right := by decide +kernel

private def box27696_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram74_left.bind (run row27696Orientation.signs 32 0x3276217661727162736121303210718632766172716286717361213032106187718632767162867173612130321061877186327671627361213032106187327671627361213032106187327671627361213032106187327671627361213032106187327671627361213032106187327671627361213032106187716221303210327673856185213075bab5763276))).map Grid.toRows)
private def box27696_12_gram75_run0 : Option (Grid 12) := box27696_12_gram75_run0Rows.map Grid.ofRows
private theorem box27696_12_gram75_run0_eq : (box27696_12_gram74_left.bind (run row27696Orientation.signs 32 0x3276217661727162736121303210718632766172716286717361213032106187718632767162867173612130321061877186327671627361213032106187327671627361213032106187327671627361213032106187327671627361213032106187327671627361213032106187327671627361213032106187716221303210327673856185213075bab5763276)) = box27696_12_gram75_run0 := by decide +kernel

private def box27696_12_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram75_run0.bind (run row27696Orientation.signs 32 0x327621766172716273612130321071863276617271628671736121303210618771863276716286717361213032106187718632767162736121303210618732767162736121303210618732767162))).map Grid.toRows)
private def box27696_12_gram75_run32 : Option (Grid 12) := box27696_12_gram75_run32Rows.map Grid.ofRows
private theorem box27696_12_gram75_run32_eq : (box27696_12_gram75_run0.bind (run row27696Orientation.signs 32 0x327621766172716273612130321071863276617271628671736121303210618771863276716286717361213032106187718632767162736121303210618732767162736121303210618732767162)) = box27696_12_gram75_run32 := by decide +kernel

private def box27696_12_gram75_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram75_run32.bind (run row27696Orientation.signs 7 0x3276217661727162736121303210))).map Grid.toRows)
private def box27696_12_gram75_run64 : Option (Grid 12) := box27696_12_gram75_run64Rows.map Grid.ofRows
private theorem box27696_12_gram75_run64_eq : (box27696_12_gram75_run32.bind (run row27696Orientation.signs 7 0x3276217661727162736121303210)) = box27696_12_gram75_run64 := by decide +kernel

private theorem box27696_12_gram75_run : box27696_12_gram74_left.bind (run row27696Orientation.signs 71 0x3276217661727162736121303210718632766172716286717361213032106187718632767162867173612130321061877186327671627361213032106187327671627361213032106187327671627361213032106187327671627361213032106187327671627361213032106187327671627361213032106187716221303210327673856185213075bab5763276) = box27696_12_gram75_run64 :=
  run_from_eq row27696Orientation.signs 32 39 0x3276217661727162736121303210718632766172716286717361213032106187718632767162867173612130321061877186327671627361213032106187327671627361213032106187327671627361213032106187327671627361213032106187327671627361213032106187327671627361213032106187716221303210327673856185213075bab5763276 box27696_12_gram75_run0_eq (run_from_eq row27696Orientation.signs 32 7 0x327621766172716273612130321071863276617271628671736121303210618771863276716286717361213032106187718632767162736121303210618732767162736121303210618732767162 box27696_12_gram75_run32_eq (box27696_12_gram75_run64_eq))

private def box27696_12_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram75_run64 0 0 7 11 (-78929731695697) false).map Grid.toRows)
private def box27696_12_gram75_left : Option (Grid 12) := box27696_12_gram75_leftRows.map Grid.ofRows
private theorem box27696_12_gram75_left_eq : splitChild? row27696Orientation.signs box27696_12_gram75_run64 0 0 7 11 (-78929731695697) false = box27696_12_gram75_left := by decide +kernel

private def box27696_12_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_12_gram75_run64 0 0 7 11 (-78929731695697) true).map Grid.toRows)
private def box27696_12_gram75_right : Option (Grid 12) := box27696_12_gram75_rightRows.map Grid.ofRows
private theorem box27696_12_gram75_right_eq : splitChild? row27696Orientation.signs box27696_12_gram75_run64 0 0 7 11 (-78929731695697) true = box27696_12_gram75_right := by decide +kernel

private def box27696_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram75_left.bind (run row27696Orientation.signs 13 0x7621213032107186327621766372617271628671736121303210))).map Grid.toRows)
private def box27696_12_gram76_run0 : Option (Grid 12) := box27696_12_gram76_run0Rows.map Grid.ofRows
private theorem box27696_12_gram76_run0_eq : (box27696_12_gram75_left.bind (run row27696Orientation.signs 13 0x7621213032107186327621766372617271628671736121303210)) = box27696_12_gram76_run0 := by decide +kernel

private theorem box27696_12_gram76_run : box27696_12_gram75_left.bind (run row27696Orientation.signs 13 0x7621213032107186327621766372617271628671736121303210) = box27696_12_gram76_run0 :=
  box27696_12_gram76_run0_eq

def box27696_12_gram76 : Tree 12 := .close 13 0x7621213032107186327621766372617271628671736121303210
private theorem box27696_12_gram76_checked : box27696_12_gram76.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram75_left = true :=
  Tree.checkToFrom_close_eq box27696_12_gram76_run (by decide +kernel)

private def box27696_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram75_right.bind (run row27696Orientation.signs 13 0x7621213032107186327621766372617271628671736121303210))).map Grid.toRows)
private def box27696_12_gram77_run0 : Option (Grid 12) := box27696_12_gram77_run0Rows.map Grid.ofRows
private theorem box27696_12_gram77_run0_eq : (box27696_12_gram75_right.bind (run row27696Orientation.signs 13 0x7621213032107186327621766372617271628671736121303210)) = box27696_12_gram77_run0 := by decide +kernel

private theorem box27696_12_gram77_run : box27696_12_gram75_right.bind (run row27696Orientation.signs 13 0x7621213032107186327621766372617271628671736121303210) = box27696_12_gram77_run0 :=
  box27696_12_gram77_run0_eq

def box27696_12_gram77 : Tree 12 := .close 13 0x7621213032107186327621766372617271628671736121303210
private theorem box27696_12_gram77_checked : box27696_12_gram77.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram75_right = true :=
  Tree.checkToFrom_close_eq box27696_12_gram77_run (by decide +kernel)

def box27696_12_gram75 : Tree 12 := .split 71 0x3276217661727162736121303210718632766172716286717361213032106187718632767162867173612130321061877186327671627361213032106187327671627361213032106187327671627361213032106187327671627361213032106187327671627361213032106187327671627361213032106187716221303210327673856185213075bab5763276 7 11 (-78929731695697) box27696_12_gram76 box27696_12_gram77
private theorem box27696_12_gram75_checked : box27696_12_gram75.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram74_left = true :=
  Tree.checkToFrom_split_eq box27696_12_gram75_run box27696_12_gram75_left_eq box27696_12_gram75_right_eq box27696_12_gram76_checked box27696_12_gram77_checked

private def box27696_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram74_right.bind (run row27696Orientation.signs 7 0x7165617221307186327661858675))).map Grid.toRows)
private def box27696_12_gram78_run0 : Option (Grid 12) := box27696_12_gram78_run0Rows.map Grid.ofRows
private theorem box27696_12_gram78_run0_eq : (box27696_12_gram74_right.bind (run row27696Orientation.signs 7 0x7165617221307186327661858675)) = box27696_12_gram78_run0 := by decide +kernel

private theorem box27696_12_gram78_run : box27696_12_gram74_right.bind (run row27696Orientation.signs 7 0x7165617221307186327661858675) = box27696_12_gram78_run0 :=
  box27696_12_gram78_run0_eq

def box27696_12_gram78 : Tree 12 := .close 7 0x7165617221307186327661858675
private theorem box27696_12_gram78_checked : box27696_12_gram78.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram74_right = true :=
  Tree.checkToFrom_close_eq box27696_12_gram78_run (by decide +kernel)

def box27696_12_gram74 : Tree 12 := .split 10 0x3210213032102130321021303276738585baa8b7 6 7 (111650811434650) box27696_12_gram75 box27696_12_gram78
private theorem box27696_12_gram74_checked : box27696_12_gram74.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram70_right = true :=
  Tree.checkToFrom_split_eq box27696_12_gram74_run box27696_12_gram74_left_eq box27696_12_gram74_right_eq box27696_12_gram75_checked box27696_12_gram78_checked

def box27696_12_gram70 : Tree 12 := .split 2 0x75ba8576 7 11 (-89179219614370) box27696_12_gram71 box27696_12_gram74
private theorem box27696_12_gram70_checked : box27696_12_gram70.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram69_left = true :=
  Tree.checkToFrom_split_eq box27696_12_gram70_run box27696_12_gram70_left_eq box27696_12_gram70_right_eq box27696_12_gram71_checked box27696_12_gram74_checked

private def box27696_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram69_right.bind (run row27696Orientation.signs 1 0xb576))).map Grid.toRows)
private def box27696_12_gram79_run0 : Option (Grid 12) := box27696_12_gram79_run0Rows.map Grid.ofRows
private theorem box27696_12_gram79_run0_eq : (box27696_12_gram69_right.bind (run row27696Orientation.signs 1 0xb576)) = box27696_12_gram79_run0 := by decide +kernel

private theorem box27696_12_gram79_run : box27696_12_gram69_right.bind (run row27696Orientation.signs 1 0xb576) = box27696_12_gram79_run0 :=
  box27696_12_gram79_run0_eq

def box27696_12_gram79 : Tree 12 := .close 1 0xb576
private theorem box27696_12_gram79_checked : box27696_12_gram79.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram69_right = true :=
  Tree.checkToFrom_close_eq box27696_12_gram79_run (by decide +kernel)

def box27696_12_gram69 : Tree 12 := .split 2 0xb365b576 6 7 (126846129273666) box27696_12_gram70 box27696_12_gram79
private theorem box27696_12_gram69_checked : box27696_12_gram69.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram68_left = true :=
  Tree.checkToFrom_split_eq box27696_12_gram69_run box27696_12_gram69_left_eq box27696_12_gram69_right_eq box27696_12_gram70_checked box27696_12_gram79_checked

private def box27696_12_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_12_gram68_right.bind (run row27696Orientation.signs 2 0xa7b8a8b7))).map Grid.toRows)
private def box27696_12_gram80_run0 : Option (Grid 12) := box27696_12_gram80_run0Rows.map Grid.ofRows
private theorem box27696_12_gram80_run0_eq : (box27696_12_gram68_right.bind (run row27696Orientation.signs 2 0xa7b8a8b7)) = box27696_12_gram80_run0 := by decide +kernel

private theorem box27696_12_gram80_run : box27696_12_gram68_right.bind (run row27696Orientation.signs 2 0xa7b8a8b7) = box27696_12_gram80_run0 :=
  box27696_12_gram80_run0_eq

def box27696_12_gram80 : Tree 12 := .close 2 0xa7b8a8b7
private theorem box27696_12_gram80_checked : box27696_12_gram80.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram68_right = true :=
  Tree.checkToFrom_close_eq box27696_12_gram80_run (by decide +kernel)

def box27696_12_gram68 : Tree 12 := .split 0 0x0 7 11 (-68680243777023) box27696_12_gram69 box27696_12_gram80
theorem box27696_12_gram68_checked : box27696_12_gram68.checkToFrom row27696Orientation.signs (fun _ => false) box27696_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box27696_12_gram68_run box27696_12_gram68_left_eq box27696_12_gram68_right_eq box27696_12_gram69_checked box27696_12_gram80_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
