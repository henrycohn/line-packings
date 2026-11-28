module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

/-! # Gram checks for row 30328 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_24_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram473_left.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_24_gram474_run0 : Option (Grid 12) := box30328_24_gram474_run0Rows.map Grid.ofRows
private theorem box30328_24_gram474_run0_eq : (box30328_24_gram473_left.bind (run row30328Orientation.signs 1 0x6052)) = box30328_24_gram474_run0 := by decide +kernel

private theorem box30328_24_gram474_run : box30328_24_gram473_left.bind (run row30328Orientation.signs 1 0x6052) = box30328_24_gram474_run0 :=
  box30328_24_gram474_run0_eq

private def box30328_24_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram474_run0 0 0 0 7 (72042579107136) false).map Grid.toRows)
private def box30328_24_gram474_left : Option (Grid 12) := box30328_24_gram474_leftRows.map Grid.ofRows
private theorem box30328_24_gram474_left_eq : splitChild? row30328Orientation.signs box30328_24_gram474_run0 0 0 0 7 (72042579107136) false = box30328_24_gram474_left := by decide +kernel

private def box30328_24_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram474_run0 0 0 0 7 (72042579107136) true).map Grid.toRows)
private def box30328_24_gram474_right : Option (Grid 12) := box30328_24_gram474_rightRows.map Grid.ofRows
private theorem box30328_24_gram474_right_eq : splitChild? row30328Orientation.signs box30328_24_gram474_run0 0 0 0 7 (72042579107136) true = box30328_24_gram474_right := by decide +kernel

private def box30328_24_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram474_left.bind (run row30328Orientation.signs 5 0x70656052657075607650))).map Grid.toRows)
private def box30328_24_gram475_run0 : Option (Grid 12) := box30328_24_gram475_run0Rows.map Grid.ofRows
private theorem box30328_24_gram475_run0_eq : (box30328_24_gram474_left.bind (run row30328Orientation.signs 5 0x70656052657075607650)) = box30328_24_gram475_run0 := by decide +kernel

private theorem box30328_24_gram475_run : box30328_24_gram474_left.bind (run row30328Orientation.signs 5 0x70656052657075607650) = box30328_24_gram475_run0 :=
  box30328_24_gram475_run0_eq

def box30328_24_gram475 : Tree 12 := .close 5 0x70656052657075607650
private theorem box30328_24_gram475_checked : box30328_24_gram475.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram474_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram475_run (by decide +kernel)

private theorem box30328_24_gram476_run : box30328_24_gram474_right.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram474_right :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram474_right

private def box30328_24_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram474_right 0 0 5 7 (-87830858226638) false).map Grid.toRows)
private def box30328_24_gram476_left : Option (Grid 12) := box30328_24_gram476_leftRows.map Grid.ofRows
private theorem box30328_24_gram476_left_eq : splitChild? row30328Orientation.signs box30328_24_gram474_right 0 0 5 7 (-87830858226638) false = box30328_24_gram476_left := by decide +kernel

private def box30328_24_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram474_right 0 0 5 7 (-87830858226638) true).map Grid.toRows)
private def box30328_24_gram476_right : Option (Grid 12) := box30328_24_gram476_rightRows.map Grid.ofRows
private theorem box30328_24_gram476_right_eq : splitChild? row30328Orientation.signs box30328_24_gram474_right 0 0 5 7 (-87830858226638) true = box30328_24_gram476_right := by decide +kernel

private def box30328_24_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram476_left.bind (run row30328Orientation.signs 14 0xa072b2a672a672b5867587656052a6b765b7b3a7b2a6a8b5a6b5ba75))).map Grid.toRows)
private def box30328_24_gram477_run0 : Option (Grid 12) := box30328_24_gram477_run0Rows.map Grid.ofRows
private theorem box30328_24_gram477_run0_eq : (box30328_24_gram476_left.bind (run row30328Orientation.signs 14 0xa072b2a672a672b5867587656052a6b765b7b3a7b2a6a8b5a6b5ba75)) = box30328_24_gram477_run0 := by decide +kernel

private theorem box30328_24_gram477_run : box30328_24_gram476_left.bind (run row30328Orientation.signs 14 0xa072b2a672a672b5867587656052a6b765b7b3a7b2a6a8b5a6b5ba75) = box30328_24_gram477_run0 :=
  box30328_24_gram477_run0_eq

private def box30328_24_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram477_run0 0 0 0 5 (140224205541154) false).map Grid.toRows)
private def box30328_24_gram477_left : Option (Grid 12) := box30328_24_gram477_leftRows.map Grid.ofRows
private theorem box30328_24_gram477_left_eq : splitChild? row30328Orientation.signs box30328_24_gram477_run0 0 0 0 5 (140224205541154) false = box30328_24_gram477_left := by decide +kernel

private def box30328_24_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram477_run0 0 0 0 5 (140224205541154) true).map Grid.toRows)
private def box30328_24_gram477_right : Option (Grid 12) := box30328_24_gram477_rightRows.map Grid.ofRows
private theorem box30328_24_gram477_right_eq : splitChild? row30328Orientation.signs box30328_24_gram477_run0 0 0 0 5 (140224205541154) true = box30328_24_gram477_right := by decide +kernel

private def box30328_24_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram477_left.bind (run row30328Orientation.signs 2 0x60756570))).map Grid.toRows)
private def box30328_24_gram478_run0 : Option (Grid 12) := box30328_24_gram478_run0Rows.map Grid.ofRows
private theorem box30328_24_gram478_run0_eq : (box30328_24_gram477_left.bind (run row30328Orientation.signs 2 0x60756570)) = box30328_24_gram478_run0 := by decide +kernel

private theorem box30328_24_gram478_run : box30328_24_gram477_left.bind (run row30328Orientation.signs 2 0x60756570) = box30328_24_gram478_run0 :=
  box30328_24_gram478_run0_eq

def box30328_24_gram478 : Tree 12 := .close 2 0x60756570
private theorem box30328_24_gram478_checked : box30328_24_gram478.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram477_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram478_run (by decide +kernel)

private def box30328_24_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram477_right.bind (run row30328Orientation.signs 3 0xb05260522150))).map Grid.toRows)
private def box30328_24_gram479_run0 : Option (Grid 12) := box30328_24_gram479_run0Rows.map Grid.ofRows
private theorem box30328_24_gram479_run0_eq : (box30328_24_gram477_right.bind (run row30328Orientation.signs 3 0xb05260522150)) = box30328_24_gram479_run0 := by decide +kernel

private theorem box30328_24_gram479_run : box30328_24_gram477_right.bind (run row30328Orientation.signs 3 0xb05260522150) = box30328_24_gram479_run0 :=
  box30328_24_gram479_run0_eq

private def box30328_24_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram479_run0 0 0 0 7 (94769787918475) false).map Grid.toRows)
private def box30328_24_gram479_left : Option (Grid 12) := box30328_24_gram479_leftRows.map Grid.ofRows
private theorem box30328_24_gram479_left_eq : splitChild? row30328Orientation.signs box30328_24_gram479_run0 0 0 0 7 (94769787918475) false = box30328_24_gram479_left := by decide +kernel

private def box30328_24_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram479_run0 0 0 0 7 (94769787918475) true).map Grid.toRows)
private def box30328_24_gram479_right : Option (Grid 12) := box30328_24_gram479_rightRows.map Grid.ofRows
private theorem box30328_24_gram479_right_eq : splitChild? row30328Orientation.signs box30328_24_gram479_run0 0 0 0 7 (94769787918475) true = box30328_24_gram479_right := by decide +kernel

private def box30328_24_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram479_left.bind (run row30328Orientation.signs 9 0x715075207120721071a57265a16561526570))).map Grid.toRows)
private def box30328_24_gram480_run0 : Option (Grid 12) := box30328_24_gram480_run0Rows.map Grid.ofRows
private theorem box30328_24_gram480_run0_eq : (box30328_24_gram479_left.bind (run row30328Orientation.signs 9 0x715075207120721071a57265a16561526570)) = box30328_24_gram480_run0 := by decide +kernel

private theorem box30328_24_gram480_run : box30328_24_gram479_left.bind (run row30328Orientation.signs 9 0x715075207120721071a57265a16561526570) = box30328_24_gram480_run0 :=
  box30328_24_gram480_run0_eq

def box30328_24_gram480 : Tree 12 := .close 9 0x715075207120721071a57265a16561526570
private theorem box30328_24_gram480_checked : box30328_24_gram480.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram479_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram480_run (by decide +kernel)

private def box30328_24_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram479_right.bind (run row30328Orientation.signs 32 0x63b8a0b7658782b6b3768675a873b0528052a0518730a12063b8a3b782b6b2a6b37686758052a6b082a0ba60873063b8a0b782b6b3768675a873b0528052a051ba6087308230a12063b8a3b7a0b782b6b2a6b3768675b0528052a6b032a0ba608730823063b8a3b7a0b782b6b2a6b3768675b0528052a051a6b03270ba6087308230a12063b8a0b782b6b2a6b37672b5b0528052a051a6b072a063703270ba608230a120a0b782b6b2a672b56372b052a051a6b03270ba60a120a0b7b2a672b5b052a6b072a0ba60a0b7b2a6a051a6b0ba60a120a0b7b052b0a7b2a6a051a6b0a120a0b7b0a7a0738073))).map Grid.toRows)
private def box30328_24_gram481_run0 : Option (Grid 12) := box30328_24_gram481_run0Rows.map Grid.ofRows
private theorem box30328_24_gram481_run0_eq : (box30328_24_gram479_right.bind (run row30328Orientation.signs 32 0x63b8a0b7658782b6b3768675a873b0528052a0518730a12063b8a3b782b6b2a6b37686758052a6b082a0ba60873063b8a0b782b6b3768675a873b0528052a051ba6087308230a12063b8a3b7a0b782b6b2a6b3768675b0528052a6b032a0ba608730823063b8a3b7a0b782b6b2a6b3768675b0528052a051a6b03270ba6087308230a12063b8a0b782b6b2a6b37672b5b0528052a051a6b072a063703270ba608230a120a0b782b6b2a672b56372b052a051a6b03270ba60a120a0b7b2a672b5b052a6b072a0ba60a0b7b2a6a051a6b0ba60a120a0b7b052b0a7b2a6a051a6b0a120a0b7b0a7a0738073)) = box30328_24_gram481_run0 := by decide +kernel

private def box30328_24_gram481_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram481_run0.bind (run row30328Orientation.signs 32 0x63b8a0b7658782b6b3768675a873b0528052a0518730a12063b8a3b782b6b2a6b37686758052a6b082a0ba60873063b8a0b782b6b3768675a873b0528052a051ba6087308230a12063b8a3b7a0b782b6b2a6b3768675b0528052a6b032a0ba608730823063b8a3b7a0b782b6b2a6b3768675b0528052a051a6b03270ba6087308230a12063b8a0b782b6b2a6b37672b5b0528052a051a6b072a063703270ba608230a120a0b782b6b2a6))).map Grid.toRows)
private def box30328_24_gram481_run32 : Option (Grid 12) := box30328_24_gram481_run32Rows.map Grid.ofRows
private theorem box30328_24_gram481_run32_eq : (box30328_24_gram481_run0.bind (run row30328Orientation.signs 32 0x63b8a0b7658782b6b3768675a873b0528052a0518730a12063b8a3b782b6b2a6b37686758052a6b082a0ba60873063b8a0b782b6b3768675a873b0528052a051ba6087308230a12063b8a3b7a0b782b6b2a6b3768675b0528052a6b032a0ba608730823063b8a3b7a0b782b6b2a6b3768675b0528052a051a6b03270ba6087308230a12063b8a0b782b6b2a6b37672b5b0528052a051a6b072a063703270ba608230a120a0b782b6b2a6)) = box30328_24_gram481_run32 := by decide +kernel

private def box30328_24_gram481_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram481_run32.bind (run row30328Orientation.signs 32 0x63b8a0b7658782b6b3768675a873b0528052a0518730a12063b8a3b782b6b2a6b37686758052a6b082a0ba60873063b8a0b782b6b3768675a873b0528052a051ba6087308230a12063b8a3b7a0b782b6b2a6b3768675b0528052a6b032a0ba608730823063b8a3b7a0b7))).map Grid.toRows)
private def box30328_24_gram481_run64 : Option (Grid 12) := box30328_24_gram481_run64Rows.map Grid.ofRows
private theorem box30328_24_gram481_run64_eq : (box30328_24_gram481_run32.bind (run row30328Orientation.signs 32 0x63b8a0b7658782b6b3768675a873b0528052a0518730a12063b8a3b782b6b2a6b37686758052a6b082a0ba60873063b8a0b782b6b3768675a873b0528052a051ba6087308230a12063b8a3b7a0b782b6b2a6b3768675b0528052a6b032a0ba608730823063b8a3b7a0b7)) = box30328_24_gram481_run64 := by decide +kernel

private def box30328_24_gram481_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram481_run64.bind (run row30328Orientation.signs 21 0x63b8a0b7658782b6b3768675a873b0528052a0518730a12063b8a3b782b6b2a6b37686758052a6b082a0))).map Grid.toRows)
private def box30328_24_gram481_run96 : Option (Grid 12) := box30328_24_gram481_run96Rows.map Grid.ofRows
private theorem box30328_24_gram481_run96_eq : (box30328_24_gram481_run64.bind (run row30328Orientation.signs 21 0x63b8a0b7658782b6b3768675a873b0528052a0518730a12063b8a3b782b6b2a6b37686758052a6b082a0)) = box30328_24_gram481_run96 := by decide +kernel

private theorem box30328_24_gram481_run : box30328_24_gram479_right.bind (run row30328Orientation.signs 117 0x63b8a0b7658782b6b3768675a873b0528052a0518730a12063b8a3b782b6b2a6b37686758052a6b082a0ba60873063b8a0b782b6b3768675a873b0528052a051ba6087308230a12063b8a3b7a0b782b6b2a6b3768675b0528052a6b032a0ba608730823063b8a3b7a0b782b6b2a6b3768675b0528052a051a6b03270ba6087308230a12063b8a0b782b6b2a6b37672b5b0528052a051a6b072a063703270ba608230a120a0b782b6b2a672b56372b052a051a6b03270ba60a120a0b7b2a672b5b052a6b072a0ba60a0b7b2a6a051a6b0ba60a120a0b7b052b0a7b2a6a051a6b0a120a0b7b0a7a0738073) = box30328_24_gram481_run96 :=
  run_from_eq row30328Orientation.signs 32 85 0x63b8a0b7658782b6b3768675a873b0528052a0518730a12063b8a3b782b6b2a6b37686758052a6b082a0ba60873063b8a0b782b6b3768675a873b0528052a051ba6087308230a12063b8a3b7a0b782b6b2a6b3768675b0528052a6b032a0ba608730823063b8a3b7a0b782b6b2a6b3768675b0528052a051a6b03270ba6087308230a12063b8a0b782b6b2a6b37672b5b0528052a051a6b072a063703270ba608230a120a0b782b6b2a672b56372b052a051a6b03270ba60a120a0b7b2a672b5b052a6b072a0ba60a0b7b2a6a051a6b0ba60a120a0b7b052b0a7b2a6a051a6b0a120a0b7b0a7a0738073 box30328_24_gram481_run0_eq (run_from_eq row30328Orientation.signs 32 53 0x63b8a0b7658782b6b3768675a873b0528052a0518730a12063b8a3b782b6b2a6b37686758052a6b082a0ba60873063b8a0b782b6b3768675a873b0528052a051ba6087308230a12063b8a3b7a0b782b6b2a6b3768675b0528052a6b032a0ba608730823063b8a3b7a0b782b6b2a6b3768675b0528052a051a6b03270ba6087308230a12063b8a0b782b6b2a6b37672b5b0528052a051a6b072a063703270ba608230a120a0b782b6b2a6 box30328_24_gram481_run32_eq (run_from_eq row30328Orientation.signs 32 21 0x63b8a0b7658782b6b3768675a873b0528052a0518730a12063b8a3b782b6b2a6b37686758052a6b082a0ba60873063b8a0b782b6b3768675a873b0528052a051ba6087308230a12063b8a3b7a0b782b6b2a6b3768675b0528052a6b032a0ba608730823063b8a3b7a0b7 box30328_24_gram481_run64_eq (box30328_24_gram481_run96_eq)))

private def box30328_24_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram481_run96 0 0 5 7 (-106843893819365) false).map Grid.toRows)
private def box30328_24_gram481_left : Option (Grid 12) := box30328_24_gram481_leftRows.map Grid.ofRows
private theorem box30328_24_gram481_left_eq : splitChild? row30328Orientation.signs box30328_24_gram481_run96 0 0 5 7 (-106843893819365) false = box30328_24_gram481_left := by decide +kernel

private def box30328_24_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram481_run96 0 0 5 7 (-106843893819365) true).map Grid.toRows)
private def box30328_24_gram481_right : Option (Grid 12) := box30328_24_gram481_rightRows.map Grid.ofRows
private theorem box30328_24_gram481_right_eq : splitChild? row30328Orientation.signs box30328_24_gram481_run96 0 0 5 7 (-106843893819365) true = box30328_24_gram481_right := by decide +kernel

private def box30328_24_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram481_left.bind (run row30328Orientation.signs 32 0xa32032a8a8b7a3b7a0b7b3878276a2b57685728586758765b052a05182a072a087306520a120a0b7658782b6b2a6a2b5ba7586758765607380526052a05182a08730a120))).map Grid.toRows)
private def box30328_24_gram482_run0 : Option (Grid 12) := box30328_24_gram482_run0Rows.map Grid.ofRows
private theorem box30328_24_gram482_run0_eq : (box30328_24_gram481_left.bind (run row30328Orientation.signs 32 0xa32032a8a8b7a3b7a0b7b3878276a2b57685728586758765b052a05182a072a087306520a120a0b7658782b6b2a6a2b5ba7586758765607380526052a05182a08730a120)) = box30328_24_gram482_run0 := by decide +kernel

private def box30328_24_gram482_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram482_run0.bind (run row30328Orientation.signs 2 0xa32032a8))).map Grid.toRows)
private def box30328_24_gram482_run32 : Option (Grid 12) := box30328_24_gram482_run32Rows.map Grid.ofRows
private theorem box30328_24_gram482_run32_eq : (box30328_24_gram482_run0.bind (run row30328Orientation.signs 2 0xa32032a8)) = box30328_24_gram482_run32 := by decide +kernel

private theorem box30328_24_gram482_run : box30328_24_gram481_left.bind (run row30328Orientation.signs 34 0xa32032a8a8b7a3b7a0b7b3878276a2b57685728586758765b052a05182a072a087306520a120a0b7658782b6b2a6a2b5ba7586758765607380526052a05182a08730a120) = box30328_24_gram482_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0xa32032a8a8b7a3b7a0b7b3878276a2b57685728586758765b052a05182a072a087306520a120a0b7658782b6b2a6a2b5ba7586758765607380526052a05182a08730a120 box30328_24_gram482_run0_eq (box30328_24_gram482_run32_eq)

def box30328_24_gram482 : Tree 12 := .close 34 0xa32032a8a8b7a3b7a0b7b3878276a2b57685728586758765b052a05182a072a087306520a120a0b7658782b6b2a6a2b5ba7586758765607380526052a05182a08730a120
private theorem box30328_24_gram482_checked : box30328_24_gram482.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram481_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram482_run (by decide +kernel)

private def box30328_24_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram481_right.bind (run row30328Orientation.signs 4 0x7063765260526570))).map Grid.toRows)
private def box30328_24_gram483_run0 : Option (Grid 12) := box30328_24_gram483_run0Rows.map Grid.ofRows
private theorem box30328_24_gram483_run0_eq : (box30328_24_gram481_right.bind (run row30328Orientation.signs 4 0x7063765260526570)) = box30328_24_gram483_run0 := by decide +kernel

private theorem box30328_24_gram483_run : box30328_24_gram481_right.bind (run row30328Orientation.signs 4 0x7063765260526570) = box30328_24_gram483_run0 :=
  box30328_24_gram483_run0_eq

def box30328_24_gram483 : Tree 12 := .close 4 0x7063765260526570
private theorem box30328_24_gram483_checked : box30328_24_gram483.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram481_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram483_run (by decide +kernel)

def box30328_24_gram481 : Tree 12 := .split 117 0x63b8a0b7658782b6b3768675a873b0528052a0518730a12063b8a3b782b6b2a6b37686758052a6b082a0ba60873063b8a0b782b6b3768675a873b0528052a051ba6087308230a12063b8a3b7a0b782b6b2a6b3768675b0528052a6b032a0ba608730823063b8a3b7a0b782b6b2a6b3768675b0528052a051a6b03270ba6087308230a12063b8a0b782b6b2a6b37672b5b0528052a051a6b072a063703270ba608230a120a0b782b6b2a672b56372b052a051a6b03270ba60a120a0b7b2a672b5b052a6b072a0ba60a0b7b2a6a051a6b0ba60a120a0b7b052b0a7b2a6a051a6b0a120a0b7b0a7a0738073 5 7 (-106843893819365) box30328_24_gram482 box30328_24_gram483
private theorem box30328_24_gram481_checked : box30328_24_gram481.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram479_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram481_run box30328_24_gram481_left_eq box30328_24_gram481_right_eq box30328_24_gram482_checked box30328_24_gram483_checked

def box30328_24_gram479 : Tree 12 := .split 3 0xb05260522150 0 7 (94769787918475) box30328_24_gram480 box30328_24_gram481
private theorem box30328_24_gram479_checked : box30328_24_gram479.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram477_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram479_run box30328_24_gram479_left_eq box30328_24_gram479_right_eq box30328_24_gram480_checked box30328_24_gram481_checked

def box30328_24_gram477 : Tree 12 := .split 14 0xa072b2a672a672b5867587656052a6b765b7b3a7b2a6a8b5a6b5ba75 0 5 (140224205541154) box30328_24_gram478 box30328_24_gram479
private theorem box30328_24_gram477_checked : box30328_24_gram477.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram476_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram477_run box30328_24_gram477_left_eq box30328_24_gram477_right_eq box30328_24_gram478_checked box30328_24_gram479_checked

private def box30328_24_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram476_right.bind (run row30328Orientation.signs 2 0x60756570))).map Grid.toRows)
private def box30328_24_gram484_run0 : Option (Grid 12) := box30328_24_gram484_run0Rows.map Grid.ofRows
private theorem box30328_24_gram484_run0_eq : (box30328_24_gram476_right.bind (run row30328Orientation.signs 2 0x60756570)) = box30328_24_gram484_run0 := by decide +kernel

private theorem box30328_24_gram484_run : box30328_24_gram476_right.bind (run row30328Orientation.signs 2 0x60756570) = box30328_24_gram484_run0 :=
  box30328_24_gram484_run0_eq

def box30328_24_gram484 : Tree 12 := .close 2 0x60756570
private theorem box30328_24_gram484_checked : box30328_24_gram484.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram476_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram484_run (by decide +kernel)

def box30328_24_gram476 : Tree 12 := .split 0 0x0 5 7 (-87830858226638) box30328_24_gram477 box30328_24_gram484
private theorem box30328_24_gram476_checked : box30328_24_gram476.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram474_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram476_run box30328_24_gram476_left_eq box30328_24_gram476_right_eq box30328_24_gram477_checked box30328_24_gram484_checked

def box30328_24_gram474 : Tree 12 := .split 1 0x6052 0 7 (72042579107136) box30328_24_gram475 box30328_24_gram476
theorem box30328_24_gram474_checked : box30328_24_gram474.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram473_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram474_run box30328_24_gram474_left_eq box30328_24_gram474_right_eq box30328_24_gram475_checked box30328_24_gram476_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
