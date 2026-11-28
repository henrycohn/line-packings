module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box12.Bounds

/-! # Gram checks for row 27719 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27719_12_gram68_run : box27719_12_gram54_right.bind (run row27719Orientation.signs 0 0x0) = box27719_12_gram54_right :=
  run_from_zero row27719Orientation.signs 0 box27719_12_gram54_right

private def box27719_12_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram54_right 0 0 1 6 (164106066822922) false).map Grid.toRows)
private def box27719_12_gram68_left : Option (Grid 12) := box27719_12_gram68_leftRows.map Grid.ofRows
private theorem box27719_12_gram68_left_eq : splitChild? row27719Orientation.signs box27719_12_gram54_right 0 0 1 6 (164106066822922) false = box27719_12_gram68_left := by decide +kernel

private def box27719_12_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram54_right 0 0 1 6 (164106066822922) true).map Grid.toRows)
private def box27719_12_gram68_right : Option (Grid 12) := box27719_12_gram68_rightRows.map Grid.ofRows
private theorem box27719_12_gram68_right_eq : splitChild? row27719Orientation.signs box27719_12_gram54_right 0 0 1 6 (164106066822922) true = box27719_12_gram68_right := by decide +kernel

private def box27719_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram68_left.bind (run row27719Orientation.signs 2 0x54b1b165))).map Grid.toRows)
private def box27719_12_gram69_run0 : Option (Grid 12) := box27719_12_gram69_run0Rows.map Grid.ofRows
private theorem box27719_12_gram69_run0_eq : (box27719_12_gram68_left.bind (run row27719Orientation.signs 2 0x54b1b165)) = box27719_12_gram69_run0 := by decide +kernel

private theorem box27719_12_gram69_run : box27719_12_gram68_left.bind (run row27719Orientation.signs 2 0x54b1b165) = box27719_12_gram69_run0 :=
  box27719_12_gram69_run0_eq

private def box27719_12_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram69_run0 0 0 0 6 (185840251373117) false).map Grid.toRows)
private def box27719_12_gram69_left : Option (Grid 12) := box27719_12_gram69_leftRows.map Grid.ofRows
private theorem box27719_12_gram69_left_eq : splitChild? row27719Orientation.signs box27719_12_gram69_run0 0 0 0 6 (185840251373117) false = box27719_12_gram69_left := by decide +kernel

private def box27719_12_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram69_run0 0 0 0 6 (185840251373117) true).map Grid.toRows)
private def box27719_12_gram69_right : Option (Grid 12) := box27719_12_gram69_rightRows.map Grid.ofRows
private theorem box27719_12_gram69_right_eq : splitChild? row27719Orientation.signs box27719_12_gram69_run0 0 0 0 6 (185840251373117) true = box27719_12_gram69_right := by decide +kernel

private def box27719_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram69_left.bind (run row27719Orientation.signs 2 0xb0652160))).map Grid.toRows)
private def box27719_12_gram70_run0 : Option (Grid 12) := box27719_12_gram70_run0Rows.map Grid.ofRows
private theorem box27719_12_gram70_run0_eq : (box27719_12_gram69_left.bind (run row27719Orientation.signs 2 0xb0652160)) = box27719_12_gram70_run0 := by decide +kernel

private theorem box27719_12_gram70_run : box27719_12_gram69_left.bind (run row27719Orientation.signs 2 0xb0652160) = box27719_12_gram70_run0 :=
  box27719_12_gram70_run0_eq

private def box27719_12_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram70_run0 0 0 1 6 (141863825270063) false).map Grid.toRows)
private def box27719_12_gram70_left : Option (Grid 12) := box27719_12_gram70_leftRows.map Grid.ofRows
private theorem box27719_12_gram70_left_eq : splitChild? row27719Orientation.signs box27719_12_gram70_run0 0 0 1 6 (141863825270063) false = box27719_12_gram70_left := by decide +kernel

private def box27719_12_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram70_run0 0 0 1 6 (141863825270063) true).map Grid.toRows)
private def box27719_12_gram70_right : Option (Grid 12) := box27719_12_gram70_rightRows.map Grid.ofRows
private theorem box27719_12_gram70_right_eq : splitChild? row27719Orientation.signs box27719_12_gram70_run0 0 0 1 6 (141863825270063) true = box27719_12_gram70_right := by decide +kernel

private def box27719_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram70_left.bind (run row27719Orientation.signs 27 0x6240642064104062604242a7a48684b164b142b1b49084b9a26386b1b0616451b49054903250a386b165b2615261b061506121606310))).map Grid.toRows)
private def box27719_12_gram71_run0 : Option (Grid 12) := box27719_12_gram71_run0Rows.map Grid.ofRows
private theorem box27719_12_gram71_run0_eq : (box27719_12_gram70_left.bind (run row27719Orientation.signs 27 0x6240642064104062604242a7a48684b164b142b1b49084b9a26386b1b0616451b49054903250a386b165b2615261b061506121606310)) = box27719_12_gram71_run0 := by decide +kernel

private theorem box27719_12_gram71_run : box27719_12_gram70_left.bind (run row27719Orientation.signs 27 0x6240642064104062604242a7a48684b164b142b1b49084b9a26386b1b0616451b49054903250a386b165b2615261b061506121606310) = box27719_12_gram71_run0 :=
  box27719_12_gram71_run0_eq

def box27719_12_gram71 : Tree 12 := .close 27 0x6240642064104062604242a7a48684b164b142b1b49084b9a26386b1b0616451b49054903250a386b165b2615261b061506121606310
private theorem box27719_12_gram71_checked : box27719_12_gram71.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram70_left = true :=
  Tree.checkToFrom_close_eq box27719_12_gram71_run (by decide +kernel)

private def box27719_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram70_right.bind (run row27719Orientation.signs 22 0x6042642042a7a486a26384b164b1b49084b9b06164514231b490549043503250a386b165b065526150616310))).map Grid.toRows)
private def box27719_12_gram72_run0 : Option (Grid 12) := box27719_12_gram72_run0Rows.map Grid.ofRows
private theorem box27719_12_gram72_run0_eq : (box27719_12_gram70_right.bind (run row27719Orientation.signs 22 0x6042642042a7a486a26384b164b1b49084b9b06164514231b490549043503250a386b165b065526150616310)) = box27719_12_gram72_run0 := by decide +kernel

private theorem box27719_12_gram72_run : box27719_12_gram70_right.bind (run row27719Orientation.signs 22 0x6042642042a7a486a26384b164b1b49084b9b06164514231b490549043503250a386b165b065526150616310) = box27719_12_gram72_run0 :=
  box27719_12_gram72_run0_eq

def box27719_12_gram72 : Tree 12 := .close 22 0x6042642042a7a486a26384b164b1b49084b9b06164514231b490549043503250a386b165b065526150616310
private theorem box27719_12_gram72_checked : box27719_12_gram72.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram70_right = true :=
  Tree.checkToFrom_close_eq box27719_12_gram72_run (by decide +kernel)

def box27719_12_gram70 : Tree 12 := .split 2 0xb0652160 1 6 (141863825270063) box27719_12_gram71 box27719_12_gram72
private theorem box27719_12_gram70_checked : box27719_12_gram70.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram69_left = true :=
  Tree.checkToFrom_split_eq box27719_12_gram70_run box27719_12_gram70_left_eq box27719_12_gram70_right_eq box27719_12_gram71_checked box27719_12_gram72_checked

private def box27719_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram69_right.bind (run row27719Orientation.signs 2 0xb0655061))).map Grid.toRows)
private def box27719_12_gram73_run0 : Option (Grid 12) := box27719_12_gram73_run0Rows.map Grid.ofRows
private theorem box27719_12_gram73_run0_eq : (box27719_12_gram69_right.bind (run row27719Orientation.signs 2 0xb0655061)) = box27719_12_gram73_run0 := by decide +kernel

private theorem box27719_12_gram73_run : box27719_12_gram69_right.bind (run row27719Orientation.signs 2 0xb0655061) = box27719_12_gram73_run0 :=
  box27719_12_gram73_run0_eq

private def box27719_12_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram73_run0 0 0 1 6 (141863825270063) false).map Grid.toRows)
private def box27719_12_gram73_left : Option (Grid 12) := box27719_12_gram73_leftRows.map Grid.ofRows
private theorem box27719_12_gram73_left_eq : splitChild? row27719Orientation.signs box27719_12_gram73_run0 0 0 1 6 (141863825270063) false = box27719_12_gram73_left := by decide +kernel

private def box27719_12_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram73_run0 0 0 1 6 (141863825270063) true).map Grid.toRows)
private def box27719_12_gram73_right : Option (Grid 12) := box27719_12_gram73_rightRows.map Grid.ofRows
private theorem box27719_12_gram73_right_eq : splitChild? row27719Orientation.signs box27719_12_gram73_run0 0 0 1 6 (141863825270063) true = box27719_12_gram73_right := by decide +kernel

private def box27719_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram73_left.bind (run row27719Orientation.signs 9 0x6481645184b986b184b1b490b410b165b061))).map Grid.toRows)
private def box27719_12_gram74_run0 : Option (Grid 12) := box27719_12_gram74_run0Rows.map Grid.ofRows
private theorem box27719_12_gram74_run0_eq : (box27719_12_gram73_left.bind (run row27719Orientation.signs 9 0x6481645184b986b184b1b490b410b165b061)) = box27719_12_gram74_run0 := by decide +kernel

private theorem box27719_12_gram74_run : box27719_12_gram73_left.bind (run row27719Orientation.signs 9 0x6481645184b986b184b1b490b410b165b061) = box27719_12_gram74_run0 :=
  box27719_12_gram74_run0_eq

private def box27719_12_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram74_run0 0 0 0 6 (197215400650878) false).map Grid.toRows)
private def box27719_12_gram74_left : Option (Grid 12) := box27719_12_gram74_leftRows.map Grid.ofRows
private theorem box27719_12_gram74_left_eq : splitChild? row27719Orientation.signs box27719_12_gram74_run0 0 0 0 6 (197215400650878) false = box27719_12_gram74_left := by decide +kernel

private def box27719_12_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram74_run0 0 0 0 6 (197215400650878) true).map Grid.toRows)
private def box27719_12_gram74_right : Option (Grid 12) := box27719_12_gram74_rightRows.map Grid.ofRows
private theorem box27719_12_gram74_right_eq : splitChild? row27719Orientation.signs box27719_12_gram74_run0 0 0 0 6 (197215400650878) true = box27719_12_gram74_right := by decide +kernel

private def box27719_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram74_left.bind (run row27719Orientation.signs 16 0xb241b24042a7a486a26384b164b1b4903250a386b2615261b061506121606310))).map Grid.toRows)
private def box27719_12_gram75_run0 : Option (Grid 12) := box27719_12_gram75_run0Rows.map Grid.ofRows
private theorem box27719_12_gram75_run0_eq : (box27719_12_gram74_left.bind (run row27719Orientation.signs 16 0xb241b24042a7a486a26384b164b1b4903250a386b2615261b061506121606310)) = box27719_12_gram75_run0 := by decide +kernel

private theorem box27719_12_gram75_run : box27719_12_gram74_left.bind (run row27719Orientation.signs 16 0xb241b24042a7a486a26384b164b1b4903250a386b2615261b061506121606310) = box27719_12_gram75_run0 :=
  box27719_12_gram75_run0_eq

def box27719_12_gram75 : Tree 12 := .close 16 0xb241b24042a7a486a26384b164b1b4903250a386b2615261b061506121606310
private theorem box27719_12_gram75_checked : box27719_12_gram75.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram74_left = true :=
  Tree.checkToFrom_close_eq box27719_12_gram75_run (by decide +kernel)

private def box27719_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram74_right.bind (run row27719Orientation.signs 31 0x63414321642043b942a7a486a26340b284b164b142b1b241b42142a7a486a386a263816386b184b164b142b1b4903210a386b3658163b261b06121606310))).map Grid.toRows)
private def box27719_12_gram76_run0 : Option (Grid 12) := box27719_12_gram76_run0Rows.map Grid.ofRows
private theorem box27719_12_gram76_run0_eq : (box27719_12_gram74_right.bind (run row27719Orientation.signs 31 0x63414321642043b942a7a486a26340b284b164b142b1b241b42142a7a486a386a263816386b184b164b142b1b4903210a386b3658163b261b06121606310)) = box27719_12_gram76_run0 := by decide +kernel

private theorem box27719_12_gram76_run : box27719_12_gram74_right.bind (run row27719Orientation.signs 31 0x63414321642043b942a7a486a26340b284b164b142b1b241b42142a7a486a386a263816386b184b164b142b1b4903210a386b3658163b261b06121606310) = box27719_12_gram76_run0 :=
  box27719_12_gram76_run0_eq

def box27719_12_gram76 : Tree 12 := .close 31 0x63414321642043b942a7a486a26340b284b164b142b1b241b42142a7a486a386a263816386b184b164b142b1b4903210a386b3658163b261b06121606310
private theorem box27719_12_gram76_checked : box27719_12_gram76.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram74_right = true :=
  Tree.checkToFrom_close_eq box27719_12_gram76_run (by decide +kernel)

def box27719_12_gram74 : Tree 12 := .split 9 0x6481645184b986b184b1b490b410b165b061 0 6 (197215400650878) box27719_12_gram75 box27719_12_gram76
private theorem box27719_12_gram74_checked : box27719_12_gram74.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram73_left = true :=
  Tree.checkToFrom_split_eq box27719_12_gram74_run box27719_12_gram74_left_eq box27719_12_gram74_right_eq box27719_12_gram75_checked box27719_12_gram76_checked

private def box27719_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram73_right.bind (run row27719Orientation.signs 9 0x84b986b16451b4905490b410b165b0615061))).map Grid.toRows)
private def box27719_12_gram77_run0 : Option (Grid 12) := box27719_12_gram77_run0Rows.map Grid.ofRows
private theorem box27719_12_gram77_run0_eq : (box27719_12_gram73_right.bind (run row27719Orientation.signs 9 0x84b986b16451b4905490b410b165b0615061)) = box27719_12_gram77_run0 := by decide +kernel

private theorem box27719_12_gram77_run : box27719_12_gram73_right.bind (run row27719Orientation.signs 9 0x84b986b16451b4905490b410b165b0615061) = box27719_12_gram77_run0 :=
  box27719_12_gram77_run0_eq

private def box27719_12_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram77_run0 0 0 0 6 (197215400650878) false).map Grid.toRows)
private def box27719_12_gram77_left : Option (Grid 12) := box27719_12_gram77_leftRows.map Grid.ofRows
private theorem box27719_12_gram77_left_eq : splitChild? row27719Orientation.signs box27719_12_gram77_run0 0 0 0 6 (197215400650878) false = box27719_12_gram77_left := by decide +kernel

private def box27719_12_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram77_run0 0 0 0 6 (197215400650878) true).map Grid.toRows)
private def box27719_12_gram77_right : Option (Grid 12) := box27719_12_gram77_rightRows.map Grid.ofRows
private theorem box27719_12_gram77_right_eq : splitChild? row27719Orientation.signs box27719_12_gram77_run0 0 0 0 6 (197215400650878) true = box27719_12_gram77_right := by decide +kernel

private def box27719_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram77_left.bind (run row27719Orientation.signs 16 0x642042a7a486a26384b164b142b1b4903250a386b2615261b061506121606310))).map Grid.toRows)
private def box27719_12_gram78_run0 : Option (Grid 12) := box27719_12_gram78_run0Rows.map Grid.ofRows
private theorem box27719_12_gram78_run0_eq : (box27719_12_gram77_left.bind (run row27719Orientation.signs 16 0x642042a7a486a26384b164b142b1b4903250a386b2615261b061506121606310)) = box27719_12_gram78_run0 := by decide +kernel

private theorem box27719_12_gram78_run : box27719_12_gram77_left.bind (run row27719Orientation.signs 16 0x642042a7a486a26384b164b142b1b4903250a386b2615261b061506121606310) = box27719_12_gram78_run0 :=
  box27719_12_gram78_run0_eq

def box27719_12_gram78 : Tree 12 := .close 16 0x642042a7a486a26384b164b142b1b4903250a386b2615261b061506121606310
private theorem box27719_12_gram78_checked : box27719_12_gram78.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram77_left = true :=
  Tree.checkToFrom_close_eq box27719_12_gram78_run (by decide +kernel)

private def box27719_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram77_right.bind (run row27719Orientation.signs 28 0x642042a7a4636431403143b9b36543b1b421532142a7a486b365a263526384b164b142b1b4903250a3865361b2615261b061506121606310))).map Grid.toRows)
private def box27719_12_gram79_run0 : Option (Grid 12) := box27719_12_gram79_run0Rows.map Grid.ofRows
private theorem box27719_12_gram79_run0_eq : (box27719_12_gram77_right.bind (run row27719Orientation.signs 28 0x642042a7a4636431403143b9b36543b1b421532142a7a486b365a263526384b164b142b1b4903250a3865361b2615261b061506121606310)) = box27719_12_gram79_run0 := by decide +kernel

private theorem box27719_12_gram79_run : box27719_12_gram77_right.bind (run row27719Orientation.signs 28 0x642042a7a4636431403143b9b36543b1b421532142a7a486b365a263526384b164b142b1b4903250a3865361b2615261b061506121606310) = box27719_12_gram79_run0 :=
  box27719_12_gram79_run0_eq

def box27719_12_gram79 : Tree 12 := .close 28 0x642042a7a4636431403143b9b36543b1b421532142a7a486b365a263526384b164b142b1b4903250a3865361b2615261b061506121606310
private theorem box27719_12_gram79_checked : box27719_12_gram79.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram77_right = true :=
  Tree.checkToFrom_close_eq box27719_12_gram79_run (by decide +kernel)

def box27719_12_gram77 : Tree 12 := .split 9 0x84b986b16451b4905490b410b165b0615061 0 6 (197215400650878) box27719_12_gram78 box27719_12_gram79
private theorem box27719_12_gram77_checked : box27719_12_gram77.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram73_right = true :=
  Tree.checkToFrom_split_eq box27719_12_gram77_run box27719_12_gram77_left_eq box27719_12_gram77_right_eq box27719_12_gram78_checked box27719_12_gram79_checked

def box27719_12_gram73 : Tree 12 := .split 2 0xb0655061 1 6 (141863825270063) box27719_12_gram74 box27719_12_gram77
private theorem box27719_12_gram73_checked : box27719_12_gram73.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram69_right = true :=
  Tree.checkToFrom_split_eq box27719_12_gram73_run box27719_12_gram73_left_eq box27719_12_gram73_right_eq box27719_12_gram74_checked box27719_12_gram77_checked

def box27719_12_gram69 : Tree 12 := .split 2 0x54b1b165 0 6 (185840251373117) box27719_12_gram70 box27719_12_gram73
private theorem box27719_12_gram69_checked : box27719_12_gram69.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram68_left = true :=
  Tree.checkToFrom_split_eq box27719_12_gram69_run box27719_12_gram69_left_eq box27719_12_gram69_right_eq box27719_12_gram70_checked box27719_12_gram73_checked

private def box27719_12_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram68_right.bind (run row27719Orientation.signs 1 0x5061))).map Grid.toRows)
private def box27719_12_gram80_run0 : Option (Grid 12) := box27719_12_gram80_run0Rows.map Grid.ofRows
private theorem box27719_12_gram80_run0_eq : (box27719_12_gram68_right.bind (run row27719Orientation.signs 1 0x5061)) = box27719_12_gram80_run0 := by decide +kernel

private theorem box27719_12_gram80_run : box27719_12_gram68_right.bind (run row27719Orientation.signs 1 0x5061) = box27719_12_gram80_run0 :=
  box27719_12_gram80_run0_eq

private def box27719_12_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram80_run0 0 0 0 6 (185840251373117) false).map Grid.toRows)
private def box27719_12_gram80_left : Option (Grid 12) := box27719_12_gram80_leftRows.map Grid.ofRows
private theorem box27719_12_gram80_left_eq : splitChild? row27719Orientation.signs box27719_12_gram80_run0 0 0 0 6 (185840251373117) false = box27719_12_gram80_left := by decide +kernel

private def box27719_12_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram80_run0 0 0 0 6 (185840251373117) true).map Grid.toRows)
private def box27719_12_gram80_right : Option (Grid 12) := box27719_12_gram80_rightRows.map Grid.ofRows
private theorem box27719_12_gram80_right_eq : splitChild? row27719Orientation.signs box27719_12_gram80_run0 0 0 0 6 (185840251373117) true = box27719_12_gram80_right := by decide +kernel

private def box27719_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram80_left.bind (run row27719Orientation.signs 3 0x52603210b065))).map Grid.toRows)
private def box27719_12_gram81_run0 : Option (Grid 12) := box27719_12_gram81_run0Rows.map Grid.ofRows
private theorem box27719_12_gram81_run0_eq : (box27719_12_gram80_left.bind (run row27719Orientation.signs 3 0x52603210b065)) = box27719_12_gram81_run0 := by decide +kernel

private theorem box27719_12_gram81_run : box27719_12_gram80_left.bind (run row27719Orientation.signs 3 0x52603210b065) = box27719_12_gram81_run0 :=
  box27719_12_gram81_run0_eq

private def box27719_12_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram81_run0 0 0 1 6 (186348308375781) false).map Grid.toRows)
private def box27719_12_gram81_left : Option (Grid 12) := box27719_12_gram81_leftRows.map Grid.ofRows
private theorem box27719_12_gram81_left_eq : splitChild? row27719Orientation.signs box27719_12_gram81_run0 0 0 1 6 (186348308375781) false = box27719_12_gram81_left := by decide +kernel

private def box27719_12_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram81_run0 0 0 1 6 (186348308375781) true).map Grid.toRows)
private def box27719_12_gram81_right : Option (Grid 12) := box27719_12_gram81_rightRows.map Grid.ofRows
private theorem box27719_12_gram81_right_eq : splitChild? row27719Orientation.signs box27719_12_gram81_run0 0 0 1 6 (186348308375781) true = box27719_12_gram81_right := by decide +kernel

private def box27719_12_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram81_left.bind (run row27719Orientation.signs 12 0x5263645143503250526354b132505410a386b16550616310))).map Grid.toRows)
private def box27719_12_gram82_run0 : Option (Grid 12) := box27719_12_gram82_run0Rows.map Grid.ofRows
private theorem box27719_12_gram82_run0_eq : (box27719_12_gram81_left.bind (run row27719Orientation.signs 12 0x5263645143503250526354b132505410a386b16550616310)) = box27719_12_gram82_run0 := by decide +kernel

private theorem box27719_12_gram82_run : box27719_12_gram81_left.bind (run row27719Orientation.signs 12 0x5263645143503250526354b132505410a386b16550616310) = box27719_12_gram82_run0 :=
  box27719_12_gram82_run0_eq

private def box27719_12_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram82_run0 0 0 0 6 (174465102095355) false).map Grid.toRows)
private def box27719_12_gram82_left : Option (Grid 12) := box27719_12_gram82_leftRows.map Grid.ofRows
private theorem box27719_12_gram82_left_eq : splitChild? row27719Orientation.signs box27719_12_gram82_run0 0 0 0 6 (174465102095355) false = box27719_12_gram82_left := by decide +kernel

private def box27719_12_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram82_run0 0 0 0 6 (174465102095355) true).map Grid.toRows)
private def box27719_12_gram82_right : Option (Grid 12) := box27719_12_gram82_rightRows.map Grid.ofRows
private theorem box27719_12_gram82_right_eq : splitChild? row27719Orientation.signs box27719_12_gram82_run0 0 0 0 6 (174465102095355) true = box27719_12_gram82_right := by decide +kernel

private def box27719_12_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram82_left.bind (run row27719Orientation.signs 23 0x42a7a463a263a653a472423143503250642043b942a7a386b365a463a26340b1b061506142315321216064106310))).map Grid.toRows)
private def box27719_12_gram83_run0 : Option (Grid 12) := box27719_12_gram83_run0Rows.map Grid.ofRows
private theorem box27719_12_gram83_run0_eq : (box27719_12_gram82_left.bind (run row27719Orientation.signs 23 0x42a7a463a263a653a472423143503250642043b942a7a386b365a463a26340b1b061506142315321216064106310)) = box27719_12_gram83_run0 := by decide +kernel

private theorem box27719_12_gram83_run : box27719_12_gram82_left.bind (run row27719Orientation.signs 23 0x42a7a463a263a653a472423143503250642043b942a7a386b365a463a26340b1b061506142315321216064106310) = box27719_12_gram83_run0 :=
  box27719_12_gram83_run0_eq

def box27719_12_gram83 : Tree 12 := .close 23 0x42a7a463a263a653a472423143503250642043b942a7a386b365a463a26340b1b061506142315321216064106310
private theorem box27719_12_gram83_checked : box27719_12_gram83.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram82_left = true :=
  Tree.checkToFrom_close_eq box27719_12_gram83_run (by decide +kernel)

private def box27719_12_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram82_right.bind (run row27719Orientation.signs 15 0x642042a7a463a263a65364b14031b49043b9a386b365b061532121606310))).map Grid.toRows)
private def box27719_12_gram84_run0 : Option (Grid 12) := box27719_12_gram84_run0Rows.map Grid.ofRows
private theorem box27719_12_gram84_run0_eq : (box27719_12_gram82_right.bind (run row27719Orientation.signs 15 0x642042a7a463a263a65364b14031b49043b9a386b365b061532121606310)) = box27719_12_gram84_run0 := by decide +kernel

private theorem box27719_12_gram84_run : box27719_12_gram82_right.bind (run row27719Orientation.signs 15 0x642042a7a463a263a65364b14031b49043b9a386b365b061532121606310) = box27719_12_gram84_run0 :=
  box27719_12_gram84_run0_eq

def box27719_12_gram84 : Tree 12 := .close 15 0x642042a7a463a263a65364b14031b49043b9a386b365b061532121606310
private theorem box27719_12_gram84_checked : box27719_12_gram84.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram82_right = true :=
  Tree.checkToFrom_close_eq box27719_12_gram84_run (by decide +kernel)

def box27719_12_gram82 : Tree 12 := .split 12 0x5263645143503250526354b132505410a386b16550616310 0 6 (174465102095355) box27719_12_gram83 box27719_12_gram84
private theorem box27719_12_gram82_checked : box27719_12_gram82.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram81_left = true :=
  Tree.checkToFrom_split_eq box27719_12_gram82_run box27719_12_gram82_left_eq box27719_12_gram82_right_eq box27719_12_gram83_checked box27719_12_gram84_checked

private def box27719_12_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram81_right.bind (run row27719Orientation.signs 13 0x21303250526343503250526354b1b0413210b165506121606310))).map Grid.toRows)
private def box27719_12_gram85_run0 : Option (Grid 12) := box27719_12_gram85_run0Rows.map Grid.ofRows
private theorem box27719_12_gram85_run0_eq : (box27719_12_gram81_right.bind (run row27719Orientation.signs 13 0x21303250526343503250526354b1b0413210b165506121606310)) = box27719_12_gram85_run0 := by decide +kernel

private theorem box27719_12_gram85_run : box27719_12_gram81_right.bind (run row27719Orientation.signs 13 0x21303250526343503250526354b1b0413210b165506121606310) = box27719_12_gram85_run0 :=
  box27719_12_gram85_run0_eq

private def box27719_12_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram85_run0 0 0 0 6 (174465102095355) false).map Grid.toRows)
private def box27719_12_gram85_left : Option (Grid 12) := box27719_12_gram85_leftRows.map Grid.ofRows
private theorem box27719_12_gram85_left_eq : splitChild? row27719Orientation.signs box27719_12_gram85_run0 0 0 0 6 (174465102095355) false = box27719_12_gram85_left := by decide +kernel

private def box27719_12_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram85_run0 0 0 0 6 (174465102095355) true).map Grid.toRows)
private def box27719_12_gram85_right : Option (Grid 12) := box27719_12_gram85_rightRows.map Grid.ofRows
private theorem box27719_12_gram85_right_eq : splitChild? row27719Orientation.signs box27719_12_gram85_run0 0 0 0 6 (174465102095355) true = box27719_12_gram85_right := by decide +kernel

private def box27719_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram85_left.bind (run row27719Orientation.signs 32 0x42a7a48787a684a6a6748764a4638463a253a47276426451425153413250213064205420431043b942a784a6b365a463a263526350624062435250425432645153414231325021306420542042a7a463a26352635062435240b16451534142313250642042a7b065a463a2635263506254b140b164515321b490325021306410541043103210a386b065526340b1b0615061532121606310))).map Grid.toRows)
private def box27719_12_gram86_run0 : Option (Grid 12) := box27719_12_gram86_run0Rows.map Grid.ofRows
private theorem box27719_12_gram86_run0_eq : (box27719_12_gram85_left.bind (run row27719Orientation.signs 32 0x42a7a48787a684a6a6748764a4638463a253a47276426451425153413250213064205420431043b942a784a6b365a463a263526350624062435250425432645153414231325021306420542042a7a463a26352635062435240b16451534142313250642042a7b065a463a2635263506254b140b164515321b490325021306410541043103210a386b065526340b1b0615061532121606310)) = box27719_12_gram86_run0 := by decide +kernel

private def box27719_12_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram86_run0.bind (run row27719Orientation.signs 32 0x42a7a48787a684a6a6748764a4638463a253a47276426451425153413250213064205420431043b942a784a6b365a463a263526350624062435250425432645153414231325021306420542042a7a463a263526350624352))).map Grid.toRows)
private def box27719_12_gram86_run32 : Option (Grid 12) := box27719_12_gram86_run32Rows.map Grid.ofRows
private theorem box27719_12_gram86_run32_eq : (box27719_12_gram86_run0.bind (run row27719Orientation.signs 32 0x42a7a48787a684a6a6748764a4638463a253a47276426451425153413250213064205420431043b942a784a6b365a463a263526350624062435250425432645153414231325021306420542042a7a463a263526350624352)) = box27719_12_gram86_run32 := by decide +kernel

private def box27719_12_gram86_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram86_run32.bind (run row27719Orientation.signs 12 0x42a7a48787a684a6a6748764a4638463a253a47276426451))).map Grid.toRows)
private def box27719_12_gram86_run64 : Option (Grid 12) := box27719_12_gram86_run64Rows.map Grid.ofRows
private theorem box27719_12_gram86_run64_eq : (box27719_12_gram86_run32.bind (run row27719Orientation.signs 12 0x42a7a48787a684a6a6748764a4638463a253a47276426451)) = box27719_12_gram86_run64 := by decide +kernel

private theorem box27719_12_gram86_run : box27719_12_gram85_left.bind (run row27719Orientation.signs 76 0x42a7a48787a684a6a6748764a4638463a253a47276426451425153413250213064205420431043b942a784a6b365a463a263526350624062435250425432645153414231325021306420542042a7a463a26352635062435240b16451534142313250642042a7b065a463a2635263506254b140b164515321b490325021306410541043103210a386b065526340b1b0615061532121606310) = box27719_12_gram86_run64 :=
  run_from_eq row27719Orientation.signs 32 44 0x42a7a48787a684a6a6748764a4638463a253a47276426451425153413250213064205420431043b942a784a6b365a463a263526350624062435250425432645153414231325021306420542042a7a463a26352635062435240b16451534142313250642042a7b065a463a2635263506254b140b164515321b490325021306410541043103210a386b065526340b1b0615061532121606310 box27719_12_gram86_run0_eq (run_from_eq row27719Orientation.signs 32 12 0x42a7a48787a684a6a6748764a4638463a253a47276426451425153413250213064205420431043b942a784a6b365a463a263526350624062435250425432645153414231325021306420542042a7a463a263526350624352 box27719_12_gram86_run32_eq (box27719_12_gram86_run64_eq))

def box27719_12_gram86 : Tree 12 := .close 76 0x42a7a48787a684a6a6748764a4638463a253a47276426451425153413250213064205420431043b942a784a6b365a463a263526350624062435250425432645153414231325021306420542042a7a463a26352635062435240b16451534142313250642042a7b065a463a2635263506254b140b164515321b490325021306410541043103210a386b065526340b1b0615061532121606310
private theorem box27719_12_gram86_checked : box27719_12_gram86.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram85_left = true :=
  Tree.checkToFrom_close_eq box27719_12_gram86_run (by decide +kernel)

private def box27719_12_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram85_right.bind (run row27719Orientation.signs 16 0x325054102165506240b152635321b4903250a3862165b0655263506221606310))).map Grid.toRows)
private def box27719_12_gram87_run0 : Option (Grid 12) := box27719_12_gram87_run0Rows.map Grid.ofRows
private theorem box27719_12_gram87_run0_eq : (box27719_12_gram85_right.bind (run row27719Orientation.signs 16 0x325054102165506240b152635321b4903250a3862165b0655263506221606310)) = box27719_12_gram87_run0 := by decide +kernel

private theorem box27719_12_gram87_run : box27719_12_gram85_right.bind (run row27719Orientation.signs 16 0x325054102165506240b152635321b4903250a3862165b0655263506221606310) = box27719_12_gram87_run0 :=
  box27719_12_gram87_run0_eq

private def box27719_12_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram87_run0 0 0 1 6 (197469429152210) false).map Grid.toRows)
private def box27719_12_gram87_left : Option (Grid 12) := box27719_12_gram87_leftRows.map Grid.ofRows
private theorem box27719_12_gram87_left_eq : splitChild? row27719Orientation.signs box27719_12_gram87_run0 0 0 1 6 (197469429152210) false = box27719_12_gram87_left := by decide +kernel

private def box27719_12_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram87_run0 0 0 1 6 (197469429152210) true).map Grid.toRows)
private def box27719_12_gram87_right : Option (Grid 12) := box27719_12_gram87_rightRows.map Grid.ofRows
private theorem box27719_12_gram87_right_eq : splitChild? row27719Orientation.signs box27719_12_gram87_run0 0 0 1 6 (197469429152210) true = box27719_12_gram87_right := by decide +kernel

private def box27719_12_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram87_left.bind (run row27719Orientation.signs 31 0x42a7a463a653a253a4724352643264b154b142315321b4903250431043b942a7a386b365b1652165a463a2635263905340b1b06150616451532121606310))).map Grid.toRows)
private def box27719_12_gram88_run0 : Option (Grid 12) := box27719_12_gram88_run0Rows.map Grid.ofRows
private theorem box27719_12_gram88_run0_eq : (box27719_12_gram87_left.bind (run row27719Orientation.signs 31 0x42a7a463a653a253a4724352643264b154b142315321b4903250431043b942a7a386b365b1652165a463a2635263905340b1b06150616451532121606310)) = box27719_12_gram88_run0 := by decide +kernel

private theorem box27719_12_gram88_run : box27719_12_gram87_left.bind (run row27719Orientation.signs 31 0x42a7a463a653a253a4724352643264b154b142315321b4903250431043b942a7a386b365b1652165a463a2635263905340b1b06150616451532121606310) = box27719_12_gram88_run0 :=
  box27719_12_gram88_run0_eq

def box27719_12_gram88 : Tree 12 := .close 31 0x42a7a463a653a253a4724352643264b154b142315321b4903250431043b942a7a386b365b1652165a463a2635263905340b1b06150616451532121606310
private theorem box27719_12_gram88_checked : box27719_12_gram88.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram87_left = true :=
  Tree.checkToFrom_close_eq box27719_12_gram88_run (by decide +kernel)

private def box27719_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram87_right.bind (run row27719Orientation.signs 29 0x60426451542042a7a463a263435254b164515321b4904250325021305410321042a7a386b1652165b065a463a263526350616451532121606310))).map Grid.toRows)
private def box27719_12_gram89_run0 : Option (Grid 12) := box27719_12_gram89_run0Rows.map Grid.ofRows
private theorem box27719_12_gram89_run0_eq : (box27719_12_gram87_right.bind (run row27719Orientation.signs 29 0x60426451542042a7a463a263435254b164515321b4904250325021305410321042a7a386b1652165b065a463a263526350616451532121606310)) = box27719_12_gram89_run0 := by decide +kernel

private theorem box27719_12_gram89_run : box27719_12_gram87_right.bind (run row27719Orientation.signs 29 0x60426451542042a7a463a263435254b164515321b4904250325021305410321042a7a386b1652165b065a463a263526350616451532121606310) = box27719_12_gram89_run0 :=
  box27719_12_gram89_run0_eq

def box27719_12_gram89 : Tree 12 := .close 29 0x60426451542042a7a463a263435254b164515321b4904250325021305410321042a7a386b1652165b065a463a263526350616451532121606310
private theorem box27719_12_gram89_checked : box27719_12_gram89.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram87_right = true :=
  Tree.checkToFrom_close_eq box27719_12_gram89_run (by decide +kernel)

def box27719_12_gram87 : Tree 12 := .split 16 0x325054102165506240b152635321b4903250a3862165b0655263506221606310 1 6 (197469429152210) box27719_12_gram88 box27719_12_gram89
private theorem box27719_12_gram87_checked : box27719_12_gram87.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram85_right = true :=
  Tree.checkToFrom_split_eq box27719_12_gram87_run box27719_12_gram87_left_eq box27719_12_gram87_right_eq box27719_12_gram88_checked box27719_12_gram89_checked

def box27719_12_gram85 : Tree 12 := .split 13 0x21303250526343503250526354b1b0413210b165506121606310 0 6 (174465102095355) box27719_12_gram86 box27719_12_gram87
private theorem box27719_12_gram85_checked : box27719_12_gram85.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram81_right = true :=
  Tree.checkToFrom_split_eq box27719_12_gram85_run box27719_12_gram85_left_eq box27719_12_gram85_right_eq box27719_12_gram86_checked box27719_12_gram87_checked

def box27719_12_gram81 : Tree 12 := .split 3 0x52603210b065 1 6 (186348308375781) box27719_12_gram82 box27719_12_gram85
private theorem box27719_12_gram81_checked : box27719_12_gram81.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram80_left = true :=
  Tree.checkToFrom_split_eq box27719_12_gram81_run box27719_12_gram81_left_eq box27719_12_gram81_right_eq box27719_12_gram82_checked box27719_12_gram85_checked

private def box27719_12_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram80_right.bind (run row27719Orientation.signs 3 0x5260a3656310))).map Grid.toRows)
private def box27719_12_gram90_run0 : Option (Grid 12) := box27719_12_gram90_run0Rows.map Grid.ofRows
private theorem box27719_12_gram90_run0_eq : (box27719_12_gram80_right.bind (run row27719Orientation.signs 3 0x5260a3656310)) = box27719_12_gram90_run0 := by decide +kernel

private theorem box27719_12_gram90_run : box27719_12_gram80_right.bind (run row27719Orientation.signs 3 0x5260a3656310) = box27719_12_gram90_run0 :=
  box27719_12_gram90_run0_eq

private def box27719_12_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram90_run0 0 0 1 6 (186348308375781) false).map Grid.toRows)
private def box27719_12_gram90_left : Option (Grid 12) := box27719_12_gram90_leftRows.map Grid.ofRows
private theorem box27719_12_gram90_left_eq : splitChild? row27719Orientation.signs box27719_12_gram90_run0 0 0 1 6 (186348308375781) false = box27719_12_gram90_left := by decide +kernel

private def box27719_12_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram90_run0 0 0 1 6 (186348308375781) true).map Grid.toRows)
private def box27719_12_gram90_right : Option (Grid 12) := box27719_12_gram90_rightRows.map Grid.ofRows
private theorem box27719_12_gram90_right_eq : splitChild? row27719Orientation.signs box27719_12_gram90_run0 0 0 1 6 (186348308375781) true = box27719_12_gram90_right := by decide +kernel

private def box27719_12_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram90_left.bind (run row27719Orientation.signs 10 0x52633250526354b13210b165b065506121606310))).map Grid.toRows)
private def box27719_12_gram91_run0 : Option (Grid 12) := box27719_12_gram91_run0Rows.map Grid.ofRows
private theorem box27719_12_gram91_run0_eq : (box27719_12_gram90_left.bind (run row27719Orientation.signs 10 0x52633250526354b13210b165b065506121606310)) = box27719_12_gram91_run0 := by decide +kernel

private theorem box27719_12_gram91_run : box27719_12_gram90_left.bind (run row27719Orientation.signs 10 0x52633250526354b13210b165b065506121606310) = box27719_12_gram91_run0 :=
  box27719_12_gram91_run0_eq

private def box27719_12_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram91_run0 0 0 0 6 (197215400650878) false).map Grid.toRows)
private def box27719_12_gram91_left : Option (Grid 12) := box27719_12_gram91_leftRows.map Grid.ofRows
private theorem box27719_12_gram91_left_eq : splitChild? row27719Orientation.signs box27719_12_gram91_run0 0 0 0 6 (197215400650878) false = box27719_12_gram91_left := by decide +kernel

private def box27719_12_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram91_run0 0 0 0 6 (197215400650878) true).map Grid.toRows)
private def box27719_12_gram91_right : Option (Grid 12) := box27719_12_gram91_rightRows.map Grid.ofRows
private theorem box27719_12_gram91_right_eq : splitChild? row27719Orientation.signs box27719_12_gram91_run0 0 0 0 6 (197215400650878) true = box27719_12_gram91_right := by decide +kernel

private def box27719_12_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram91_left.bind (run row27719Orientation.signs 32 0x5421542042a7a4635263a653a253506264b140315321b490325043b9a386b365b0655263a6539053506243b16451532154903250a386b36552635062b06150615321216032506310))).map Grid.toRows)
private def box27719_12_gram92_run0 : Option (Grid 12) := box27719_12_gram92_run0Rows.map Grid.ofRows
private theorem box27719_12_gram92_run0_eq : (box27719_12_gram91_left.bind (run row27719Orientation.signs 32 0x5421542042a7a4635263a653a253506264b140315321b490325043b9a386b365b0655263a6539053506243b16451532154903250a386b36552635062b06150615321216032506310)) = box27719_12_gram92_run0 := by decide +kernel

private def box27719_12_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram92_run0.bind (run row27719Orientation.signs 4 0x5421542042a7a463))).map Grid.toRows)
private def box27719_12_gram92_run32 : Option (Grid 12) := box27719_12_gram92_run32Rows.map Grid.ofRows
private theorem box27719_12_gram92_run32_eq : (box27719_12_gram92_run0.bind (run row27719Orientation.signs 4 0x5421542042a7a463)) = box27719_12_gram92_run32 := by decide +kernel

private theorem box27719_12_gram92_run : box27719_12_gram91_left.bind (run row27719Orientation.signs 36 0x5421542042a7a4635263a653a253506264b140315321b490325043b9a386b365b0655263a6539053506243b16451532154903250a386b36552635062b06150615321216032506310) = box27719_12_gram92_run32 :=
  run_from_eq row27719Orientation.signs 32 4 0x5421542042a7a4635263a653a253506264b140315321b490325043b9a386b365b0655263a6539053506243b16451532154903250a386b36552635062b06150615321216032506310 box27719_12_gram92_run0_eq (box27719_12_gram92_run32_eq)

def box27719_12_gram92 : Tree 12 := .close 36 0x5421542042a7a4635263a653a253506264b140315321b490325043b9a386b365b0655263a6539053506243b16451532154903250a386b36552635062b06150615321216032506310
private theorem box27719_12_gram92_checked : box27719_12_gram92.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram91_left = true :=
  Tree.checkToFrom_close_eq box27719_12_gram92_run (by decide +kernel)

private def box27719_12_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram91_right.bind (run row27719Orientation.signs 11 0x84935263506298b143b132509140b365532121606310))).map Grid.toRows)
private def box27719_12_gram93_run0 : Option (Grid 12) := box27719_12_gram93_run0Rows.map Grid.ofRows
private theorem box27719_12_gram93_run0_eq : (box27719_12_gram91_right.bind (run row27719Orientation.signs 11 0x84935263506298b143b132509140b365532121606310)) = box27719_12_gram93_run0 := by decide +kernel

private theorem box27719_12_gram93_run : box27719_12_gram91_right.bind (run row27719Orientation.signs 11 0x84935263506298b143b132509140b365532121606310) = box27719_12_gram93_run0 :=
  box27719_12_gram93_run0_eq

private def box27719_12_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram93_run0 0 0 1 6 (175227187599351) false).map Grid.toRows)
private def box27719_12_gram93_left : Option (Grid 12) := box27719_12_gram93_leftRows.map Grid.ofRows
private theorem box27719_12_gram93_left_eq : splitChild? row27719Orientation.signs box27719_12_gram93_run0 0 0 1 6 (175227187599351) false = box27719_12_gram93_left := by decide +kernel

private def box27719_12_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram93_run0 0 0 1 6 (175227187599351) true).map Grid.toRows)
private def box27719_12_gram93_right : Option (Grid 12) := box27719_12_gram93_rightRows.map Grid.ofRows
private theorem box27719_12_gram93_right_eq : splitChild? row27719Orientation.signs box27719_12_gram93_run0 0 0 1 6 (175227187599351) true = box27719_12_gram93_right := by decide +kernel

private def box27719_12_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram93_left.bind (run row27719Orientation.signs 23 0x42a7a486a263a65386b184b164b142315321b490325043b9a386b365b1659053b061506164515321549021606310))).map Grid.toRows)
private def box27719_12_gram94_run0 : Option (Grid 12) := box27719_12_gram94_run0Rows.map Grid.ofRows
private theorem box27719_12_gram94_run0_eq : (box27719_12_gram93_left.bind (run row27719Orientation.signs 23 0x42a7a486a263a65386b184b164b142315321b490325043b9a386b365b1659053b061506164515321549021606310)) = box27719_12_gram94_run0 := by decide +kernel

private theorem box27719_12_gram94_run : box27719_12_gram93_left.bind (run row27719Orientation.signs 23 0x42a7a486a263a65386b184b164b142315321b490325043b9a386b365b1659053b061506164515321549021606310) = box27719_12_gram94_run0 :=
  box27719_12_gram94_run0_eq

def box27719_12_gram94 : Tree 12 := .close 23 0x42a7a486a263a65386b184b164b142315321b490325043b9a386b365b1659053b061506164515321549021606310
private theorem box27719_12_gram94_checked : box27719_12_gram94.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram93_left = true :=
  Tree.checkToFrom_close_eq box27719_12_gram94_run (by decide +kernel)

private def box27719_12_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram93_right.bind (run row27719Orientation.signs 23 0x42a7a486a653a25384b164b1645142315321b490549043503250a386b165216552639053b0615061532121606310))).map Grid.toRows)
private def box27719_12_gram95_run0 : Option (Grid 12) := box27719_12_gram95_run0Rows.map Grid.ofRows
private theorem box27719_12_gram95_run0_eq : (box27719_12_gram93_right.bind (run row27719Orientation.signs 23 0x42a7a486a653a25384b164b1645142315321b490549043503250a386b165216552639053b0615061532121606310)) = box27719_12_gram95_run0 := by decide +kernel

private theorem box27719_12_gram95_run : box27719_12_gram93_right.bind (run row27719Orientation.signs 23 0x42a7a486a653a25384b164b1645142315321b490549043503250a386b165216552639053b0615061532121606310) = box27719_12_gram95_run0 :=
  box27719_12_gram95_run0_eq

def box27719_12_gram95 : Tree 12 := .close 23 0x42a7a486a653a25384b164b1645142315321b490549043503250a386b165216552639053b0615061532121606310
private theorem box27719_12_gram95_checked : box27719_12_gram95.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram93_right = true :=
  Tree.checkToFrom_close_eq box27719_12_gram95_run (by decide +kernel)

def box27719_12_gram93 : Tree 12 := .split 11 0x84935263506298b143b132509140b365532121606310 1 6 (175227187599351) box27719_12_gram94 box27719_12_gram95
private theorem box27719_12_gram93_checked : box27719_12_gram93.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram91_right = true :=
  Tree.checkToFrom_split_eq box27719_12_gram93_run box27719_12_gram93_left_eq box27719_12_gram93_right_eq box27719_12_gram94_checked box27719_12_gram95_checked

def box27719_12_gram91 : Tree 12 := .split 10 0x52633250526354b13210b165b065506121606310 0 6 (197215400650878) box27719_12_gram92 box27719_12_gram93
private theorem box27719_12_gram91_checked : box27719_12_gram91.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram90_left = true :=
  Tree.checkToFrom_split_eq box27719_12_gram91_run box27719_12_gram91_left_eq box27719_12_gram91_right_eq box27719_12_gram92_checked box27719_12_gram93_checked

private def box27719_12_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram90_right.bind (run row27719Orientation.signs 1 0xb165))).map Grid.toRows)
private def box27719_12_gram96_run0 : Option (Grid 12) := box27719_12_gram96_run0Rows.map Grid.ofRows
private theorem box27719_12_gram96_run0_eq : (box27719_12_gram90_right.bind (run row27719Orientation.signs 1 0xb165)) = box27719_12_gram96_run0 := by decide +kernel

private theorem box27719_12_gram96_run : box27719_12_gram90_right.bind (run row27719Orientation.signs 1 0xb165) = box27719_12_gram96_run0 :=
  box27719_12_gram96_run0_eq

private def box27719_12_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram96_run0 0 0 0 6 (197215400650878) false).map Grid.toRows)
private def box27719_12_gram96_left : Option (Grid 12) := box27719_12_gram96_leftRows.map Grid.ofRows
private theorem box27719_12_gram96_left_eq : splitChild? row27719Orientation.signs box27719_12_gram96_run0 0 0 0 6 (197215400650878) false = box27719_12_gram96_left := by decide +kernel

private def box27719_12_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram96_run0 0 0 0 6 (197215400650878) true).map Grid.toRows)
private def box27719_12_gram96_right : Option (Grid 12) := box27719_12_gram96_rightRows.map Grid.ofRows
private theorem box27719_12_gram96_right_eq : splitChild? row27719Orientation.signs box27719_12_gram96_run0 0 0 0 6 (197215400650878) true = box27719_12_gram96_right := by decide +kernel

private def box27719_12_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram96_left.bind (run row27719Orientation.signs 16 0x506243b1b3655263b0515321321021658493526398b143b13210b36521606310))).map Grid.toRows)
private def box27719_12_gram97_run0 : Option (Grid 12) := box27719_12_gram97_run0Rows.map Grid.ofRows
private theorem box27719_12_gram97_run0_eq : (box27719_12_gram96_left.bind (run row27719Orientation.signs 16 0x506243b1b3655263b0515321321021658493526398b143b13210b36521606310)) = box27719_12_gram97_run0 := by decide +kernel

private theorem box27719_12_gram97_run : box27719_12_gram96_left.bind (run row27719Orientation.signs 16 0x506243b1b3655263b0515321321021658493526398b143b13210b36521606310) = box27719_12_gram97_run0 :=
  box27719_12_gram97_run0_eq

private def box27719_12_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram97_run0 0 0 1 6 (197469429152210) false).map Grid.toRows)
private def box27719_12_gram97_left : Option (Grid 12) := box27719_12_gram97_leftRows.map Grid.ofRows
private theorem box27719_12_gram97_left_eq : splitChild? row27719Orientation.signs box27719_12_gram97_run0 0 0 1 6 (197469429152210) false = box27719_12_gram97_left := by decide +kernel

private def box27719_12_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram97_run0 0 0 1 6 (197469429152210) true).map Grid.toRows)
private def box27719_12_gram97_right : Option (Grid 12) := box27719_12_gram97_rightRows.map Grid.ofRows
private theorem box27719_12_gram97_right_eq : splitChild? row27719Orientation.signs box27719_12_gram97_run0 0 0 1 6 (197469429152210) true = box27719_12_gram97_right := by decide +kernel

private def box27719_12_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram97_left.bind (run row27719Orientation.signs 32 0x542042a7a4865263a653a253506284b164b154b140b16451423140315321b4903250541043b9a386b365b1652165b0655263905340b1b0615061532121606310))).map Grid.toRows)
private def box27719_12_gram98_run0 : Option (Grid 12) := box27719_12_gram98_run0Rows.map Grid.ofRows
private theorem box27719_12_gram98_run0_eq : (box27719_12_gram97_left.bind (run row27719Orientation.signs 32 0x542042a7a4865263a653a253506284b164b154b140b16451423140315321b4903250541043b9a386b365b1652165b0655263905340b1b0615061532121606310)) = box27719_12_gram98_run0 := by decide +kernel

private theorem box27719_12_gram98_run : box27719_12_gram97_left.bind (run row27719Orientation.signs 32 0x542042a7a4865263a653a253506284b164b154b140b16451423140315321b4903250541043b9a386b365b1652165b0655263905340b1b0615061532121606310) = box27719_12_gram98_run0 :=
  box27719_12_gram98_run0_eq

def box27719_12_gram98 : Tree 12 := .close 32 0x542042a7a4865263a653a253506284b164b154b140b16451423140315321b4903250541043b9a386b365b1652165b0655263905340b1b0615061532121606310
private theorem box27719_12_gram98_checked : box27719_12_gram98.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram97_left = true :=
  Tree.checkToFrom_close_eq box27719_12_gram98_run (by decide +kernel)

private def box27719_12_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram97_right.bind (run row27719Orientation.signs 25 0xb42042a7a486b265a25384b16451b4905263905354b140b1b051532195b0b49054103210a386b1652165b065905350616310))).map Grid.toRows)
private def box27719_12_gram99_run0 : Option (Grid 12) := box27719_12_gram99_run0Rows.map Grid.ofRows
private theorem box27719_12_gram99_run0_eq : (box27719_12_gram97_right.bind (run row27719Orientation.signs 25 0xb42042a7a486b265a25384b16451b4905263905354b140b1b051532195b0b49054103210a386b1652165b065905350616310)) = box27719_12_gram99_run0 := by decide +kernel

private theorem box27719_12_gram99_run : box27719_12_gram97_right.bind (run row27719Orientation.signs 25 0xb42042a7a486b265a25384b16451b4905263905354b140b1b051532195b0b49054103210a386b1652165b065905350616310) = box27719_12_gram99_run0 :=
  box27719_12_gram99_run0_eq

def box27719_12_gram99 : Tree 12 := .close 25 0xb42042a7a486b265a25384b16451b4905263905354b140b1b051532195b0b49054103210a386b1652165b065905350616310
private theorem box27719_12_gram99_checked : box27719_12_gram99.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram97_right = true :=
  Tree.checkToFrom_close_eq box27719_12_gram99_run (by decide +kernel)

def box27719_12_gram97 : Tree 12 := .split 16 0x506243b1b3655263b0515321321021658493526398b143b13210b36521606310 1 6 (197469429152210) box27719_12_gram98 box27719_12_gram99
private theorem box27719_12_gram97_checked : box27719_12_gram97.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram96_left = true :=
  Tree.checkToFrom_split_eq box27719_12_gram97_run box27719_12_gram97_left_eq box27719_12_gram97_right_eq box27719_12_gram98_checked box27719_12_gram99_checked

private def box27719_12_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram96_right.bind (run row27719Orientation.signs 23 0x52635062b05132102165b0655263506253215021321021655263321021658493526398b143b13210b36521606310))).map Grid.toRows)
private def box27719_12_gram100_run0 : Option (Grid 12) := box27719_12_gram100_run0Rows.map Grid.ofRows
private theorem box27719_12_gram100_run0_eq : (box27719_12_gram96_right.bind (run row27719Orientation.signs 23 0x52635062b05132102165b0655263506253215021321021655263321021658493526398b143b13210b36521606310)) = box27719_12_gram100_run0 := by decide +kernel

private theorem box27719_12_gram100_run : box27719_12_gram96_right.bind (run row27719Orientation.signs 23 0x52635062b05132102165b0655263506253215021321021655263321021658493526398b143b13210b36521606310) = box27719_12_gram100_run0 :=
  box27719_12_gram100_run0_eq

private def box27719_12_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram100_run0 0 0 1 6 (197469429152210) false).map Grid.toRows)
private def box27719_12_gram100_left : Option (Grid 12) := box27719_12_gram100_leftRows.map Grid.ofRows
private theorem box27719_12_gram100_left_eq : splitChild? row27719Orientation.signs box27719_12_gram100_run0 0 0 1 6 (197469429152210) false = box27719_12_gram100_left := by decide +kernel

private def box27719_12_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_12_gram100_run0 0 0 1 6 (197469429152210) true).map Grid.toRows)
private def box27719_12_gram100_right : Option (Grid 12) := box27719_12_gram100_rightRows.map Grid.ofRows
private theorem box27719_12_gram100_right_eq : splitChild? row27719Orientation.signs box27719_12_gram100_run0 0 0 1 6 (197469429152210) true = box27719_12_gram100_right := by decide +kernel

private def box27719_12_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram100_left.bind (run row27719Orientation.signs 21 0x42a7a486a653a25384b164b1645142b0b4905490a386b265b165b065526390535061b251532121606310))).map Grid.toRows)
private def box27719_12_gram101_run0 : Option (Grid 12) := box27719_12_gram101_run0Rows.map Grid.ofRows
private theorem box27719_12_gram101_run0_eq : (box27719_12_gram100_left.bind (run row27719Orientation.signs 21 0x42a7a486a653a25384b164b1645142b0b4905490a386b265b165b065526390535061b251532121606310)) = box27719_12_gram101_run0 := by decide +kernel

private theorem box27719_12_gram101_run : box27719_12_gram100_left.bind (run row27719Orientation.signs 21 0x42a7a486a653a25384b164b1645142b0b4905490a386b265b165b065526390535061b251532121606310) = box27719_12_gram101_run0 :=
  box27719_12_gram101_run0_eq

def box27719_12_gram101 : Tree 12 := .close 21 0x42a7a486a653a25384b164b1645142b0b4905490a386b265b165b065526390535061b251532121606310
private theorem box27719_12_gram101_checked : box27719_12_gram101.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram100_left = true :=
  Tree.checkToFrom_close_eq box27719_12_gram101_run (by decide +kernel)

private def box27719_12_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_12_gram100_right.bind (run row27719Orientation.signs 14 0x65326321532121506310521032102165526350626052506160516310))).map Grid.toRows)
private def box27719_12_gram102_run0 : Option (Grid 12) := box27719_12_gram102_run0Rows.map Grid.ofRows
private theorem box27719_12_gram102_run0_eq : (box27719_12_gram100_right.bind (run row27719Orientation.signs 14 0x65326321532121506310521032102165526350626052506160516310)) = box27719_12_gram102_run0 := by decide +kernel

private theorem box27719_12_gram102_run : box27719_12_gram100_right.bind (run row27719Orientation.signs 14 0x65326321532121506310521032102165526350626052506160516310) = box27719_12_gram102_run0 :=
  box27719_12_gram102_run0_eq

def box27719_12_gram102 : Tree 12 := .close 14 0x65326321532121506310521032102165526350626052506160516310
private theorem box27719_12_gram102_checked : box27719_12_gram102.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram100_right = true :=
  Tree.checkToFrom_close_eq box27719_12_gram102_run (by decide +kernel)

def box27719_12_gram100 : Tree 12 := .split 23 0x52635062b05132102165b0655263506253215021321021655263321021658493526398b143b13210b36521606310 1 6 (197469429152210) box27719_12_gram101 box27719_12_gram102
private theorem box27719_12_gram100_checked : box27719_12_gram100.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram96_right = true :=
  Tree.checkToFrom_split_eq box27719_12_gram100_run box27719_12_gram100_left_eq box27719_12_gram100_right_eq box27719_12_gram101_checked box27719_12_gram102_checked

def box27719_12_gram96 : Tree 12 := .split 1 0xb165 0 6 (197215400650878) box27719_12_gram97 box27719_12_gram100
private theorem box27719_12_gram96_checked : box27719_12_gram96.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram90_right = true :=
  Tree.checkToFrom_split_eq box27719_12_gram96_run box27719_12_gram96_left_eq box27719_12_gram96_right_eq box27719_12_gram97_checked box27719_12_gram100_checked

def box27719_12_gram90 : Tree 12 := .split 3 0x5260a3656310 1 6 (186348308375781) box27719_12_gram91 box27719_12_gram96
private theorem box27719_12_gram90_checked : box27719_12_gram90.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram80_right = true :=
  Tree.checkToFrom_split_eq box27719_12_gram90_run box27719_12_gram90_left_eq box27719_12_gram90_right_eq box27719_12_gram91_checked box27719_12_gram96_checked

def box27719_12_gram80 : Tree 12 := .split 1 0x5061 0 6 (185840251373117) box27719_12_gram81 box27719_12_gram90
private theorem box27719_12_gram80_checked : box27719_12_gram80.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram68_right = true :=
  Tree.checkToFrom_split_eq box27719_12_gram80_run box27719_12_gram80_left_eq box27719_12_gram80_right_eq box27719_12_gram81_checked box27719_12_gram90_checked

def box27719_12_gram68 : Tree 12 := .split 0 0x0 1 6 (164106066822922) box27719_12_gram69 box27719_12_gram80
theorem box27719_12_gram68_checked : box27719_12_gram68.checkToFrom row27719Orientation.signs (fun _ => false) box27719_12_gram54_right = true :=
  Tree.checkToFrom_split_eq box27719_12_gram68_run box27719_12_gram68_left_eq box27719_12_gram68_right_eq box27719_12_gram69_checked box27719_12_gram80_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
