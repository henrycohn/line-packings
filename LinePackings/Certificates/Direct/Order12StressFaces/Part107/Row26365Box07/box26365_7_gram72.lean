module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box07.Bounds

/-! # Gram checks for row 26365 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_7_gram72_run : box26365_7_gram0_right.bind (run row26365Orientation.signs 0 0x0) = box26365_7_gram0_right :=
  run_from_zero row26365Orientation.signs 0 box26365_7_gram0_right

private def box26365_7_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram0_right 0 0 2 4 (-109257826106747) false).map Grid.toRows)
private def box26365_7_gram72_left : Option (Grid 12) := box26365_7_gram72_leftRows.map Grid.ofRows
private theorem box26365_7_gram72_left_eq : splitChild? row26365Orientation.signs box26365_7_gram0_right 0 0 2 4 (-109257826106747) false = box26365_7_gram72_left := by decide +kernel

private def box26365_7_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram0_right 0 0 2 4 (-109257826106747) true).map Grid.toRows)
private def box26365_7_gram72_right : Option (Grid 12) := box26365_7_gram72_rightRows.map Grid.ofRows
private theorem box26365_7_gram72_right_eq : splitChild? row26365Orientation.signs box26365_7_gram0_right 0 0 2 4 (-109257826106747) true = box26365_7_gram72_right := by decide +kernel

private def box26365_7_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram72_left.bind (run row26365Orientation.signs 16 0xa186a821a16565a1a261a186a8219240a1659041904284329132423132402140))).map Grid.toRows)
private def box26365_7_gram73_run0 : Option (Grid 12) := box26365_7_gram73_run0Rows.map Grid.ofRows
private theorem box26365_7_gram73_run0_eq : (box26365_7_gram72_left.bind (run row26365Orientation.signs 16 0xa186a821a16565a1a261a186a8219240a1659041904284329132423132402140)) = box26365_7_gram73_run0 := by decide +kernel

private theorem box26365_7_gram73_run : box26365_7_gram72_left.bind (run row26365Orientation.signs 16 0xa186a821a16565a1a261a186a8219240a1659041904284329132423132402140) = box26365_7_gram73_run0 :=
  box26365_7_gram73_run0_eq

private def box26365_7_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram73_run0 0 0 2 9 (-72775588664866) false).map Grid.toRows)
private def box26365_7_gram73_left : Option (Grid 12) := box26365_7_gram73_leftRows.map Grid.ofRows
private theorem box26365_7_gram73_left_eq : splitChild? row26365Orientation.signs box26365_7_gram73_run0 0 0 2 9 (-72775588664866) false = box26365_7_gram73_left := by decide +kernel

private def box26365_7_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram73_run0 0 0 2 9 (-72775588664866) true).map Grid.toRows)
private def box26365_7_gram73_right : Option (Grid 12) := box26365_7_gram73_rightRows.map Grid.ofRows
private theorem box26365_7_gram73_right_eq : splitChild? row26365Orientation.signs box26365_7_gram73_run0 0 0 2 9 (-72775588664866) true = box26365_7_gram73_right := by decide +kernel

private theorem box26365_7_gram74_run : box26365_7_gram73_left.bind (run row26365Orientation.signs 0 0x0) = box26365_7_gram73_left :=
  run_from_zero row26365Orientation.signs 0 box26365_7_gram73_left

private def box26365_7_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram73_left 0 0 2 4 (-144312247280537) false).map Grid.toRows)
private def box26365_7_gram74_left : Option (Grid 12) := box26365_7_gram74_leftRows.map Grid.ofRows
private theorem box26365_7_gram74_left_eq : splitChild? row26365Orientation.signs box26365_7_gram73_left 0 0 2 4 (-144312247280537) false = box26365_7_gram74_left := by decide +kernel

private def box26365_7_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram73_left 0 0 2 4 (-144312247280537) true).map Grid.toRows)
private def box26365_7_gram74_right : Option (Grid 12) := box26365_7_gram74_rightRows.map Grid.ofRows
private theorem box26365_7_gram74_right_eq : splitChild? row26365Orientation.signs box26365_7_gram73_left 0 0 2 4 (-144312247280537) true = box26365_7_gram74_right := by decide +kernel

private def box26365_7_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram74_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_7_gram75_run0 : Option (Grid 12) := box26365_7_gram75_run0Rows.map Grid.ofRows
private theorem box26365_7_gram75_run0_eq : (box26365_7_gram74_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_7_gram75_run0 := by decide +kernel

private theorem box26365_7_gram75_run : box26365_7_gram74_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_7_gram75_run0 :=
  box26365_7_gram75_run0_eq

def box26365_7_gram75 : Tree 12 := .close 1 0x4120
private theorem box26365_7_gram75_checked : box26365_7_gram75.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram74_left = true :=
  Tree.checkToFrom_close_eq box26365_7_gram75_run (by decide +kernel)

private def box26365_7_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram74_right.bind (run row26365Orientation.signs 16 0xa16565a1a251a186a821a165a2515293329096406394219460929642904265a1))).map Grid.toRows)
private def box26365_7_gram76_run0 : Option (Grid 12) := box26365_7_gram76_run0Rows.map Grid.ofRows
private theorem box26365_7_gram76_run0_eq : (box26365_7_gram74_right.bind (run row26365Orientation.signs 16 0xa16565a1a251a186a821a165a2515293329096406394219460929642904265a1)) = box26365_7_gram76_run0 := by decide +kernel

private theorem box26365_7_gram76_run : box26365_7_gram74_right.bind (run row26365Orientation.signs 16 0xa16565a1a251a186a821a165a2515293329096406394219460929642904265a1) = box26365_7_gram76_run0 :=
  box26365_7_gram76_run0_eq

private def box26365_7_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram76_run0 0 0 2 9 (-93360287299122) false).map Grid.toRows)
private def box26365_7_gram76_left : Option (Grid 12) := box26365_7_gram76_leftRows.map Grid.ofRows
private theorem box26365_7_gram76_left_eq : splitChild? row26365Orientation.signs box26365_7_gram76_run0 0 0 2 9 (-93360287299122) false = box26365_7_gram76_left := by decide +kernel

private def box26365_7_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram76_run0 0 0 2 9 (-93360287299122) true).map Grid.toRows)
private def box26365_7_gram76_right : Option (Grid 12) := box26365_7_gram76_rightRows.map Grid.ofRows
private theorem box26365_7_gram76_right_eq : splitChild? row26365Orientation.signs box26365_7_gram76_run0 0 0 2 9 (-93360287299122) true = box26365_7_gram76_right := by decide +kernel

private def box26365_7_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram76_left.bind (run row26365Orientation.signs 32 0xa386a186a16565a1a251a821a186a16565a1a251a821a186a16565a1a251a821a186a16565a1a251a821a186a16565a1a251a821a186a165a251a821a186529365a1a251a82132909140a186a1655293a253907265a1a8213290a386a376a16573927092907265a1a951a251634091407096a18673645293769274926092a821))).map Grid.toRows)
private def box26365_7_gram77_run0 : Option (Grid 12) := box26365_7_gram77_run0Rows.map Grid.ofRows
private theorem box26365_7_gram77_run0_eq : (box26365_7_gram76_left.bind (run row26365Orientation.signs 32 0xa386a186a16565a1a251a821a186a16565a1a251a821a186a16565a1a251a821a186a16565a1a251a821a186a16565a1a251a821a186a165a251a821a186529365a1a251a82132909140a186a1655293a253907265a1a8213290a386a376a16573927092907265a1a951a251634091407096a18673645293769274926092a821)) = box26365_7_gram77_run0 := by decide +kernel

private def box26365_7_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram77_run0.bind (run row26365Orientation.signs 32 0xa386a186a16565a1a251a821a186a16565a1a251a821a186a16565a1a251a821a186a16565a1a251a821a186a16565a1a251a821a186a165a251a821a1865293))).map Grid.toRows)
private def box26365_7_gram77_run32 : Option (Grid 12) := box26365_7_gram77_run32Rows.map Grid.ofRows
private theorem box26365_7_gram77_run32_eq : (box26365_7_gram77_run0.bind (run row26365Orientation.signs 32 0xa386a186a16565a1a251a821a186a16565a1a251a821a186a16565a1a251a821a186a16565a1a251a821a186a16565a1a251a821a186a165a251a821a1865293)) = box26365_7_gram77_run32 := by decide +kernel

private theorem box26365_7_gram77_run : box26365_7_gram76_left.bind (run row26365Orientation.signs 64 0xa386a186a16565a1a251a821a186a16565a1a251a821a186a16565a1a251a821a186a16565a1a251a821a186a16565a1a251a821a186a165a251a821a186529365a1a251a82132909140a186a1655293a253907265a1a8213290a386a376a16573927092907265a1a951a251634091407096a18673645293769274926092a821) = box26365_7_gram77_run32 :=
  run_from_eq row26365Orientation.signs 32 32 0xa386a186a16565a1a251a821a186a16565a1a251a821a186a16565a1a251a821a186a16565a1a251a821a186a16565a1a251a821a186a165a251a821a186529365a1a251a82132909140a186a1655293a253907265a1a8213290a386a376a16573927092907265a1a951a251634091407096a18673645293769274926092a821 box26365_7_gram77_run0_eq (box26365_7_gram77_run32_eq)

private def box26365_7_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram77_run32 0 0 2 4 (-126785036693642) false).map Grid.toRows)
private def box26365_7_gram77_left : Option (Grid 12) := box26365_7_gram77_leftRows.map Grid.ofRows
private theorem box26365_7_gram77_left_eq : splitChild? row26365Orientation.signs box26365_7_gram77_run32 0 0 2 4 (-126785036693642) false = box26365_7_gram77_left := by decide +kernel

private def box26365_7_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram77_run32 0 0 2 4 (-126785036693642) true).map Grid.toRows)
private def box26365_7_gram77_right : Option (Grid 12) := box26365_7_gram77_rightRows.map Grid.ofRows
private theorem box26365_7_gram77_right_eq : splitChild? row26365Orientation.signs box26365_7_gram77_run32 0 0 2 4 (-126785036693642) true = box26365_7_gram77_right := by decide +kernel

private def box26365_7_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram77_left.bind (run row26365Orientation.signs 8 0xa186a195a953a9629642a251a8212140))).map Grid.toRows)
private def box26365_7_gram78_run0 : Option (Grid 12) := box26365_7_gram78_run0Rows.map Grid.ofRows
private theorem box26365_7_gram78_run0_eq : (box26365_7_gram77_left.bind (run row26365Orientation.signs 8 0xa186a195a953a9629642a251a8212140)) = box26365_7_gram78_run0 := by decide +kernel

private theorem box26365_7_gram78_run : box26365_7_gram77_left.bind (run row26365Orientation.signs 8 0xa186a195a953a9629642a251a8212140) = box26365_7_gram78_run0 :=
  box26365_7_gram78_run0_eq

def box26365_7_gram78 : Tree 12 := .close 8 0xa186a195a953a9629642a251a8212140
private theorem box26365_7_gram78_checked : box26365_7_gram78.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram77_left = true :=
  Tree.checkToFrom_close_eq box26365_7_gram78_run (by decide +kernel)

private def box26365_7_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram77_right.bind (run row26365Orientation.signs 20 0x82a1a281a861a2618231a821324061402140321081a6a186a1952194a953a96296426042a251a821))).map Grid.toRows)
private def box26365_7_gram79_run0 : Option (Grid 12) := box26365_7_gram79_run0Rows.map Grid.ofRows
private theorem box26365_7_gram79_run0_eq : (box26365_7_gram77_right.bind (run row26365Orientation.signs 20 0x82a1a281a861a2618231a821324061402140321081a6a186a1952194a953a96296426042a251a821)) = box26365_7_gram79_run0 := by decide +kernel

private theorem box26365_7_gram79_run : box26365_7_gram77_right.bind (run row26365Orientation.signs 20 0x82a1a281a861a2618231a821324061402140321081a6a186a1952194a953a96296426042a251a821) = box26365_7_gram79_run0 :=
  box26365_7_gram79_run0_eq

def box26365_7_gram79 : Tree 12 := .close 20 0x82a1a281a861a2618231a821324061402140321081a6a186a1952194a953a96296426042a251a821
private theorem box26365_7_gram79_checked : box26365_7_gram79.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram77_right = true :=
  Tree.checkToFrom_close_eq box26365_7_gram79_run (by decide +kernel)

def box26365_7_gram77 : Tree 12 := .split 64 0xa386a186a16565a1a251a821a186a16565a1a251a821a186a16565a1a251a821a186a16565a1a251a821a186a16565a1a251a821a186a165a251a821a186529365a1a251a82132909140a186a1655293a253907265a1a8213290a386a376a16573927092907265a1a951a251634091407096a18673645293769274926092a821 2 4 (-126785036693642) box26365_7_gram78 box26365_7_gram79
private theorem box26365_7_gram77_checked : box26365_7_gram77.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram76_left = true :=
  Tree.checkToFrom_split_eq box26365_7_gram77_run box26365_7_gram77_left_eq box26365_7_gram77_right_eq box26365_7_gram78_checked box26365_7_gram79_checked

private def box26365_7_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram76_right.bind (run row26365Orientation.signs 20 0x843181a6a1958463a962a951a251a821634091406140a186219452936092964290429132a8213290))).map Grid.toRows)
private def box26365_7_gram80_run0 : Option (Grid 12) := box26365_7_gram80_run0Rows.map Grid.ofRows
private theorem box26365_7_gram80_run0_eq : (box26365_7_gram76_right.bind (run row26365Orientation.signs 20 0x843181a6a1958463a962a951a251a821634091406140a186219452936092964290429132a8213290)) = box26365_7_gram80_run0 := by decide +kernel

private theorem box26365_7_gram80_run : box26365_7_gram76_right.bind (run row26365Orientation.signs 20 0x843181a6a1958463a962a951a251a821634091406140a186219452936092964290429132a8213290) = box26365_7_gram80_run0 :=
  box26365_7_gram80_run0_eq

def box26365_7_gram80 : Tree 12 := .close 20 0x843181a6a1958463a962a951a251a821634091406140a186219452936092964290429132a8213290
private theorem box26365_7_gram80_checked : box26365_7_gram80.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram76_right = true :=
  Tree.checkToFrom_close_eq box26365_7_gram80_run (by decide +kernel)

def box26365_7_gram76 : Tree 12 := .split 16 0xa16565a1a251a186a821a165a2515293329096406394219460929642904265a1 2 9 (-93360287299122) box26365_7_gram77 box26365_7_gram80
private theorem box26365_7_gram76_checked : box26365_7_gram76.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram74_right = true :=
  Tree.checkToFrom_split_eq box26365_7_gram76_run box26365_7_gram76_left_eq box26365_7_gram76_right_eq box26365_7_gram77_checked box26365_7_gram80_checked

def box26365_7_gram74 : Tree 12 := .split 0 0x0 2 4 (-144312247280537) box26365_7_gram75 box26365_7_gram76
private theorem box26365_7_gram74_checked : box26365_7_gram74.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram73_left = true :=
  Tree.checkToFrom_split_eq box26365_7_gram74_run box26365_7_gram74_left_eq box26365_7_gram74_right_eq box26365_7_gram75_checked box26365_7_gram76_checked

private def box26365_7_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram73_right.bind (run row26365Orientation.signs 32 0x843181a6a1958463a953a962a3628132a951a251a82196406340914061402196a386a186a1655293609293429042813265a1a251a82142903290964093406340914061406310a165529360929642904265a1a26142903290))).map Grid.toRows)
private def box26365_7_gram81_run0 : Option (Grid 12) := box26365_7_gram81_run0Rows.map Grid.ofRows
private theorem box26365_7_gram81_run0_eq : (box26365_7_gram73_right.bind (run row26365Orientation.signs 32 0x843181a6a1958463a953a962a3628132a951a251a82196406340914061402196a386a186a1655293609293429042813265a1a251a82142903290964093406340914061406310a165529360929642904265a1a26142903290)) = box26365_7_gram81_run0 := by decide +kernel

private def box26365_7_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram81_run0.bind (run row26365Orientation.signs 12 0x843181a6a1958463a953a962a3628132a951a251a8219640))).map Grid.toRows)
private def box26365_7_gram81_run32 : Option (Grid 12) := box26365_7_gram81_run32Rows.map Grid.ofRows
private theorem box26365_7_gram81_run32_eq : (box26365_7_gram81_run0.bind (run row26365Orientation.signs 12 0x843181a6a1958463a953a962a3628132a951a251a8219640)) = box26365_7_gram81_run32 := by decide +kernel

private theorem box26365_7_gram81_run : box26365_7_gram73_right.bind (run row26365Orientation.signs 44 0x843181a6a1958463a953a962a3628132a951a251a82196406340914061402196a386a186a1655293609293429042813265a1a251a82142903290964093406340914061406310a165529360929642904265a1a26142903290) = box26365_7_gram81_run32 :=
  run_from_eq row26365Orientation.signs 32 12 0x843181a6a1958463a953a962a3628132a951a251a82196406340914061402196a386a186a1655293609293429042813265a1a251a82142903290964093406340914061406310a165529360929642904265a1a26142903290 box26365_7_gram81_run0_eq (box26365_7_gram81_run32_eq)

def box26365_7_gram81 : Tree 12 := .close 44 0x843181a6a1958463a953a962a3628132a951a251a82196406340914061402196a386a186a1655293609293429042813265a1a251a82142903290964093406340914061406310a165529360929642904265a1a26142903290
private theorem box26365_7_gram81_checked : box26365_7_gram81.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram73_right = true :=
  Tree.checkToFrom_close_eq box26365_7_gram81_run (by decide +kernel)

def box26365_7_gram73 : Tree 12 := .split 16 0xa186a821a16565a1a261a186a8219240a1659041904284329132423132402140 2 9 (-72775588664866) box26365_7_gram74 box26365_7_gram81
private theorem box26365_7_gram73_checked : box26365_7_gram73.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram72_left = true :=
  Tree.checkToFrom_split_eq box26365_7_gram73_run box26365_7_gram73_left_eq box26365_7_gram73_right_eq box26365_7_gram74_checked box26365_7_gram81_checked

private def box26365_7_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram72_right.bind (run row26365Orientation.signs 4 0xa1653280a2648462))).map Grid.toRows)
private def box26365_7_gram82_run0 : Option (Grid 12) := box26365_7_gram82_run0Rows.map Grid.ofRows
private theorem box26365_7_gram82_run0_eq : (box26365_7_gram72_right.bind (run row26365Orientation.signs 4 0xa1653280a2648462)) = box26365_7_gram82_run0 := by decide +kernel

private theorem box26365_7_gram82_run : box26365_7_gram72_right.bind (run row26365Orientation.signs 4 0xa1653280a2648462) = box26365_7_gram82_run0 :=
  box26365_7_gram82_run0_eq

private def box26365_7_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram82_run0 0 0 2 9 (-67545793703079) false).map Grid.toRows)
private def box26365_7_gram82_left : Option (Grid 12) := box26365_7_gram82_leftRows.map Grid.ofRows
private theorem box26365_7_gram82_left_eq : splitChild? row26365Orientation.signs box26365_7_gram82_run0 0 0 2 9 (-67545793703079) false = box26365_7_gram82_left := by decide +kernel

private def box26365_7_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram82_run0 0 0 2 9 (-67545793703079) true).map Grid.toRows)
private def box26365_7_gram82_right : Option (Grid 12) := box26365_7_gram82_rightRows.map Grid.ofRows
private theorem box26365_7_gram82_right_eq : splitChild? row26365Orientation.signs box26365_7_gram82_run0 0 0 2 9 (-67545793703079) true = box26365_7_gram82_right := by decide +kernel

private theorem box26365_7_gram83_run : box26365_7_gram82_left.bind (run row26365Orientation.signs 0 0x0) = box26365_7_gram82_left :=
  run_from_zero row26365Orientation.signs 0 box26365_7_gram82_left

private def box26365_7_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram82_left 0 0 2 4 (-67397020735380) false).map Grid.toRows)
private def box26365_7_gram83_left : Option (Grid 12) := box26365_7_gram83_leftRows.map Grid.ofRows
private theorem box26365_7_gram83_left_eq : splitChild? row26365Orientation.signs box26365_7_gram82_left 0 0 2 4 (-67397020735380) false = box26365_7_gram83_left := by decide +kernel

private def box26365_7_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram82_left 0 0 2 4 (-67397020735380) true).map Grid.toRows)
private def box26365_7_gram83_right : Option (Grid 12) := box26365_7_gram83_rightRows.map Grid.ofRows
private theorem box26365_7_gram83_right_eq : splitChild? row26365Orientation.signs box26365_7_gram82_left 0 0 2 4 (-67397020735380) true = box26365_7_gram83_right := by decide +kernel

private def box26365_7_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram83_left.bind (run row26365Orientation.signs 5 0x96406092a84296429042))).map Grid.toRows)
private def box26365_7_gram84_run0 : Option (Grid 12) := box26365_7_gram84_run0Rows.map Grid.ofRows
private theorem box26365_7_gram84_run0_eq : (box26365_7_gram83_left.bind (run row26365Orientation.signs 5 0x96406092a84296429042)) = box26365_7_gram84_run0 := by decide +kernel

private theorem box26365_7_gram84_run : box26365_7_gram83_left.bind (run row26365Orientation.signs 5 0x96406092a84296429042) = box26365_7_gram84_run0 :=
  box26365_7_gram84_run0_eq

private def box26365_7_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram84_run0 0 0 2 9 (-90745389818229) false).map Grid.toRows)
private def box26365_7_gram84_left : Option (Grid 12) := box26365_7_gram84_leftRows.map Grid.ofRows
private theorem box26365_7_gram84_left_eq : splitChild? row26365Orientation.signs box26365_7_gram84_run0 0 0 2 9 (-90745389818229) false = box26365_7_gram84_left := by decide +kernel

private def box26365_7_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_7_gram84_run0 0 0 2 9 (-90745389818229) true).map Grid.toRows)
private def box26365_7_gram84_right : Option (Grid 12) := box26365_7_gram84_rightRows.map Grid.ofRows
private theorem box26365_7_gram84_right_eq : splitChild? row26365Orientation.signs box26365_7_gram84_run0 0 0 2 9 (-90745389818229) true = box26365_7_gram84_right := by decide +kernel

private def box26365_7_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram84_left.bind (run row26365Orientation.signs 32 0xa953a962a342a251a321532196409240324021402130a386a1862194529360929072a8428432329096409340634092409140913070926092907263107096706476927492609296429042))).map Grid.toRows)
private def box26365_7_gram85_run0 : Option (Grid 12) := box26365_7_gram85_run0Rows.map Grid.ofRows
private theorem box26365_7_gram85_run0_eq : (box26365_7_gram84_left.bind (run row26365Orientation.signs 32 0xa953a962a342a251a321532196409240324021402130a386a1862194529360929072a8428432329096409340634092409140913070926092907263107096706476927492609296429042)) = box26365_7_gram85_run0 := by decide +kernel

private def box26365_7_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram85_run0.bind (run row26365Orientation.signs 5 0xa953a962a342a251a321))).map Grid.toRows)
private def box26365_7_gram85_run32 : Option (Grid 12) := box26365_7_gram85_run32Rows.map Grid.ofRows
private theorem box26365_7_gram85_run32_eq : (box26365_7_gram85_run0.bind (run row26365Orientation.signs 5 0xa953a962a342a251a321)) = box26365_7_gram85_run32 := by decide +kernel

private theorem box26365_7_gram85_run : box26365_7_gram84_left.bind (run row26365Orientation.signs 37 0xa953a962a342a251a321532196409240324021402130a386a1862194529360929072a8428432329096409340634092409140913070926092907263107096706476927492609296429042) = box26365_7_gram85_run32 :=
  run_from_eq row26365Orientation.signs 32 5 0xa953a962a342a251a321532196409240324021402130a386a1862194529360929072a8428432329096409340634092409140913070926092907263107096706476927492609296429042 box26365_7_gram85_run0_eq (box26365_7_gram85_run32_eq)

def box26365_7_gram85 : Tree 12 := .close 37 0xa953a962a342a251a321532196409240324021402130a386a1862194529360929072a8428432329096409340634092409140913070926092907263107096706476927492609296429042
private theorem box26365_7_gram85_checked : box26365_7_gram85.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram84_left = true :=
  Tree.checkToFrom_close_eq box26365_7_gram85_run (by decide +kernel)

private def box26365_7_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram84_right.bind (run row26365Orientation.signs 32 0x953252a1a261a2515321614021303210a186a1956092a962a84284328132a2519640324091406140214021303210a186219452936092907291323290216096406140709676926092906296429042))).map Grid.toRows)
private def box26365_7_gram86_run0 : Option (Grid 12) := box26365_7_gram86_run0Rows.map Grid.ofRows
private theorem box26365_7_gram86_run0_eq : (box26365_7_gram84_right.bind (run row26365Orientation.signs 32 0x953252a1a261a2515321614021303210a186a1956092a962a84284328132a2519640324091406140214021303210a186219452936092907291323290216096406140709676926092906296429042)) = box26365_7_gram86_run0 := by decide +kernel

private def box26365_7_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram86_run0.bind (run row26365Orientation.signs 7 0x953252a1a261a251532161402130))).map Grid.toRows)
private def box26365_7_gram86_run32 : Option (Grid 12) := box26365_7_gram86_run32Rows.map Grid.ofRows
private theorem box26365_7_gram86_run32_eq : (box26365_7_gram86_run0.bind (run row26365Orientation.signs 7 0x953252a1a261a251532161402130)) = box26365_7_gram86_run32 := by decide +kernel

private theorem box26365_7_gram86_run : box26365_7_gram84_right.bind (run row26365Orientation.signs 39 0x953252a1a261a2515321614021303210a186a1956092a962a84284328132a2519640324091406140214021303210a186219452936092907291323290216096406140709676926092906296429042) = box26365_7_gram86_run32 :=
  run_from_eq row26365Orientation.signs 32 7 0x953252a1a261a2515321614021303210a186a1956092a962a84284328132a2519640324091406140214021303210a186219452936092907291323290216096406140709676926092906296429042 box26365_7_gram86_run0_eq (box26365_7_gram86_run32_eq)

def box26365_7_gram86 : Tree 12 := .close 39 0x953252a1a261a2515321614021303210a186a1956092a962a84284328132a2519640324091406140214021303210a186219452936092907291323290216096406140709676926092906296429042
private theorem box26365_7_gram86_checked : box26365_7_gram86.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram84_right = true :=
  Tree.checkToFrom_close_eq box26365_7_gram86_run (by decide +kernel)

def box26365_7_gram84 : Tree 12 := .split 5 0x96406092a84296429042 2 9 (-90745389818229) box26365_7_gram85 box26365_7_gram86
private theorem box26365_7_gram84_checked : box26365_7_gram84.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram83_left = true :=
  Tree.checkToFrom_split_eq box26365_7_gram84_run box26365_7_gram84_left_eq box26365_7_gram84_right_eq box26365_7_gram85_checked box26365_7_gram86_checked

private def box26365_7_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram83_right.bind (run row26365Orientation.signs 5 0x84308420804384628042))).map Grid.toRows)
private def box26365_7_gram87_run0 : Option (Grid 12) := box26365_7_gram87_run0Rows.map Grid.ofRows
private theorem box26365_7_gram87_run0_eq : (box26365_7_gram83_right.bind (run row26365Orientation.signs 5 0x84308420804384628042)) = box26365_7_gram87_run0 := by decide +kernel

private theorem box26365_7_gram87_run : box26365_7_gram83_right.bind (run row26365Orientation.signs 5 0x84308420804384628042) = box26365_7_gram87_run0 :=
  box26365_7_gram87_run0_eq

def box26365_7_gram87 : Tree 12 := .close 5 0x84308420804384628042
private theorem box26365_7_gram87_checked : box26365_7_gram87.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram83_right = true :=
  Tree.checkToFrom_close_eq box26365_7_gram87_run (by decide +kernel)

def box26365_7_gram83 : Tree 12 := .split 0 0x0 2 4 (-67397020735380) box26365_7_gram84 box26365_7_gram87
private theorem box26365_7_gram83_checked : box26365_7_gram83.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram82_left = true :=
  Tree.checkToFrom_split_eq box26365_7_gram83_run box26365_7_gram83_left_eq box26365_7_gram83_right_eq box26365_7_gram84_checked box26365_7_gram87_checked

private def box26365_7_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram82_right.bind (run row26365Orientation.signs 32 0xa143a492a392a192a951a25192314231932121303210a386a18691a5a195a97291328132a951a251634032402140213042103210a186a165219452936392609296829062a84298328432913265a1a2519041423196403240213042103210a1862194529360929682a84298329132423132402130321021949132329098729062))).map Grid.toRows)
private def box26365_7_gram88_run0 : Option (Grid 12) := box26365_7_gram88_run0Rows.map Grid.ofRows
private theorem box26365_7_gram88_run0_eq : (box26365_7_gram82_right.bind (run row26365Orientation.signs 32 0xa143a492a392a192a951a25192314231932121303210a386a18691a5a195a97291328132a951a251634032402140213042103210a186a165219452936392609296829062a84298328432913265a1a2519041423196403240213042103210a1862194529360929682a84298329132423132402130321021949132329098729062)) = box26365_7_gram88_run0 := by decide +kernel

private def box26365_7_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_7_gram88_run0.bind (run row26365Orientation.signs 32 0xa143a492a392a192a951a25192314231932121303210a386a18691a5a195a97291328132a951a251634032402140213042103210a186a1652194529363926092))).map Grid.toRows)
private def box26365_7_gram88_run32 : Option (Grid 12) := box26365_7_gram88_run32Rows.map Grid.ofRows
private theorem box26365_7_gram88_run32_eq : (box26365_7_gram88_run0.bind (run row26365Orientation.signs 32 0xa143a492a392a192a951a25192314231932121303210a386a18691a5a195a97291328132a951a251634032402140213042103210a186a1652194529363926092)) = box26365_7_gram88_run32 := by decide +kernel

private theorem box26365_7_gram88_run : box26365_7_gram82_right.bind (run row26365Orientation.signs 64 0xa143a492a392a192a951a25192314231932121303210a386a18691a5a195a97291328132a951a251634032402140213042103210a186a165219452936392609296829062a84298328432913265a1a2519041423196403240213042103210a1862194529360929682a84298329132423132402130321021949132329098729062) = box26365_7_gram88_run32 :=
  run_from_eq row26365Orientation.signs 32 32 0xa143a492a392a192a951a25192314231932121303210a386a18691a5a195a97291328132a951a251634032402140213042103210a186a165219452936392609296829062a84298328432913265a1a2519041423196403240213042103210a1862194529360929682a84298329132423132402130321021949132329098729062 box26365_7_gram88_run0_eq (box26365_7_gram88_run32_eq)

def box26365_7_gram88 : Tree 12 := .close 64 0xa143a492a392a192a951a25192314231932121303210a386a18691a5a195a97291328132a951a251634032402140213042103210a186a165219452936392609296829062a84298328432913265a1a2519041423196403240213042103210a1862194529360929682a84298329132423132402130321021949132329098729062
private theorem box26365_7_gram88_checked : box26365_7_gram88.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram82_right = true :=
  Tree.checkToFrom_close_eq box26365_7_gram88_run (by decide +kernel)

def box26365_7_gram82 : Tree 12 := .split 4 0xa1653280a2648462 2 9 (-67545793703079) box26365_7_gram83 box26365_7_gram88
private theorem box26365_7_gram82_checked : box26365_7_gram82.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram72_right = true :=
  Tree.checkToFrom_split_eq box26365_7_gram82_run box26365_7_gram82_left_eq box26365_7_gram82_right_eq box26365_7_gram83_checked box26365_7_gram88_checked

def box26365_7_gram72 : Tree 12 := .split 0 0x0 2 4 (-109257826106747) box26365_7_gram73 box26365_7_gram82
theorem box26365_7_gram72_checked : box26365_7_gram72.checkToFrom row26365Orientation.signs (fun _ => false) box26365_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box26365_7_gram72_run box26365_7_gram72_left_eq box26365_7_gram72_right_eq box26365_7_gram73_checked box26365_7_gram82_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
