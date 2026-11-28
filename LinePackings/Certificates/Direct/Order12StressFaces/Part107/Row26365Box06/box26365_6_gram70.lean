module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box06.Bounds

/-! # Gram checks for row 26365 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_6_gram70_run : box26365_6_gram0_right.bind (run row26365Orientation.signs 0 0x0) = box26365_6_gram0_right :=
  run_from_zero row26365Orientation.signs 0 box26365_6_gram0_right

private def box26365_6_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram0_right 0 0 2 4 (-109603206743019) false).map Grid.toRows)
private def box26365_6_gram70_left : Option (Grid 12) := box26365_6_gram70_leftRows.map Grid.ofRows
private theorem box26365_6_gram70_left_eq : splitChild? row26365Orientation.signs box26365_6_gram0_right 0 0 2 4 (-109603206743019) false = box26365_6_gram70_left := by decide +kernel

private def box26365_6_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram0_right 0 0 2 4 (-109603206743019) true).map Grid.toRows)
private def box26365_6_gram70_right : Option (Grid 12) := box26365_6_gram70_rightRows.map Grid.ofRows
private theorem box26365_6_gram70_right_eq : splitChild? row26365Orientation.signs box26365_6_gram0_right 0 0 2 4 (-109603206743019) true = box26365_6_gram70_right := by decide +kernel

private def box26365_6_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram70_left.bind (run row26365Orientation.signs 15 0xa186a16565a1a821a261a186a8219240a165904190429132423132402140))).map Grid.toRows)
private def box26365_6_gram71_run0 : Option (Grid 12) := box26365_6_gram71_run0Rows.map Grid.ofRows
private theorem box26365_6_gram71_run0_eq : (box26365_6_gram70_left.bind (run row26365Orientation.signs 15 0xa186a16565a1a821a261a186a8219240a165904190429132423132402140)) = box26365_6_gram71_run0 := by decide +kernel

private theorem box26365_6_gram71_run : box26365_6_gram70_left.bind (run row26365Orientation.signs 15 0xa186a16565a1a821a261a186a8219240a165904190429132423132402140) = box26365_6_gram71_run0 :=
  box26365_6_gram71_run0_eq

private def box26365_6_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram71_run0 0 0 2 9 (-71848316869163) false).map Grid.toRows)
private def box26365_6_gram71_left : Option (Grid 12) := box26365_6_gram71_leftRows.map Grid.ofRows
private theorem box26365_6_gram71_left_eq : splitChild? row26365Orientation.signs box26365_6_gram71_run0 0 0 2 9 (-71848316869163) false = box26365_6_gram71_left := by decide +kernel

private def box26365_6_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram71_run0 0 0 2 9 (-71848316869163) true).map Grid.toRows)
private def box26365_6_gram71_right : Option (Grid 12) := box26365_6_gram71_rightRows.map Grid.ofRows
private theorem box26365_6_gram71_right_eq : splitChild? row26365Orientation.signs box26365_6_gram71_run0 0 0 2 9 (-71848316869163) true = box26365_6_gram71_right := by decide +kernel

private def box26365_6_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram71_left.bind (run row26365Orientation.signs 4 0xa1865293a8213290))).map Grid.toRows)
private def box26365_6_gram72_run0 : Option (Grid 12) := box26365_6_gram72_run0Rows.map Grid.ofRows
private theorem box26365_6_gram72_run0_eq : (box26365_6_gram71_left.bind (run row26365Orientation.signs 4 0xa1865293a8213290)) = box26365_6_gram72_run0 := by decide +kernel

private theorem box26365_6_gram72_run : box26365_6_gram71_left.bind (run row26365Orientation.signs 4 0xa1865293a8213290) = box26365_6_gram72_run0 :=
  box26365_6_gram72_run0_eq

private def box26365_6_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram72_run0 0 0 2 4 (-145368973397308) false).map Grid.toRows)
private def box26365_6_gram72_left : Option (Grid 12) := box26365_6_gram72_leftRows.map Grid.ofRows
private theorem box26365_6_gram72_left_eq : splitChild? row26365Orientation.signs box26365_6_gram72_run0 0 0 2 4 (-145368973397308) false = box26365_6_gram72_left := by decide +kernel

private def box26365_6_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram72_run0 0 0 2 4 (-145368973397308) true).map Grid.toRows)
private def box26365_6_gram72_right : Option (Grid 12) := box26365_6_gram72_rightRows.map Grid.ofRows
private theorem box26365_6_gram72_right_eq : splitChild? row26365Orientation.signs box26365_6_gram72_run0 0 0 2 4 (-145368973397308) true = box26365_6_gram72_right := by decide +kernel

private def box26365_6_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram72_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_6_gram73_run0 : Option (Grid 12) := box26365_6_gram73_run0Rows.map Grid.ofRows
private theorem box26365_6_gram73_run0_eq : (box26365_6_gram72_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_6_gram73_run0 := by decide +kernel

private theorem box26365_6_gram73_run : box26365_6_gram72_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_6_gram73_run0 :=
  box26365_6_gram73_run0_eq

def box26365_6_gram73 : Tree 12 := .close 1 0x4120
private theorem box26365_6_gram73_checked : box26365_6_gram73.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram72_left = true :=
  Tree.checkToFrom_close_eq box26365_6_gram73_run (by decide +kernel)

private def box26365_6_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram72_right.bind (run row26365Orientation.signs 32 0xa386a186a16565a1a821a16565a1a251a186a821a16565a1a251a186a8217096a165609265a1a951a25196406340a18652936092a821329096409140a16563942194769260929642904265a1a251))).map Grid.toRows)
private def box26365_6_gram74_run0 : Option (Grid 12) := box26365_6_gram74_run0Rows.map Grid.ofRows
private theorem box26365_6_gram74_run0_eq : (box26365_6_gram72_right.bind (run row26365Orientation.signs 32 0xa386a186a16565a1a821a16565a1a251a186a821a16565a1a251a186a8217096a165609265a1a951a25196406340a18652936092a821329096409140a16563942194769260929642904265a1a251)) = box26365_6_gram74_run0 := by decide +kernel

private def box26365_6_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram74_run0.bind (run row26365Orientation.signs 7 0xa386a186a16565a1a821a16565a1))).map Grid.toRows)
private def box26365_6_gram74_run32 : Option (Grid 12) := box26365_6_gram74_run32Rows.map Grid.ofRows
private theorem box26365_6_gram74_run32_eq : (box26365_6_gram74_run0.bind (run row26365Orientation.signs 7 0xa386a186a16565a1a821a16565a1)) = box26365_6_gram74_run32 := by decide +kernel

private theorem box26365_6_gram74_run : box26365_6_gram72_right.bind (run row26365Orientation.signs 39 0xa386a186a16565a1a821a16565a1a251a186a821a16565a1a251a186a8217096a165609265a1a951a25196406340a18652936092a821329096409140a16563942194769260929642904265a1a251) = box26365_6_gram74_run32 :=
  run_from_eq row26365Orientation.signs 32 7 0xa386a186a16565a1a821a16565a1a251a186a821a16565a1a251a186a8217096a165609265a1a951a25196406340a18652936092a821329096409140a16563942194769260929642904265a1a251 box26365_6_gram74_run0_eq (box26365_6_gram74_run32_eq)

private def box26365_6_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram74_run32 0 0 2 9 (-92533669077837) false).map Grid.toRows)
private def box26365_6_gram74_left : Option (Grid 12) := box26365_6_gram74_leftRows.map Grid.ofRows
private theorem box26365_6_gram74_left_eq : splitChild? row26365Orientation.signs box26365_6_gram74_run32 0 0 2 9 (-92533669077837) false = box26365_6_gram74_left := by decide +kernel

private def box26365_6_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram74_run32 0 0 2 9 (-92533669077837) true).map Grid.toRows)
private def box26365_6_gram74_right : Option (Grid 12) := box26365_6_gram74_rightRows.map Grid.ofRows
private theorem box26365_6_gram74_right_eq : splitChild? row26365Orientation.signs box26365_6_gram74_run32 0 0 2 9 (-92533669077837) true = box26365_6_gram74_right := by decide +kernel

private def box26365_6_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram74_left.bind (run row26365Orientation.signs 32 0xa951a9419140a18691a5a19591a4a962a261a951a2519041a821a18691a5a1955293a962a251a82132909140a186a1955293a953a2539072a962a251a821329096409140a386a186a376a1655293739270926092907265a1a251a8213290964063407096a186a1652194736452937692749260929072964265a1a251a821))).map Grid.toRows)
private def box26365_6_gram75_run0 : Option (Grid 12) := box26365_6_gram75_run0Rows.map Grid.ofRows
private theorem box26365_6_gram75_run0_eq : (box26365_6_gram74_left.bind (run row26365Orientation.signs 32 0xa951a9419140a18691a5a19591a4a962a261a951a2519041a821a18691a5a1955293a962a251a82132909140a186a1955293a953a2539072a962a251a821329096409140a386a186a376a1655293739270926092907265a1a251a8213290964063407096a186a1652194736452937692749260929072964265a1a251a821)) = box26365_6_gram75_run0 := by decide +kernel

private def box26365_6_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram75_run0.bind (run row26365Orientation.signs 31 0xa951a9419140a18691a5a19591a4a962a261a951a2519041a821a18691a5a1955293a962a251a82132909140a186a1955293a953a2539072a962a251a821))).map Grid.toRows)
private def box26365_6_gram75_run32 : Option (Grid 12) := box26365_6_gram75_run32Rows.map Grid.ofRows
private theorem box26365_6_gram75_run32_eq : (box26365_6_gram75_run0.bind (run row26365Orientation.signs 31 0xa951a9419140a18691a5a19591a4a962a261a951a2519041a821a18691a5a1955293a962a251a82132909140a186a1955293a953a2539072a962a251a821)) = box26365_6_gram75_run32 := by decide +kernel

private theorem box26365_6_gram75_run : box26365_6_gram74_left.bind (run row26365Orientation.signs 63 0xa951a9419140a18691a5a19591a4a962a261a951a2519041a821a18691a5a1955293a962a251a82132909140a186a1955293a953a2539072a962a251a821329096409140a386a186a376a1655293739270926092907265a1a251a8213290964063407096a186a1652194736452937692749260929072964265a1a251a821) = box26365_6_gram75_run32 :=
  run_from_eq row26365Orientation.signs 32 31 0xa951a9419140a18691a5a19591a4a962a261a951a2519041a821a18691a5a1955293a962a251a82132909140a186a1955293a953a2539072a962a251a821329096409140a386a186a376a1655293739270926092907265a1a251a8213290964063407096a186a1652194736452937692749260929072964265a1a251a821 box26365_6_gram75_run0_eq (box26365_6_gram75_run32_eq)

def box26365_6_gram75 : Tree 12 := .close 63 0xa951a9419140a18691a5a19591a4a962a261a951a2519041a821a18691a5a1955293a962a251a82132909140a186a1955293a953a2539072a962a251a821329096409140a386a186a376a1655293739270926092907265a1a251a8213290964063407096a186a1652194736452937692749260929072964265a1a251a821
private theorem box26365_6_gram75_checked : box26365_6_gram75.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram74_left = true :=
  Tree.checkToFrom_close_eq box26365_6_gram75_run (by decide +kernel)

private def box26365_6_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram74_right.bind (run row26365Orientation.signs 15 0x81a6a195a962a251a821914061402194a2935293a9536092964290423290))).map Grid.toRows)
private def box26365_6_gram76_run0 : Option (Grid 12) := box26365_6_gram76_run0Rows.map Grid.ofRows
private theorem box26365_6_gram76_run0_eq : (box26365_6_gram74_right.bind (run row26365Orientation.signs 15 0x81a6a195a962a251a821914061402194a2935293a9536092964290423290)) = box26365_6_gram76_run0 := by decide +kernel

private theorem box26365_6_gram76_run : box26365_6_gram74_right.bind (run row26365Orientation.signs 15 0x81a6a195a962a251a821914061402194a2935293a9536092964290423290) = box26365_6_gram76_run0 :=
  box26365_6_gram76_run0_eq

def box26365_6_gram76 : Tree 12 := .close 15 0x81a6a195a962a251a821914061402194a2935293a9536092964290423290
private theorem box26365_6_gram76_checked : box26365_6_gram76.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram74_right = true :=
  Tree.checkToFrom_close_eq box26365_6_gram76_run (by decide +kernel)

def box26365_6_gram74 : Tree 12 := .split 39 0xa386a186a16565a1a821a16565a1a251a186a821a16565a1a251a186a8217096a165609265a1a951a25196406340a18652936092a821329096409140a16563942194769260929642904265a1a251 2 9 (-92533669077837) box26365_6_gram75 box26365_6_gram76
private theorem box26365_6_gram74_checked : box26365_6_gram74.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram72_right = true :=
  Tree.checkToFrom_split_eq box26365_6_gram74_run box26365_6_gram74_left_eq box26365_6_gram74_right_eq box26365_6_gram75_checked box26365_6_gram76_checked

def box26365_6_gram72 : Tree 12 := .split 4 0xa1865293a8213290 2 4 (-145368973397308) box26365_6_gram73 box26365_6_gram74
private theorem box26365_6_gram72_checked : box26365_6_gram72.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram71_left = true :=
  Tree.checkToFrom_split_eq box26365_6_gram72_run box26365_6_gram72_left_eq box26365_6_gram72_right_eq box26365_6_gram73_checked box26365_6_gram74_checked

private def box26365_6_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram71_right.bind (run row26365Orientation.signs 32 0xa18661a5a1956593a953a962a3628132a951a251a82132909640934063402196a386a186a165659352936092934290428132a251a8214290329096409340634091406140a1656394529360929642904265a1a26142903290))).map Grid.toRows)
private def box26365_6_gram77_run0 : Option (Grid 12) := box26365_6_gram77_run0Rows.map Grid.ofRows
private theorem box26365_6_gram77_run0_eq : (box26365_6_gram71_right.bind (run row26365Orientation.signs 32 0xa18661a5a1956593a953a962a3628132a951a251a82132909640934063402196a386a186a165659352936092934290428132a251a8214290329096409340634091406140a1656394529360929642904265a1a26142903290)) = box26365_6_gram77_run0 := by decide +kernel

private def box26365_6_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram77_run0.bind (run row26365Orientation.signs 12 0xa18661a5a1956593a953a962a3628132a951a251a8213290))).map Grid.toRows)
private def box26365_6_gram77_run32 : Option (Grid 12) := box26365_6_gram77_run32Rows.map Grid.ofRows
private theorem box26365_6_gram77_run32_eq : (box26365_6_gram77_run0.bind (run row26365Orientation.signs 12 0xa18661a5a1956593a953a962a3628132a951a251a8213290)) = box26365_6_gram77_run32 := by decide +kernel

private theorem box26365_6_gram77_run : box26365_6_gram71_right.bind (run row26365Orientation.signs 44 0xa18661a5a1956593a953a962a3628132a951a251a82132909640934063402196a386a186a165659352936092934290428132a251a8214290329096409340634091406140a1656394529360929642904265a1a26142903290) = box26365_6_gram77_run32 :=
  run_from_eq row26365Orientation.signs 32 12 0xa18661a5a1956593a953a962a3628132a951a251a82132909640934063402196a386a186a165659352936092934290428132a251a8214290329096409340634091406140a1656394529360929642904265a1a26142903290 box26365_6_gram77_run0_eq (box26365_6_gram77_run32_eq)

def box26365_6_gram77 : Tree 12 := .close 44 0xa18661a5a1956593a953a962a3628132a951a251a82132909640934063402196a386a186a165659352936092934290428132a251a8214290329096409340634091406140a1656394529360929642904265a1a26142903290
private theorem box26365_6_gram77_checked : box26365_6_gram77.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram71_right = true :=
  Tree.checkToFrom_close_eq box26365_6_gram77_run (by decide +kernel)

def box26365_6_gram71 : Tree 12 := .split 15 0xa186a16565a1a821a261a186a8219240a165904190429132423132402140 2 9 (-71848316869163) box26365_6_gram72 box26365_6_gram77
private theorem box26365_6_gram71_checked : box26365_6_gram71.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram70_left = true :=
  Tree.checkToFrom_split_eq box26365_6_gram71_run box26365_6_gram71_left_eq box26365_6_gram71_right_eq box26365_6_gram72_checked box26365_6_gram77_checked

private def box26365_6_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram70_right.bind (run row26365Orientation.signs 2 0x32808462))).map Grid.toRows)
private def box26365_6_gram78_run0 : Option (Grid 12) := box26365_6_gram78_run0Rows.map Grid.ofRows
private theorem box26365_6_gram78_run0_eq : (box26365_6_gram70_right.bind (run row26365Orientation.signs 2 0x32808462)) = box26365_6_gram78_run0 := by decide +kernel

private theorem box26365_6_gram78_run : box26365_6_gram70_right.bind (run row26365Orientation.signs 2 0x32808462) = box26365_6_gram78_run0 :=
  box26365_6_gram78_run0_eq

private def box26365_6_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram78_run0 0 0 2 9 (-66641564686245) false).map Grid.toRows)
private def box26365_6_gram78_left : Option (Grid 12) := box26365_6_gram78_leftRows.map Grid.ofRows
private theorem box26365_6_gram78_left_eq : splitChild? row26365Orientation.signs box26365_6_gram78_run0 0 0 2 9 (-66641564686245) false = box26365_6_gram78_left := by decide +kernel

private def box26365_6_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram78_run0 0 0 2 9 (-66641564686245) true).map Grid.toRows)
private def box26365_6_gram78_right : Option (Grid 12) := box26365_6_gram78_rightRows.map Grid.ofRows
private theorem box26365_6_gram78_right_eq : splitChild? row26365Orientation.signs box26365_6_gram78_run0 0 0 2 9 (-66641564686245) true = box26365_6_gram78_right := by decide +kernel

private theorem box26365_6_gram79_run : box26365_6_gram78_left.bind (run row26365Orientation.signs 0 0x0) = box26365_6_gram78_left :=
  run_from_zero row26365Orientation.signs 0 box26365_6_gram78_left

private def box26365_6_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram78_left 0 0 2 4 (-67062017012946) false).map Grid.toRows)
private def box26365_6_gram79_left : Option (Grid 12) := box26365_6_gram79_leftRows.map Grid.ofRows
private theorem box26365_6_gram79_left_eq : splitChild? row26365Orientation.signs box26365_6_gram78_left 0 0 2 4 (-67062017012946) false = box26365_6_gram79_left := by decide +kernel

private def box26365_6_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram78_left 0 0 2 4 (-67062017012946) true).map Grid.toRows)
private def box26365_6_gram79_right : Option (Grid 12) := box26365_6_gram79_rightRows.map Grid.ofRows
private theorem box26365_6_gram79_right_eq : splitChild? row26365Orientation.signs box26365_6_gram78_left 0 0 2 4 (-67062017012946) true = box26365_6_gram79_right := by decide +kernel

private def box26365_6_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram79_left.bind (run row26365Orientation.signs 3 0x9640a8429042))).map Grid.toRows)
private def box26365_6_gram80_run0 : Option (Grid 12) := box26365_6_gram80_run0Rows.map Grid.ofRows
private theorem box26365_6_gram80_run0_eq : (box26365_6_gram79_left.bind (run row26365Orientation.signs 3 0x9640a8429042)) = box26365_6_gram80_run0 := by decide +kernel

private theorem box26365_6_gram80_run : box26365_6_gram79_left.bind (run row26365Orientation.signs 3 0x9640a8429042) = box26365_6_gram80_run0 :=
  box26365_6_gram80_run0_eq

private def box26365_6_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram80_run0 0 0 2 9 (-89930292986378) false).map Grid.toRows)
private def box26365_6_gram80_left : Option (Grid 12) := box26365_6_gram80_leftRows.map Grid.ofRows
private theorem box26365_6_gram80_left_eq : splitChild? row26365Orientation.signs box26365_6_gram80_run0 0 0 2 9 (-89930292986378) false = box26365_6_gram80_left := by decide +kernel

private def box26365_6_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram80_run0 0 0 2 9 (-89930292986378) true).map Grid.toRows)
private def box26365_6_gram80_right : Option (Grid 12) := box26365_6_gram80_rightRows.map Grid.ofRows
private theorem box26365_6_gram80_right_eq : splitChild? row26365Orientation.signs box26365_6_gram80_run0 0 0 2 9 (-89930292986378) true = box26365_6_gram80_right := by decide +kernel

private def box26365_6_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram80_left.bind (run row26365Orientation.signs 29 0xa9629642a951a2514290924091402130a186a16552939072a8429042843242903290934092407092907270969164706476927492609296429042))).map Grid.toRows)
private def box26365_6_gram81_run0 : Option (Grid 12) := box26365_6_gram81_run0Rows.map Grid.ofRows
private theorem box26365_6_gram81_run0_eq : (box26365_6_gram80_left.bind (run row26365Orientation.signs 29 0xa9629642a951a2514290924091402130a186a16552939072a8429042843242903290934092407092907270969164706476927492609296429042)) = box26365_6_gram81_run0 := by decide +kernel

private theorem box26365_6_gram81_run : box26365_6_gram80_left.bind (run row26365Orientation.signs 29 0xa9629642a951a2514290924091402130a186a16552939072a8429042843242903290934092407092907270969164706476927492609296429042) = box26365_6_gram81_run0 :=
  box26365_6_gram81_run0_eq

def box26365_6_gram81 : Tree 12 := .close 29 0xa9629642a951a2514290924091402130a186a16552939072a8429042843242903290934092407092907270969164706476927492609296429042
private theorem box26365_6_gram81_checked : box26365_6_gram81.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram80_left = true :=
  Tree.checkToFrom_close_eq box26365_6_gram81_run (by decide +kernel)

private def box26365_6_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram80_right.bind (run row26365Orientation.signs 32 0xa186a195a962a84284328132a951a2519640324091406140214021303210a186a1652194529360929072913232909140614021307096769260929062964290423290))).map Grid.toRows)
private def box26365_6_gram82_run0 : Option (Grid 12) := box26365_6_gram82_run0Rows.map Grid.ofRows
private theorem box26365_6_gram82_run0_eq : (box26365_6_gram80_right.bind (run row26365Orientation.signs 32 0xa186a195a962a84284328132a951a2519640324091406140214021303210a186a1652194529360929072913232909140614021307096769260929062964290423290)) = box26365_6_gram82_run0 := by decide +kernel

private def box26365_6_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram82_run0.bind (run row26365Orientation.signs 1 0xa186))).map Grid.toRows)
private def box26365_6_gram82_run32 : Option (Grid 12) := box26365_6_gram82_run32Rows.map Grid.ofRows
private theorem box26365_6_gram82_run32_eq : (box26365_6_gram82_run0.bind (run row26365Orientation.signs 1 0xa186)) = box26365_6_gram82_run32 := by decide +kernel

private theorem box26365_6_gram82_run : box26365_6_gram80_right.bind (run row26365Orientation.signs 33 0xa186a195a962a84284328132a951a2519640324091406140214021303210a186a1652194529360929072913232909140614021307096769260929062964290423290) = box26365_6_gram82_run32 :=
  run_from_eq row26365Orientation.signs 32 1 0xa186a195a962a84284328132a951a2519640324091406140214021303210a186a1652194529360929072913232909140614021307096769260929062964290423290 box26365_6_gram82_run0_eq (box26365_6_gram82_run32_eq)

def box26365_6_gram82 : Tree 12 := .close 33 0xa186a195a962a84284328132a951a2519640324091406140214021303210a186a1652194529360929072913232909140614021307096769260929062964290423290
private theorem box26365_6_gram82_checked : box26365_6_gram82.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram80_right = true :=
  Tree.checkToFrom_close_eq box26365_6_gram82_run (by decide +kernel)

def box26365_6_gram80 : Tree 12 := .split 3 0x9640a8429042 2 9 (-89930292986378) box26365_6_gram81 box26365_6_gram82
private theorem box26365_6_gram80_checked : box26365_6_gram80.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram79_left = true :=
  Tree.checkToFrom_split_eq box26365_6_gram80_run box26365_6_gram80_left_eq box26365_6_gram80_right_eq box26365_6_gram81_checked box26365_6_gram82_checked

private def box26365_6_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram79_right.bind (run row26365Orientation.signs 5 0x84308420804384628042))).map Grid.toRows)
private def box26365_6_gram83_run0 : Option (Grid 12) := box26365_6_gram83_run0Rows.map Grid.ofRows
private theorem box26365_6_gram83_run0_eq : (box26365_6_gram79_right.bind (run row26365Orientation.signs 5 0x84308420804384628042)) = box26365_6_gram83_run0 := by decide +kernel

private theorem box26365_6_gram83_run : box26365_6_gram79_right.bind (run row26365Orientation.signs 5 0x84308420804384628042) = box26365_6_gram83_run0 :=
  box26365_6_gram83_run0_eq

def box26365_6_gram83 : Tree 12 := .close 5 0x84308420804384628042
private theorem box26365_6_gram83_checked : box26365_6_gram83.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram79_right = true :=
  Tree.checkToFrom_close_eq box26365_6_gram83_run (by decide +kernel)

def box26365_6_gram79 : Tree 12 := .split 0 0x0 2 4 (-67062017012946) box26365_6_gram80 box26365_6_gram83
private theorem box26365_6_gram79_checked : box26365_6_gram79.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram78_left = true :=
  Tree.checkToFrom_split_eq box26365_6_gram79_run box26365_6_gram79_left_eq box26365_6_gram79_right_eq box26365_6_gram80_checked box26365_6_gram83_checked

private def box26365_6_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram78_right.bind (run row26365Orientation.signs 31 0x312021a55293a25132402140213042103210a186a16521945293a84284329132a25142313240213042103210a18621945293a84291323240213032909062))).map Grid.toRows)
private def box26365_6_gram84_run0 : Option (Grid 12) := box26365_6_gram84_run0Rows.map Grid.ofRows
private theorem box26365_6_gram84_run0_eq : (box26365_6_gram78_right.bind (run row26365Orientation.signs 31 0x312021a55293a25132402140213042103210a186a16521945293a84284329132a25142313240213042103210a18621945293a84291323240213032909062)) = box26365_6_gram84_run0 := by decide +kernel

private theorem box26365_6_gram84_run : box26365_6_gram78_right.bind (run row26365Orientation.signs 31 0x312021a55293a25132402140213042103210a186a16521945293a84284329132a25142313240213042103210a18621945293a84291323240213032909062) = box26365_6_gram84_run0 :=
  box26365_6_gram84_run0_eq

def box26365_6_gram84 : Tree 12 := .close 31 0x312021a55293a25132402140213042103210a186a16521945293a84284329132a25142313240213042103210a18621945293a84291323240213032909062
private theorem box26365_6_gram84_checked : box26365_6_gram84.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram78_right = true :=
  Tree.checkToFrom_close_eq box26365_6_gram84_run (by decide +kernel)

def box26365_6_gram78 : Tree 12 := .split 2 0x32808462 2 9 (-66641564686245) box26365_6_gram79 box26365_6_gram84
private theorem box26365_6_gram78_checked : box26365_6_gram78.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram70_right = true :=
  Tree.checkToFrom_split_eq box26365_6_gram78_run box26365_6_gram78_left_eq box26365_6_gram78_right_eq box26365_6_gram79_checked box26365_6_gram84_checked

def box26365_6_gram70 : Tree 12 := .split 0 0x0 2 4 (-109603206743019) box26365_6_gram71 box26365_6_gram78
theorem box26365_6_gram70_checked : box26365_6_gram70.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box26365_6_gram70_run box26365_6_gram70_left_eq box26365_6_gram70_right_eq box26365_6_gram71_checked box26365_6_gram78_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
