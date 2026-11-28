module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box07.Bounds

/-! # Gram checks for row 27679 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_7_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram33_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27679_7_gram71_run0 : Option (Grid 12) := box27679_7_gram71_run0Rows.map Grid.ofRows
private theorem box27679_7_gram71_run0_eq : (box27679_7_gram33_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_7_gram71_run0 := by decide +kernel

private theorem box27679_7_gram71_run : box27679_7_gram33_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_7_gram71_run0 :=
  box27679_7_gram71_run0_eq

private def box27679_7_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram71_run0 0 0 1 7 (-133963344386974) false).map Grid.toRows)
private def box27679_7_gram71_left : Option (Grid 12) := box27679_7_gram71_leftRows.map Grid.ofRows
private theorem box27679_7_gram71_left_eq : splitChild? row27679Orientation.signs box27679_7_gram71_run0 0 0 1 7 (-133963344386974) false = box27679_7_gram71_left := by decide +kernel

private def box27679_7_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram71_run0 0 0 1 7 (-133963344386974) true).map Grid.toRows)
private def box27679_7_gram71_right : Option (Grid 12) := box27679_7_gram71_rightRows.map Grid.ofRows
private theorem box27679_7_gram71_right_eq : splitChild? row27679Orientation.signs box27679_7_gram71_run0 0 0 1 7 (-133963344386974) true = box27679_7_gram71_right := by decide +kernel

private def box27679_7_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram71_left.bind (run row27679Orientation.signs 1 0x4173))).map Grid.toRows)
private def box27679_7_gram72_run0 : Option (Grid 12) := box27679_7_gram72_run0Rows.map Grid.ofRows
private theorem box27679_7_gram72_run0_eq : (box27679_7_gram71_left.bind (run row27679Orientation.signs 1 0x4173)) = box27679_7_gram72_run0 := by decide +kernel

private theorem box27679_7_gram72_run : box27679_7_gram71_left.bind (run row27679Orientation.signs 1 0x4173) = box27679_7_gram72_run0 :=
  box27679_7_gram72_run0_eq

def box27679_7_gram72 : Tree 12 := .close 1 0x4173
private theorem box27679_7_gram72_checked : box27679_7_gram72.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram71_left = true :=
  Tree.checkToFrom_close_eq box27679_7_gram72_run (by decide +kernel)

private def box27679_7_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram71_right.bind (run row27679Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27679_7_gram73_run0 : Option (Grid 12) := box27679_7_gram73_run0Rows.map Grid.ofRows
private theorem box27679_7_gram73_run0_eq : (box27679_7_gram71_right.bind (run row27679Orientation.signs 1 0x7341)) = box27679_7_gram73_run0 := by decide +kernel

private theorem box27679_7_gram73_run : box27679_7_gram71_right.bind (run row27679Orientation.signs 1 0x7341) = box27679_7_gram73_run0 :=
  box27679_7_gram73_run0_eq

private def box27679_7_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram73_run0 0 0 3 4 (185594674710614) false).map Grid.toRows)
private def box27679_7_gram73_left : Option (Grid 12) := box27679_7_gram73_leftRows.map Grid.ofRows
private theorem box27679_7_gram73_left_eq : splitChild? row27679Orientation.signs box27679_7_gram73_run0 0 0 3 4 (185594674710614) false = box27679_7_gram73_left := by decide +kernel

private def box27679_7_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram73_run0 0 0 3 4 (185594674710614) true).map Grid.toRows)
private def box27679_7_gram73_right : Option (Grid 12) := box27679_7_gram73_rightRows.map Grid.ofRows
private theorem box27679_7_gram73_right_eq : splitChild? row27679Orientation.signs box27679_7_gram73_run0 0 0 3 4 (185594674710614) true = box27679_7_gram73_right := by decide +kernel

private def box27679_7_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram73_left.bind (run row27679Orientation.signs 7 0xb490b08391439043804370434031))).map Grid.toRows)
private def box27679_7_gram74_run0 : Option (Grid 12) := box27679_7_gram74_run0Rows.map Grid.ofRows
private theorem box27679_7_gram74_run0_eq : (box27679_7_gram73_left.bind (run row27679Orientation.signs 7 0xb490b08391439043804370434031)) = box27679_7_gram74_run0 := by decide +kernel

private theorem box27679_7_gram74_run : box27679_7_gram73_left.bind (run row27679Orientation.signs 7 0xb490b08391439043804370434031) = box27679_7_gram74_run0 :=
  box27679_7_gram74_run0_eq

private def box27679_7_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram74_run0 0 0 1 7 (-116958056708377) false).map Grid.toRows)
private def box27679_7_gram74_left : Option (Grid 12) := box27679_7_gram74_leftRows.map Grid.ofRows
private theorem box27679_7_gram74_left_eq : splitChild? row27679Orientation.signs box27679_7_gram74_run0 0 0 1 7 (-116958056708377) false = box27679_7_gram74_left := by decide +kernel

private def box27679_7_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram74_run0 0 0 1 7 (-116958056708377) true).map Grid.toRows)
private def box27679_7_gram74_right : Option (Grid 12) := box27679_7_gram74_rightRows.map Grid.ofRows
private theorem box27679_7_gram74_right_eq : splitChild? row27679Orientation.signs box27679_7_gram74_run0 0 0 1 7 (-116958056708377) true = box27679_7_gram74_right := by decide +kernel

private def box27679_7_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram74_left.bind (run row27679Orientation.signs 32 0xa387a375a8b45371b49075baa4b8a475b584b084a854a354b05485715471b49075bab5a7b7a5a475b584507385715471b79075baa397b584b08485715471b790b490974075bab584b084857390735471b790b490974075bab584b084b7939073807380437043854170314031b4909740b0848193847390739843547143717341973175317031))).map Grid.toRows)
private def box27679_7_gram75_run0 : Option (Grid 12) := box27679_7_gram75_run0Rows.map Grid.ofRows
private theorem box27679_7_gram75_run0_eq : (box27679_7_gram74_left.bind (run row27679Orientation.signs 32 0xa387a375a8b45371b49075baa4b8a475b584b084a854a354b05485715471b49075bab5a7b7a5a475b584507385715471b79075baa397b584b08485715471b790b490974075bab584b084857390735471b790b490974075bab584b084b7939073807380437043854170314031b4909740b0848193847390739843547143717341973175317031)) = box27679_7_gram75_run0 := by decide +kernel

private def box27679_7_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram75_run0.bind (run row27679Orientation.signs 32 0xa387a375a8b45371b49075baa4b8a475b584b084a854a354b05485715471b49075bab5a7b7a5a475b584507385715471b79075baa397b584b08485715471b790b490974075ba))).map Grid.toRows)
private def box27679_7_gram75_run32 : Option (Grid 12) := box27679_7_gram75_run32Rows.map Grid.ofRows
private theorem box27679_7_gram75_run32_eq : (box27679_7_gram75_run0.bind (run row27679Orientation.signs 32 0xa387a375a8b45371b49075baa4b8a475b584b084a854a354b05485715471b49075bab5a7b7a5a475b584507385715471b79075baa397b584b08485715471b790b490974075ba)) = box27679_7_gram75_run32 := by decide +kernel

private def box27679_7_gram75_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram75_run32.bind (run row27679Orientation.signs 3 0xa387a375a8b4))).map Grid.toRows)
private def box27679_7_gram75_run64 : Option (Grid 12) := box27679_7_gram75_run64Rows.map Grid.ofRows
private theorem box27679_7_gram75_run64_eq : (box27679_7_gram75_run32.bind (run row27679Orientation.signs 3 0xa387a375a8b4)) = box27679_7_gram75_run64 := by decide +kernel

private theorem box27679_7_gram75_run : box27679_7_gram74_left.bind (run row27679Orientation.signs 67 0xa387a375a8b45371b49075baa4b8a475b584b084a854a354b05485715471b49075bab5a7b7a5a475b584507385715471b79075baa397b584b08485715471b790b490974075bab584b084857390735471b790b490974075bab584b084b7939073807380437043854170314031b4909740b0848193847390739843547143717341973175317031) = box27679_7_gram75_run64 :=
  run_from_eq row27679Orientation.signs 32 35 0xa387a375a8b45371b49075baa4b8a475b584b084a854a354b05485715471b49075bab5a7b7a5a475b584507385715471b79075baa397b584b08485715471b790b490974075bab584b084857390735471b790b490974075bab584b084b7939073807380437043854170314031b4909740b0848193847390739843547143717341973175317031 box27679_7_gram75_run0_eq (run_from_eq row27679Orientation.signs 32 3 0xa387a375a8b45371b49075baa4b8a475b584b084a854a354b05485715471b49075bab5a7b7a5a475b584507385715471b79075baa397b584b08485715471b790b490974075ba box27679_7_gram75_run32_eq (box27679_7_gram75_run64_eq))

def box27679_7_gram75 : Tree 12 := .close 67 0xa387a375a8b45371b49075baa4b8a475b584b084a854a354b05485715471b49075bab5a7b7a5a475b584507385715471b79075baa397b584b08485715471b790b490974075bab584b084857390735471b790b490974075bab584b084b7939073807380437043854170314031b4909740b0848193847390739843547143717341973175317031
private theorem box27679_7_gram75_checked : box27679_7_gram75.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram74_left = true :=
  Tree.checkToFrom_close_eq box27679_7_gram75_run (by decide +kernel)

private def box27679_7_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram74_right.bind (run row27679Orientation.signs 3 0x703154717341))).map Grid.toRows)
private def box27679_7_gram76_run0 : Option (Grid 12) := box27679_7_gram76_run0Rows.map Grid.ofRows
private theorem box27679_7_gram76_run0_eq : (box27679_7_gram74_right.bind (run row27679Orientation.signs 3 0x703154717341)) = box27679_7_gram76_run0 := by decide +kernel

private theorem box27679_7_gram76_run : box27679_7_gram74_right.bind (run row27679Orientation.signs 3 0x703154717341) = box27679_7_gram76_run0 :=
  box27679_7_gram76_run0_eq

private def box27679_7_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram76_run0 0 0 3 4 (176077956203350) false).map Grid.toRows)
private def box27679_7_gram76_left : Option (Grid 12) := box27679_7_gram76_leftRows.map Grid.ofRows
private theorem box27679_7_gram76_left_eq : splitChild? row27679Orientation.signs box27679_7_gram76_run0 0 0 3 4 (176077956203350) false = box27679_7_gram76_left := by decide +kernel

private def box27679_7_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram76_run0 0 0 3 4 (176077956203350) true).map Grid.toRows)
private def box27679_7_gram76_right : Option (Grid 12) := box27679_7_gram76_rightRows.map Grid.ofRows
private theorem box27679_7_gram76_right_eq : splitChild? row27679Orientation.signs box27679_7_gram76_run0 0 0 3 4 (176077956203350) true = box27679_7_gram76_right := by decide +kernel

private def box27679_7_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram76_left.bind (run row27679Orientation.signs 32 0x75ba5471b54075ba54715041b54075ba5471b54075ba5471b54075ba54715041b54075ba5471b54075bab0845471b790b490b54075bab084b790b490b540b084b490b084b490b0849831b49097409140b084b193819384739843914390438043704150414031))).map Grid.toRows)
private def box27679_7_gram77_run0 : Option (Grid 12) := box27679_7_gram77_run0Rows.map Grid.ofRows
private theorem box27679_7_gram77_run0_eq : (box27679_7_gram76_left.bind (run row27679Orientation.signs 32 0x75ba5471b54075ba54715041b54075ba5471b54075ba5471b54075ba54715041b54075ba5471b54075bab0845471b790b490b54075bab084b790b490b540b084b490b084b490b0849831b49097409140b084b193819384739843914390438043704150414031)) = box27679_7_gram77_run0 := by decide +kernel

private def box27679_7_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram77_run0.bind (run row27679Orientation.signs 19 0x75ba5471b54075ba54715041b54075ba5471b54075ba5471b54075ba54715041b54075ba5471))).map Grid.toRows)
private def box27679_7_gram77_run32 : Option (Grid 12) := box27679_7_gram77_run32Rows.map Grid.ofRows
private theorem box27679_7_gram77_run32_eq : (box27679_7_gram77_run0.bind (run row27679Orientation.signs 19 0x75ba5471b54075ba54715041b54075ba5471b54075ba5471b54075ba54715041b54075ba5471)) = box27679_7_gram77_run32 := by decide +kernel

private theorem box27679_7_gram77_run : box27679_7_gram76_left.bind (run row27679Orientation.signs 51 0x75ba5471b54075ba54715041b54075ba5471b54075ba5471b54075ba54715041b54075ba5471b54075bab0845471b790b490b54075bab084b790b490b540b084b490b084b490b0849831b49097409140b084b193819384739843914390438043704150414031) = box27679_7_gram77_run32 :=
  run_from_eq row27679Orientation.signs 32 19 0x75ba5471b54075ba54715041b54075ba5471b54075ba5471b54075ba54715041b54075ba5471b54075bab0845471b790b490b54075bab084b790b490b540b084b490b084b490b0849831b49097409140b084b193819384739843914390438043704150414031 box27679_7_gram77_run0_eq (box27679_7_gram77_run32_eq)

private def box27679_7_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram77_run32 0 0 1 7 (-108455412869079) false).map Grid.toRows)
private def box27679_7_gram77_left : Option (Grid 12) := box27679_7_gram77_leftRows.map Grid.ofRows
private theorem box27679_7_gram77_left_eq : splitChild? row27679Orientation.signs box27679_7_gram77_run32 0 0 1 7 (-108455412869079) false = box27679_7_gram77_left := by decide +kernel

private def box27679_7_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram77_run32 0 0 1 7 (-108455412869079) true).map Grid.toRows)
private def box27679_7_gram77_right : Option (Grid 12) := box27679_7_gram77_rightRows.map Grid.ofRows
private theorem box27679_7_gram77_right_eq : splitChild? row27679Orientation.signs box27679_7_gram77_run32 0 0 1 7 (-108455412869079) true = box27679_7_gram77_right := by decide +kernel

private def box27679_7_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram77_left.bind (run row27679Orientation.signs 27 0x735275bab5a775965296b584927352737632957185715471b790b4903270974075ba7031b7909740b540b08484735471734170417531))).map Grid.toRows)
private def box27679_7_gram78_run0 : Option (Grid 12) := box27679_7_gram78_run0Rows.map Grid.ofRows
private theorem box27679_7_gram78_run0_eq : (box27679_7_gram77_left.bind (run row27679Orientation.signs 27 0x735275bab5a775965296b584927352737632957185715471b790b4903270974075ba7031b7909740b540b08484735471734170417531)) = box27679_7_gram78_run0 := by decide +kernel

private theorem box27679_7_gram78_run : box27679_7_gram77_left.bind (run row27679Orientation.signs 27 0x735275bab5a775965296b584927352737632957185715471b790b4903270974075ba7031b7909740b540b08484735471734170417531) = box27679_7_gram78_run0 :=
  box27679_7_gram78_run0_eq

def box27679_7_gram78 : Tree 12 := .close 27 0x735275bab5a775965296b584927352737632957185715471b790b4903270974075ba7031b7909740b540b08484735471734170417531
private theorem box27679_7_gram78_checked : box27679_7_gram78.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram77_left = true :=
  Tree.checkToFrom_close_eq box27679_7_gram78_run (by decide +kernel)

private def box27679_7_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram77_right.bind (run row27679Orientation.signs 32 0x71b991b8b1a781a7b7a5a1759765b584a854b75476327532b57195718571a47154715371b490b19075bab5a785a7639775965296a175b584b084527376327532957185715471b790b49075baa8976397529685b4b0849273527375637632b571957185715471b790b490b1903270974075bab08475637632b7817031b790b49032709740b540b184b0848473547197417341704150417031b490))).map Grid.toRows)
private def box27679_7_gram79_run0 : Option (Grid 12) := box27679_7_gram79_run0Rows.map Grid.ofRows
private theorem box27679_7_gram79_run0_eq : (box27679_7_gram77_right.bind (run row27679Orientation.signs 32 0x71b991b8b1a781a7b7a5a1759765b584a854b75476327532b57195718571a47154715371b490b19075bab5a785a7639775965296a175b584b084527376327532957185715471b790b49075baa8976397529685b4b0849273527375637632b571957185715471b790b490b1903270974075bab08475637632b7817031b790b49032709740b540b184b0848473547197417341704150417031b490)) = box27679_7_gram79_run0 := by decide +kernel

private def box27679_7_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram79_run0.bind (run row27679Orientation.signs 32 0x71b991b8b1a781a7b7a5a1759765b584a854b75476327532b57195718571a47154715371b490b19075bab5a785a7639775965296a175b584b084527376327532957185715471b790b49075baa8976397529685b4b08492735273))).map Grid.toRows)
private def box27679_7_gram79_run32 : Option (Grid 12) := box27679_7_gram79_run32Rows.map Grid.ofRows
private theorem box27679_7_gram79_run32_eq : (box27679_7_gram79_run0.bind (run row27679Orientation.signs 32 0x71b991b8b1a781a7b7a5a1759765b584a854b75476327532b57195718571a47154715371b490b19075bab5a785a7639775965296a175b584b084527376327532957185715471b790b49075baa8976397529685b4b08492735273)) = box27679_7_gram79_run32 := by decide +kernel

private def box27679_7_gram79_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram79_run32.bind (run row27679Orientation.signs 13 0x71b991b8b1a781a7b7a5a1759765b584a854b75476327532b571))).map Grid.toRows)
private def box27679_7_gram79_run64 : Option (Grid 12) := box27679_7_gram79_run64Rows.map Grid.ofRows
private theorem box27679_7_gram79_run64_eq : (box27679_7_gram79_run32.bind (run row27679Orientation.signs 13 0x71b991b8b1a781a7b7a5a1759765b584a854b75476327532b571)) = box27679_7_gram79_run64 := by decide +kernel

private theorem box27679_7_gram79_run : box27679_7_gram77_right.bind (run row27679Orientation.signs 77 0x71b991b8b1a781a7b7a5a1759765b584a854b75476327532b57195718571a47154715371b490b19075bab5a785a7639775965296a175b584b084527376327532957185715471b790b49075baa8976397529685b4b0849273527375637632b571957185715471b790b490b1903270974075bab08475637632b7817031b790b49032709740b540b184b0848473547197417341704150417031b490) = box27679_7_gram79_run64 :=
  run_from_eq row27679Orientation.signs 32 45 0x71b991b8b1a781a7b7a5a1759765b584a854b75476327532b57195718571a47154715371b490b19075bab5a785a7639775965296a175b584b084527376327532957185715471b790b49075baa8976397529685b4b0849273527375637632b571957185715471b790b490b1903270974075bab08475637632b7817031b790b49032709740b540b184b0848473547197417341704150417031b490 box27679_7_gram79_run0_eq (run_from_eq row27679Orientation.signs 32 13 0x71b991b8b1a781a7b7a5a1759765b584a854b75476327532b57195718571a47154715371b490b19075bab5a785a7639775965296a175b584b084527376327532957185715471b790b49075baa8976397529685b4b08492735273 box27679_7_gram79_run32_eq (box27679_7_gram79_run64_eq))

def box27679_7_gram79 : Tree 12 := .close 77 0x71b991b8b1a781a7b7a5a1759765b584a854b75476327532b57195718571a47154715371b490b19075bab5a785a7639775965296a175b584b084527376327532957185715471b790b49075baa8976397529685b4b0849273527375637632b571957185715471b790b490b1903270974075bab08475637632b7817031b790b49032709740b540b184b0848473547197417341704150417031b490
private theorem box27679_7_gram79_checked : box27679_7_gram79.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram77_right = true :=
  Tree.checkToFrom_close_eq box27679_7_gram79_run (by decide +kernel)

def box27679_7_gram77 : Tree 12 := .split 51 0x75ba5471b54075ba54715041b54075ba5471b54075ba5471b54075ba54715041b54075ba5471b54075bab0845471b790b490b54075bab084b790b490b540b084b490b084b490b0849831b49097409140b084b193819384739843914390438043704150414031 1 7 (-108455412869079) box27679_7_gram78 box27679_7_gram79
private theorem box27679_7_gram77_checked : box27679_7_gram77.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram76_left = true :=
  Tree.checkToFrom_split_eq box27679_7_gram77_run box27679_7_gram77_left_eq box27679_7_gram77_right_eq box27679_7_gram78_checked box27679_7_gram79_checked

private def box27679_7_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram76_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_7_gram80_run0 : Option (Grid 12) := box27679_7_gram80_run0Rows.map Grid.ofRows
private theorem box27679_7_gram80_run0_eq : (box27679_7_gram76_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_7_gram80_run0 := by decide +kernel

private theorem box27679_7_gram80_run : box27679_7_gram76_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_7_gram80_run0 :=
  box27679_7_gram80_run0_eq

def box27679_7_gram80 : Tree 12 := .close 1 0x7043
private theorem box27679_7_gram80_checked : box27679_7_gram80.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram76_right = true :=
  Tree.checkToFrom_close_eq box27679_7_gram80_run (by decide +kernel)

def box27679_7_gram76 : Tree 12 := .split 3 0x703154717341 3 4 (176077956203350) box27679_7_gram77 box27679_7_gram80
private theorem box27679_7_gram76_checked : box27679_7_gram76.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram74_right = true :=
  Tree.checkToFrom_split_eq box27679_7_gram76_run box27679_7_gram76_left_eq box27679_7_gram76_right_eq box27679_7_gram77_checked box27679_7_gram80_checked

def box27679_7_gram74 : Tree 12 := .split 7 0xb490b08391439043804370434031 1 7 (-116958056708377) box27679_7_gram75 box27679_7_gram76
private theorem box27679_7_gram74_checked : box27679_7_gram74.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram73_left = true :=
  Tree.checkToFrom_split_eq box27679_7_gram74_run box27679_7_gram74_left_eq box27679_7_gram74_right_eq box27679_7_gram75_checked box27679_7_gram76_checked

private def box27679_7_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram73_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_7_gram81_run0 : Option (Grid 12) := box27679_7_gram81_run0Rows.map Grid.ofRows
private theorem box27679_7_gram81_run0_eq : (box27679_7_gram73_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_7_gram81_run0 := by decide +kernel

private theorem box27679_7_gram81_run : box27679_7_gram73_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_7_gram81_run0 :=
  box27679_7_gram81_run0_eq

def box27679_7_gram81 : Tree 12 := .close 1 0x7043
private theorem box27679_7_gram81_checked : box27679_7_gram81.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram73_right = true :=
  Tree.checkToFrom_close_eq box27679_7_gram81_run (by decide +kernel)

def box27679_7_gram73 : Tree 12 := .split 1 0x7341 3 4 (185594674710614) box27679_7_gram74 box27679_7_gram81
private theorem box27679_7_gram73_checked : box27679_7_gram73.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram71_right = true :=
  Tree.checkToFrom_split_eq box27679_7_gram73_run box27679_7_gram73_left_eq box27679_7_gram73_right_eq box27679_7_gram74_checked box27679_7_gram81_checked

def box27679_7_gram71 : Tree 12 := .split 1 0xb384 1 7 (-133963344386974) box27679_7_gram72 box27679_7_gram73
theorem box27679_7_gram71_checked : box27679_7_gram71.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram33_right = true :=
  Tree.checkToFrom_split_eq box27679_7_gram71_run box27679_7_gram71_left_eq box27679_7_gram71_right_eq box27679_7_gram72_checked box27679_7_gram73_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
