module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box10.Bounds

/-! # Gram checks for row 27516 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27516_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram20_right.bind (run row27516Orientation.signs 1 0x96b1))).map Grid.toRows)
private def box27516_10_gram66_run0 : Option (Grid 12) := box27516_10_gram66_run0Rows.map Grid.ofRows
private theorem box27516_10_gram66_run0_eq : (box27516_10_gram20_right.bind (run row27516Orientation.signs 1 0x96b1)) = box27516_10_gram66_run0 := by decide +kernel

private theorem box27516_10_gram66_run : box27516_10_gram20_right.bind (run row27516Orientation.signs 1 0x96b1) = box27516_10_gram66_run0 :=
  box27516_10_gram66_run0_eq

private def box27516_10_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram66_run0 0 0 5 9 (-64483923815178) false).map Grid.toRows)
private def box27516_10_gram66_left : Option (Grid 12) := box27516_10_gram66_leftRows.map Grid.ofRows
private theorem box27516_10_gram66_left_eq : splitChild? row27516Orientation.signs box27516_10_gram66_run0 0 0 5 9 (-64483923815178) false = box27516_10_gram66_left := by decide +kernel

private def box27516_10_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram66_run0 0 0 5 9 (-64483923815178) true).map Grid.toRows)
private def box27516_10_gram66_right : Option (Grid 12) := box27516_10_gram66_rightRows.map Grid.ofRows
private theorem box27516_10_gram66_right_eq : splitChild? row27516Orientation.signs box27516_10_gram66_run0 0 0 5 9 (-64483923815178) true = box27516_10_gram66_right := by decide +kernel

private def box27516_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram66_left.bind (run row27516Orientation.signs 3 0xb19561949153))).map Grid.toRows)
private def box27516_10_gram67_run0 : Option (Grid 12) := box27516_10_gram67_run0Rows.map Grid.ofRows
private theorem box27516_10_gram67_run0_eq : (box27516_10_gram66_left.bind (run row27516Orientation.signs 3 0xb19561949153)) = box27516_10_gram67_run0 := by decide +kernel

private theorem box27516_10_gram67_run : box27516_10_gram66_left.bind (run row27516Orientation.signs 3 0xb19561949153) = box27516_10_gram67_run0 :=
  box27516_10_gram67_run0_eq

private def box27516_10_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram67_run0 0 0 1 9 (152801540004440) false).map Grid.toRows)
private def box27516_10_gram67_left : Option (Grid 12) := box27516_10_gram67_leftRows.map Grid.ofRows
private theorem box27516_10_gram67_left_eq : splitChild? row27516Orientation.signs box27516_10_gram67_run0 0 0 1 9 (152801540004440) false = box27516_10_gram67_left := by decide +kernel

private def box27516_10_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram67_run0 0 0 1 9 (152801540004440) true).map Grid.toRows)
private def box27516_10_gram67_right : Option (Grid 12) := box27516_10_gram67_rightRows.map Grid.ofRows
private theorem box27516_10_gram67_right_eq : splitChild? row27516Orientation.signs box27516_10_gram67_run0 0 0 1 9 (152801540004440) true = box27516_10_gram67_right := by decide +kernel

private def box27516_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram67_left.bind (run row27516Orientation.signs 32 0x31203265216565b352b36391b261526163212160612063103210609465b39631602121606310602121606120609465b1403160212160612060944381403160212160521060948193439150919031))).map Grid.toRows)
private def box27516_10_gram68_run0 : Option (Grid 12) := box27516_10_gram68_run0Rows.map Grid.ofRows
private theorem box27516_10_gram68_run0_eq : (box27516_10_gram67_left.bind (run row27516Orientation.signs 32 0x31203265216565b352b36391b261526163212160612063103210609465b39631602121606310602121606120609465b1403160212160612060944381403160212160521060948193439150919031)) = box27516_10_gram68_run0 := by decide +kernel

private def box27516_10_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram68_run0.bind (run row27516Orientation.signs 7 0x31203265216565b352b36391b261))).map Grid.toRows)
private def box27516_10_gram68_run32 : Option (Grid 12) := box27516_10_gram68_run32Rows.map Grid.ofRows
private theorem box27516_10_gram68_run32_eq : (box27516_10_gram68_run0.bind (run row27516Orientation.signs 7 0x31203265216565b352b36391b261)) = box27516_10_gram68_run32 := by decide +kernel

private theorem box27516_10_gram68_run : box27516_10_gram67_left.bind (run row27516Orientation.signs 39 0x31203265216565b352b36391b261526163212160612063103210609465b39631602121606310602121606120609465b1403160212160612060944381403160212160521060948193439150919031) = box27516_10_gram68_run32 :=
  run_from_eq row27516Orientation.signs 32 7 0x31203265216565b352b36391b261526163212160612063103210609465b39631602121606310602121606120609465b1403160212160612060944381403160212160521060948193439150919031 box27516_10_gram68_run0_eq (box27516_10_gram68_run32_eq)

def box27516_10_gram68 : Tree 12 := .close 39 0x31203265216565b352b36391b261526163212160612063103210609465b39631602121606310602121606120609465b1403160212160612060944381403160212160521060948193439150919031
private theorem box27516_10_gram68_checked : box27516_10_gram68.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram67_left = true :=
  Tree.checkToFrom_close_eq box27516_10_gram68_run (by decide +kernel)

private def box27516_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram67_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_10_gram69_run0 : Option (Grid 12) := box27516_10_gram69_run0Rows.map Grid.ofRows
private theorem box27516_10_gram69_run0_eq : (box27516_10_gram67_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_10_gram69_run0 := by decide +kernel

private theorem box27516_10_gram69_run : box27516_10_gram67_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_10_gram69_run0 :=
  box27516_10_gram69_run0_eq

def box27516_10_gram69 : Tree 12 := .close 1 0x9051
private theorem box27516_10_gram69_checked : box27516_10_gram69.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram67_right = true :=
  Tree.checkToFrom_close_eq box27516_10_gram69_run (by decide +kernel)

def box27516_10_gram67 : Tree 12 := .split 3 0xb19561949153 1 9 (152801540004440) box27516_10_gram68 box27516_10_gram69
private theorem box27516_10_gram67_checked : box27516_10_gram67.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram66_left = true :=
  Tree.checkToFrom_split_eq box27516_10_gram67_run box27516_10_gram67_left_eq box27516_10_gram67_right_eq box27516_10_gram68_checked box27516_10_gram69_checked

private theorem box27516_10_gram70_run : box27516_10_gram66_right.bind (run row27516Orientation.signs 0 0x0) = box27516_10_gram66_right :=
  run_from_zero row27516Orientation.signs 0 box27516_10_gram66_right

private def box27516_10_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram66_right 0 0 1 9 (167501189343929) false).map Grid.toRows)
private def box27516_10_gram70_left : Option (Grid 12) := box27516_10_gram70_leftRows.map Grid.ofRows
private theorem box27516_10_gram70_left_eq : splitChild? row27516Orientation.signs box27516_10_gram66_right 0 0 1 9 (167501189343929) false = box27516_10_gram70_left := by decide +kernel

private def box27516_10_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram66_right 0 0 1 9 (167501189343929) true).map Grid.toRows)
private def box27516_10_gram70_right : Option (Grid 12) := box27516_10_gram70_rightRows.map Grid.ofRows
private theorem box27516_10_gram70_right_eq : splitChild? row27516Orientation.signs box27516_10_gram66_right 0 0 1 9 (167501189343929) true = box27516_10_gram70_right := by decide +kernel

private def box27516_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram70_left.bind (run row27516Orientation.signs 8 0x70627640609440314381819343919031))).map Grid.toRows)
private def box27516_10_gram71_run0 : Option (Grid 12) := box27516_10_gram71_run0Rows.map Grid.ofRows
private theorem box27516_10_gram71_run0_eq : (box27516_10_gram70_left.bind (run row27516Orientation.signs 8 0x70627640609440314381819343919031)) = box27516_10_gram71_run0 := by decide +kernel

private theorem box27516_10_gram71_run : box27516_10_gram70_left.bind (run row27516Orientation.signs 8 0x70627640609440314381819343919031) = box27516_10_gram71_run0 :=
  box27516_10_gram71_run0_eq

private def box27516_10_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram71_run0 0 0 5 9 (-44444821339714) false).map Grid.toRows)
private def box27516_10_gram71_left : Option (Grid 12) := box27516_10_gram71_leftRows.map Grid.ofRows
private theorem box27516_10_gram71_left_eq : splitChild? row27516Orientation.signs box27516_10_gram71_run0 0 0 5 9 (-44444821339714) false = box27516_10_gram71_left := by decide +kernel

private def box27516_10_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram71_run0 0 0 5 9 (-44444821339714) true).map Grid.toRows)
private def box27516_10_gram71_right : Option (Grid 12) := box27516_10_gram71_rightRows.map Grid.ofRows
private theorem box27516_10_gram71_right_eq : splitChild? row27516Orientation.signs box27516_10_gram71_run0 0 0 5 9 (-44444821339714) true = box27516_10_gram71_right := by decide +kernel

private theorem box27516_10_gram72_run : box27516_10_gram71_left.bind (run row27516Orientation.signs 0 0x0) = box27516_10_gram71_left :=
  run_from_zero row27516Orientation.signs 0 box27516_10_gram71_left

private def box27516_10_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram71_left 0 0 1 9 (148489460506006) false).map Grid.toRows)
private def box27516_10_gram72_left : Option (Grid 12) := box27516_10_gram72_leftRows.map Grid.ofRows
private theorem box27516_10_gram72_left_eq : splitChild? row27516Orientation.signs box27516_10_gram71_left 0 0 1 9 (148489460506006) false = box27516_10_gram72_left := by decide +kernel

private def box27516_10_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram71_left 0 0 1 9 (148489460506006) true).map Grid.toRows)
private def box27516_10_gram72_right : Option (Grid 12) := box27516_10_gram72_rightRows.map Grid.ofRows
private theorem box27516_10_gram72_right_eq : splitChild? row27516Orientation.signs box27516_10_gram71_left 0 0 1 9 (148489460506006) true = box27516_10_gram72_right := by decide +kernel

private def box27516_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram72_left.bind (run row27516Orientation.signs 18 0x612060316120631060946391964160212160612063106094403160212160612043919031))).map Grid.toRows)
private def box27516_10_gram73_run0 : Option (Grid 12) := box27516_10_gram73_run0Rows.map Grid.ofRows
private theorem box27516_10_gram73_run0_eq : (box27516_10_gram72_left.bind (run row27516Orientation.signs 18 0x612060316120631060946391964160212160612063106094403160212160612043919031)) = box27516_10_gram73_run0 := by decide +kernel

private theorem box27516_10_gram73_run : box27516_10_gram72_left.bind (run row27516Orientation.signs 18 0x612060316120631060946391964160212160612063106094403160212160612043919031) = box27516_10_gram73_run0 :=
  box27516_10_gram73_run0_eq

def box27516_10_gram73 : Tree 12 := .close 18 0x612060316120631060946391964160212160612063106094403160212160612043919031
private theorem box27516_10_gram73_checked : box27516_10_gram73.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram72_left = true :=
  Tree.checkToFrom_close_eq box27516_10_gram73_run (by decide +kernel)

private def box27516_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram72_right.bind (run row27516Orientation.signs 28 0x60316321602121808230632061203210609463b182b132b1b8914081b2618031827021608740b1956394619484938193804396b143919031))).map Grid.toRows)
private def box27516_10_gram74_run0 : Option (Grid 12) := box27516_10_gram74_run0Rows.map Grid.ofRows
private theorem box27516_10_gram74_run0_eq : (box27516_10_gram72_right.bind (run row27516Orientation.signs 28 0x60316321602121808230632061203210609463b182b132b1b8914081b2618031827021608740b1956394619484938193804396b143919031)) = box27516_10_gram74_run0 := by decide +kernel

private theorem box27516_10_gram74_run : box27516_10_gram72_right.bind (run row27516Orientation.signs 28 0x60316321602121808230632061203210609463b182b132b1b8914081b2618031827021608740b1956394619484938193804396b143919031) = box27516_10_gram74_run0 :=
  box27516_10_gram74_run0_eq

def box27516_10_gram74 : Tree 12 := .close 28 0x60316321602121808230632061203210609463b182b132b1b8914081b2618031827021608740b1956394619484938193804396b143919031
private theorem box27516_10_gram74_checked : box27516_10_gram74.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram72_right = true :=
  Tree.checkToFrom_close_eq box27516_10_gram74_run (by decide +kernel)

def box27516_10_gram72 : Tree 12 := .split 0 0x0 1 9 (148489460506006) box27516_10_gram73 box27516_10_gram74
private theorem box27516_10_gram72_checked : box27516_10_gram72.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram71_left = true :=
  Tree.checkToFrom_split_eq box27516_10_gram72_run box27516_10_gram72_left_eq box27516_10_gram72_right_eq box27516_10_gram73_checked box27516_10_gram74_checked

private def box27516_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram71_right.bind (run row27516Orientation.signs 1 0x85b9))).map Grid.toRows)
private def box27516_10_gram75_run0 : Option (Grid 12) := box27516_10_gram75_run0Rows.map Grid.ofRows
private theorem box27516_10_gram75_run0_eq : (box27516_10_gram71_right.bind (run row27516Orientation.signs 1 0x85b9)) = box27516_10_gram75_run0 := by decide +kernel

private theorem box27516_10_gram75_run : box27516_10_gram71_right.bind (run row27516Orientation.signs 1 0x85b9) = box27516_10_gram75_run0 :=
  box27516_10_gram75_run0_eq

private def box27516_10_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram75_run0 0 0 1 9 (148489460506006) false).map Grid.toRows)
private def box27516_10_gram75_left : Option (Grid 12) := box27516_10_gram75_leftRows.map Grid.ofRows
private theorem box27516_10_gram75_left_eq : splitChild? row27516Orientation.signs box27516_10_gram75_run0 0 0 1 9 (148489460506006) false = box27516_10_gram75_left := by decide +kernel

private def box27516_10_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_10_gram75_run0 0 0 1 9 (148489460506006) true).map Grid.toRows)
private def box27516_10_gram75_right : Option (Grid 12) := box27516_10_gram75_rightRows.map Grid.ofRows
private theorem box27516_10_gram75_right_eq : splitChild? row27516Orientation.signs box27516_10_gram75_run0 0 0 1 9 (148489460506006) true = box27516_10_gram75_right := by decide +kernel

private def box27516_10_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram75_left.bind (run row27516Orientation.signs 26 0x87a5854187907590974075a887a57062549180918541803140318790759054907640609484935493819380938043439150919031))).map Grid.toRows)
private def box27516_10_gram76_run0 : Option (Grid 12) := box27516_10_gram76_run0Rows.map Grid.ofRows
private theorem box27516_10_gram76_run0_eq : (box27516_10_gram75_left.bind (run row27516Orientation.signs 26 0x87a5854187907590974075a887a57062549180918541803140318790759054907640609484935493819380938043439150919031)) = box27516_10_gram76_run0 := by decide +kernel

private theorem box27516_10_gram76_run : box27516_10_gram75_left.bind (run row27516Orientation.signs 26 0x87a5854187907590974075a887a57062549180918541803140318790759054907640609484935493819380938043439150919031) = box27516_10_gram76_run0 :=
  box27516_10_gram76_run0_eq

def box27516_10_gram76 : Tree 12 := .close 26 0x87a5854187907590974075a887a57062549180918541803140318790759054907640609484935493819380938043439150919031
private theorem box27516_10_gram76_checked : box27516_10_gram76.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram75_left = true :=
  Tree.checkToFrom_close_eq box27516_10_gram76_run (by decide +kernel)

private def box27516_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram75_right.bind (run row27516Orientation.signs 18 0x60416021218082306120321060944081803184908270216087408193804396b143919031))).map Grid.toRows)
private def box27516_10_gram77_run0 : Option (Grid 12) := box27516_10_gram77_run0Rows.map Grid.ofRows
private theorem box27516_10_gram77_run0_eq : (box27516_10_gram75_right.bind (run row27516Orientation.signs 18 0x60416021218082306120321060944081803184908270216087408193804396b143919031)) = box27516_10_gram77_run0 := by decide +kernel

private theorem box27516_10_gram77_run : box27516_10_gram75_right.bind (run row27516Orientation.signs 18 0x60416021218082306120321060944081803184908270216087408193804396b143919031) = box27516_10_gram77_run0 :=
  box27516_10_gram77_run0_eq

def box27516_10_gram77 : Tree 12 := .close 18 0x60416021218082306120321060944081803184908270216087408193804396b143919031
private theorem box27516_10_gram77_checked : box27516_10_gram77.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram75_right = true :=
  Tree.checkToFrom_close_eq box27516_10_gram77_run (by decide +kernel)

def box27516_10_gram75 : Tree 12 := .split 1 0x85b9 1 9 (148489460506006) box27516_10_gram76 box27516_10_gram77
private theorem box27516_10_gram75_checked : box27516_10_gram75.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram71_right = true :=
  Tree.checkToFrom_split_eq box27516_10_gram75_run box27516_10_gram75_left_eq box27516_10_gram75_right_eq box27516_10_gram76_checked box27516_10_gram77_checked

def box27516_10_gram71 : Tree 12 := .split 8 0x70627640609440314381819343919031 5 9 (-44444821339714) box27516_10_gram72 box27516_10_gram75
private theorem box27516_10_gram71_checked : box27516_10_gram71.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram70_left = true :=
  Tree.checkToFrom_split_eq box27516_10_gram71_run box27516_10_gram71_left_eq box27516_10_gram71_right_eq box27516_10_gram72_checked box27516_10_gram75_checked

private def box27516_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_10_gram70_right.bind (run row27516Orientation.signs 22 0x312021b632b1b26121606120b21060944081b031803184902160b19581938093804396b14391b09195319031))).map Grid.toRows)
private def box27516_10_gram78_run0 : Option (Grid 12) := box27516_10_gram78_run0Rows.map Grid.ofRows
private theorem box27516_10_gram78_run0_eq : (box27516_10_gram70_right.bind (run row27516Orientation.signs 22 0x312021b632b1b26121606120b21060944081b031803184902160b19581938093804396b14391b09195319031)) = box27516_10_gram78_run0 := by decide +kernel

private theorem box27516_10_gram78_run : box27516_10_gram70_right.bind (run row27516Orientation.signs 22 0x312021b632b1b26121606120b21060944081b031803184902160b19581938093804396b14391b09195319031) = box27516_10_gram78_run0 :=
  box27516_10_gram78_run0_eq

def box27516_10_gram78 : Tree 12 := .close 22 0x312021b632b1b26121606120b21060944081b031803184902160b19581938093804396b14391b09195319031
private theorem box27516_10_gram78_checked : box27516_10_gram78.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram70_right = true :=
  Tree.checkToFrom_close_eq box27516_10_gram78_run (by decide +kernel)

def box27516_10_gram70 : Tree 12 := .split 0 0x0 1 9 (167501189343929) box27516_10_gram71 box27516_10_gram78
private theorem box27516_10_gram70_checked : box27516_10_gram70.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram66_right = true :=
  Tree.checkToFrom_split_eq box27516_10_gram70_run box27516_10_gram70_left_eq box27516_10_gram70_right_eq box27516_10_gram71_checked box27516_10_gram78_checked

def box27516_10_gram66 : Tree 12 := .split 1 0x96b1 5 9 (-64483923815178) box27516_10_gram67 box27516_10_gram70
theorem box27516_10_gram66_checked : box27516_10_gram66.checkToFrom row27516Orientation.signs (fun _ => false) box27516_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box27516_10_gram66_run box27516_10_gram66_left_eq box27516_10_gram66_right_eq box27516_10_gram67_checked box27516_10_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
