module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box07.Bounds

/-! # Gram checks for row 27658 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram10_left.bind (run row27658Orientation.signs 31 0x40319073435097404051504140315021435021303210b184b193405150414031502143502130b3849174b083917350735471437182713271807143707310))).map Grid.toRows)
private def box27658_7_gram11_run0 : Option (Grid 12) := box27658_7_gram11_run0Rows.map Grid.ofRows
private theorem box27658_7_gram11_run0_eq : (box27658_7_gram10_left.bind (run row27658Orientation.signs 31 0x40319073435097404051504140315021435021303210b184b193405150414031502143502130b3849174b083917350735471437182713271807143707310)) = box27658_7_gram11_run0 := by decide +kernel

private theorem box27658_7_gram11_run : box27658_7_gram10_left.bind (run row27658Orientation.signs 31 0x40319073435097404051504140315021435021303210b184b193405150414031502143502130b3849174b083917350735471437182713271807143707310) = box27658_7_gram11_run0 :=
  box27658_7_gram11_run0_eq

private def box27658_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram11_run0 0 0 0 7 (66359315458076) false).map Grid.toRows)
private def box27658_7_gram11_left : Option (Grid 12) := box27658_7_gram11_leftRows.map Grid.ofRows
private theorem box27658_7_gram11_left_eq : splitChild? row27658Orientation.signs box27658_7_gram11_run0 0 0 0 7 (66359315458076) false = box27658_7_gram11_left := by decide +kernel

private def box27658_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram11_run0 0 0 0 7 (66359315458076) true).map Grid.toRows)
private def box27658_7_gram11_right : Option (Grid 12) := box27658_7_gram11_rightRows.map Grid.ofRows
private theorem box27658_7_gram11_right_eq : splitChild? row27658Orientation.signs box27658_7_gram11_run0 0 0 0 7 (66359315458076) true = box27658_7_gram11_right := by decide +kernel

private def box27658_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram11_left.bind (run row27658Orientation.signs 29 0x974021303210b384907397402130612043103210405140315021b290927021304310b084b083907380736073a052763240314370327097407310))).map Grid.toRows)
private def box27658_7_gram12_run0 : Option (Grid 12) := box27658_7_gram12_run0Rows.map Grid.ofRows
private theorem box27658_7_gram12_run0_eq : (box27658_7_gram11_left.bind (run row27658Orientation.signs 29 0x974021303210b384907397402130612043103210405140315021b290927021304310b084b083907380736073a052763240314370327097407310)) = box27658_7_gram12_run0 := by decide +kernel

private theorem box27658_7_gram12_run : box27658_7_gram11_left.bind (run row27658Orientation.signs 29 0x974021303210b384907397402130612043103210405140315021b290927021304310b084b083907380736073a052763240314370327097407310) = box27658_7_gram12_run0 :=
  box27658_7_gram12_run0_eq

private def box27658_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram12_run0 0 0 1 7 (-136868401256690) false).map Grid.toRows)
private def box27658_7_gram12_left : Option (Grid 12) := box27658_7_gram12_leftRows.map Grid.ofRows
private theorem box27658_7_gram12_left_eq : splitChild? row27658Orientation.signs box27658_7_gram12_run0 0 0 1 7 (-136868401256690) false = box27658_7_gram12_left := by decide +kernel

private def box27658_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram12_run0 0 0 1 7 (-136868401256690) true).map Grid.toRows)
private def box27658_7_gram12_right : Option (Grid 12) := box27658_7_gram12_rightRows.map Grid.ofRows
private theorem box27658_7_gram12_right_eq : splitChild? row27658Orientation.signs box27658_7_gram12_run0 0 0 1 7 (-136868401256690) true = box27658_7_gram12_right := by decide +kernel

private def box27658_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram12_left.bind (run row27658Orientation.signs 32 0x21b8b1a6b6a5b2a5a175a265b593957365735273a763b352a352615276326132b281b2615341b62197409540431065baa3b96397b287a296b6a5b193657352739073b15276326132b281a351405150414031b6215321b790b59092709170a9509740954021306397a175b384b084b193957352739173617390738073507376326132b281547143718271327180715071534140314370327091707310))).map Grid.toRows)
private def box27658_7_gram13_run0 : Option (Grid 12) := box27658_7_gram13_run0Rows.map Grid.ofRows
private theorem box27658_7_gram13_run0_eq : (box27658_7_gram12_left.bind (run row27658Orientation.signs 32 0x21b8b1a6b6a5b2a5a175a265b593957365735273a763b352a352615276326132b281b2615341b62197409540431065baa3b96397b287a296b6a5b193657352739073b15276326132b281a351405150414031b6215321b790b59092709170a9509740954021306397a175b384b084b193957352739173617390738073507376326132b281547143718271327180715071534140314370327091707310)) = box27658_7_gram13_run0 := by decide +kernel

private def box27658_7_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram13_run0.bind (run row27658Orientation.signs 32 0x21b8b1a6b6a5b2a5a175a265b593957365735273a763b352a352615276326132b281b2615341b62197409540431065baa3b96397b287a296b6a5b193657352739073b15276326132b281a351405150414031b6215321b790b5909270))).map Grid.toRows)
private def box27658_7_gram13_run32 : Option (Grid 12) := box27658_7_gram13_run32Rows.map Grid.ofRows
private theorem box27658_7_gram13_run32_eq : (box27658_7_gram13_run0.bind (run row27658Orientation.signs 32 0x21b8b1a6b6a5b2a5a175a265b593957365735273a763b352a352615276326132b281b2615341b62197409540431065baa3b96397b287a296b6a5b193657352739073b15276326132b281a351405150414031b6215321b790b5909270)) = box27658_7_gram13_run32 := by decide +kernel

private def box27658_7_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram13_run32.bind (run row27658Orientation.signs 14 0x21b8b1a6b6a5b2a5a175a265b593957365735273a763b352a3526152))).map Grid.toRows)
private def box27658_7_gram13_run64 : Option (Grid 12) := box27658_7_gram13_run64Rows.map Grid.ofRows
private theorem box27658_7_gram13_run64_eq : (box27658_7_gram13_run32.bind (run row27658Orientation.signs 14 0x21b8b1a6b6a5b2a5a175a265b593957365735273a763b352a3526152)) = box27658_7_gram13_run64 := by decide +kernel

private theorem box27658_7_gram13_run : box27658_7_gram12_left.bind (run row27658Orientation.signs 78 0x21b8b1a6b6a5b2a5a175a265b593957365735273a763b352a352615276326132b281b2615341b62197409540431065baa3b96397b287a296b6a5b193657352739073b15276326132b281a351405150414031b6215321b790b59092709170a9509740954021306397a175b384b084b193957352739173617390738073507376326132b281547143718271327180715071534140314370327091707310) = box27658_7_gram13_run64 :=
  run_from_eq row27658Orientation.signs 32 46 0x21b8b1a6b6a5b2a5a175a265b593957365735273a763b352a352615276326132b281b2615341b62197409540431065baa3b96397b287a296b6a5b193657352739073b15276326132b281a351405150414031b6215321b790b59092709170a9509740954021306397a175b384b084b193957352739173617390738073507376326132b281547143718271327180715071534140314370327091707310 box27658_7_gram13_run0_eq (run_from_eq row27658Orientation.signs 32 14 0x21b8b1a6b6a5b2a5a175a265b593957365735273a763b352a352615276326132b281b2615341b62197409540431065baa3b96397b287a296b6a5b193657352739073b15276326132b281a351405150414031b6215321b790b5909270 box27658_7_gram13_run32_eq (box27658_7_gram13_run64_eq))

def box27658_7_gram13 : Tree 12 := .close 78 0x21b8b1a6b6a5b2a5a175a265b593957365735273a763b352a352615276326132b281b2615341b62197409540431065baa3b96397b287a296b6a5b193657352739073b15276326132b281a351405150414031b6215321b790b59092709170a9509740954021306397a175b384b084b193957352739173617390738073507376326132b281547143718271327180715071534140314370327091707310
private theorem box27658_7_gram13_checked : box27658_7_gram13.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box27658_7_gram13_run (by decide +kernel)

private def box27658_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram12_right.bind (run row27658Orientation.signs 9 0x907340319740431040314310405154714371))).map Grid.toRows)
private def box27658_7_gram14_run0 : Option (Grid 12) := box27658_7_gram14_run0Rows.map Grid.ofRows
private theorem box27658_7_gram14_run0_eq : (box27658_7_gram12_right.bind (run row27658Orientation.signs 9 0x907340319740431040314310405154714371)) = box27658_7_gram14_run0 := by decide +kernel

private theorem box27658_7_gram14_run : box27658_7_gram12_right.bind (run row27658Orientation.signs 9 0x907340319740431040314310405154714371) = box27658_7_gram14_run0 :=
  box27658_7_gram14_run0_eq

private def box27658_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram14_run0 0 0 0 7 (58823863127193) false).map Grid.toRows)
private def box27658_7_gram14_left : Option (Grid 12) := box27658_7_gram14_leftRows.map Grid.ofRows
private theorem box27658_7_gram14_left_eq : splitChild? row27658Orientation.signs box27658_7_gram14_run0 0 0 0 7 (58823863127193) false = box27658_7_gram14_left := by decide +kernel

private def box27658_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram14_run0 0 0 0 7 (58823863127193) true).map Grid.toRows)
private def box27658_7_gram14_right : Option (Grid 12) := box27658_7_gram14_rightRows.map Grid.ofRows
private theorem box27658_7_gram14_right_eq : splitChild? row27658Orientation.signs box27658_7_gram14_run0 0 0 0 7 (58823863127193) true = box27658_7_gram14_right := by decide +kernel

private def box27658_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram14_left.bind (run row27658Orientation.signs 32 0x21a8a296a175a8b4a763a453a952a3527632a4515341a821a8b9a3b96397a496a296b3846453a952a15276329870437092709740954065ba6397a29690737692763253414031b62143709270a9509740b54095403210b084957390738073a0526132b2815271507140514031502143703270217097407310))).map Grid.toRows)
private def box27658_7_gram15_run0 : Option (Grid 12) := box27658_7_gram15_run0Rows.map Grid.ofRows
private theorem box27658_7_gram15_run0_eq : (box27658_7_gram14_left.bind (run row27658Orientation.signs 32 0x21a8a296a175a8b4a763a453a952a3527632a4515341a821a8b9a3b96397a496a296b3846453a952a15276329870437092709740954065ba6397a29690737692763253414031b62143709270a9509740b54095403210b084957390738073a0526132b2815271507140514031502143703270217097407310)) = box27658_7_gram15_run0 := by decide +kernel

private def box27658_7_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram15_run0.bind (run row27658Orientation.signs 28 0x21a8a296a175a8b4a763a453a952a3527632a4515341a821a8b9a3b96397a496a296b3846453a952a15276329870437092709740954065ba))).map Grid.toRows)
private def box27658_7_gram15_run32 : Option (Grid 12) := box27658_7_gram15_run32Rows.map Grid.ofRows
private theorem box27658_7_gram15_run32_eq : (box27658_7_gram15_run0.bind (run row27658Orientation.signs 28 0x21a8a296a175a8b4a763a453a952a3527632a4515341a821a8b9a3b96397a496a296b3846453a952a15276329870437092709740954065ba)) = box27658_7_gram15_run32 := by decide +kernel

private theorem box27658_7_gram15_run : box27658_7_gram14_left.bind (run row27658Orientation.signs 60 0x21a8a296a175a8b4a763a453a952a3527632a4515341a821a8b9a3b96397a496a296b3846453a952a15276329870437092709740954065ba6397a29690737692763253414031b62143709270a9509740b54095403210b084957390738073a0526132b2815271507140514031502143703270217097407310) = box27658_7_gram15_run32 :=
  run_from_eq row27658Orientation.signs 32 28 0x21a8a296a175a8b4a763a453a952a3527632a4515341a821a8b9a3b96397a496a296b3846453a952a15276329870437092709740954065ba6397a29690737692763253414031b62143709270a9509740b54095403210b084957390738073a0526132b2815271507140514031502143703270217097407310 box27658_7_gram15_run0_eq (box27658_7_gram15_run32_eq)

def box27658_7_gram15 : Tree 12 := .close 60 0x21a8a296a175a8b4a763a453a952a3527632a4515341a821a8b9a3b96397a496a296b3846453a952a15276329870437092709740954065ba6397a29690737692763253414031b62143709270a9509740b54095403210b084957390738073a0526132b2815271507140514031502143703270217097407310
private theorem box27658_7_gram15_checked : box27658_7_gram15.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box27658_7_gram15_run (by decide +kernel)

private def box27658_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram14_right.bind (run row27658Orientation.signs 32 0x92a5a965a265926565a3957365735273a253a952a35276325341437097409540a3b9a3976397a296b384527390737632405143709270a95097409540639795739073507376325071534140314370327097407310))).map Grid.toRows)
private def box27658_7_gram16_run0 : Option (Grid 12) := box27658_7_gram16_run0Rows.map Grid.ofRows
private theorem box27658_7_gram16_run0_eq : (box27658_7_gram14_right.bind (run row27658Orientation.signs 32 0x92a5a965a265926565a3957365735273a253a952a35276325341437097409540a3b9a3976397a296b384527390737632405143709270a95097409540639795739073507376325071534140314370327097407310)) = box27658_7_gram16_run0 := by decide +kernel

private def box27658_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram16_run0.bind (run row27658Orientation.signs 10 0x92a5a965a265926565a3957365735273a253a952))).map Grid.toRows)
private def box27658_7_gram16_run32 : Option (Grid 12) := box27658_7_gram16_run32Rows.map Grid.ofRows
private theorem box27658_7_gram16_run32_eq : (box27658_7_gram16_run0.bind (run row27658Orientation.signs 10 0x92a5a965a265926565a3957365735273a253a952)) = box27658_7_gram16_run32 := by decide +kernel

private theorem box27658_7_gram16_run : box27658_7_gram14_right.bind (run row27658Orientation.signs 42 0x92a5a965a265926565a3957365735273a253a952a35276325341437097409540a3b9a3976397a296b384527390737632405143709270a95097409540639795739073507376325071534140314370327097407310) = box27658_7_gram16_run32 :=
  run_from_eq row27658Orientation.signs 32 10 0x92a5a965a265926565a3957365735273a253a952a35276325341437097409540a3b9a3976397a296b384527390737632405143709270a95097409540639795739073507376325071534140314370327097407310 box27658_7_gram16_run0_eq (box27658_7_gram16_run32_eq)

def box27658_7_gram16 : Tree 12 := .close 42 0x92a5a965a265926565a3957365735273a253a952a35276325341437097409540a3b9a3976397a296b384527390737632405143709270a95097409540639795739073507376325071534140314370327097407310
private theorem box27658_7_gram16_checked : box27658_7_gram16.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box27658_7_gram16_run (by decide +kernel)

def box27658_7_gram14 : Tree 12 := .split 9 0x907340319740431040314310405154714371 0 7 (58823863127193) box27658_7_gram15 box27658_7_gram16
private theorem box27658_7_gram14_checked : box27658_7_gram14.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram14_run box27658_7_gram14_left_eq box27658_7_gram14_right_eq box27658_7_gram15_checked box27658_7_gram16_checked

def box27658_7_gram12 : Tree 12 := .split 29 0x974021303210b384907397402130612043103210405140315021b290927021304310b084b083907380736073a052763240314370327097407310 1 7 (-136868401256690) box27658_7_gram13 box27658_7_gram14
private theorem box27658_7_gram12_checked : box27658_7_gram12.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram11_left = true :=
  Tree.checkToFrom_split_eq box27658_7_gram12_run box27658_7_gram12_left_eq box27658_7_gram12_right_eq box27658_7_gram13_checked box27658_7_gram14_checked

private def box27658_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram11_right.bind (run row27658Orientation.signs 32 0x21b8b1a6b6a5b2a5a175b684b593b6839573657382735273a763a26364536472a35276326132a261a351425153418621b4903270213073106397a165b384b0848673657382735273617390738073763265326132547153714371807140717031403143703270974071307310))).map Grid.toRows)
private def box27658_7_gram17_run0 : Option (Grid 12) := box27658_7_gram17_run0Rows.map Grid.ofRows
private theorem box27658_7_gram17_run0_eq : (box27658_7_gram11_right.bind (run row27658Orientation.signs 32 0x21b8b1a6b6a5b2a5a175b684b593b6839573657382735273a763a26364536472a35276326132a261a351425153418621b4903270213073106397a165b384b0848673657382735273617390738073763265326132547153714371807140717031403143703270974071307310)) = box27658_7_gram17_run0 := by decide +kernel

private def box27658_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram17_run0.bind (run row27658Orientation.signs 22 0x21b8b1a6b6a5b2a5a175b684b593b6839573657382735273a763a26364536472a35276326132a261a3514251))).map Grid.toRows)
private def box27658_7_gram17_run32 : Option (Grid 12) := box27658_7_gram17_run32Rows.map Grid.ofRows
private theorem box27658_7_gram17_run32_eq : (box27658_7_gram17_run0.bind (run row27658Orientation.signs 22 0x21b8b1a6b6a5b2a5a175b684b593b6839573657382735273a763a26364536472a35276326132a261a3514251)) = box27658_7_gram17_run32 := by decide +kernel

private theorem box27658_7_gram17_run : box27658_7_gram11_right.bind (run row27658Orientation.signs 54 0x21b8b1a6b6a5b2a5a175b684b593b6839573657382735273a763a26364536472a35276326132a261a351425153418621b4903270213073106397a165b384b0848673657382735273617390738073763265326132547153714371807140717031403143703270974071307310) = box27658_7_gram17_run32 :=
  run_from_eq row27658Orientation.signs 32 22 0x21b8b1a6b6a5b2a5a175b684b593b6839573657382735273a763a26364536472a35276326132a261a351425153418621b4903270213073106397a165b384b0848673657382735273617390738073763265326132547153714371807140717031403143703270974071307310 box27658_7_gram17_run0_eq (box27658_7_gram17_run32_eq)

def box27658_7_gram17 : Tree 12 := .close 54 0x21b8b1a6b6a5b2a5a175b684b593b6839573657382735273a763a26364536472a35276326132a261a351425153418621b4903270213073106397a165b384b0848673657382735273617390738073763265326132547153714371807140717031403143703270974071307310
private theorem box27658_7_gram17_checked : box27658_7_gram17.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box27658_7_gram17_run (by decide +kernel)

def box27658_7_gram11 : Tree 12 := .split 31 0x40319073435097404051504140315021435021303210b184b193405150414031502143502130b3849174b083917350735471437182713271807143707310 0 7 (66359315458076) box27658_7_gram12 box27658_7_gram17
theorem box27658_7_gram11_checked : box27658_7_gram11.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box27658_7_gram11_run box27658_7_gram11_left_eq box27658_7_gram11_right_eq box27658_7_gram12_checked box27658_7_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
