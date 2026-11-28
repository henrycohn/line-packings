module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27141 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27141_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27141Pattern row27141Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27141_1_start : Option (Grid 12) := box27141_1_startRows.map Grid.ofRows
private theorem box27141_1_start_eq : (some (angleStart row27141Pattern row27141Cuts (204157319045446, 204526754952379))) = box27141_1_start := by decide +kernel

private def box27141_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_1_start.bind (run row27141Orientation.signs 10 0x86722130321054a3a04376a298b1b04121303210))).map Grid.toRows)
private def box27141_1_gram0_run0 : Option (Grid 12) := box27141_1_gram0_run0Rows.map Grid.ofRows
private theorem box27141_1_gram0_run0_eq : (box27141_1_start.bind (run row27141Orientation.signs 10 0x86722130321054a3a04376a298b1b04121303210)) = box27141_1_gram0_run0 := by decide +kernel

private theorem box27141_1_gram0_run : box27141_1_start.bind (run row27141Orientation.signs 10 0x86722130321054a3a04376a298b1b04121303210) = box27141_1_gram0_run0 :=
  box27141_1_gram0_run0_eq

private def box27141_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_1_gram0_run0 0 0 1 6 (112005162850217) false).map Grid.toRows)
private def box27141_1_gram0_left : Option (Grid 12) := box27141_1_gram0_leftRows.map Grid.ofRows
private theorem box27141_1_gram0_left_eq : splitChild? row27141Orientation.signs box27141_1_gram0_run0 0 0 1 6 (112005162850217) false = box27141_1_gram0_left := by decide +kernel

private def box27141_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_1_gram0_run0 0 0 1 6 (112005162850217) true).map Grid.toRows)
private def box27141_1_gram0_right : Option (Grid 12) := box27141_1_gram0_rightRows.map Grid.ofRows
private theorem box27141_1_gram0_right_eq : splitChild? row27141Orientation.signs box27141_1_gram0_run0 0 0 1 6 (112005162850217) true = box27141_1_gram0_right := by decide +kernel

private def box27141_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_1_gram0_left.bind (run row27141Orientation.signs 6 0x869186b961b5b691b6516351))).map Grid.toRows)
private def box27141_1_gram1_run0 : Option (Grid 12) := box27141_1_gram1_run0Rows.map Grid.ofRows
private theorem box27141_1_gram1_run0_eq : (box27141_1_gram0_left.bind (run row27141Orientation.signs 6 0x869186b961b5b691b6516351)) = box27141_1_gram1_run0 := by decide +kernel

private theorem box27141_1_gram1_run : box27141_1_gram0_left.bind (run row27141Orientation.signs 6 0x869186b961b5b691b6516351) = box27141_1_gram1_run0 :=
  box27141_1_gram1_run0_eq

private def box27141_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_1_gram1_run0 0 0 4 6 (-76351462054657) false).map Grid.toRows)
private def box27141_1_gram1_left : Option (Grid 12) := box27141_1_gram1_leftRows.map Grid.ofRows
private theorem box27141_1_gram1_left_eq : splitChild? row27141Orientation.signs box27141_1_gram1_run0 0 0 4 6 (-76351462054657) false = box27141_1_gram1_left := by decide +kernel

private def box27141_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_1_gram1_run0 0 0 4 6 (-76351462054657) true).map Grid.toRows)
private def box27141_1_gram1_right : Option (Grid 12) := box27141_1_gram1_rightRows.map Grid.ofRows
private theorem box27141_1_gram1_right_eq : splitChild? row27141Orientation.signs box27141_1_gram1_run0 0 0 4 6 (-76351462054657) true = box27141_1_gram1_right := by decide +kernel

private def box27141_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_1_gram1_left.bind (run row27141Orientation.signs 29 0x8653854184a6a8618653854184a66394a86193a66394a964865385415463a16364a984a693a66394a964a89164a993a4a194a96464a963a4a964))).map Grid.toRows)
private def box27141_1_gram2_run0 : Option (Grid 12) := box27141_1_gram2_run0Rows.map Grid.ofRows
private theorem box27141_1_gram2_run0_eq : (box27141_1_gram1_left.bind (run row27141Orientation.signs 29 0x8653854184a6a8618653854184a66394a86193a66394a964865385415463a16364a984a693a66394a964a89164a993a4a194a96464a963a4a964)) = box27141_1_gram2_run0 := by decide +kernel

private theorem box27141_1_gram2_run : box27141_1_gram1_left.bind (run row27141Orientation.signs 29 0x8653854184a6a8618653854184a66394a86193a66394a964865385415463a16364a984a693a66394a964a89164a993a4a194a96464a963a4a964) = box27141_1_gram2_run0 :=
  box27141_1_gram2_run0_eq

private def box27141_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_1_gram2_run0 0 0 1 6 (76086979949846) false).map Grid.toRows)
private def box27141_1_gram2_left : Option (Grid 12) := box27141_1_gram2_leftRows.map Grid.ofRows
private theorem box27141_1_gram2_left_eq : splitChild? row27141Orientation.signs box27141_1_gram2_run0 0 0 1 6 (76086979949846) false = box27141_1_gram2_left := by decide +kernel

private def box27141_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_1_gram2_run0 0 0 1 6 (76086979949846) true).map Grid.toRows)
private def box27141_1_gram2_right : Option (Grid 12) := box27141_1_gram2_rightRows.map Grid.ofRows
private theorem box27141_1_gram2_right_eq : splitChild? row27141Orientation.signs box27141_1_gram2_run0 0 0 1 6 (76086979949846) true = box27141_1_gram2_right := by decide +kernel

private def box27141_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_1_gram2_left.bind (run row27141Orientation.signs 2 0xa694a961))).map Grid.toRows)
private def box27141_1_gram3_run0 : Option (Grid 12) := box27141_1_gram3_run0Rows.map Grid.ofRows
private theorem box27141_1_gram3_run0_eq : (box27141_1_gram2_left.bind (run row27141Orientation.signs 2 0xa694a961)) = box27141_1_gram3_run0 := by decide +kernel

private theorem box27141_1_gram3_run : box27141_1_gram2_left.bind (run row27141Orientation.signs 2 0xa694a961) = box27141_1_gram3_run0 :=
  box27141_1_gram3_run0_eq

def box27141_1_gram3 : Tree 12 := .close 2 0xa694a961
private theorem box27141_1_gram3_checked : box27141_1_gram3.checkToFrom row27141Orientation.signs (fun _ => false) box27141_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box27141_1_gram3_run (by decide +kernel)

private def box27141_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_1_gram2_right.bind (run row27141Orientation.signs 10 0x106360a2a062a041a287a8648691a86182616031))).map Grid.toRows)
private def box27141_1_gram4_run0 : Option (Grid 12) := box27141_1_gram4_run0Rows.map Grid.ofRows
private theorem box27141_1_gram4_run0_eq : (box27141_1_gram2_right.bind (run row27141Orientation.signs 10 0x106360a2a062a041a287a8648691a86182616031)) = box27141_1_gram4_run0 := by decide +kernel

private theorem box27141_1_gram4_run : box27141_1_gram2_right.bind (run row27141Orientation.signs 10 0x106360a2a062a041a287a8648691a86182616031) = box27141_1_gram4_run0 :=
  box27141_1_gram4_run0_eq

def box27141_1_gram4 : Tree 12 := .close 10 0x106360a2a062a041a287a8648691a86182616031
private theorem box27141_1_gram4_checked : box27141_1_gram4.checkToFrom row27141Orientation.signs (fun _ => false) box27141_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box27141_1_gram4_run (by decide +kernel)

def box27141_1_gram2 : Tree 12 := .split 29 0x8653854184a6a8618653854184a66394a86193a66394a964865385415463a16364a984a693a66394a964a89164a993a4a194a96464a963a4a964 1 6 (76086979949846) box27141_1_gram3 box27141_1_gram4
private theorem box27141_1_gram2_checked : box27141_1_gram2.checkToFrom row27141Orientation.signs (fun _ => false) box27141_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box27141_1_gram2_run box27141_1_gram2_left_eq box27141_1_gram2_right_eq box27141_1_gram3_checked box27141_1_gram4_checked

private theorem box27141_1_gram5_run : box27141_1_gram1_right.bind (run row27141Orientation.signs 0 0x0) = box27141_1_gram1_right :=
  run_from_zero row27141Orientation.signs 0 box27141_1_gram1_right

private def box27141_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_1_gram1_right 0 0 1 6 (76086979949846) false).map Grid.toRows)
private def box27141_1_gram5_left : Option (Grid 12) := box27141_1_gram5_leftRows.map Grid.ofRows
private theorem box27141_1_gram5_left_eq : splitChild? row27141Orientation.signs box27141_1_gram1_right 0 0 1 6 (76086979949846) false = box27141_1_gram5_left := by decide +kernel

private def box27141_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_1_gram1_right 0 0 1 6 (76086979949846) true).map Grid.toRows)
private def box27141_1_gram5_right : Option (Grid 12) := box27141_1_gram5_rightRows.map Grid.ofRows
private theorem box27141_1_gram5_right_eq : splitChild? row27141Orientation.signs box27141_1_gram1_right 0 0 1 6 (76086979949846) true = box27141_1_gram5_right := by decide +kernel

private def box27141_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_1_gram5_left.bind (run row27141Orientation.signs 5 0xb1a4a164ba61b461b651))).map Grid.toRows)
private def box27141_1_gram6_run0 : Option (Grid 12) := box27141_1_gram6_run0Rows.map Grid.ofRows
private theorem box27141_1_gram6_run0_eq : (box27141_1_gram5_left.bind (run row27141Orientation.signs 5 0xb1a4a164ba61b461b651)) = box27141_1_gram6_run0 := by decide +kernel

private theorem box27141_1_gram6_run : box27141_1_gram5_left.bind (run row27141Orientation.signs 5 0xb1a4a164ba61b461b651) = box27141_1_gram6_run0 :=
  box27141_1_gram6_run0_eq

def box27141_1_gram6 : Tree 12 := .close 5 0xb1a4a164ba61b461b651
private theorem box27141_1_gram6_checked : box27141_1_gram6.checkToFrom row27141Orientation.signs (fun _ => false) box27141_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box27141_1_gram6_run (by decide +kernel)

private def box27141_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_1_gram5_right.bind (run row27141Orientation.signs 3 0x603163818691))).map Grid.toRows)
private def box27141_1_gram7_run0 : Option (Grid 12) := box27141_1_gram7_run0Rows.map Grid.ofRows
private theorem box27141_1_gram7_run0_eq : (box27141_1_gram5_right.bind (run row27141Orientation.signs 3 0x603163818691)) = box27141_1_gram7_run0 := by decide +kernel

private theorem box27141_1_gram7_run : box27141_1_gram5_right.bind (run row27141Orientation.signs 3 0x603163818691) = box27141_1_gram7_run0 :=
  box27141_1_gram7_run0_eq

private def box27141_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_1_gram7_run0 0 0 4 6 (-45516098142149) false).map Grid.toRows)
private def box27141_1_gram7_left : Option (Grid 12) := box27141_1_gram7_leftRows.map Grid.ofRows
private theorem box27141_1_gram7_left_eq : splitChild? row27141Orientation.signs box27141_1_gram7_run0 0 0 4 6 (-45516098142149) false = box27141_1_gram7_left := by decide +kernel

private def box27141_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_1_gram7_run0 0 0 4 6 (-45516098142149) true).map Grid.toRows)
private def box27141_1_gram7_right : Option (Grid 12) := box27141_1_gram7_rightRows.map Grid.ofRows
private theorem box27141_1_gram7_right_eq : splitChild? row27141Orientation.signs box27141_1_gram7_run0 0 0 4 6 (-45516098142149) true = box27141_1_gram7_right := by decide +kernel

private def box27141_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_1_gram7_left.bind (run row27141Orientation.signs 7 0xa694a691a961a196a194a964a164))).map Grid.toRows)
private def box27141_1_gram8_run0 : Option (Grid 12) := box27141_1_gram8_run0Rows.map Grid.ofRows
private theorem box27141_1_gram8_run0_eq : (box27141_1_gram7_left.bind (run row27141Orientation.signs 7 0xa694a691a961a196a194a964a164)) = box27141_1_gram8_run0 := by decide +kernel

private theorem box27141_1_gram8_run : box27141_1_gram7_left.bind (run row27141Orientation.signs 7 0xa694a691a961a196a194a964a164) = box27141_1_gram8_run0 :=
  box27141_1_gram8_run0_eq

def box27141_1_gram8 : Tree 12 := .close 7 0xa694a691a961a196a194a964a164
private theorem box27141_1_gram8_checked : box27141_1_gram8.checkToFrom row27141Orientation.signs (fun _ => false) box27141_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box27141_1_gram8_run (by decide +kernel)

private def box27141_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_1_gram7_right.bind (run row27141Orientation.signs 3 0x306163416041))).map Grid.toRows)
private def box27141_1_gram9_run0 : Option (Grid 12) := box27141_1_gram9_run0Rows.map Grid.ofRows
private theorem box27141_1_gram9_run0_eq : (box27141_1_gram7_right.bind (run row27141Orientation.signs 3 0x306163416041)) = box27141_1_gram9_run0 := by decide +kernel

private theorem box27141_1_gram9_run : box27141_1_gram7_right.bind (run row27141Orientation.signs 3 0x306163416041) = box27141_1_gram9_run0 :=
  box27141_1_gram9_run0_eq

def box27141_1_gram9 : Tree 12 := .close 3 0x306163416041
private theorem box27141_1_gram9_checked : box27141_1_gram9.checkToFrom row27141Orientation.signs (fun _ => false) box27141_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box27141_1_gram9_run (by decide +kernel)

def box27141_1_gram7 : Tree 12 := .split 3 0x603163818691 4 6 (-45516098142149) box27141_1_gram8 box27141_1_gram9
private theorem box27141_1_gram7_checked : box27141_1_gram7.checkToFrom row27141Orientation.signs (fun _ => false) box27141_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box27141_1_gram7_run box27141_1_gram7_left_eq box27141_1_gram7_right_eq box27141_1_gram8_checked box27141_1_gram9_checked

def box27141_1_gram5 : Tree 12 := .split 0 0x0 1 6 (76086979949846) box27141_1_gram6 box27141_1_gram7
private theorem box27141_1_gram5_checked : box27141_1_gram5.checkToFrom row27141Orientation.signs (fun _ => false) box27141_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box27141_1_gram5_run box27141_1_gram5_left_eq box27141_1_gram5_right_eq box27141_1_gram6_checked box27141_1_gram7_checked

def box27141_1_gram1 : Tree 12 := .split 6 0x869186b961b5b691b6516351 4 6 (-76351462054657) box27141_1_gram2 box27141_1_gram5
private theorem box27141_1_gram1_checked : box27141_1_gram1.checkToFrom row27141Orientation.signs (fun _ => false) box27141_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27141_1_gram1_run box27141_1_gram1_left_eq box27141_1_gram1_right_eq box27141_1_gram2_checked box27141_1_gram5_checked

private def box27141_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_1_gram0_right.bind (run row27141Orientation.signs 2 0x86b9b691))).map Grid.toRows)
private def box27141_1_gram10_run0 : Option (Grid 12) := box27141_1_gram10_run0Rows.map Grid.ofRows
private theorem box27141_1_gram10_run0_eq : (box27141_1_gram0_right.bind (run row27141Orientation.signs 2 0x86b9b691)) = box27141_1_gram10_run0 := by decide +kernel

private theorem box27141_1_gram10_run : box27141_1_gram0_right.bind (run row27141Orientation.signs 2 0x86b9b691) = box27141_1_gram10_run0 :=
  box27141_1_gram10_run0_eq

private def box27141_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_1_gram10_run0 0 0 4 6 (-76351462054657) false).map Grid.toRows)
private def box27141_1_gram10_left : Option (Grid 12) := box27141_1_gram10_leftRows.map Grid.ofRows
private theorem box27141_1_gram10_left_eq : splitChild? row27141Orientation.signs box27141_1_gram10_run0 0 0 4 6 (-76351462054657) false = box27141_1_gram10_left := by decide +kernel

private def box27141_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_1_gram10_run0 0 0 4 6 (-76351462054657) true).map Grid.toRows)
private def box27141_1_gram10_right : Option (Grid 12) := box27141_1_gram10_rightRows.map Grid.ofRows
private theorem box27141_1_gram10_right_eq : splitChild? row27141Orientation.signs box27141_1_gram10_run0 0 0 4 6 (-76351462054657) true = box27141_1_gram10_right := by decide +kernel

private def box27141_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_1_gram10_left.bind (run row27141Orientation.signs 2 0x63a46041))).map Grid.toRows)
private def box27141_1_gram11_run0 : Option (Grid 12) := box27141_1_gram11_run0Rows.map Grid.ofRows
private theorem box27141_1_gram11_run0_eq : (box27141_1_gram10_left.bind (run row27141Orientation.signs 2 0x63a46041)) = box27141_1_gram11_run0 := by decide +kernel

private theorem box27141_1_gram11_run : box27141_1_gram10_left.bind (run row27141Orientation.signs 2 0x63a46041) = box27141_1_gram11_run0 :=
  box27141_1_gram11_run0_eq

private def box27141_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_1_gram11_run0 0 0 1 6 (143656129792191) false).map Grid.toRows)
private def box27141_1_gram11_left : Option (Grid 12) := box27141_1_gram11_leftRows.map Grid.ofRows
private theorem box27141_1_gram11_left_eq : splitChild? row27141Orientation.signs box27141_1_gram11_run0 0 0 1 6 (143656129792191) false = box27141_1_gram11_left := by decide +kernel

private def box27141_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_1_gram11_run0 0 0 1 6 (143656129792191) true).map Grid.toRows)
private def box27141_1_gram11_right : Option (Grid 12) := box27141_1_gram11_rightRows.map Grid.ofRows
private theorem box27141_1_gram11_right_eq : splitChild? row27141Orientation.signs box27141_1_gram11_run0 0 0 1 6 (143656129792191) true = box27141_1_gram11_right := by decide +kernel

private def box27141_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_1_gram11_left.bind (run row27141Orientation.signs 1 0x8631))).map Grid.toRows)
private def box27141_1_gram12_run0 : Option (Grid 12) := box27141_1_gram12_run0Rows.map Grid.ofRows
private theorem box27141_1_gram12_run0_eq : (box27141_1_gram11_left.bind (run row27141Orientation.signs 1 0x8631)) = box27141_1_gram12_run0 := by decide +kernel

private theorem box27141_1_gram12_run : box27141_1_gram11_left.bind (run row27141Orientation.signs 1 0x8631) = box27141_1_gram12_run0 :=
  box27141_1_gram12_run0_eq

private def box27141_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_1_gram12_run0 0 0 4 6 (-105867520817597) false).map Grid.toRows)
private def box27141_1_gram12_left : Option (Grid 12) := box27141_1_gram12_leftRows.map Grid.ofRows
private theorem box27141_1_gram12_left_eq : splitChild? row27141Orientation.signs box27141_1_gram12_run0 0 0 4 6 (-105867520817597) false = box27141_1_gram12_left := by decide +kernel

private def box27141_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_1_gram12_run0 0 0 4 6 (-105867520817597) true).map Grid.toRows)
private def box27141_1_gram12_right : Option (Grid 12) := box27141_1_gram12_rightRows.map Grid.ofRows
private theorem box27141_1_gram12_right_eq : splitChild? row27141Orientation.signs box27141_1_gram12_run0 0 0 4 6 (-105867520817597) true = box27141_1_gram12_right := by decide +kernel

private def box27141_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_1_gram12_left.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_1_gram13_run0 : Option (Grid 12) := box27141_1_gram13_run0Rows.map Grid.ofRows
private theorem box27141_1_gram13_run0_eq : (box27141_1_gram12_left.bind (run row27141Orientation.signs 1 0x6041)) = box27141_1_gram13_run0 := by decide +kernel

private theorem box27141_1_gram13_run : box27141_1_gram12_left.bind (run row27141Orientation.signs 1 0x6041) = box27141_1_gram13_run0 :=
  box27141_1_gram13_run0_eq

def box27141_1_gram13 : Tree 12 := .close 1 0x6041
private theorem box27141_1_gram13_checked : box27141_1_gram13.checkToFrom row27141Orientation.signs (fun _ => false) box27141_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box27141_1_gram13_run (by decide +kernel)

private def box27141_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_1_gram12_right.bind (run row27141Orientation.signs 13 0xa06360a2a062a287a653a891826186946394849393a4a964a164))).map Grid.toRows)
private def box27141_1_gram14_run0 : Option (Grid 12) := box27141_1_gram14_run0Rows.map Grid.ofRows
private theorem box27141_1_gram14_run0_eq : (box27141_1_gram12_right.bind (run row27141Orientation.signs 13 0xa06360a2a062a287a653a891826186946394849393a4a964a164)) = box27141_1_gram14_run0 := by decide +kernel

private theorem box27141_1_gram14_run : box27141_1_gram12_right.bind (run row27141Orientation.signs 13 0xa06360a2a062a287a653a891826186946394849393a4a964a164) = box27141_1_gram14_run0 :=
  box27141_1_gram14_run0_eq

def box27141_1_gram14 : Tree 12 := .close 13 0xa06360a2a062a287a653a891826186946394849393a4a964a164
private theorem box27141_1_gram14_checked : box27141_1_gram14.checkToFrom row27141Orientation.signs (fun _ => false) box27141_1_gram12_right = true :=
  Tree.checkToFrom_close_eq box27141_1_gram14_run (by decide +kernel)

def box27141_1_gram12 : Tree 12 := .split 1 0x8631 4 6 (-105867520817597) box27141_1_gram13 box27141_1_gram14
private theorem box27141_1_gram12_checked : box27141_1_gram12.checkToFrom row27141Orientation.signs (fun _ => false) box27141_1_gram11_left = true :=
  Tree.checkToFrom_split_eq box27141_1_gram12_run box27141_1_gram12_left_eq box27141_1_gram12_right_eq box27141_1_gram13_checked box27141_1_gram14_checked

private def box27141_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_1_gram11_right.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_1_gram15_run0 : Option (Grid 12) := box27141_1_gram15_run0Rows.map Grid.ofRows
private theorem box27141_1_gram15_run0_eq : (box27141_1_gram11_right.bind (run row27141Orientation.signs 1 0x6041)) = box27141_1_gram15_run0 := by decide +kernel

private theorem box27141_1_gram15_run : box27141_1_gram11_right.bind (run row27141Orientation.signs 1 0x6041) = box27141_1_gram15_run0 :=
  box27141_1_gram15_run0_eq

def box27141_1_gram15 : Tree 12 := .close 1 0x6041
private theorem box27141_1_gram15_checked : box27141_1_gram15.checkToFrom row27141Orientation.signs (fun _ => false) box27141_1_gram11_right = true :=
  Tree.checkToFrom_close_eq box27141_1_gram15_run (by decide +kernel)

def box27141_1_gram11 : Tree 12 := .split 2 0x63a46041 1 6 (143656129792191) box27141_1_gram12 box27141_1_gram15
private theorem box27141_1_gram11_checked : box27141_1_gram11.checkToFrom row27141Orientation.signs (fun _ => false) box27141_1_gram10_left = true :=
  Tree.checkToFrom_split_eq box27141_1_gram11_run box27141_1_gram11_left_eq box27141_1_gram11_right_eq box27141_1_gram12_checked box27141_1_gram15_checked

private theorem box27141_1_gram16_run : box27141_1_gram10_right.bind (run row27141Orientation.signs 0 0x0) = box27141_1_gram10_right :=
  run_from_zero row27141Orientation.signs 0 box27141_1_gram10_right

private def box27141_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_1_gram10_right 0 0 1 6 (158265958901298) false).map Grid.toRows)
private def box27141_1_gram16_left : Option (Grid 12) := box27141_1_gram16_leftRows.map Grid.ofRows
private theorem box27141_1_gram16_left_eq : splitChild? row27141Orientation.signs box27141_1_gram10_right 0 0 1 6 (158265958901298) false = box27141_1_gram16_left := by decide +kernel

private def box27141_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_1_gram10_right 0 0 1 6 (158265958901298) true).map Grid.toRows)
private def box27141_1_gram16_right : Option (Grid 12) := box27141_1_gram16_rightRows.map Grid.ofRows
private theorem box27141_1_gram16_right_eq : splitChild? row27141Orientation.signs box27141_1_gram10_right 0 0 1 6 (158265958901298) true = box27141_1_gram16_right := by decide +kernel

private theorem box27141_1_gram17_run : box27141_1_gram16_left.bind (run row27141Orientation.signs 0 0x0) = box27141_1_gram16_left :=
  run_from_zero row27141Orientation.signs 0 box27141_1_gram16_left

private def box27141_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_1_gram16_left 0 0 4 6 (-45516098142149) false).map Grid.toRows)
private def box27141_1_gram17_left : Option (Grid 12) := box27141_1_gram17_leftRows.map Grid.ofRows
private theorem box27141_1_gram17_left_eq : splitChild? row27141Orientation.signs box27141_1_gram16_left 0 0 4 6 (-45516098142149) false = box27141_1_gram17_left := by decide +kernel

private def box27141_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_1_gram16_left 0 0 4 6 (-45516098142149) true).map Grid.toRows)
private def box27141_1_gram17_right : Option (Grid 12) := box27141_1_gram17_rightRows.map Grid.ofRows
private theorem box27141_1_gram17_right_eq : splitChild? row27141Orientation.signs box27141_1_gram16_left 0 0 4 6 (-45516098142149) true = box27141_1_gram17_right := by decide +kernel

private def box27141_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_1_gram17_left.bind (run row27141Orientation.signs 4 0x6394a89193a4a964))).map Grid.toRows)
private def box27141_1_gram18_run0 : Option (Grid 12) := box27141_1_gram18_run0Rows.map Grid.ofRows
private theorem box27141_1_gram18_run0_eq : (box27141_1_gram17_left.bind (run row27141Orientation.signs 4 0x6394a89193a4a964)) = box27141_1_gram18_run0 := by decide +kernel

private theorem box27141_1_gram18_run : box27141_1_gram17_left.bind (run row27141Orientation.signs 4 0x6394a89193a4a964) = box27141_1_gram18_run0 :=
  box27141_1_gram18_run0_eq

private def box27141_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_1_gram18_run0 0 0 1 6 (135135560875757) false).map Grid.toRows)
private def box27141_1_gram18_left : Option (Grid 12) := box27141_1_gram18_leftRows.map Grid.ofRows
private theorem box27141_1_gram18_left_eq : splitChild? row27141Orientation.signs box27141_1_gram18_run0 0 0 1 6 (135135560875757) false = box27141_1_gram18_left := by decide +kernel

private def box27141_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_1_gram18_run0 0 0 1 6 (135135560875757) true).map Grid.toRows)
private def box27141_1_gram18_right : Option (Grid 12) := box27141_1_gram18_rightRows.map Grid.ofRows
private theorem box27141_1_gram18_right_eq : splitChild? row27141Orientation.signs box27141_1_gram18_run0 0 0 1 6 (135135560875757) true = box27141_1_gram18_right := by decide +kernel

private def box27141_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_1_gram18_left.bind (run row27141Orientation.signs 1 0x84a6))).map Grid.toRows)
private def box27141_1_gram19_run0 : Option (Grid 12) := box27141_1_gram19_run0Rows.map Grid.ofRows
private theorem box27141_1_gram19_run0_eq : (box27141_1_gram18_left.bind (run row27141Orientation.signs 1 0x84a6)) = box27141_1_gram19_run0 := by decide +kernel

private theorem box27141_1_gram19_run : box27141_1_gram18_left.bind (run row27141Orientation.signs 1 0x84a6) = box27141_1_gram19_run0 :=
  box27141_1_gram19_run0_eq

private def box27141_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_1_gram19_run0 0 0 4 6 (-60933780098403) false).map Grid.toRows)
private def box27141_1_gram19_left : Option (Grid 12) := box27141_1_gram19_leftRows.map Grid.ofRows
private theorem box27141_1_gram19_left_eq : splitChild? row27141Orientation.signs box27141_1_gram19_run0 0 0 4 6 (-60933780098403) false = box27141_1_gram19_left := by decide +kernel

private def box27141_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_1_gram19_run0 0 0 4 6 (-60933780098403) true).map Grid.toRows)
private def box27141_1_gram19_right : Option (Grid 12) := box27141_1_gram19_rightRows.map Grid.ofRows
private theorem box27141_1_gram19_right_eq : splitChild? row27141Orientation.signs box27141_1_gram19_run0 0 0 4 6 (-60933780098403) true = box27141_1_gram19_right := by decide +kernel

private def box27141_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_1_gram19_left.bind (run row27141Orientation.signs 12 0xa062a287a8918261863163408694603184a963a46394a964))).map Grid.toRows)
private def box27141_1_gram20_run0 : Option (Grid 12) := box27141_1_gram20_run0Rows.map Grid.ofRows
private theorem box27141_1_gram20_run0_eq : (box27141_1_gram19_left.bind (run row27141Orientation.signs 12 0xa062a287a8918261863163408694603184a963a46394a964)) = box27141_1_gram20_run0 := by decide +kernel

private theorem box27141_1_gram20_run : box27141_1_gram19_left.bind (run row27141Orientation.signs 12 0xa062a287a8918261863163408694603184a963a46394a964) = box27141_1_gram20_run0 :=
  box27141_1_gram20_run0_eq

def box27141_1_gram20 : Tree 12 := .close 12 0xa062a287a8918261863163408694603184a963a46394a964
private theorem box27141_1_gram20_checked : box27141_1_gram20.checkToFrom row27141Orientation.signs (fun _ => false) box27141_1_gram19_left = true :=
  Tree.checkToFrom_close_eq box27141_1_gram20_run (by decide +kernel)

private def box27141_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_1_gram19_right.bind (run row27141Orientation.signs 16 0x409660949084906480648463604363418631631090a486946394a964a0646041))).map Grid.toRows)
private def box27141_1_gram21_run0 : Option (Grid 12) := box27141_1_gram21_run0Rows.map Grid.ofRows
private theorem box27141_1_gram21_run0_eq : (box27141_1_gram19_right.bind (run row27141Orientation.signs 16 0x409660949084906480648463604363418631631090a486946394a964a0646041)) = box27141_1_gram21_run0 := by decide +kernel

private theorem box27141_1_gram21_run : box27141_1_gram19_right.bind (run row27141Orientation.signs 16 0x409660949084906480648463604363418631631090a486946394a964a0646041) = box27141_1_gram21_run0 :=
  box27141_1_gram21_run0_eq

def box27141_1_gram21 : Tree 12 := .close 16 0x409660949084906480648463604363418631631090a486946394a964a0646041
private theorem box27141_1_gram21_checked : box27141_1_gram21.checkToFrom row27141Orientation.signs (fun _ => false) box27141_1_gram19_right = true :=
  Tree.checkToFrom_close_eq box27141_1_gram21_run (by decide +kernel)

def box27141_1_gram19 : Tree 12 := .split 1 0x84a6 4 6 (-60933780098403) box27141_1_gram20 box27141_1_gram21
private theorem box27141_1_gram19_checked : box27141_1_gram19.checkToFrom row27141Orientation.signs (fun _ => false) box27141_1_gram18_left = true :=
  Tree.checkToFrom_split_eq box27141_1_gram19_run box27141_1_gram19_left_eq box27141_1_gram19_right_eq box27141_1_gram20_checked box27141_1_gram21_checked

private def box27141_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_1_gram18_right.bind (run row27141Orientation.signs 32 0x21862165869452a3846363a28672325082a7a2878694a26376a2826152613250213084a68694867252613250213082a784a68694a263a89152613250213084a68694849398b1a891504132506310b165a164b6915461526150616041))).map Grid.toRows)
private def box27141_1_gram22_run0 : Option (Grid 12) := box27141_1_gram22_run0Rows.map Grid.ofRows
private theorem box27141_1_gram22_run0_eq : (box27141_1_gram18_right.bind (run row27141Orientation.signs 32 0x21862165869452a3846363a28672325082a7a2878694a26376a2826152613250213084a68694867252613250213082a784a68694a263a89152613250213084a68694849398b1a891504132506310b165a164b6915461526150616041)) = box27141_1_gram22_run0 := by decide +kernel

private def box27141_1_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_1_gram22_run0.bind (run row27141Orientation.signs 14 0x21862165869452a3846363a28672325082a7a2878694a26376a28261))).map Grid.toRows)
private def box27141_1_gram22_run32 : Option (Grid 12) := box27141_1_gram22_run32Rows.map Grid.ofRows
private theorem box27141_1_gram22_run32_eq : (box27141_1_gram22_run0.bind (run row27141Orientation.signs 14 0x21862165869452a3846363a28672325082a7a2878694a26376a28261)) = box27141_1_gram22_run32 := by decide +kernel

private theorem box27141_1_gram22_run : box27141_1_gram18_right.bind (run row27141Orientation.signs 46 0x21862165869452a3846363a28672325082a7a2878694a26376a2826152613250213084a68694867252613250213082a784a68694a263a89152613250213084a68694849398b1a891504132506310b165a164b6915461526150616041) = box27141_1_gram22_run32 :=
  run_from_eq row27141Orientation.signs 32 14 0x21862165869452a3846363a28672325082a7a2878694a26376a2826152613250213084a68694867252613250213082a784a68694a263a89152613250213084a68694849398b1a891504132506310b165a164b6915461526150616041 box27141_1_gram22_run0_eq (box27141_1_gram22_run32_eq)

def box27141_1_gram22 : Tree 12 := .close 46 0x21862165869452a3846363a28672325082a7a2878694a26376a2826152613250213084a68694867252613250213082a784a68694a263a89152613250213084a68694849398b1a891504132506310b165a164b6915461526150616041
private theorem box27141_1_gram22_checked : box27141_1_gram22.checkToFrom row27141Orientation.signs (fun _ => false) box27141_1_gram18_right = true :=
  Tree.checkToFrom_close_eq box27141_1_gram22_run (by decide +kernel)

def box27141_1_gram18 : Tree 12 := .split 4 0x6394a89193a4a964 1 6 (135135560875757) box27141_1_gram19 box27141_1_gram22
private theorem box27141_1_gram18_checked : box27141_1_gram18.checkToFrom row27141Orientation.signs (fun _ => false) box27141_1_gram17_left = true :=
  Tree.checkToFrom_split_eq box27141_1_gram18_run box27141_1_gram18_left_eq box27141_1_gram18_right_eq box27141_1_gram19_checked box27141_1_gram22_checked

private theorem box27141_1_gram23_run : box27141_1_gram17_right.bind (run row27141Orientation.signs 0 0x0) = box27141_1_gram17_right :=
  run_from_zero row27141Orientation.signs 0 box27141_1_gram17_right

private def box27141_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_1_gram17_right 0 0 1 6 (135135560875757) false).map Grid.toRows)
private def box27141_1_gram23_left : Option (Grid 12) := box27141_1_gram23_leftRows.map Grid.ofRows
private theorem box27141_1_gram23_left_eq : splitChild? row27141Orientation.signs box27141_1_gram17_right 0 0 1 6 (135135560875757) false = box27141_1_gram23_left := by decide +kernel

private def box27141_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_1_gram17_right 0 0 1 6 (135135560875757) true).map Grid.toRows)
private def box27141_1_gram23_right : Option (Grid 12) := box27141_1_gram23_rightRows.map Grid.ofRows
private theorem box27141_1_gram23_right_eq : splitChild? row27141Orientation.signs box27141_1_gram17_right 0 0 1 6 (135135560875757) true = box27141_1_gram23_right := by decide +kernel

private def box27141_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_1_gram23_left.bind (run row27141Orientation.signs 17 0x4086806486b1b6818641b16584638631b640b4108410b06580615061634160416310))).map Grid.toRows)
private def box27141_1_gram24_run0 : Option (Grid 12) := box27141_1_gram24_run0Rows.map Grid.ofRows
private theorem box27141_1_gram24_run0_eq : (box27141_1_gram23_left.bind (run row27141Orientation.signs 17 0x4086806486b1b6818641b16584638631b640b4108410b06580615061634160416310)) = box27141_1_gram24_run0 := by decide +kernel

private theorem box27141_1_gram24_run : box27141_1_gram23_left.bind (run row27141Orientation.signs 17 0x4086806486b1b6818641b16584638631b640b4108410b06580615061634160416310) = box27141_1_gram24_run0 :=
  box27141_1_gram24_run0_eq

def box27141_1_gram24 : Tree 12 := .close 17 0x4086806486b1b6818641b16584638631b640b4108410b06580615061634160416310
private theorem box27141_1_gram24_checked : box27141_1_gram24.checkToFrom row27141Orientation.signs (fun _ => false) box27141_1_gram23_left = true :=
  Tree.checkToFrom_close_eq box27141_1_gram24_run (by decide +kernel)

private def box27141_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_1_gram23_right.bind (run row27141Orientation.signs 17 0x32505261213032505261213032505261213098b132506310b165b691526150616041))).map Grid.toRows)
private def box27141_1_gram25_run0 : Option (Grid 12) := box27141_1_gram25_run0Rows.map Grid.ofRows
private theorem box27141_1_gram25_run0_eq : (box27141_1_gram23_right.bind (run row27141Orientation.signs 17 0x32505261213032505261213032505261213098b132506310b165b691526150616041)) = box27141_1_gram25_run0 := by decide +kernel

private theorem box27141_1_gram25_run : box27141_1_gram23_right.bind (run row27141Orientation.signs 17 0x32505261213032505261213032505261213098b132506310b165b691526150616041) = box27141_1_gram25_run0 :=
  box27141_1_gram25_run0_eq

private def box27141_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_1_gram25_run0 0 0 4 6 (-30098416185895) false).map Grid.toRows)
private def box27141_1_gram25_left : Option (Grid 12) := box27141_1_gram25_leftRows.map Grid.ofRows
private theorem box27141_1_gram25_left_eq : splitChild? row27141Orientation.signs box27141_1_gram25_run0 0 0 4 6 (-30098416185895) false = box27141_1_gram25_left := by decide +kernel

private def box27141_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_1_gram25_run0 0 0 4 6 (-30098416185895) true).map Grid.toRows)
private def box27141_1_gram25_right : Option (Grid 12) := box27141_1_gram25_rightRows.map Grid.ofRows
private theorem box27141_1_gram25_right_eq : splitChild? row27141Orientation.signs box27141_1_gram25_run0 0 0 4 6 (-30098416185895) true = box27141_1_gram25_right := by decide +kernel

private def box27141_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_1_gram25_left.bind (run row27141Orientation.signs 32 0xa287216552a382618640843021303210a287216586946084806452a38672826132508430a2878694806452a376a2867282618430a2878694806476a286728261843082a7a28786948064a25376a28672826152618430213082a7a287869480648463a25376a286728261325082a7a28786948463a25376a28672826152618430213082a7a28786948064a25376a2867282b1b291928182613250843082a7b296a2538672928152618061213082a78694a2538672325082a784a68694639484a376a2a8915041631093a4a964a164a2535461526160412130))).map Grid.toRows)
private def box27141_1_gram26_run0 : Option (Grid 12) := box27141_1_gram26_run0Rows.map Grid.ofRows
private theorem box27141_1_gram26_run0_eq : (box27141_1_gram25_left.bind (run row27141Orientation.signs 32 0xa287216552a382618640843021303210a287216586946084806452a38672826132508430a2878694806452a376a2867282618430a2878694806476a286728261843082a7a28786948064a25376a28672826152618430213082a7a287869480648463a25376a286728261325082a7a28786948463a25376a28672826152618430213082a7a28786948064a25376a2867282b1b291928182613250843082a7b296a2538672928152618061213082a78694a2538672325082a784a68694639484a376a2a8915041631093a4a964a164a2535461526160412130)) = box27141_1_gram26_run0 := by decide +kernel

private def box27141_1_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_1_gram26_run0.bind (run row27141Orientation.signs 32 0xa287216552a382618640843021303210a287216586946084806452a38672826132508430a2878694806452a376a2867282618430a2878694806476a286728261843082a7a28786948064a25376a28672826152618430213082a7a287869480648463a25376a286728261325082a7a28786948463a25376a28672826152618430213082a7a28786948064a25376a2867282b1b29192818261))).map Grid.toRows)
private def box27141_1_gram26_run32 : Option (Grid 12) := box27141_1_gram26_run32Rows.map Grid.ofRows
private theorem box27141_1_gram26_run32_eq : (box27141_1_gram26_run0.bind (run row27141Orientation.signs 32 0xa287216552a382618640843021303210a287216586946084806452a38672826132508430a2878694806452a376a2867282618430a2878694806476a286728261843082a7a28786948064a25376a28672826152618430213082a7a287869480648463a25376a286728261325082a7a28786948463a25376a28672826152618430213082a7a28786948064a25376a2867282b1b29192818261)) = box27141_1_gram26_run32 := by decide +kernel

private def box27141_1_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_1_gram26_run32.bind (run row27141Orientation.signs 32 0xa287216552a382618640843021303210a287216586946084806452a38672826132508430a2878694806452a376a2867282618430a2878694806476a286728261843082a7a28786948064a25376a286728261526184302130))).map Grid.toRows)
private def box27141_1_gram26_run64 : Option (Grid 12) := box27141_1_gram26_run64Rows.map Grid.ofRows
private theorem box27141_1_gram26_run64_eq : (box27141_1_gram26_run32.bind (run row27141Orientation.signs 32 0xa287216552a382618640843021303210a287216586946084806452a38672826132508430a2878694806452a376a2867282618430a2878694806476a286728261843082a7a28786948064a25376a286728261526184302130)) = box27141_1_gram26_run64 := by decide +kernel

private def box27141_1_gram26_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_1_gram26_run64.bind (run row27141Orientation.signs 12 0xa287216552a382618640843021303210a287216586946084))).map Grid.toRows)
private def box27141_1_gram26_run96 : Option (Grid 12) := box27141_1_gram26_run96Rows.map Grid.ofRows
private theorem box27141_1_gram26_run96_eq : (box27141_1_gram26_run64.bind (run row27141Orientation.signs 12 0xa287216552a382618640843021303210a287216586946084)) = box27141_1_gram26_run96 := by decide +kernel

private theorem box27141_1_gram26_run : box27141_1_gram25_left.bind (run row27141Orientation.signs 108 0xa287216552a382618640843021303210a287216586946084806452a38672826132508430a2878694806452a376a2867282618430a2878694806476a286728261843082a7a28786948064a25376a28672826152618430213082a7a287869480648463a25376a286728261325082a7a28786948463a25376a28672826152618430213082a7a28786948064a25376a2867282b1b291928182613250843082a7b296a2538672928152618061213082a78694a2538672325082a784a68694639484a376a2a8915041631093a4a964a164a2535461526160412130) = box27141_1_gram26_run96 :=
  run_from_eq row27141Orientation.signs 32 76 0xa287216552a382618640843021303210a287216586946084806452a38672826132508430a2878694806452a376a2867282618430a2878694806476a286728261843082a7a28786948064a25376a28672826152618430213082a7a287869480648463a25376a286728261325082a7a28786948463a25376a28672826152618430213082a7a28786948064a25376a2867282b1b291928182613250843082a7b296a2538672928152618061213082a78694a2538672325082a784a68694639484a376a2a8915041631093a4a964a164a2535461526160412130 box27141_1_gram26_run0_eq (run_from_eq row27141Orientation.signs 32 44 0xa287216552a382618640843021303210a287216586946084806452a38672826132508430a2878694806452a376a2867282618430a2878694806476a286728261843082a7a28786948064a25376a28672826152618430213082a7a287869480648463a25376a286728261325082a7a28786948463a25376a28672826152618430213082a7a28786948064a25376a2867282b1b29192818261 box27141_1_gram26_run32_eq (run_from_eq row27141Orientation.signs 32 12 0xa287216552a382618640843021303210a287216586946084806452a38672826132508430a2878694806452a376a2867282618430a2878694806476a286728261843082a7a28786948064a25376a286728261526184302130 box27141_1_gram26_run64_eq (box27141_1_gram26_run96_eq)))

private def box27141_1_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_1_gram26_run96 0 0 1 6 (146700759888527) false).map Grid.toRows)
private def box27141_1_gram26_left : Option (Grid 12) := box27141_1_gram26_leftRows.map Grid.ofRows
private theorem box27141_1_gram26_left_eq : splitChild? row27141Orientation.signs box27141_1_gram26_run96 0 0 1 6 (146700759888527) false = box27141_1_gram26_left := by decide +kernel

private def box27141_1_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_1_gram26_run96 0 0 1 6 (146700759888527) true).map Grid.toRows)
private def box27141_1_gram26_right : Option (Grid 12) := box27141_1_gram26_rightRows.map Grid.ofRows
private theorem box27141_1_gram26_right_eq : splitChild? row27141Orientation.signs box27141_1_gram26_run96 0 0 1 6 (146700759888527) true = box27141_1_gram26_right := by decide +kernel

private def box27141_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_1_gram26_left.bind (run row27141Orientation.signs 4 0x53a2526121303210))).map Grid.toRows)
private def box27141_1_gram27_run0 : Option (Grid 12) := box27141_1_gram27_run0Rows.map Grid.ofRows
private theorem box27141_1_gram27_run0_eq : (box27141_1_gram26_left.bind (run row27141Orientation.signs 4 0x53a2526121303210)) = box27141_1_gram27_run0 := by decide +kernel

private theorem box27141_1_gram27_run : box27141_1_gram26_left.bind (run row27141Orientation.signs 4 0x53a2526121303210) = box27141_1_gram27_run0 :=
  box27141_1_gram27_run0_eq

def box27141_1_gram27 : Tree 12 := .close 4 0x53a2526121303210
private theorem box27141_1_gram27_checked : box27141_1_gram27.checkToFrom row27141Orientation.signs (fun _ => false) box27141_1_gram26_left = true :=
  Tree.checkToFrom_close_eq box27141_1_gram27_run (by decide +kernel)

private def box27141_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_1_gram26_right.bind (run row27141Orientation.signs 4 0x53a2526121303210))).map Grid.toRows)
private def box27141_1_gram28_run0 : Option (Grid 12) := box27141_1_gram28_run0Rows.map Grid.ofRows
private theorem box27141_1_gram28_run0_eq : (box27141_1_gram26_right.bind (run row27141Orientation.signs 4 0x53a2526121303210)) = box27141_1_gram28_run0 := by decide +kernel

private theorem box27141_1_gram28_run : box27141_1_gram26_right.bind (run row27141Orientation.signs 4 0x53a2526121303210) = box27141_1_gram28_run0 :=
  box27141_1_gram28_run0_eq

def box27141_1_gram28 : Tree 12 := .close 4 0x53a2526121303210
private theorem box27141_1_gram28_checked : box27141_1_gram28.checkToFrom row27141Orientation.signs (fun _ => false) box27141_1_gram26_right = true :=
  Tree.checkToFrom_close_eq box27141_1_gram28_run (by decide +kernel)

def box27141_1_gram26 : Tree 12 := .split 108 0xa287216552a382618640843021303210a287216586946084806452a38672826132508430a2878694806452a376a2867282618430a2878694806476a286728261843082a7a28786948064a25376a28672826152618430213082a7a287869480648463a25376a286728261325082a7a28786948463a25376a28672826152618430213082a7a28786948064a25376a2867282b1b291928182613250843082a7b296a2538672928152618061213082a78694a2538672325082a784a68694639484a376a2a8915041631093a4a964a164a2535461526160412130 1 6 (146700759888527) box27141_1_gram27 box27141_1_gram28
private theorem box27141_1_gram26_checked : box27141_1_gram26.checkToFrom row27141Orientation.signs (fun _ => false) box27141_1_gram25_left = true :=
  Tree.checkToFrom_split_eq box27141_1_gram26_run box27141_1_gram26_left_eq box27141_1_gram26_right_eq box27141_1_gram27_checked box27141_1_gram28_checked

private def box27141_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_1_gram25_right.bind (run row27141Orientation.signs 29 0xa2878296a8648463a25398b186b1b68192815261864153418640213082a7b16586949184a864b6548463a2535461863132505463506163416041))).map Grid.toRows)
private def box27141_1_gram29_run0 : Option (Grid 12) := box27141_1_gram29_run0Rows.map Grid.ofRows
private theorem box27141_1_gram29_run0_eq : (box27141_1_gram25_right.bind (run row27141Orientation.signs 29 0xa2878296a8648463a25398b186b1b68192815261864153418640213082a7b16586949184a864b6548463a2535461863132505463506163416041)) = box27141_1_gram29_run0 := by decide +kernel

private theorem box27141_1_gram29_run : box27141_1_gram25_right.bind (run row27141Orientation.signs 29 0xa2878296a8648463a25398b186b1b68192815261864153418640213082a7b16586949184a864b6548463a2535461863132505463506163416041) = box27141_1_gram29_run0 :=
  box27141_1_gram29_run0_eq

def box27141_1_gram29 : Tree 12 := .close 29 0xa2878296a8648463a25398b186b1b68192815261864153418640213082a7b16586949184a864b6548463a2535461863132505463506163416041
private theorem box27141_1_gram29_checked : box27141_1_gram29.checkToFrom row27141Orientation.signs (fun _ => false) box27141_1_gram25_right = true :=
  Tree.checkToFrom_close_eq box27141_1_gram29_run (by decide +kernel)

def box27141_1_gram25 : Tree 12 := .split 17 0x32505261213032505261213032505261213098b132506310b165b691526150616041 4 6 (-30098416185895) box27141_1_gram26 box27141_1_gram29
private theorem box27141_1_gram25_checked : box27141_1_gram25.checkToFrom row27141Orientation.signs (fun _ => false) box27141_1_gram23_right = true :=
  Tree.checkToFrom_split_eq box27141_1_gram25_run box27141_1_gram25_left_eq box27141_1_gram25_right_eq box27141_1_gram26_checked box27141_1_gram29_checked

def box27141_1_gram23 : Tree 12 := .split 0 0x0 1 6 (135135560875757) box27141_1_gram24 box27141_1_gram25
private theorem box27141_1_gram23_checked : box27141_1_gram23.checkToFrom row27141Orientation.signs (fun _ => false) box27141_1_gram17_right = true :=
  Tree.checkToFrom_split_eq box27141_1_gram23_run box27141_1_gram23_left_eq box27141_1_gram23_right_eq box27141_1_gram24_checked box27141_1_gram25_checked

def box27141_1_gram17 : Tree 12 := .split 0 0x0 4 6 (-45516098142149) box27141_1_gram18 box27141_1_gram23
private theorem box27141_1_gram17_checked : box27141_1_gram17.checkToFrom row27141Orientation.signs (fun _ => false) box27141_1_gram16_left = true :=
  Tree.checkToFrom_split_eq box27141_1_gram17_run box27141_1_gram17_left_eq box27141_1_gram17_right_eq box27141_1_gram18_checked box27141_1_gram23_checked

private def box27141_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_1_gram16_right.bind (run row27141Orientation.signs 3 0x7062b6916041))).map Grid.toRows)
private def box27141_1_gram30_run0 : Option (Grid 12) := box27141_1_gram30_run0Rows.map Grid.ofRows
private theorem box27141_1_gram30_run0_eq : (box27141_1_gram16_right.bind (run row27141Orientation.signs 3 0x7062b6916041)) = box27141_1_gram30_run0 := by decide +kernel

private theorem box27141_1_gram30_run : box27141_1_gram16_right.bind (run row27141Orientation.signs 3 0x7062b6916041) = box27141_1_gram30_run0 :=
  box27141_1_gram30_run0_eq

private def box27141_1_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_1_gram30_run0 0 0 4 6 (-45516098142149) false).map Grid.toRows)
private def box27141_1_gram30_left : Option (Grid 12) := box27141_1_gram30_leftRows.map Grid.ofRows
private theorem box27141_1_gram30_left_eq : splitChild? row27141Orientation.signs box27141_1_gram30_run0 0 0 4 6 (-45516098142149) false = box27141_1_gram30_left := by decide +kernel

private def box27141_1_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_1_gram30_run0 0 0 4 6 (-45516098142149) true).map Grid.toRows)
private def box27141_1_gram30_right : Option (Grid 12) := box27141_1_gram30_rightRows.map Grid.ofRows
private theorem box27141_1_gram30_right_eq : splitChild? row27141Orientation.signs box27141_1_gram30_run0 0 0 4 6 (-45516098142149) true = box27141_1_gram30_right := by decide +kernel

private def box27141_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_1_gram30_left.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_1_gram31_run0 : Option (Grid 12) := box27141_1_gram31_run0Rows.map Grid.ofRows
private theorem box27141_1_gram31_run0_eq : (box27141_1_gram30_left.bind (run row27141Orientation.signs 1 0x6041)) = box27141_1_gram31_run0 := by decide +kernel

private theorem box27141_1_gram31_run : box27141_1_gram30_left.bind (run row27141Orientation.signs 1 0x6041) = box27141_1_gram31_run0 :=
  box27141_1_gram31_run0_eq

def box27141_1_gram31 : Tree 12 := .close 1 0x6041
private theorem box27141_1_gram31_checked : box27141_1_gram31.checkToFrom row27141Orientation.signs (fun _ => false) box27141_1_gram30_left = true :=
  Tree.checkToFrom_close_eq box27141_1_gram31_run (by decide +kernel)

private def box27141_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_1_gram30_right.bind (run row27141Orientation.signs 2 0xa964a164))).map Grid.toRows)
private def box27141_1_gram32_run0 : Option (Grid 12) := box27141_1_gram32_run0Rows.map Grid.ofRows
private theorem box27141_1_gram32_run0_eq : (box27141_1_gram30_right.bind (run row27141Orientation.signs 2 0xa964a164)) = box27141_1_gram32_run0 := by decide +kernel

private theorem box27141_1_gram32_run : box27141_1_gram30_right.bind (run row27141Orientation.signs 2 0xa964a164) = box27141_1_gram32_run0 :=
  box27141_1_gram32_run0_eq

private def box27141_1_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_1_gram32_run0 0 0 1 6 (181396356926838) false).map Grid.toRows)
private def box27141_1_gram32_left : Option (Grid 12) := box27141_1_gram32_leftRows.map Grid.ofRows
private theorem box27141_1_gram32_left_eq : splitChild? row27141Orientation.signs box27141_1_gram32_run0 0 0 1 6 (181396356926838) false = box27141_1_gram32_left := by decide +kernel

private def box27141_1_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_1_gram32_run0 0 0 1 6 (181396356926838) true).map Grid.toRows)
private def box27141_1_gram32_right : Option (Grid 12) := box27141_1_gram32_rightRows.map Grid.ofRows
private theorem box27141_1_gram32_right_eq : splitChild? row27141Orientation.signs box27141_1_gram32_run0 0 0 1 6 (181396356926838) true = box27141_1_gram32_right := by decide +kernel

private def box27141_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_1_gram32_left.bind (run row27141Orientation.signs 32 0x216552a3532121303210a287216552a35263a8913250a940a140a287a0729062a8919281504154a0a940a14082a7a2877064a072906282b1a8919281a140213082a774a67064a25376a2a072a28774a670645263a25376a282b1b2813250213082a7a28774a6b29621655263a25376a282b1b29192813250213082a7b2965263a25392813250213082a7a2635263a8913250526398b150413250b1652165546152615061634163406310))).map Grid.toRows)
private def box27141_1_gram33_run0 : Option (Grid 12) := box27141_1_gram33_run0Rows.map Grid.ofRows
private theorem box27141_1_gram33_run0_eq : (box27141_1_gram32_left.bind (run row27141Orientation.signs 32 0x216552a3532121303210a287216552a35263a8913250a940a140a287a0729062a8919281504154a0a940a14082a7a2877064a072906282b1a8919281a140213082a774a67064a25376a2a072a28774a670645263a25376a282b1b2813250213082a7a28774a6b29621655263a25376a282b1b29192813250213082a7b2965263a25392813250213082a7a2635263a8913250526398b150413250b1652165546152615061634163406310)) = box27141_1_gram33_run0 := by decide +kernel

private def box27141_1_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_1_gram33_run0.bind (run row27141Orientation.signs 32 0x216552a3532121303210a287216552a35263a8913250a940a140a287a0729062a8919281504154a0a940a14082a7a2877064a072906282b1a8919281a140213082a774a67064a25376a2a072a28774a670645263a25376a282b1b2813250213082a7a28774a6b2962165))).map Grid.toRows)
private def box27141_1_gram33_run32 : Option (Grid 12) := box27141_1_gram33_run32Rows.map Grid.ofRows
private theorem box27141_1_gram33_run32_eq : (box27141_1_gram33_run0.bind (run row27141Orientation.signs 32 0x216552a3532121303210a287216552a35263a8913250a940a140a287a0729062a8919281504154a0a940a14082a7a2877064a072906282b1a8919281a140213082a774a67064a25376a2a072a28774a670645263a25376a282b1b2813250213082a7a28774a6b2962165)) = box27141_1_gram33_run32 := by decide +kernel

private def box27141_1_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_1_gram33_run32.bind (run row27141Orientation.signs 21 0x216552a3532121303210a287216552a35263a8913250a940a140a287a0729062a8919281504154a0a940))).map Grid.toRows)
private def box27141_1_gram33_run64 : Option (Grid 12) := box27141_1_gram33_run64Rows.map Grid.ofRows
private theorem box27141_1_gram33_run64_eq : (box27141_1_gram33_run32.bind (run row27141Orientation.signs 21 0x216552a3532121303210a287216552a35263a8913250a940a140a287a0729062a8919281504154a0a940)) = box27141_1_gram33_run64 := by decide +kernel

private theorem box27141_1_gram33_run : box27141_1_gram32_left.bind (run row27141Orientation.signs 85 0x216552a3532121303210a287216552a35263a8913250a940a140a287a0729062a8919281504154a0a940a14082a7a2877064a072906282b1a8919281a140213082a774a67064a25376a2a072a28774a670645263a25376a282b1b2813250213082a7a28774a6b29621655263a25376a282b1b29192813250213082a7b2965263a25392813250213082a7a2635263a8913250526398b150413250b1652165546152615061634163406310) = box27141_1_gram33_run64 :=
  run_from_eq row27141Orientation.signs 32 53 0x216552a3532121303210a287216552a35263a8913250a940a140a287a0729062a8919281504154a0a940a14082a7a2877064a072906282b1a8919281a140213082a774a67064a25376a2a072a28774a670645263a25376a282b1b2813250213082a7a28774a6b29621655263a25376a282b1b29192813250213082a7b2965263a25392813250213082a7a2635263a8913250526398b150413250b1652165546152615061634163406310 box27141_1_gram33_run0_eq (run_from_eq row27141Orientation.signs 32 21 0x216552a3532121303210a287216552a35263a8913250a940a140a287a0729062a8919281504154a0a940a14082a7a2877064a072906282b1a8919281a140213082a774a67064a25376a2a072a28774a670645263a25376a282b1b2813250213082a7a28774a6b2962165 box27141_1_gram33_run32_eq (box27141_1_gram33_run64_eq))

def box27141_1_gram33 : Tree 12 := .close 85 0x216552a3532121303210a287216552a35263a8913250a940a140a287a0729062a8919281504154a0a940a14082a7a2877064a072906282b1a8919281a140213082a774a67064a25376a2a072a28774a670645263a25376a282b1b2813250213082a7a28774a6b29621655263a25376a282b1b29192813250213082a7b2965263a25392813250213082a7a2635263a8913250526398b150413250b1652165546152615061634163406310
private theorem box27141_1_gram33_checked : box27141_1_gram33.checkToFrom row27141Orientation.signs (fun _ => false) box27141_1_gram32_left = true :=
  Tree.checkToFrom_close_eq box27141_1_gram33_run (by decide +kernel)

private def box27141_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_1_gram32_right.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_1_gram34_run0 : Option (Grid 12) := box27141_1_gram34_run0Rows.map Grid.ofRows
private theorem box27141_1_gram34_run0_eq : (box27141_1_gram32_right.bind (run row27141Orientation.signs 1 0x6041)) = box27141_1_gram34_run0 := by decide +kernel

private theorem box27141_1_gram34_run : box27141_1_gram32_right.bind (run row27141Orientation.signs 1 0x6041) = box27141_1_gram34_run0 :=
  box27141_1_gram34_run0_eq

def box27141_1_gram34 : Tree 12 := .close 1 0x6041
private theorem box27141_1_gram34_checked : box27141_1_gram34.checkToFrom row27141Orientation.signs (fun _ => false) box27141_1_gram32_right = true :=
  Tree.checkToFrom_close_eq box27141_1_gram34_run (by decide +kernel)

def box27141_1_gram32 : Tree 12 := .split 2 0xa964a164 1 6 (181396356926838) box27141_1_gram33 box27141_1_gram34
private theorem box27141_1_gram32_checked : box27141_1_gram32.checkToFrom row27141Orientation.signs (fun _ => false) box27141_1_gram30_right = true :=
  Tree.checkToFrom_split_eq box27141_1_gram32_run box27141_1_gram32_left_eq box27141_1_gram32_right_eq box27141_1_gram33_checked box27141_1_gram34_checked

def box27141_1_gram30 : Tree 12 := .split 3 0x7062b6916041 4 6 (-45516098142149) box27141_1_gram31 box27141_1_gram32
private theorem box27141_1_gram30_checked : box27141_1_gram30.checkToFrom row27141Orientation.signs (fun _ => false) box27141_1_gram16_right = true :=
  Tree.checkToFrom_split_eq box27141_1_gram30_run box27141_1_gram30_left_eq box27141_1_gram30_right_eq box27141_1_gram31_checked box27141_1_gram32_checked

def box27141_1_gram16 : Tree 12 := .split 0 0x0 1 6 (158265958901298) box27141_1_gram17 box27141_1_gram30
private theorem box27141_1_gram16_checked : box27141_1_gram16.checkToFrom row27141Orientation.signs (fun _ => false) box27141_1_gram10_right = true :=
  Tree.checkToFrom_split_eq box27141_1_gram16_run box27141_1_gram16_left_eq box27141_1_gram16_right_eq box27141_1_gram17_checked box27141_1_gram30_checked

def box27141_1_gram10 : Tree 12 := .split 2 0x86b9b691 4 6 (-76351462054657) box27141_1_gram11 box27141_1_gram16
private theorem box27141_1_gram10_checked : box27141_1_gram10.checkToFrom row27141Orientation.signs (fun _ => false) box27141_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27141_1_gram10_run box27141_1_gram10_left_eq box27141_1_gram10_right_eq box27141_1_gram11_checked box27141_1_gram16_checked

def box27141_1_gram0 : Tree 12 := .split 10 0x86722130321054a3a04376a298b1b04121303210 1 6 (112005162850217) box27141_1_gram1 box27141_1_gram10
private theorem box27141_1_gram0_checked : box27141_1_gram0.checkToFrom row27141Orientation.signs (fun _ => false) box27141_1_start = true :=
  Tree.checkToFrom_split_eq box27141_1_gram0_run box27141_1_gram0_left_eq box27141_1_gram0_right_eq box27141_1_gram1_checked box27141_1_gram10_checked

def box27141_1 : CoherenceTree 12 := .box box27141_1_gram0

theorem box27141_1_checked : box27141_1.withAngles row27141Pattern row27141Orientation.signs row27141Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27141Pattern) (s := row27141Orientation.signs) (cuts := row27141Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27141_1_gram0)
    box27141_1_start_eq box27141_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
