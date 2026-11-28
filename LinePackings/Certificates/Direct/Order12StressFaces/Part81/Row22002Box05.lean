module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22002Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22002Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22002 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22002_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22002Pattern row22002Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box22002_5_start : Option (Grid 12) := box22002_5_startRows.map Grid.ofRows
private theorem box22002_5_start_eq : (some (angleStart row22002Pattern row22002Cuts (207112806300908, 207482242207841))) = box22002_5_start := by decide +kernel

private def box22002_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_5_start.bind (run row22002Orientation.signs 12 0x213073207064b3a995b77485438570942153548194603210))).map Grid.toRows)
private def box22002_5_gram0_run0 : Option (Grid 12) := box22002_5_gram0_run0Rows.map Grid.ofRows
private theorem box22002_5_gram0_run0_eq : (box22002_5_start.bind (run row22002Orientation.signs 12 0x213073207064b3a995b77485438570942153548194603210)) = box22002_5_gram0_run0 := by decide +kernel

private theorem box22002_5_gram0_run : box22002_5_start.bind (run row22002Orientation.signs 12 0x213073207064b3a995b77485438570942153548194603210) = box22002_5_gram0_run0 :=
  box22002_5_gram0_run0_eq

private def box22002_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_5_gram0_run0 0 0 1 6 (-115399824534878) false).map Grid.toRows)
private def box22002_5_gram0_left : Option (Grid 12) := box22002_5_gram0_leftRows.map Grid.ofRows
private theorem box22002_5_gram0_left_eq : splitChild? row22002Orientation.signs box22002_5_gram0_run0 0 0 1 6 (-115399824534878) false = box22002_5_gram0_left := by decide +kernel

private def box22002_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_5_gram0_run0 0 0 1 6 (-115399824534878) true).map Grid.toRows)
private def box22002_5_gram0_right : Option (Grid 12) := box22002_5_gram0_rightRows.map Grid.ofRows
private theorem box22002_5_gram0_right_eq : splitChild? row22002Orientation.signs box22002_5_gram0_run0 0 0 1 6 (-115399824534878) true = box22002_5_gram0_right := by decide +kernel

private def box22002_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_5_gram0_left.bind (run row22002Orientation.signs 32 0xa3b8b3a873a9a3b8b3a8b37586936372321073b973a9a3b8b3a8b37598b321532130321073b973a9a3b8b3a821532130321073b9a3b8b3a8215321303210a3b8b3a8215321303210a3b8b3a82153634121303210))).map Grid.toRows)
private def box22002_5_gram1_run0 : Option (Grid 12) := box22002_5_gram1_run0Rows.map Grid.ofRows
private theorem box22002_5_gram1_run0_eq : (box22002_5_gram0_left.bind (run row22002Orientation.signs 32 0xa3b8b3a873a9a3b8b3a8b37586936372321073b973a9a3b8b3a8b37598b321532130321073b973a9a3b8b3a821532130321073b9a3b8b3a8215321303210a3b8b3a8215321303210a3b8b3a82153634121303210)) = box22002_5_gram1_run0 := by decide +kernel

private def box22002_5_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_5_gram1_run0.bind (run row22002Orientation.signs 10 0xa3b8b3a873a9a3b8b3a8b37586936372321073b9))).map Grid.toRows)
private def box22002_5_gram1_run32 : Option (Grid 12) := box22002_5_gram1_run32Rows.map Grid.ofRows
private theorem box22002_5_gram1_run32_eq : (box22002_5_gram1_run0.bind (run row22002Orientation.signs 10 0xa3b8b3a873a9a3b8b3a8b37586936372321073b9)) = box22002_5_gram1_run32 := by decide +kernel

private theorem box22002_5_gram1_run : box22002_5_gram0_left.bind (run row22002Orientation.signs 42 0xa3b8b3a873a9a3b8b3a8b37586936372321073b973a9a3b8b3a8b37598b321532130321073b973a9a3b8b3a821532130321073b9a3b8b3a8215321303210a3b8b3a8215321303210a3b8b3a82153634121303210) = box22002_5_gram1_run32 :=
  run_from_eq row22002Orientation.signs 32 10 0xa3b8b3a873a9a3b8b3a8b37586936372321073b973a9a3b8b3a8b37598b321532130321073b973a9a3b8b3a821532130321073b9a3b8b3a8215321303210a3b8b3a8215321303210a3b8b3a82153634121303210 box22002_5_gram1_run0_eq (box22002_5_gram1_run32_eq)

private def box22002_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_5_gram1_run32 0 0 1 6 (-161441033371360) false).map Grid.toRows)
private def box22002_5_gram1_left : Option (Grid 12) := box22002_5_gram1_leftRows.map Grid.ofRows
private theorem box22002_5_gram1_left_eq : splitChild? row22002Orientation.signs box22002_5_gram1_run32 0 0 1 6 (-161441033371360) false = box22002_5_gram1_left := by decide +kernel

private def box22002_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_5_gram1_run32 0 0 1 6 (-161441033371360) true).map Grid.toRows)
private def box22002_5_gram1_right : Option (Grid 12) := box22002_5_gram1_rightRows.map Grid.ofRows
private theorem box22002_5_gram1_right_eq : splitChild? row22002Orientation.signs box22002_5_gram1_run32 0 0 1 6 (-161441033371360) true = box22002_5_gram1_right := by decide +kernel

private def box22002_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_5_gram1_left.bind (run row22002Orientation.signs 1 0x6021))).map Grid.toRows)
private def box22002_5_gram2_run0 : Option (Grid 12) := box22002_5_gram2_run0Rows.map Grid.ofRows
private theorem box22002_5_gram2_run0_eq : (box22002_5_gram1_left.bind (run row22002Orientation.signs 1 0x6021)) = box22002_5_gram2_run0 := by decide +kernel

private theorem box22002_5_gram2_run : box22002_5_gram1_left.bind (run row22002Orientation.signs 1 0x6021) = box22002_5_gram2_run0 :=
  box22002_5_gram2_run0_eq

def box22002_5_gram2 : Tree 12 := .close 1 0x6021
private theorem box22002_5_gram2_checked : box22002_5_gram2.checkToFrom row22002Orientation.signs (fun _ => false) box22002_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box22002_5_gram2_run (by decide +kernel)

private def box22002_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_5_gram1_right.bind (run row22002Orientation.signs 32 0xa19661a4a164a69363a1a641a1b8b1a8b17571656184a164a69386936372a13263413210b1a971a92196a27643856184a164716492a391a3a693869321536372543243616341321091baa6b8b1a8a27643856184a164a69386932153543263415341a6b8438586935432436186416341))).map Grid.toRows)
private def box22002_5_gram3_run0 : Option (Grid 12) := box22002_5_gram3_run0Rows.map Grid.ofRows
private theorem box22002_5_gram3_run0_eq : (box22002_5_gram1_right.bind (run row22002Orientation.signs 32 0xa19661a4a164a69363a1a641a1b8b1a8b17571656184a164a69386936372a13263413210b1a971a92196a27643856184a164716492a391a3a693869321536372543243616341321091baa6b8b1a8a27643856184a164a69386932153543263415341a6b8438586935432436186416341)) = box22002_5_gram3_run0 := by decide +kernel

private def box22002_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_5_gram3_run0.bind (run row22002Orientation.signs 24 0xa19661a4a164a69363a1a641a1b8b1a8b17571656184a164a69386936372a13263413210b1a971a92196a27643856184))).map Grid.toRows)
private def box22002_5_gram3_run32 : Option (Grid 12) := box22002_5_gram3_run32Rows.map Grid.ofRows
private theorem box22002_5_gram3_run32_eq : (box22002_5_gram3_run0.bind (run row22002Orientation.signs 24 0xa19661a4a164a69363a1a641a1b8b1a8b17571656184a164a69386936372a13263413210b1a971a92196a27643856184)) = box22002_5_gram3_run32 := by decide +kernel

private theorem box22002_5_gram3_run : box22002_5_gram1_right.bind (run row22002Orientation.signs 56 0xa19661a4a164a69363a1a641a1b8b1a8b17571656184a164a69386936372a13263413210b1a971a92196a27643856184a164716492a391a3a693869321536372543243616341321091baa6b8b1a8a27643856184a164a69386932153543263415341a6b8438586935432436186416341) = box22002_5_gram3_run32 :=
  run_from_eq row22002Orientation.signs 32 24 0xa19661a4a164a69363a1a641a1b8b1a8b17571656184a164a69386936372a13263413210b1a971a92196a27643856184a164716492a391a3a693869321536372543243616341321091baa6b8b1a8a27643856184a164a69386932153543263415341a6b8438586935432436186416341 box22002_5_gram3_run0_eq (box22002_5_gram3_run32_eq)

def box22002_5_gram3 : Tree 12 := .close 56 0xa19661a4a164a69363a1a641a1b8b1a8b17571656184a164a69386936372a13263413210b1a971a92196a27643856184a164716492a391a3a693869321536372543243616341321091baa6b8b1a8a27643856184a164a69386932153543263415341a6b8438586935432436186416341
private theorem box22002_5_gram3_checked : box22002_5_gram3.checkToFrom row22002Orientation.signs (fun _ => false) box22002_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box22002_5_gram3_run (by decide +kernel)

def box22002_5_gram1 : Tree 12 := .split 42 0xa3b8b3a873a9a3b8b3a8b37586936372321073b973a9a3b8b3a8b37598b321532130321073b973a9a3b8b3a821532130321073b9a3b8b3a8215321303210a3b8b3a8215321303210a3b8b3a82153634121303210 1 6 (-161441033371360) box22002_5_gram2 box22002_5_gram3
private theorem box22002_5_gram1_checked : box22002_5_gram1.checkToFrom row22002Orientation.signs (fun _ => false) box22002_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box22002_5_gram1_run box22002_5_gram1_left_eq box22002_5_gram1_right_eq box22002_5_gram2_checked box22002_5_gram3_checked

private def box22002_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_5_gram0_right.bind (run row22002Orientation.signs 32 0x73b9a3b8b3a8a597b375a27373b9a3b8b3a8b3752130321073b973a9a3b8b3a8b37521532130321073b973a9a3b8b3a821532130321073b9a3b8b3a8215321303210a3b8b3a8215321303210a3b8b3a8215321303210))).map Grid.toRows)
private def box22002_5_gram4_run0 : Option (Grid 12) := box22002_5_gram4_run0Rows.map Grid.ofRows
private theorem box22002_5_gram4_run0_eq : (box22002_5_gram0_right.bind (run row22002Orientation.signs 32 0x73b9a3b8b3a8a597b375a27373b9a3b8b3a8b3752130321073b973a9a3b8b3a8b37521532130321073b973a9a3b8b3a821532130321073b9a3b8b3a8215321303210a3b8b3a8215321303210a3b8b3a8215321303210)) = box22002_5_gram4_run0 := by decide +kernel

private def box22002_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_5_gram4_run0.bind (run row22002Orientation.signs 11 0x73b9a3b8b3a8a597b375a27373b9a3b8b3a8b3752130))).map Grid.toRows)
private def box22002_5_gram4_run32 : Option (Grid 12) := box22002_5_gram4_run32Rows.map Grid.ofRows
private theorem box22002_5_gram4_run32_eq : (box22002_5_gram4_run0.bind (run row22002Orientation.signs 11 0x73b9a3b8b3a8a597b375a27373b9a3b8b3a8b3752130)) = box22002_5_gram4_run32 := by decide +kernel

private theorem box22002_5_gram4_run : box22002_5_gram0_right.bind (run row22002Orientation.signs 43 0x73b9a3b8b3a8a597b375a27373b9a3b8b3a8b3752130321073b973a9a3b8b3a8b37521532130321073b973a9a3b8b3a821532130321073b9a3b8b3a8215321303210a3b8b3a8215321303210a3b8b3a8215321303210) = box22002_5_gram4_run32 :=
  run_from_eq row22002Orientation.signs 32 11 0x73b9a3b8b3a8a597b375a27373b9a3b8b3a8b3752130321073b973a9a3b8b3a8b37521532130321073b973a9a3b8b3a821532130321073b9a3b8b3a8215321303210a3b8b3a8215321303210a3b8b3a8215321303210 box22002_5_gram4_run0_eq (box22002_5_gram4_run32_eq)

private def box22002_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_5_gram4_run32 0 0 1 6 (-69358615698396) false).map Grid.toRows)
private def box22002_5_gram4_left : Option (Grid 12) := box22002_5_gram4_leftRows.map Grid.ofRows
private theorem box22002_5_gram4_left_eq : splitChild? row22002Orientation.signs box22002_5_gram4_run32 0 0 1 6 (-69358615698396) false = box22002_5_gram4_left := by decide +kernel

private def box22002_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_5_gram4_run32 0 0 1 6 (-69358615698396) true).map Grid.toRows)
private def box22002_5_gram4_right : Option (Grid 12) := box22002_5_gram4_rightRows.map Grid.ofRows
private theorem box22002_5_gram4_right_eq : splitChild? row22002Orientation.signs box22002_5_gram4_run32 0 0 1 6 (-69358615698396) true = box22002_5_gram4_right := by decide +kernel

private theorem box22002_5_gram5_run : box22002_5_gram4_left.bind (run row22002Orientation.signs 0 0x0) = box22002_5_gram4_left :=
  run_from_zero row22002Orientation.signs 0 box22002_5_gram4_left

private def box22002_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_5_gram4_left 0 0 1 2 (83508573126456) false).map Grid.toRows)
private def box22002_5_gram5_left : Option (Grid 12) := box22002_5_gram5_leftRows.map Grid.ofRows
private theorem box22002_5_gram5_left_eq : splitChild? row22002Orientation.signs box22002_5_gram4_left 0 0 1 2 (83508573126456) false = box22002_5_gram5_left := by decide +kernel

private def box22002_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_5_gram4_left 0 0 1 2 (83508573126456) true).map Grid.toRows)
private def box22002_5_gram5_right : Option (Grid 12) := box22002_5_gram5_rightRows.map Grid.ofRows
private theorem box22002_5_gram5_right_eq : splitChild? row22002Orientation.signs box22002_5_gram4_left 0 0 1 2 (83508573126456) true = box22002_5_gram5_right := by decide +kernel

private def box22002_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_5_gram5_left.bind (run row22002Orientation.signs 5 0xa24343a2a34232514321))).map Grid.toRows)
private def box22002_5_gram6_run0 : Option (Grid 12) := box22002_5_gram6_run0Rows.map Grid.ofRows
private theorem box22002_5_gram6_run0_eq : (box22002_5_gram5_left.bind (run row22002Orientation.signs 5 0xa24343a2a34232514321)) = box22002_5_gram6_run0 := by decide +kernel

private theorem box22002_5_gram6_run : box22002_5_gram5_left.bind (run row22002Orientation.signs 5 0xa24343a2a34232514321) = box22002_5_gram6_run0 :=
  box22002_5_gram6_run0_eq

def box22002_5_gram6 : Tree 12 := .close 5 0xa24343a2a34232514321
private theorem box22002_5_gram6_checked : box22002_5_gram6.checkToFrom row22002Orientation.signs (fun _ => false) box22002_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box22002_5_gram6_run (by decide +kernel)

private def box22002_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_5_gram5_right.bind (run row22002Orientation.signs 17 0xa253a543a243a3424251534154214321213032104385a27354325341432121303210))).map Grid.toRows)
private def box22002_5_gram7_run0 : Option (Grid 12) := box22002_5_gram7_run0Rows.map Grid.ofRows
private theorem box22002_5_gram7_run0_eq : (box22002_5_gram5_right.bind (run row22002Orientation.signs 17 0xa253a543a243a3424251534154214321213032104385a27354325341432121303210)) = box22002_5_gram7_run0 := by decide +kernel

private theorem box22002_5_gram7_run : box22002_5_gram5_right.bind (run row22002Orientation.signs 17 0xa253a543a243a3424251534154214321213032104385a27354325341432121303210) = box22002_5_gram7_run0 :=
  box22002_5_gram7_run0_eq

def box22002_5_gram7 : Tree 12 := .close 17 0xa253a543a243a3424251534154214321213032104385a27354325341432121303210
private theorem box22002_5_gram7_checked : box22002_5_gram7.checkToFrom row22002Orientation.signs (fun _ => false) box22002_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box22002_5_gram7_run (by decide +kernel)

def box22002_5_gram5 : Tree 12 := .split 0 0x0 1 2 (83508573126456) box22002_5_gram6 box22002_5_gram7
private theorem box22002_5_gram5_checked : box22002_5_gram5.checkToFrom row22002Orientation.signs (fun _ => false) box22002_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box22002_5_gram5_run box22002_5_gram5_left_eq box22002_5_gram5_right_eq box22002_5_gram6_checked box22002_5_gram7_checked

private def box22002_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_5_gram4_right.bind (run row22002Orientation.signs 2 0x43616310))).map Grid.toRows)
private def box22002_5_gram8_run0 : Option (Grid 12) := box22002_5_gram8_run0Rows.map Grid.ofRows
private theorem box22002_5_gram8_run0_eq : (box22002_5_gram4_right.bind (run row22002Orientation.signs 2 0x43616310)) = box22002_5_gram8_run0 := by decide +kernel

private theorem box22002_5_gram8_run : box22002_5_gram4_right.bind (run row22002Orientation.signs 2 0x43616310) = box22002_5_gram8_run0 :=
  box22002_5_gram8_run0_eq

private def box22002_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_5_gram8_run0 0 0 1 2 (83508573126456) false).map Grid.toRows)
private def box22002_5_gram8_left : Option (Grid 12) := box22002_5_gram8_leftRows.map Grid.ofRows
private theorem box22002_5_gram8_left_eq : splitChild? row22002Orientation.signs box22002_5_gram8_run0 0 0 1 2 (83508573126456) false = box22002_5_gram8_left := by decide +kernel

private def box22002_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_5_gram8_run0 0 0 1 2 (83508573126456) true).map Grid.toRows)
private def box22002_5_gram8_right : Option (Grid 12) := box22002_5_gram8_rightRows.map Grid.ofRows
private theorem box22002_5_gram8_right_eq : splitChild? row22002Orientation.signs box22002_5_gram8_run0 0 0 1 2 (83508573126456) true = box22002_5_gram8_right := by decide +kernel

private def box22002_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_5_gram8_left.bind (run row22002Orientation.signs 1 0x4321))).map Grid.toRows)
private def box22002_5_gram9_run0 : Option (Grid 12) := box22002_5_gram9_run0Rows.map Grid.ofRows
private theorem box22002_5_gram9_run0_eq : (box22002_5_gram8_left.bind (run row22002Orientation.signs 1 0x4321)) = box22002_5_gram9_run0 := by decide +kernel

private theorem box22002_5_gram9_run : box22002_5_gram8_left.bind (run row22002Orientation.signs 1 0x4321) = box22002_5_gram9_run0 :=
  box22002_5_gram9_run0_eq

def box22002_5_gram9 : Tree 12 := .close 1 0x4321
private theorem box22002_5_gram9_checked : box22002_5_gram9.checkToFrom row22002Orientation.signs (fun _ => false) box22002_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box22002_5_gram9_run (by decide +kernel)

private def box22002_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_5_gram8_right.bind (run row22002Orientation.signs 6 0x103232616341432121303210))).map Grid.toRows)
private def box22002_5_gram10_run0 : Option (Grid 12) := box22002_5_gram10_run0Rows.map Grid.ofRows
private theorem box22002_5_gram10_run0_eq : (box22002_5_gram8_right.bind (run row22002Orientation.signs 6 0x103232616341432121303210)) = box22002_5_gram10_run0 := by decide +kernel

private theorem box22002_5_gram10_run : box22002_5_gram8_right.bind (run row22002Orientation.signs 6 0x103232616341432121303210) = box22002_5_gram10_run0 :=
  box22002_5_gram10_run0_eq

def box22002_5_gram10 : Tree 12 := .close 6 0x103232616341432121303210
private theorem box22002_5_gram10_checked : box22002_5_gram10.checkToFrom row22002Orientation.signs (fun _ => false) box22002_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box22002_5_gram10_run (by decide +kernel)

def box22002_5_gram8 : Tree 12 := .split 2 0x43616310 1 2 (83508573126456) box22002_5_gram9 box22002_5_gram10
private theorem box22002_5_gram8_checked : box22002_5_gram8.checkToFrom row22002Orientation.signs (fun _ => false) box22002_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box22002_5_gram8_run box22002_5_gram8_left_eq box22002_5_gram8_right_eq box22002_5_gram9_checked box22002_5_gram10_checked

def box22002_5_gram4 : Tree 12 := .split 43 0x73b9a3b8b3a8a597b375a27373b9a3b8b3a8b3752130321073b973a9a3b8b3a8b37521532130321073b973a9a3b8b3a821532130321073b9a3b8b3a8215321303210a3b8b3a8215321303210a3b8b3a8215321303210 1 6 (-69358615698396) box22002_5_gram5 box22002_5_gram8
private theorem box22002_5_gram4_checked : box22002_5_gram4.checkToFrom row22002Orientation.signs (fun _ => false) box22002_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box22002_5_gram4_run box22002_5_gram4_left_eq box22002_5_gram4_right_eq box22002_5_gram5_checked box22002_5_gram8_checked

def box22002_5_gram0 : Tree 12 := .split 12 0x213073207064b3a995b77485438570942153548194603210 1 6 (-115399824534878) box22002_5_gram1 box22002_5_gram4
private theorem box22002_5_gram0_checked : box22002_5_gram0.checkToFrom row22002Orientation.signs (fun _ => false) box22002_5_start = true :=
  Tree.checkToFrom_split_eq box22002_5_gram0_run box22002_5_gram0_left_eq box22002_5_gram0_right_eq box22002_5_gram1_checked box22002_5_gram4_checked

def box22002_5 : CoherenceTree 12 := .box box22002_5_gram0

theorem box22002_5_checked : box22002_5.withAngles row22002Pattern row22002Orientation.signs row22002Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22002Pattern) (s := row22002Orientation.signs) (cuts := row22002Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box22002_5_gram0)
    box22002_5_start_eq box22002_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
