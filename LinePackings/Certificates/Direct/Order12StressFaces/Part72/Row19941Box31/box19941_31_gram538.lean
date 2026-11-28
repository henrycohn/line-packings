module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds

/-! # Gram checks for row 19941 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_31_gram538_run : box19941_31_gram506_right.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram506_right :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram506_right

private def box19941_31_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram506_right 0 0 3 11 (-79711257187298) false).map Grid.toRows)
private def box19941_31_gram538_left : Option (Grid 12) := box19941_31_gram538_leftRows.map Grid.ofRows
private theorem box19941_31_gram538_left_eq : splitChild? row19941Orientation.signs box19941_31_gram506_right 0 0 3 11 (-79711257187298) false = box19941_31_gram538_left := by decide +kernel

private def box19941_31_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram506_right 0 0 3 11 (-79711257187298) true).map Grid.toRows)
private def box19941_31_gram538_right : Option (Grid 12) := box19941_31_gram538_rightRows.map Grid.ofRows
private theorem box19941_31_gram538_right_eq : splitChild? row19941Orientation.signs box19941_31_gram506_right 0 0 3 11 (-79711257187298) true = box19941_31_gram538_right := by decide +kernel

private def box19941_31_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram538_left.bind (run row19941Orientation.signs 3 0xb73181b3b153))).map Grid.toRows)
private def box19941_31_gram539_run0 : Option (Grid 12) := box19941_31_gram539_run0Rows.map Grid.ofRows
private theorem box19941_31_gram539_run0_eq : (box19941_31_gram538_left.bind (run row19941Orientation.signs 3 0xb73181b3b153)) = box19941_31_gram539_run0 := by decide +kernel

private theorem box19941_31_gram539_run : box19941_31_gram538_left.bind (run row19941Orientation.signs 3 0xb73181b3b153) = box19941_31_gram539_run0 :=
  box19941_31_gram539_run0_eq

private def box19941_31_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram539_run0 0 0 4 11 (164880669269076) false).map Grid.toRows)
private def box19941_31_gram539_left : Option (Grid 12) := box19941_31_gram539_leftRows.map Grid.ofRows
private theorem box19941_31_gram539_left_eq : splitChild? row19941Orientation.signs box19941_31_gram539_run0 0 0 4 11 (164880669269076) false = box19941_31_gram539_left := by decide +kernel

private def box19941_31_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram539_run0 0 0 4 11 (164880669269076) true).map Grid.toRows)
private def box19941_31_gram539_right : Option (Grid 12) := box19941_31_gram539_rightRows.map Grid.ofRows
private theorem box19941_31_gram539_right_eq : splitChild? row19941Orientation.signs box19941_31_gram539_run0 0 0 4 11 (164880669269076) true = box19941_31_gram539_right := by decide +kernel

private def box19941_31_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram539_left.bind (run row19941Orientation.signs 32 0xa096a076a9b4a094a674907490626052b9816481608192614031502184b02130321081b92196618491746152653243b18691849163914391b981648197319231b031403184b081b993b891b8b198b974a974917480736152653243b1b98163819371b051b341b73197318731b031403174ba81b993b891b8b1986184b974917461836152653243b18691849163914391648170816571b731973181b9b19886a7a894619491748471874187949184a6748471874184b993b891b864a797b48794b974a974a07474ba))).map Grid.toRows)
private def box19941_31_gram540_run0 : Option (Grid 12) := box19941_31_gram540_run0Rows.map Grid.ofRows
private theorem box19941_31_gram540_run0_eq : (box19941_31_gram539_left.bind (run row19941Orientation.signs 32 0xa096a076a9b4a094a674907490626052b9816481608192614031502184b02130321081b92196618491746152653243b18691849163914391b981648197319231b031403184b081b993b891b8b198b974a974917480736152653243b1b98163819371b051b341b73197318731b031403174ba81b993b891b8b1986184b974917461836152653243b18691849163914391648170816571b731973181b9b19886a7a894619491748471874187949184a6748471874184b993b891b864a797b48794b974a974a07474ba)) = box19941_31_gram540_run0 := by decide +kernel

private def box19941_31_gram540_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram540_run0.bind (run row19941Orientation.signs 32 0xa096a076a9b4a094a674907490626052b9816481608192614031502184b02130321081b92196618491746152653243b18691849163914391b981648197319231b031403184b081b993b891b8b198b974a974917480736152653243b1b98163819371b051b341b73197318731b031403174ba81b993b891b8b1986184b974917461836152653243b1))).map Grid.toRows)
private def box19941_31_gram540_run32 : Option (Grid 12) := box19941_31_gram540_run32Rows.map Grid.ofRows
private theorem box19941_31_gram540_run32_eq : (box19941_31_gram540_run0.bind (run row19941Orientation.signs 32 0xa096a076a9b4a094a674907490626052b9816481608192614031502184b02130321081b92196618491746152653243b18691849163914391b981648197319231b031403184b081b993b891b8b198b974a974917480736152653243b1b98163819371b051b341b73197318731b031403174ba81b993b891b8b1986184b974917461836152653243b1)) = box19941_31_gram540_run32 := by decide +kernel

private def box19941_31_gram540_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram540_run32.bind (run row19941Orientation.signs 32 0xa096a076a9b4a094a674907490626052b9816481608192614031502184b02130321081b92196618491746152653243b18691849163914391b981648197319231b031403184b081b9))).map Grid.toRows)
private def box19941_31_gram540_run64 : Option (Grid 12) := box19941_31_gram540_run64Rows.map Grid.ofRows
private theorem box19941_31_gram540_run64_eq : (box19941_31_gram540_run32.bind (run row19941Orientation.signs 32 0xa096a076a9b4a094a674907490626052b9816481608192614031502184b02130321081b92196618491746152653243b18691849163914391b981648197319231b031403184b081b9)) = box19941_31_gram540_run64 := by decide +kernel

private def box19941_31_gram540_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram540_run64.bind (run row19941Orientation.signs 4 0xa096a076a9b4a094))).map Grid.toRows)
private def box19941_31_gram540_run96 : Option (Grid 12) := box19941_31_gram540_run96Rows.map Grid.ofRows
private theorem box19941_31_gram540_run96_eq : (box19941_31_gram540_run64.bind (run row19941Orientation.signs 4 0xa096a076a9b4a094)) = box19941_31_gram540_run96 := by decide +kernel

private theorem box19941_31_gram540_run : box19941_31_gram539_left.bind (run row19941Orientation.signs 100 0xa096a076a9b4a094a674907490626052b9816481608192614031502184b02130321081b92196618491746152653243b18691849163914391b981648197319231b031403184b081b993b891b8b198b974a974917480736152653243b1b98163819371b051b341b73197318731b031403174ba81b993b891b8b1986184b974917461836152653243b18691849163914391648170816571b731973181b9b19886a7a894619491748471874187949184a6748471874184b993b891b864a797b48794b974a974a07474ba) = box19941_31_gram540_run96 :=
  run_from_eq row19941Orientation.signs 32 68 0xa096a076a9b4a094a674907490626052b9816481608192614031502184b02130321081b92196618491746152653243b18691849163914391b981648197319231b031403184b081b993b891b8b198b974a974917480736152653243b1b98163819371b051b341b73197318731b031403174ba81b993b891b8b1986184b974917461836152653243b18691849163914391648170816571b731973181b9b19886a7a894619491748471874187949184a6748471874184b993b891b864a797b48794b974a974a07474ba box19941_31_gram540_run0_eq (run_from_eq row19941Orientation.signs 32 36 0xa096a076a9b4a094a674907490626052b9816481608192614031502184b02130321081b92196618491746152653243b18691849163914391b981648197319231b031403184b081b993b891b8b198b974a974917480736152653243b1b98163819371b051b341b73197318731b031403174ba81b993b891b8b1986184b974917461836152653243b1 box19941_31_gram540_run32_eq (run_from_eq row19941Orientation.signs 32 4 0xa096a076a9b4a094a674907490626052b9816481608192614031502184b02130321081b92196618491746152653243b18691849163914391b981648197319231b031403184b081b9 box19941_31_gram540_run64_eq (box19941_31_gram540_run96_eq)))

def box19941_31_gram540 : Tree 12 := .close 100 0xa096a076a9b4a094a674907490626052b9816481608192614031502184b02130321081b92196618491746152653243b18691849163914391b981648197319231b031403184b081b993b891b8b198b974a974917480736152653243b1b98163819371b051b341b73197318731b031403174ba81b993b891b8b1986184b974917461836152653243b18691849163914391648170816571b731973181b9b19886a7a894619491748471874187949184a6748471874184b993b891b864a797b48794b974a974a07474ba
private theorem box19941_31_gram540_checked : box19941_31_gram540.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram539_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram540_run (by decide +kernel)

private def box19941_31_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram539_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_31_gram541_run0 : Option (Grid 12) := box19941_31_gram541_run0Rows.map Grid.ofRows
private theorem box19941_31_gram541_run0_eq : (box19941_31_gram539_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_31_gram541_run0 := by decide +kernel

private theorem box19941_31_gram541_run : box19941_31_gram539_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_31_gram541_run0 :=
  box19941_31_gram541_run0_eq

def box19941_31_gram541 : Tree 12 := .close 1 0xb084
private theorem box19941_31_gram541_checked : box19941_31_gram541.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram539_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram541_run (by decide +kernel)

def box19941_31_gram539 : Tree 12 := .split 3 0xb73181b3b153 4 11 (164880669269076) box19941_31_gram540 box19941_31_gram541
private theorem box19941_31_gram539_checked : box19941_31_gram539.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram538_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram539_run box19941_31_gram539_left_eq box19941_31_gram539_right_eq box19941_31_gram540_checked box19941_31_gram541_checked

private def box19941_31_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram538_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_31_gram542_run0 : Option (Grid 12) := box19941_31_gram542_run0Rows.map Grid.ofRows
private theorem box19941_31_gram542_run0_eq : (box19941_31_gram538_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_31_gram542_run0 := by decide +kernel

private theorem box19941_31_gram542_run : box19941_31_gram538_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_31_gram542_run0 :=
  box19941_31_gram542_run0_eq

private def box19941_31_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram542_run0 0 0 1 11 (164880669269076) false).map Grid.toRows)
private def box19941_31_gram542_left : Option (Grid 12) := box19941_31_gram542_leftRows.map Grid.ofRows
private theorem box19941_31_gram542_left_eq : splitChild? row19941Orientation.signs box19941_31_gram542_run0 0 0 1 11 (164880669269076) false = box19941_31_gram542_left := by decide +kernel

private def box19941_31_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram542_run0 0 0 1 11 (164880669269076) true).map Grid.toRows)
private def box19941_31_gram542_right : Option (Grid 12) := box19941_31_gram542_rightRows.map Grid.ofRows
private theorem box19941_31_gram542_right_eq : splitChild? row19941Orientation.signs box19941_31_gram542_run0 0 0 1 11 (164880669269076) true = box19941_31_gram542_right := by decide +kernel

private def box19941_31_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram542_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_31_gram543_run0 : Option (Grid 12) := box19941_31_gram543_run0Rows.map Grid.ofRows
private theorem box19941_31_gram543_run0_eq : (box19941_31_gram542_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_31_gram543_run0 := by decide +kernel

private theorem box19941_31_gram543_run : box19941_31_gram542_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_31_gram543_run0 :=
  box19941_31_gram543_run0_eq

private def box19941_31_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram543_run0 0 0 4 11 (164880669269076) false).map Grid.toRows)
private def box19941_31_gram543_left : Option (Grid 12) := box19941_31_gram543_leftRows.map Grid.ofRows
private theorem box19941_31_gram543_left_eq : splitChild? row19941Orientation.signs box19941_31_gram543_run0 0 0 4 11 (164880669269076) false = box19941_31_gram543_left := by decide +kernel

private def box19941_31_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram543_run0 0 0 4 11 (164880669269076) true).map Grid.toRows)
private def box19941_31_gram543_right : Option (Grid 12) := box19941_31_gram543_rightRows.map Grid.ofRows
private theorem box19941_31_gram543_right_eq : splitChild? row19941Orientation.signs box19941_31_gram543_run0 0 0 4 11 (164880669269076) true = box19941_31_gram543_right := by decide +kernel

private theorem box19941_31_gram544_run : box19941_31_gram543_left.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram543_left :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram543_left

private def box19941_31_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram543_left 0 0 3 11 (-55068680657644) false).map Grid.toRows)
private def box19941_31_gram544_left : Option (Grid 12) := box19941_31_gram544_leftRows.map Grid.ofRows
private theorem box19941_31_gram544_left_eq : splitChild? row19941Orientation.signs box19941_31_gram543_left 0 0 3 11 (-55068680657644) false = box19941_31_gram544_left := by decide +kernel

private def box19941_31_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram543_left 0 0 3 11 (-55068680657644) true).map Grid.toRows)
private def box19941_31_gram544_right : Option (Grid 12) := box19941_31_gram544_rightRows.map Grid.ofRows
private theorem box19941_31_gram544_right_eq : splitChild? row19941Orientation.signs box19941_31_gram543_left 0 0 3 11 (-55068680657644) true = box19941_31_gram544_right := by decide +kernel

private def box19941_31_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram544_left.bind (run row19941Orientation.signs 2 0x708181b3))).map Grid.toRows)
private def box19941_31_gram545_run0 : Option (Grid 12) := box19941_31_gram545_run0Rows.map Grid.ofRows
private theorem box19941_31_gram545_run0_eq : (box19941_31_gram544_left.bind (run row19941Orientation.signs 2 0x708181b3)) = box19941_31_gram545_run0 := by decide +kernel

private theorem box19941_31_gram545_run : box19941_31_gram544_left.bind (run row19941Orientation.signs 2 0x708181b3) = box19941_31_gram545_run0 :=
  box19941_31_gram545_run0_eq

private def box19941_31_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram545_run0 0 0 1 11 (142471575078895) false).map Grid.toRows)
private def box19941_31_gram545_left : Option (Grid 12) := box19941_31_gram545_leftRows.map Grid.ofRows
private theorem box19941_31_gram545_left_eq : splitChild? row19941Orientation.signs box19941_31_gram545_run0 0 0 1 11 (142471575078895) false = box19941_31_gram545_left := by decide +kernel

private def box19941_31_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram545_run0 0 0 1 11 (142471575078895) true).map Grid.toRows)
private def box19941_31_gram545_right : Option (Grid 12) := box19941_31_gram545_rightRows.map Grid.ofRows
private theorem box19941_31_gram545_right_eq : splitChild? row19941Orientation.signs box19941_31_gram545_run0 0 0 1 11 (142471575078895) true = box19941_31_gram545_right := by decide +kernel

private def box19941_31_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram545_left.bind (run row19941Orientation.signs 23 0x917491737491973174ba93b87194b974917497839173b74174ba93b8b97487b3b74174bab74174bab730b051b731))).map Grid.toRows)
private def box19941_31_gram546_run0 : Option (Grid 12) := box19941_31_gram546_run0Rows.map Grid.ofRows
private theorem box19941_31_gram546_run0_eq : (box19941_31_gram545_left.bind (run row19941Orientation.signs 23 0x917491737491973174ba93b87194b974917497839173b74174ba93b8b97487b3b74174bab74174bab730b051b731)) = box19941_31_gram546_run0 := by decide +kernel

private theorem box19941_31_gram546_run : box19941_31_gram545_left.bind (run row19941Orientation.signs 23 0x917491737491973174ba93b87194b974917497839173b74174ba93b8b97487b3b74174bab74174bab730b051b731) = box19941_31_gram546_run0 :=
  box19941_31_gram546_run0_eq

def box19941_31_gram546 : Tree 12 := .close 23 0x917491737491973174ba93b87194b974917497839173b74174ba93b8b97487b3b74174bab74174bab730b051b731
private theorem box19941_31_gram546_checked : box19941_31_gram546.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram545_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram546_run (by decide +kernel)

private def box19941_31_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram545_right.bind (run row19941Orientation.signs 9 0x974191b8b97491749781873174ba81b3b731))).map Grid.toRows)
private def box19941_31_gram547_run0 : Option (Grid 12) := box19941_31_gram547_run0Rows.map Grid.ofRows
private theorem box19941_31_gram547_run0_eq : (box19941_31_gram545_right.bind (run row19941Orientation.signs 9 0x974191b8b97491749781873174ba81b3b731)) = box19941_31_gram547_run0 := by decide +kernel

private theorem box19941_31_gram547_run : box19941_31_gram545_right.bind (run row19941Orientation.signs 9 0x974191b8b97491749781873174ba81b3b731) = box19941_31_gram547_run0 :=
  box19941_31_gram547_run0_eq

def box19941_31_gram547 : Tree 12 := .close 9 0x974191b8b97491749781873174ba81b3b731
private theorem box19941_31_gram547_checked : box19941_31_gram547.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram545_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram547_run (by decide +kernel)

def box19941_31_gram545 : Tree 12 := .split 2 0x708181b3 1 11 (142471575078895) box19941_31_gram546 box19941_31_gram547
private theorem box19941_31_gram545_checked : box19941_31_gram545.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram544_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram545_run box19941_31_gram545_left_eq box19941_31_gram545_right_eq box19941_31_gram546_checked box19941_31_gram547_checked

private def box19941_31_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram544_right.bind (run row19941Orientation.signs 13 0x86106183867363b260b2b671b730708187b381b3b683b083b253))).map Grid.toRows)
private def box19941_31_gram548_run0 : Option (Grid 12) := box19941_31_gram548_run0Rows.map Grid.ofRows
private theorem box19941_31_gram548_run0_eq : (box19941_31_gram544_right.bind (run row19941Orientation.signs 13 0x86106183867363b260b2b671b730708187b381b3b683b083b253)) = box19941_31_gram548_run0 := by decide +kernel

private theorem box19941_31_gram548_run : box19941_31_gram544_right.bind (run row19941Orientation.signs 13 0x86106183867363b260b2b671b730708187b381b3b683b083b253) = box19941_31_gram548_run0 :=
  box19941_31_gram548_run0_eq

def box19941_31_gram548 : Tree 12 := .close 13 0x86106183867363b260b2b671b730708187b381b3b683b083b253
private theorem box19941_31_gram548_checked : box19941_31_gram548.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram544_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram548_run (by decide +kernel)

def box19941_31_gram544 : Tree 12 := .split 0 0x0 3 11 (-55068680657644) box19941_31_gram545 box19941_31_gram548
private theorem box19941_31_gram544_checked : box19941_31_gram544.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram543_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram544_run box19941_31_gram544_left_eq box19941_31_gram544_right_eq box19941_31_gram545_checked box19941_31_gram548_checked

private def box19941_31_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram543_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_31_gram549_run0 : Option (Grid 12) := box19941_31_gram549_run0Rows.map Grid.ofRows
private theorem box19941_31_gram549_run0_eq : (box19941_31_gram543_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_31_gram549_run0 := by decide +kernel

private theorem box19941_31_gram549_run : box19941_31_gram543_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_31_gram549_run0 :=
  box19941_31_gram549_run0_eq

def box19941_31_gram549 : Tree 12 := .close 1 0xb084
private theorem box19941_31_gram549_checked : box19941_31_gram549.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram543_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram549_run (by decide +kernel)

def box19941_31_gram543 : Tree 12 := .split 1 0xb051 4 11 (164880669269076) box19941_31_gram544 box19941_31_gram549
private theorem box19941_31_gram543_checked : box19941_31_gram543.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram542_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram543_run box19941_31_gram543_left_eq box19941_31_gram543_right_eq box19941_31_gram544_checked box19941_31_gram549_checked

private def box19941_31_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram542_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_31_gram550_run0 : Option (Grid 12) := box19941_31_gram550_run0Rows.map Grid.ofRows
private theorem box19941_31_gram550_run0_eq : (box19941_31_gram542_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_31_gram550_run0 := by decide +kernel

private theorem box19941_31_gram550_run : box19941_31_gram542_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_31_gram550_run0 :=
  box19941_31_gram550_run0_eq

def box19941_31_gram550 : Tree 12 := .close 1 0xb031
private theorem box19941_31_gram550_checked : box19941_31_gram550.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram542_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram550_run (by decide +kernel)

def box19941_31_gram542 : Tree 12 := .split 1 0xb083 1 11 (164880669269076) box19941_31_gram543 box19941_31_gram550
private theorem box19941_31_gram542_checked : box19941_31_gram542.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram538_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram542_run box19941_31_gram542_left_eq box19941_31_gram542_right_eq box19941_31_gram543_checked box19941_31_gram550_checked

def box19941_31_gram538 : Tree 12 := .split 0 0x0 3 11 (-79711257187298) box19941_31_gram539 box19941_31_gram542
theorem box19941_31_gram538_checked : box19941_31_gram538.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram506_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram538_run box19941_31_gram538_left_eq box19941_31_gram538_right_eq box19941_31_gram539_checked box19941_31_gram542_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
