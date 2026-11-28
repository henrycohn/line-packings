module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23860 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23860_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23860Pattern row23860Cuts (203972601091980, 204157319045446)))).map Grid.toRows)
private def box23860_1_start : Option (Grid 12) := box23860_1_startRows.map Grid.ofRows
private theorem box23860_1_start_eq : (some (angleStart row23860Pattern row23860Cuts (203972601091980, 204157319045446))) = box23860_1_start := by decide +kernel

private def box23860_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_1_start.bind (run row23860Orientation.signs 13 0x2153213032102153715280515021213032102153614021303210))).map Grid.toRows)
private def box23860_1_gram0_run0 : Option (Grid 12) := box23860_1_gram0_run0Rows.map Grid.ofRows
private theorem box23860_1_gram0_run0_eq : (box23860_1_start.bind (run row23860Orientation.signs 13 0x2153213032102153715280515021213032102153614021303210)) = box23860_1_gram0_run0 := by decide +kernel

private theorem box23860_1_gram0_run : box23860_1_start.bind (run row23860Orientation.signs 13 0x2153213032102153715280515021213032102153614021303210) = box23860_1_gram0_run0 :=
  box23860_1_gram0_run0_eq

private def box23860_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_1_gram0_run0 0 0 1 11 (109151191377454) false).map Grid.toRows)
private def box23860_1_gram0_left : Option (Grid 12) := box23860_1_gram0_leftRows.map Grid.ofRows
private theorem box23860_1_gram0_left_eq : splitChild? row23860Orientation.signs box23860_1_gram0_run0 0 0 1 11 (109151191377454) false = box23860_1_gram0_left := by decide +kernel

private def box23860_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_1_gram0_run0 0 0 1 11 (109151191377454) true).map Grid.toRows)
private def box23860_1_gram0_right : Option (Grid 12) := box23860_1_gram0_rightRows.map Grid.ofRows
private theorem box23860_1_gram0_right_eq : splitChild? row23860Orientation.signs box23860_1_gram0_run0 0 0 1 11 (109151191377454) true = box23860_1_gram0_right := by decide +kernel

private def box23860_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_1_gram0_left.bind (run row23860Orientation.signs 23 0x73857532738575327385753273857532502121303210738521537532213032107385215321303210215321303210))).map Grid.toRows)
private def box23860_1_gram1_run0 : Option (Grid 12) := box23860_1_gram1_run0Rows.map Grid.ofRows
private theorem box23860_1_gram1_run0_eq : (box23860_1_gram0_left.bind (run row23860Orientation.signs 23 0x73857532738575327385753273857532502121303210738521537532213032107385215321303210215321303210)) = box23860_1_gram1_run0 := by decide +kernel

private theorem box23860_1_gram1_run : box23860_1_gram0_left.bind (run row23860Orientation.signs 23 0x73857532738575327385753273857532502121303210738521537532213032107385215321303210215321303210) = box23860_1_gram1_run0 :=
  box23860_1_gram1_run0_eq

private def box23860_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_1_gram1_run0 0 0 1 11 (61648127543458) false).map Grid.toRows)
private def box23860_1_gram1_left : Option (Grid 12) := box23860_1_gram1_leftRows.map Grid.ofRows
private theorem box23860_1_gram1_left_eq : splitChild? row23860Orientation.signs box23860_1_gram1_run0 0 0 1 11 (61648127543458) false = box23860_1_gram1_left := by decide +kernel

private def box23860_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_1_gram1_run0 0 0 1 11 (61648127543458) true).map Grid.toRows)
private def box23860_1_gram1_right : Option (Grid 12) := box23860_1_gram1_rightRows.map Grid.ofRows
private theorem box23860_1_gram1_right_eq : splitChild? row23860Orientation.signs box23860_1_gram1_run0 0 0 1 11 (61648127543458) true = box23860_1_gram1_right := by decide +kernel

private def box23860_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_1_gram1_left.bind (run row23860Orientation.signs 32 0x97a497539543734275327432432194603240213074a994a79586738597a4986397534253954365436342604295327532743286b154b14051923143215021869094603240213074a994a7738597a4b154619398539753425321539543924391436342604295327532743254b1405192314321502194609160324021307385b1546193986342532153914363426042753286b154b14051432150219460324021307385b154425321536042753254b143213240b154425354b1432142b561b4b15454b1b251))).map Grid.toRows)
private def box23860_1_gram2_run0 : Option (Grid 12) := box23860_1_gram2_run0Rows.map Grid.ofRows
private theorem box23860_1_gram2_run0_eq : (box23860_1_gram1_left.bind (run row23860Orientation.signs 32 0x97a497539543734275327432432194603240213074a994a79586738597a4986397534253954365436342604295327532743286b154b14051923143215021869094603240213074a994a7738597a4b154619398539753425321539543924391436342604295327532743254b1405192314321502194609160324021307385b1546193986342532153914363426042753286b154b14051432150219460324021307385b154425321536042753254b143213240b154425354b1432142b561b4b15454b1b251)) = box23860_1_gram2_run0 := by decide +kernel

private def box23860_1_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_1_gram2_run0.bind (run row23860Orientation.signs 32 0x97a497539543734275327432432194603240213074a994a79586738597a4986397534253954365436342604295327532743286b154b14051923143215021869094603240213074a994a7738597a4b154619398539753425321539543924391436342604295327532743254b1405192314321502194609160324021307385b15461939863))).map Grid.toRows)
private def box23860_1_gram2_run32 : Option (Grid 12) := box23860_1_gram2_run32Rows.map Grid.ofRows
private theorem box23860_1_gram2_run32_eq : (box23860_1_gram2_run0.bind (run row23860Orientation.signs 32 0x97a497539543734275327432432194603240213074a994a79586738597a4986397534253954365436342604295327532743286b154b14051923143215021869094603240213074a994a7738597a4b154619398539753425321539543924391436342604295327532743254b1405192314321502194609160324021307385b15461939863)) = box23860_1_gram2_run32 := by decide +kernel

private def box23860_1_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_1_gram2_run32.bind (run row23860Orientation.signs 32 0x97a497539543734275327432432194603240213074a994a79586738597a4986397534253954365436342604295327532743286b154b14051923143215021869094603240))).map Grid.toRows)
private def box23860_1_gram2_run64 : Option (Grid 12) := box23860_1_gram2_run64Rows.map Grid.ofRows
private theorem box23860_1_gram2_run64_eq : (box23860_1_gram2_run32.bind (run row23860Orientation.signs 32 0x97a497539543734275327432432194603240213074a994a79586738597a4986397534253954365436342604295327532743286b154b14051923143215021869094603240)) = box23860_1_gram2_run64 := by decide +kernel

private def box23860_1_gram2_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_1_gram2_run64.bind (run row23860Orientation.signs 2 0x97a49753))).map Grid.toRows)
private def box23860_1_gram2_run96 : Option (Grid 12) := box23860_1_gram2_run96Rows.map Grid.ofRows
private theorem box23860_1_gram2_run96_eq : (box23860_1_gram2_run64.bind (run row23860Orientation.signs 2 0x97a49753)) = box23860_1_gram2_run96 := by decide +kernel

private theorem box23860_1_gram2_run : box23860_1_gram1_left.bind (run row23860Orientation.signs 98 0x97a497539543734275327432432194603240213074a994a79586738597a4986397534253954365436342604295327532743286b154b14051923143215021869094603240213074a994a7738597a4b154619398539753425321539543924391436342604295327532743254b1405192314321502194609160324021307385b1546193986342532153914363426042753286b154b14051432150219460324021307385b154425321536042753254b143213240b154425354b1432142b561b4b15454b1b251) = box23860_1_gram2_run96 :=
  run_from_eq row23860Orientation.signs 32 66 0x97a497539543734275327432432194603240213074a994a79586738597a4986397534253954365436342604295327532743286b154b14051923143215021869094603240213074a994a7738597a4b154619398539753425321539543924391436342604295327532743254b1405192314321502194609160324021307385b1546193986342532153914363426042753286b154b14051432150219460324021307385b154425321536042753254b143213240b154425354b1432142b561b4b15454b1b251 box23860_1_gram2_run0_eq (run_from_eq row23860Orientation.signs 32 34 0x97a497539543734275327432432194603240213074a994a79586738597a4986397534253954365436342604295327532743286b154b14051923143215021869094603240213074a994a7738597a4b154619398539753425321539543924391436342604295327532743254b1405192314321502194609160324021307385b15461939863 box23860_1_gram2_run32_eq (run_from_eq row23860Orientation.signs 32 2 0x97a497539543734275327432432194603240213074a994a79586738597a4986397534253954365436342604295327532743286b154b14051923143215021869094603240 box23860_1_gram2_run64_eq (box23860_1_gram2_run96_eq)))

def box23860_1_gram2 : Tree 12 := .close 98 0x97a497539543734275327432432194603240213074a994a79586738597a4986397534253954365436342604295327532743286b154b14051923143215021869094603240213074a994a7738597a4b154619398539753425321539543924391436342604295327532743254b1405192314321502194609160324021307385b1546193986342532153914363426042753286b154b14051432150219460324021307385b154425321536042753254b143213240b154425354b1432142b561b4b15454b1b251
private theorem box23860_1_gram2_checked : box23860_1_gram2.checkToFrom row23860Orientation.signs (fun _ => false) box23860_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box23860_1_gram2_run (by decide +kernel)

private def box23860_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_1_gram1_right.bind (run row23860Orientation.signs 2 0x845154b1))).map Grid.toRows)
private def box23860_1_gram3_run0 : Option (Grid 12) := box23860_1_gram3_run0Rows.map Grid.ofRows
private theorem box23860_1_gram3_run0_eq : (box23860_1_gram1_right.bind (run row23860Orientation.signs 2 0x845154b1)) = box23860_1_gram3_run0 := by decide +kernel

private theorem box23860_1_gram3_run : box23860_1_gram1_right.bind (run row23860Orientation.signs 2 0x845154b1) = box23860_1_gram3_run0 :=
  box23860_1_gram3_run0_eq

private def box23860_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_1_gram3_run0 0 0 0 5 (162717787841658) false).map Grid.toRows)
private def box23860_1_gram3_left : Option (Grid 12) := box23860_1_gram3_leftRows.map Grid.ofRows
private theorem box23860_1_gram3_left_eq : splitChild? row23860Orientation.signs box23860_1_gram3_run0 0 0 0 5 (162717787841658) false = box23860_1_gram3_left := by decide +kernel

private def box23860_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_1_gram3_run0 0 0 0 5 (162717787841658) true).map Grid.toRows)
private def box23860_1_gram3_right : Option (Grid 12) := box23860_1_gram3_rightRows.map Grid.ofRows
private theorem box23860_1_gram3_right_eq : splitChild? row23860Orientation.signs box23860_1_gram3_run0 0 0 0 5 (162717787841658) true = box23860_1_gram3_right := by decide +kernel

private def box23860_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_1_gram3_left.bind (run row23860Orientation.signs 32 0x7432437142607340714074204210321074a994a797a49753745370539562605295327532713270329231432194609260426091606540614021305310321061b5738560527532425140515021215065405310))).map Grid.toRows)
private def box23860_1_gram4_run0 : Option (Grid 12) := box23860_1_gram4_run0Rows.map Grid.ofRows
private theorem box23860_1_gram4_run0_eq : (box23860_1_gram3_left.bind (run row23860Orientation.signs 32 0x7432437142607340714074204210321074a994a797a49753745370539562605295327532713270329231432194609260426091606540614021305310321061b5738560527532425140515021215065405310)) = box23860_1_gram4_run0 := by decide +kernel

private def box23860_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_1_gram4_run0.bind (run row23860Orientation.signs 9 0x7432437142607340714074204210321074a9))).map Grid.toRows)
private def box23860_1_gram4_run32 : Option (Grid 12) := box23860_1_gram4_run32Rows.map Grid.ofRows
private theorem box23860_1_gram4_run32_eq : (box23860_1_gram4_run0.bind (run row23860Orientation.signs 9 0x7432437142607340714074204210321074a9)) = box23860_1_gram4_run32 := by decide +kernel

private theorem box23860_1_gram4_run : box23860_1_gram3_left.bind (run row23860Orientation.signs 41 0x7432437142607340714074204210321074a994a797a49753745370539562605295327532713270329231432194609260426091606540614021305310321061b5738560527532425140515021215065405310) = box23860_1_gram4_run32 :=
  run_from_eq row23860Orientation.signs 32 9 0x7432437142607340714074204210321074a994a797a49753745370539562605295327532713270329231432194609260426091606540614021305310321061b5738560527532425140515021215065405310 box23860_1_gram4_run0_eq (box23860_1_gram4_run32_eq)

def box23860_1_gram4 : Tree 12 := .close 41 0x7432437142607340714074204210321074a994a797a49753745370539562605295327532713270329231432194609260426091606540614021305310321061b5738560527532425140515021215065405310
private theorem box23860_1_gram4_checked : box23860_1_gram4.checkToFrom row23860Orientation.signs (fun _ => false) box23860_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box23860_1_gram4_run (by decide +kernel)

private def box23860_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_1_gram3_right.bind (run row23860Orientation.signs 1 0x4251))).map Grid.toRows)
private def box23860_1_gram5_run0 : Option (Grid 12) := box23860_1_gram5_run0Rows.map Grid.ofRows
private theorem box23860_1_gram5_run0_eq : (box23860_1_gram3_right.bind (run row23860Orientation.signs 1 0x4251)) = box23860_1_gram5_run0 := by decide +kernel

private theorem box23860_1_gram5_run : box23860_1_gram3_right.bind (run row23860Orientation.signs 1 0x4251) = box23860_1_gram5_run0 :=
  box23860_1_gram5_run0_eq

private def box23860_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_1_gram5_run0 0 0 1 11 (85399659460456) false).map Grid.toRows)
private def box23860_1_gram5_left : Option (Grid 12) := box23860_1_gram5_leftRows.map Grid.ofRows
private theorem box23860_1_gram5_left_eq : splitChild? row23860Orientation.signs box23860_1_gram5_run0 0 0 1 11 (85399659460456) false = box23860_1_gram5_left := by decide +kernel

private def box23860_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_1_gram5_run0 0 0 1 11 (85399659460456) true).map Grid.toRows)
private def box23860_1_gram5_right : Option (Grid 12) := box23860_1_gram5_rightRows.map Grid.ofRows
private theorem box23860_1_gram5_right_eq : splitChild? row23860Orientation.signs box23860_1_gram5_run0 0 0 1 11 (85399659460456) true = box23860_1_gram5_right := by decide +kernel

private def box23860_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_1_gram5_left.bind (run row23860Orientation.signs 6 0x4321b3104385425354b1b051))).map Grid.toRows)
private def box23860_1_gram6_run0 : Option (Grid 12) := box23860_1_gram6_run0Rows.map Grid.ofRows
private theorem box23860_1_gram6_run0_eq : (box23860_1_gram5_left.bind (run row23860Orientation.signs 6 0x4321b3104385425354b1b051)) = box23860_1_gram6_run0 := by decide +kernel

private theorem box23860_1_gram6_run : box23860_1_gram5_left.bind (run row23860Orientation.signs 6 0x4321b3104385425354b1b051) = box23860_1_gram6_run0 :=
  box23860_1_gram6_run0_eq

private def box23860_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_1_gram6_run0 0 0 0 5 (183437553443552) false).map Grid.toRows)
private def box23860_1_gram6_left : Option (Grid 12) := box23860_1_gram6_leftRows.map Grid.ofRows
private theorem box23860_1_gram6_left_eq : splitChild? row23860Orientation.signs box23860_1_gram6_run0 0 0 0 5 (183437553443552) false = box23860_1_gram6_left := by decide +kernel

private def box23860_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_1_gram6_run0 0 0 0 5 (183437553443552) true).map Grid.toRows)
private def box23860_1_gram6_right : Option (Grid 12) := box23860_1_gram6_rightRows.map Grid.ofRows
private theorem box23860_1_gram6_right_eq : splitChild? row23860Orientation.signs box23860_1_gram6_run0 0 0 0 5 (183437553443552) true = box23860_1_gram6_right := by decide +kernel

private def box23860_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_1_gram6_left.bind (run row23860Orientation.signs 32 0x74a994a797a497537453753274a994a7738597a49753745395627532923191b0b96094606540213032107385215360527532654021303210738543514051215095305310))).map Grid.toRows)
private def box23860_1_gram7_run0 : Option (Grid 12) := box23860_1_gram7_run0Rows.map Grid.ofRows
private theorem box23860_1_gram7_run0_eq : (box23860_1_gram6_left.bind (run row23860Orientation.signs 32 0x74a994a797a497537453753274a994a7738597a49753745395627532923191b0b96094606540213032107385215360527532654021303210738543514051215095305310)) = box23860_1_gram7_run0 := by decide +kernel

private def box23860_1_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_1_gram7_run0.bind (run row23860Orientation.signs 2 0x74a994a7))).map Grid.toRows)
private def box23860_1_gram7_run32 : Option (Grid 12) := box23860_1_gram7_run32Rows.map Grid.ofRows
private theorem box23860_1_gram7_run32_eq : (box23860_1_gram7_run0.bind (run row23860Orientation.signs 2 0x74a994a7)) = box23860_1_gram7_run32 := by decide +kernel

private theorem box23860_1_gram7_run : box23860_1_gram6_left.bind (run row23860Orientation.signs 34 0x74a994a797a497537453753274a994a7738597a49753745395627532923191b0b96094606540213032107385215360527532654021303210738543514051215095305310) = box23860_1_gram7_run32 :=
  run_from_eq row23860Orientation.signs 32 2 0x74a994a797a497537453753274a994a7738597a49753745395627532923191b0b96094606540213032107385215360527532654021303210738543514051215095305310 box23860_1_gram7_run0_eq (box23860_1_gram7_run32_eq)

def box23860_1_gram7 : Tree 12 := .close 34 0x74a994a797a497537453753274a994a7738597a49753745395627532923191b0b96094606540213032107385215360527532654021303210738543514051215095305310
private theorem box23860_1_gram7_checked : box23860_1_gram7.checkToFrom row23860Orientation.signs (fun _ => false) box23860_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box23860_1_gram7_run (by decide +kernel)

private def box23860_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_1_gram6_right.bind (run row23860Orientation.signs 10 0x7385953191b0b96094604351b051405195305310))).map Grid.toRows)
private def box23860_1_gram8_run0 : Option (Grid 12) := box23860_1_gram8_run0Rows.map Grid.ofRows
private theorem box23860_1_gram8_run0_eq : (box23860_1_gram6_right.bind (run row23860Orientation.signs 10 0x7385953191b0b96094604351b051405195305310)) = box23860_1_gram8_run0 := by decide +kernel

private theorem box23860_1_gram8_run : box23860_1_gram6_right.bind (run row23860Orientation.signs 10 0x7385953191b0b96094604351b051405195305310) = box23860_1_gram8_run0 :=
  box23860_1_gram8_run0_eq

private def box23860_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_1_gram8_run0 0 0 1 11 (73523893501957) false).map Grid.toRows)
private def box23860_1_gram8_left : Option (Grid 12) := box23860_1_gram8_leftRows.map Grid.ofRows
private theorem box23860_1_gram8_left_eq : splitChild? row23860Orientation.signs box23860_1_gram8_run0 0 0 1 11 (73523893501957) false = box23860_1_gram8_left := by decide +kernel

private def box23860_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_1_gram8_run0 0 0 1 11 (73523893501957) true).map Grid.toRows)
private def box23860_1_gram8_right : Option (Grid 12) := box23860_1_gram8_rightRows.map Grid.ofRows
private theorem box23860_1_gram8_right_eq : splitChild? row23860Orientation.signs box23860_1_gram8_run0 0 0 1 11 (73523893501957) true = box23860_1_gram8_right := by decide +kernel

private def box23860_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_1_gram8_left.bind (run row23860Orientation.signs 21 0x5397958797a4743298b1435194b0b960324074a994a797a498b397537453425395b154b1b351b05191b0))).map Grid.toRows)
private def box23860_1_gram9_run0 : Option (Grid 12) := box23860_1_gram9_run0Rows.map Grid.ofRows
private theorem box23860_1_gram9_run0_eq : (box23860_1_gram8_left.bind (run row23860Orientation.signs 21 0x5397958797a4743298b1435194b0b960324074a994a797a498b397537453425395b154b1b351b05191b0)) = box23860_1_gram9_run0 := by decide +kernel

private theorem box23860_1_gram9_run : box23860_1_gram8_left.bind (run row23860Orientation.signs 21 0x5397958797a4743298b1435194b0b960324074a994a797a498b397537453425395b154b1b351b05191b0) = box23860_1_gram9_run0 :=
  box23860_1_gram9_run0_eq

def box23860_1_gram9 : Tree 12 := .close 21 0x5397958797a4743298b1435194b0b960324074a994a797a498b397537453425395b154b1b351b05191b0
private theorem box23860_1_gram9_checked : box23860_1_gram9.checkToFrom row23860Orientation.signs (fun _ => false) box23860_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box23860_1_gram9_run (by decide +kernel)

private def box23860_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_1_gram8_right.bind (run row23860Orientation.signs 20 0x74a994a797a49753745375324351954194b091b0b960324094a797a4975374534253954354b1b051))).map Grid.toRows)
private def box23860_1_gram10_run0 : Option (Grid 12) := box23860_1_gram10_run0Rows.map Grid.ofRows
private theorem box23860_1_gram10_run0_eq : (box23860_1_gram8_right.bind (run row23860Orientation.signs 20 0x74a994a797a49753745375324351954194b091b0b960324094a797a4975374534253954354b1b051)) = box23860_1_gram10_run0 := by decide +kernel

private theorem box23860_1_gram10_run : box23860_1_gram8_right.bind (run row23860Orientation.signs 20 0x74a994a797a49753745375324351954194b091b0b960324094a797a4975374534253954354b1b051) = box23860_1_gram10_run0 :=
  box23860_1_gram10_run0_eq

def box23860_1_gram10 : Tree 12 := .close 20 0x74a994a797a49753745375324351954194b091b0b960324094a797a4975374534253954354b1b051
private theorem box23860_1_gram10_checked : box23860_1_gram10.checkToFrom row23860Orientation.signs (fun _ => false) box23860_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box23860_1_gram10_run (by decide +kernel)

def box23860_1_gram8 : Tree 12 := .split 10 0x7385953191b0b96094604351b051405195305310 1 11 (73523893501957) box23860_1_gram9 box23860_1_gram10
private theorem box23860_1_gram8_checked : box23860_1_gram8.checkToFrom row23860Orientation.signs (fun _ => false) box23860_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box23860_1_gram8_run box23860_1_gram8_left_eq box23860_1_gram8_right_eq box23860_1_gram9_checked box23860_1_gram10_checked

def box23860_1_gram6 : Tree 12 := .split 6 0x4321b3104385425354b1b051 0 5 (183437553443552) box23860_1_gram7 box23860_1_gram8
private theorem box23860_1_gram6_checked : box23860_1_gram6.checkToFrom row23860Orientation.signs (fun _ => false) box23860_1_gram5_left = true :=
  Tree.checkToFrom_split_eq box23860_1_gram6_run box23860_1_gram6_left_eq box23860_1_gram6_right_eq box23860_1_gram7_checked box23860_1_gram8_checked

private def box23860_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_1_gram5_right.bind (run row23860Orientation.signs 3 0x4381405154b1))).map Grid.toRows)
private def box23860_1_gram11_run0 : Option (Grid 12) := box23860_1_gram11_run0Rows.map Grid.ofRows
private theorem box23860_1_gram11_run0_eq : (box23860_1_gram5_right.bind (run row23860Orientation.signs 3 0x4381405154b1)) = box23860_1_gram11_run0 := by decide +kernel

private theorem box23860_1_gram11_run : box23860_1_gram5_right.bind (run row23860Orientation.signs 3 0x4381405154b1) = box23860_1_gram11_run0 :=
  box23860_1_gram11_run0_eq

private def box23860_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_1_gram11_run0 0 0 0 5 (183437553443552) false).map Grid.toRows)
private def box23860_1_gram11_left : Option (Grid 12) := box23860_1_gram11_leftRows.map Grid.ofRows
private theorem box23860_1_gram11_left_eq : splitChild? row23860Orientation.signs box23860_1_gram11_run0 0 0 0 5 (183437553443552) false = box23860_1_gram11_left := by decide +kernel

private def box23860_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_1_gram11_run0 0 0 0 5 (183437553443552) true).map Grid.toRows)
private def box23860_1_gram11_right : Option (Grid 12) := box23860_1_gram11_rightRows.map Grid.ofRows
private theorem box23860_1_gram11_right_eq : splitChild? row23860Orientation.signs box23860_1_gram11_run0 0 0 0 5 (183437553443552) true = box23860_1_gram11_right := by decide +kernel

private def box23860_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_1_gram11_left.bind (run row23860Orientation.signs 32 0x74a994a797a4975374539562753292312130321074a994a7738597a49753745321539562753292319460916061402130321061b5738521536052753243514051654095305310))).map Grid.toRows)
private def box23860_1_gram12_run0 : Option (Grid 12) := box23860_1_gram12_run0Rows.map Grid.ofRows
private theorem box23860_1_gram12_run0_eq : (box23860_1_gram11_left.bind (run row23860Orientation.signs 32 0x74a994a797a4975374539562753292312130321074a994a7738597a49753745321539562753292319460916061402130321061b5738521536052753243514051654095305310)) = box23860_1_gram12_run0 := by decide +kernel

private def box23860_1_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_1_gram12_run0.bind (run row23860Orientation.signs 3 0x74a994a797a4))).map Grid.toRows)
private def box23860_1_gram12_run32 : Option (Grid 12) := box23860_1_gram12_run32Rows.map Grid.ofRows
private theorem box23860_1_gram12_run32_eq : (box23860_1_gram12_run0.bind (run row23860Orientation.signs 3 0x74a994a797a4)) = box23860_1_gram12_run32 := by decide +kernel

private theorem box23860_1_gram12_run : box23860_1_gram11_left.bind (run row23860Orientation.signs 35 0x74a994a797a4975374539562753292312130321074a994a7738597a49753745321539562753292319460916061402130321061b5738521536052753243514051654095305310) = box23860_1_gram12_run32 :=
  run_from_eq row23860Orientation.signs 32 3 0x74a994a797a4975374539562753292312130321074a994a7738597a49753745321539562753292319460916061402130321061b5738521536052753243514051654095305310 box23860_1_gram12_run0_eq (box23860_1_gram12_run32_eq)

def box23860_1_gram12 : Tree 12 := .close 35 0x74a994a797a4975374539562753292312130321074a994a7738597a49753745321539562753292319460916061402130321061b5738521536052753243514051654095305310
private theorem box23860_1_gram12_checked : box23860_1_gram12.checkToFrom row23860Orientation.signs (fun _ => false) box23860_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box23860_1_gram12_run (by decide +kernel)

private def box23860_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_1_gram11_right.bind (run row23860Orientation.signs 11 0x7385753294b0b960321021534351b051215095305310))).map Grid.toRows)
private def box23860_1_gram13_run0 : Option (Grid 12) := box23860_1_gram13_run0Rows.map Grid.ofRows
private theorem box23860_1_gram13_run0_eq : (box23860_1_gram11_right.bind (run row23860Orientation.signs 11 0x7385753294b0b960321021534351b051215095305310)) = box23860_1_gram13_run0 := by decide +kernel

private theorem box23860_1_gram13_run : box23860_1_gram11_right.bind (run row23860Orientation.signs 11 0x7385753294b0b960321021534351b051215095305310) = box23860_1_gram13_run0 :=
  box23860_1_gram13_run0_eq

private def box23860_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_1_gram13_run0 0 0 1 11 (97275425418955) false).map Grid.toRows)
private def box23860_1_gram13_left : Option (Grid 12) := box23860_1_gram13_leftRows.map Grid.ofRows
private theorem box23860_1_gram13_left_eq : splitChild? row23860Orientation.signs box23860_1_gram13_run0 0 0 1 11 (97275425418955) false = box23860_1_gram13_left := by decide +kernel

private def box23860_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_1_gram13_run0 0 0 1 11 (97275425418955) true).map Grid.toRows)
private def box23860_1_gram13_right : Option (Grid 12) := box23860_1_gram13_rightRows.map Grid.ofRows
private theorem box23860_1_gram13_right_eq : splitChild? row23860Orientation.signs box23860_1_gram13_run0 0 0 1 11 (97275425418955) true = box23860_1_gram13_right := by decide +kernel

private def box23860_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_1_gram13_left.bind (run row23860Orientation.signs 20 0x94a797a49753745343519541953194b091b0b96074a994a797a497537453753254b1b051954191b0))).map Grid.toRows)
private def box23860_1_gram14_run0 : Option (Grid 12) := box23860_1_gram14_run0Rows.map Grid.ofRows
private theorem box23860_1_gram14_run0_eq : (box23860_1_gram13_left.bind (run row23860Orientation.signs 20 0x94a797a49753745343519541953194b091b0b96074a994a797a497537453753254b1b051954191b0)) = box23860_1_gram14_run0 := by decide +kernel

private theorem box23860_1_gram14_run : box23860_1_gram13_left.bind (run row23860Orientation.signs 20 0x94a797a49753745343519541953194b091b0b96074a994a797a497537453753254b1b051954191b0) = box23860_1_gram14_run0 :=
  box23860_1_gram14_run0_eq

def box23860_1_gram14 : Tree 12 := .close 20 0x94a797a49753745343519541953194b091b0b96074a994a797a497537453753254b1b051954191b0
private theorem box23860_1_gram14_checked : box23860_1_gram14.checkToFrom row23860Orientation.signs (fun _ => false) box23860_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box23860_1_gram14_run (by decide +kernel)

private def box23860_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_1_gram13_right.bind (run row23860Orientation.signs 12 0x74a994a797a4975374534351954194b091b0b96054b1b051))).map Grid.toRows)
private def box23860_1_gram15_run0 : Option (Grid 12) := box23860_1_gram15_run0Rows.map Grid.ofRows
private theorem box23860_1_gram15_run0_eq : (box23860_1_gram13_right.bind (run row23860Orientation.signs 12 0x74a994a797a4975374534351954194b091b0b96054b1b051)) = box23860_1_gram15_run0 := by decide +kernel

private theorem box23860_1_gram15_run : box23860_1_gram13_right.bind (run row23860Orientation.signs 12 0x74a994a797a4975374534351954194b091b0b96054b1b051) = box23860_1_gram15_run0 :=
  box23860_1_gram15_run0_eq

def box23860_1_gram15 : Tree 12 := .close 12 0x74a994a797a4975374534351954194b091b0b96054b1b051
private theorem box23860_1_gram15_checked : box23860_1_gram15.checkToFrom row23860Orientation.signs (fun _ => false) box23860_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box23860_1_gram15_run (by decide +kernel)

def box23860_1_gram13 : Tree 12 := .split 11 0x7385753294b0b960321021534351b051215095305310 1 11 (97275425418955) box23860_1_gram14 box23860_1_gram15
private theorem box23860_1_gram13_checked : box23860_1_gram13.checkToFrom row23860Orientation.signs (fun _ => false) box23860_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box23860_1_gram13_run box23860_1_gram13_left_eq box23860_1_gram13_right_eq box23860_1_gram14_checked box23860_1_gram15_checked

def box23860_1_gram11 : Tree 12 := .split 3 0x4381405154b1 0 5 (183437553443552) box23860_1_gram12 box23860_1_gram13
private theorem box23860_1_gram11_checked : box23860_1_gram11.checkToFrom row23860Orientation.signs (fun _ => false) box23860_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box23860_1_gram11_run box23860_1_gram11_left_eq box23860_1_gram11_right_eq box23860_1_gram12_checked box23860_1_gram13_checked

def box23860_1_gram5 : Tree 12 := .split 1 0x4251 1 11 (85399659460456) box23860_1_gram6 box23860_1_gram11
private theorem box23860_1_gram5_checked : box23860_1_gram5.checkToFrom row23860Orientation.signs (fun _ => false) box23860_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box23860_1_gram5_run box23860_1_gram5_left_eq box23860_1_gram5_right_eq box23860_1_gram6_checked box23860_1_gram11_checked

def box23860_1_gram3 : Tree 12 := .split 2 0x845154b1 0 5 (162717787841658) box23860_1_gram4 box23860_1_gram5
private theorem box23860_1_gram3_checked : box23860_1_gram3.checkToFrom row23860Orientation.signs (fun _ => false) box23860_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box23860_1_gram3_run box23860_1_gram3_left_eq box23860_1_gram3_right_eq box23860_1_gram4_checked box23860_1_gram5_checked

def box23860_1_gram1 : Tree 12 := .split 23 0x73857532738575327385753273857532502121303210738521537532213032107385215321303210215321303210 1 11 (61648127543458) box23860_1_gram2 box23860_1_gram3
private theorem box23860_1_gram1_checked : box23860_1_gram1.checkToFrom row23860Orientation.signs (fun _ => false) box23860_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box23860_1_gram1_run box23860_1_gram1_left_eq box23860_1_gram1_right_eq box23860_1_gram2_checked box23860_1_gram3_checked

private def box23860_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_1_gram0_right.bind (run row23860Orientation.signs 9 0x502132107385215321303210215321303210))).map Grid.toRows)
private def box23860_1_gram16_run0 : Option (Grid 12) := box23860_1_gram16_run0Rows.map Grid.ofRows
private theorem box23860_1_gram16_run0_eq : (box23860_1_gram0_right.bind (run row23860Orientation.signs 9 0x502132107385215321303210215321303210)) = box23860_1_gram16_run0 := by decide +kernel

private theorem box23860_1_gram16_run : box23860_1_gram0_right.bind (run row23860Orientation.signs 9 0x502132107385215321303210215321303210) = box23860_1_gram16_run0 :=
  box23860_1_gram16_run0_eq

private def box23860_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_1_gram16_run0 0 0 1 11 (156654255211450) false).map Grid.toRows)
private def box23860_1_gram16_left : Option (Grid 12) := box23860_1_gram16_leftRows.map Grid.ofRows
private theorem box23860_1_gram16_left_eq : splitChild? row23860Orientation.signs box23860_1_gram16_run0 0 0 1 11 (156654255211450) false = box23860_1_gram16_left := by decide +kernel

private def box23860_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_1_gram16_run0 0 0 1 11 (156654255211450) true).map Grid.toRows)
private def box23860_1_gram16_right : Option (Grid 12) := box23860_1_gram16_rightRows.map Grid.ofRows
private theorem box23860_1_gram16_right_eq : splitChild? row23860Orientation.signs box23860_1_gram16_run0 0 0 1 11 (156654255211450) true = box23860_1_gram16_right := by decide +kernel

private def box23860_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_1_gram16_left.bind (run row23860Orientation.signs 8 0x95b6b960b06161b561b0654054b1b051))).map Grid.toRows)
private def box23860_1_gram17_run0 : Option (Grid 12) := box23860_1_gram17_run0Rows.map Grid.ofRows
private theorem box23860_1_gram17_run0_eq : (box23860_1_gram16_left.bind (run row23860Orientation.signs 8 0x95b6b960b06161b561b0654054b1b051)) = box23860_1_gram17_run0 := by decide +kernel

private theorem box23860_1_gram17_run : box23860_1_gram16_left.bind (run row23860Orientation.signs 8 0x95b6b960b06161b561b0654054b1b051) = box23860_1_gram17_run0 :=
  box23860_1_gram17_run0_eq

private def box23860_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_1_gram17_run0 0 0 0 5 (162717787841658) false).map Grid.toRows)
private def box23860_1_gram17_left : Option (Grid 12) := box23860_1_gram17_leftRows.map Grid.ofRows
private theorem box23860_1_gram17_left_eq : splitChild? row23860Orientation.signs box23860_1_gram17_run0 0 0 0 5 (162717787841658) false = box23860_1_gram17_left := by decide +kernel

private def box23860_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_1_gram17_run0 0 0 0 5 (162717787841658) true).map Grid.toRows)
private def box23860_1_gram17_right : Option (Grid 12) := box23860_1_gram17_rightRows.map Grid.ofRows
private theorem box23860_1_gram17_right_eq : splitChild? row23860Orientation.signs box23860_1_gram17_run0 0 0 0 5 (162717787841658) true = box23860_1_gram17_right := by decide +kernel

private def box23860_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_1_gram17_left.bind (run row23860Orientation.signs 21 0x94a797a49753745375324321956094604260654021304310321073856052753240515460215065405310))).map Grid.toRows)
private def box23860_1_gram18_run0 : Option (Grid 12) := box23860_1_gram18_run0Rows.map Grid.ofRows
private theorem box23860_1_gram18_run0_eq : (box23860_1_gram17_left.bind (run row23860Orientation.signs 21 0x94a797a49753745375324321956094604260654021304310321073856052753240515460215065405310)) = box23860_1_gram18_run0 := by decide +kernel

private theorem box23860_1_gram18_run : box23860_1_gram17_left.bind (run row23860Orientation.signs 21 0x94a797a49753745375324321956094604260654021304310321073856052753240515460215065405310) = box23860_1_gram18_run0 :=
  box23860_1_gram18_run0_eq

def box23860_1_gram18 : Tree 12 := .close 21 0x94a797a49753745375324321956094604260654021304310321073856052753240515460215065405310
private theorem box23860_1_gram18_checked : box23860_1_gram18.checkToFrom row23860Orientation.signs (fun _ => false) box23860_1_gram17_left = true :=
  Tree.checkToFrom_close_eq box23860_1_gram18_run (by decide +kernel)

private def box23860_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_1_gram17_right.bind (run row23860Orientation.signs 23 0x321073852153753221303210738521537532213032107385215375322130321073852153753261b5654095305310))).map Grid.toRows)
private def box23860_1_gram19_run0 : Option (Grid 12) := box23860_1_gram19_run0Rows.map Grid.ofRows
private theorem box23860_1_gram19_run0_eq : (box23860_1_gram17_right.bind (run row23860Orientation.signs 23 0x321073852153753221303210738521537532213032107385215375322130321073852153753261b5654095305310)) = box23860_1_gram19_run0 := by decide +kernel

private theorem box23860_1_gram19_run : box23860_1_gram17_right.bind (run row23860Orientation.signs 23 0x321073852153753221303210738521537532213032107385215375322130321073852153753261b5654095305310) = box23860_1_gram19_run0 :=
  box23860_1_gram19_run0_eq

private def box23860_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_1_gram19_run0 0 0 1 11 (132902723294452) false).map Grid.toRows)
private def box23860_1_gram19_left : Option (Grid 12) := box23860_1_gram19_leftRows.map Grid.ofRows
private theorem box23860_1_gram19_left_eq : splitChild? row23860Orientation.signs box23860_1_gram19_run0 0 0 1 11 (132902723294452) false = box23860_1_gram19_left := by decide +kernel

private def box23860_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_1_gram19_run0 0 0 1 11 (132902723294452) true).map Grid.toRows)
private def box23860_1_gram19_right : Option (Grid 12) := box23860_1_gram19_rightRows.map Grid.ofRows
private theorem box23860_1_gram19_right_eq : splitChild? row23860Orientation.signs box23860_1_gram19_run0 0 0 1 11 (132902723294452) true = box23860_1_gram19_right := by decide +kernel

private def box23860_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_1_gram19_left.bind (run row23860Orientation.signs 13 0x94b061b5738575324251405143b0b96065407385753254b1b051))).map Grid.toRows)
private def box23860_1_gram20_run0 : Option (Grid 12) := box23860_1_gram20_run0Rows.map Grid.ofRows
private theorem box23860_1_gram20_run0_eq : (box23860_1_gram19_left.bind (run row23860Orientation.signs 13 0x94b061b5738575324251405143b0b96065407385753254b1b051)) = box23860_1_gram20_run0 := by decide +kernel

private theorem box23860_1_gram20_run : box23860_1_gram19_left.bind (run row23860Orientation.signs 13 0x94b061b5738575324251405143b0b96065407385753254b1b051) = box23860_1_gram20_run0 :=
  box23860_1_gram20_run0_eq

private def box23860_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_1_gram20_run0 0 0 0 5 (183437553443552) false).map Grid.toRows)
private def box23860_1_gram20_left : Option (Grid 12) := box23860_1_gram20_leftRows.map Grid.ofRows
private theorem box23860_1_gram20_left_eq : splitChild? row23860Orientation.signs box23860_1_gram20_run0 0 0 0 5 (183437553443552) false = box23860_1_gram20_left := by decide +kernel

private def box23860_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_1_gram20_run0 0 0 0 5 (183437553443552) true).map Grid.toRows)
private def box23860_1_gram20_right : Option (Grid 12) := box23860_1_gram20_rightRows.map Grid.ofRows
private theorem box23860_1_gram20_right_eq : splitChild? row23860Orientation.signs box23860_1_gram20_run0 0 0 0 5 (183437553443552) true = box23860_1_gram20_right := by decide +kernel

private def box23860_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_1_gram20_left.bind (run row23860Orientation.signs 31 0x74a994a797a49753745395627532432194b092b0b9609460426095402130321021b57385b253215360527532b261b3514351b251b0514051215065405310))).map Grid.toRows)
private def box23860_1_gram21_run0 : Option (Grid 12) := box23860_1_gram21_run0Rows.map Grid.ofRows
private theorem box23860_1_gram21_run0_eq : (box23860_1_gram20_left.bind (run row23860Orientation.signs 31 0x74a994a797a49753745395627532432194b092b0b9609460426095402130321021b57385b253215360527532b261b3514351b251b0514051215065405310)) = box23860_1_gram21_run0 := by decide +kernel

private theorem box23860_1_gram21_run : box23860_1_gram20_left.bind (run row23860Orientation.signs 31 0x74a994a797a49753745395627532432194b092b0b9609460426095402130321021b57385b253215360527532b261b3514351b251b0514051215065405310) = box23860_1_gram21_run0 :=
  box23860_1_gram21_run0_eq

def box23860_1_gram21 : Tree 12 := .close 31 0x74a994a797a49753745395627532432194b092b0b9609460426095402130321021b57385b253215360527532b261b3514351b251b0514051215065405310
private theorem box23860_1_gram21_checked : box23860_1_gram21.checkToFrom row23860Orientation.signs (fun _ => false) box23860_1_gram20_left = true :=
  Tree.checkToFrom_close_eq box23860_1_gram21_run (by decide +kernel)

private def box23860_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_1_gram20_right.bind (run row23860Orientation.signs 19 0x94a797a474a994a797a497537453956294b092b0b960b253b261b3514351b251b05195305310))).map Grid.toRows)
private def box23860_1_gram22_run0 : Option (Grid 12) := box23860_1_gram22_run0Rows.map Grid.ofRows
private theorem box23860_1_gram22_run0_eq : (box23860_1_gram20_right.bind (run row23860Orientation.signs 19 0x94a797a474a994a797a497537453956294b092b0b960b253b261b3514351b251b05195305310)) = box23860_1_gram22_run0 := by decide +kernel

private theorem box23860_1_gram22_run : box23860_1_gram20_right.bind (run row23860Orientation.signs 19 0x94a797a474a994a797a497537453956294b092b0b960b253b261b3514351b251b05195305310) = box23860_1_gram22_run0 :=
  box23860_1_gram22_run0_eq

def box23860_1_gram22 : Tree 12 := .close 19 0x94a797a474a994a797a497537453956294b092b0b960b253b261b3514351b251b05195305310
private theorem box23860_1_gram22_checked : box23860_1_gram22.checkToFrom row23860Orientation.signs (fun _ => false) box23860_1_gram20_right = true :=
  Tree.checkToFrom_close_eq box23860_1_gram22_run (by decide +kernel)

def box23860_1_gram20 : Tree 12 := .split 13 0x94b061b5738575324251405143b0b96065407385753254b1b051 0 5 (183437553443552) box23860_1_gram21 box23860_1_gram22
private theorem box23860_1_gram20_checked : box23860_1_gram20.checkToFrom row23860Orientation.signs (fun _ => false) box23860_1_gram19_left = true :=
  Tree.checkToFrom_split_eq box23860_1_gram20_run box23860_1_gram20_left_eq box23860_1_gram20_right_eq box23860_1_gram21_checked box23860_1_gram22_checked

private def box23860_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_1_gram19_right.bind (run row23860Orientation.signs 32 0x71545473745353724372735275327132754142314321321074a994a721b5738571b497a4975374539562b73275327132b261432192b0b96094609540321074a994a761b521b5738597a497537453b253215395627532b261b061b321432194b064b043b092b0426095406540321061b521b57385b253215365b27532b26143514251405194b061b0b960321061b521b57385b25365b2753254b1b261b351b251b051))).map Grid.toRows)
private def box23860_1_gram23_run0 : Option (Grid 12) := box23860_1_gram23_run0Rows.map Grid.ofRows
private theorem box23860_1_gram23_run0_eq : (box23860_1_gram19_right.bind (run row23860Orientation.signs 32 0x71545473745353724372735275327132754142314321321074a994a721b5738571b497a4975374539562b73275327132b261432192b0b96094609540321074a994a761b521b5738597a497537453b253215395627532b261b061b321432194b064b043b092b0426095406540321061b521b57385b253215365b27532b26143514251405194b061b0b960321061b521b57385b25365b2753254b1b261b351b251b051)) = box23860_1_gram23_run0 := by decide +kernel

private def box23860_1_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_1_gram23_run0.bind (run row23860Orientation.signs 32 0x71545473745353724372735275327132754142314321321074a994a721b5738571b497a4975374539562b73275327132b261432192b0b96094609540321074a994a761b521b5738597a497537453b253215395627532b261b061b321432194b064b0))).map Grid.toRows)
private def box23860_1_gram23_run32 : Option (Grid 12) := box23860_1_gram23_run32Rows.map Grid.ofRows
private theorem box23860_1_gram23_run32_eq : (box23860_1_gram23_run0.bind (run row23860Orientation.signs 32 0x71545473745353724372735275327132754142314321321074a994a721b5738571b497a4975374539562b73275327132b261432192b0b96094609540321074a994a761b521b5738597a497537453b253215395627532b261b061b321432194b064b0)) = box23860_1_gram23_run32 := by decide +kernel

private def box23860_1_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_1_gram23_run32.bind (run row23860Orientation.signs 17 0x71545473745353724372735275327132754142314321321074a994a721b5738571b4))).map Grid.toRows)
private def box23860_1_gram23_run64 : Option (Grid 12) := box23860_1_gram23_run64Rows.map Grid.ofRows
private theorem box23860_1_gram23_run64_eq : (box23860_1_gram23_run32.bind (run row23860Orientation.signs 17 0x71545473745353724372735275327132754142314321321074a994a721b5738571b4)) = box23860_1_gram23_run64 := by decide +kernel

private theorem box23860_1_gram23_run : box23860_1_gram19_right.bind (run row23860Orientation.signs 81 0x71545473745353724372735275327132754142314321321074a994a721b5738571b497a4975374539562b73275327132b261432192b0b96094609540321074a994a761b521b5738597a497537453b253215395627532b261b061b321432194b064b043b092b0426095406540321061b521b57385b253215365b27532b26143514251405194b061b0b960321061b521b57385b25365b2753254b1b261b351b251b051) = box23860_1_gram23_run64 :=
  run_from_eq row23860Orientation.signs 32 49 0x71545473745353724372735275327132754142314321321074a994a721b5738571b497a4975374539562b73275327132b261432192b0b96094609540321074a994a761b521b5738597a497537453b253215395627532b261b061b321432194b064b043b092b0426095406540321061b521b57385b253215365b27532b26143514251405194b061b0b960321061b521b57385b25365b2753254b1b261b351b251b051 box23860_1_gram23_run0_eq (run_from_eq row23860Orientation.signs 32 17 0x71545473745353724372735275327132754142314321321074a994a721b5738571b497a4975374539562b73275327132b261432192b0b96094609540321074a994a761b521b5738597a497537453b253215395627532b261b061b321432194b064b0 box23860_1_gram23_run32_eq (box23860_1_gram23_run64_eq))

def box23860_1_gram23 : Tree 12 := .close 81 0x71545473745353724372735275327132754142314321321074a994a721b5738571b497a4975374539562b73275327132b261432192b0b96094609540321074a994a761b521b5738597a497537453b253215395627532b261b061b321432194b064b043b092b0426095406540321061b521b57385b253215365b27532b26143514251405194b061b0b960321061b521b57385b25365b2753254b1b261b351b251b051
private theorem box23860_1_gram23_checked : box23860_1_gram23.checkToFrom row23860Orientation.signs (fun _ => false) box23860_1_gram19_right = true :=
  Tree.checkToFrom_close_eq box23860_1_gram23_run (by decide +kernel)

def box23860_1_gram19 : Tree 12 := .split 23 0x321073852153753221303210738521537532213032107385215375322130321073852153753261b5654095305310 1 11 (132902723294452) box23860_1_gram20 box23860_1_gram23
private theorem box23860_1_gram19_checked : box23860_1_gram19.checkToFrom row23860Orientation.signs (fun _ => false) box23860_1_gram17_right = true :=
  Tree.checkToFrom_split_eq box23860_1_gram19_run box23860_1_gram19_left_eq box23860_1_gram19_right_eq box23860_1_gram20_checked box23860_1_gram23_checked

def box23860_1_gram17 : Tree 12 := .split 8 0x95b6b960b06161b561b0654054b1b051 0 5 (162717787841658) box23860_1_gram18 box23860_1_gram19
private theorem box23860_1_gram17_checked : box23860_1_gram17.checkToFrom row23860Orientation.signs (fun _ => false) box23860_1_gram16_left = true :=
  Tree.checkToFrom_split_eq box23860_1_gram17_run box23860_1_gram17_left_eq box23860_1_gram17_right_eq box23860_1_gram18_checked box23860_1_gram19_checked

private def box23860_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_1_gram16_right.bind (run row23860Orientation.signs 24 0x62b5b25365b2b3626352b321532121b0321021b6b265b25365b26152b32121b0321021b5b26565b2b062b253b351b051))).map Grid.toRows)
private def box23860_1_gram24_run0 : Option (Grid 12) := box23860_1_gram24_run0Rows.map Grid.ofRows
private theorem box23860_1_gram24_run0_eq : (box23860_1_gram16_right.bind (run row23860Orientation.signs 24 0x62b5b25365b2b3626352b321532121b0321021b6b265b25365b26152b32121b0321021b5b26565b2b062b253b351b051)) = box23860_1_gram24_run0 := by decide +kernel

private theorem box23860_1_gram24_run : box23860_1_gram16_right.bind (run row23860Orientation.signs 24 0x62b5b25365b2b3626352b321532121b0321021b6b265b25365b26152b32121b0321021b5b26565b2b062b253b351b051) = box23860_1_gram24_run0 :=
  box23860_1_gram24_run0_eq

def box23860_1_gram24 : Tree 12 := .close 24 0x62b5b25365b2b3626352b321532121b0321021b6b265b25365b26152b32121b0321021b5b26565b2b062b253b351b051
private theorem box23860_1_gram24_checked : box23860_1_gram24.checkToFrom row23860Orientation.signs (fun _ => false) box23860_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box23860_1_gram24_run (by decide +kernel)

def box23860_1_gram16 : Tree 12 := .split 9 0x502132107385215321303210215321303210 1 11 (156654255211450) box23860_1_gram17 box23860_1_gram24
private theorem box23860_1_gram16_checked : box23860_1_gram16.checkToFrom row23860Orientation.signs (fun _ => false) box23860_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box23860_1_gram16_run box23860_1_gram16_left_eq box23860_1_gram16_right_eq box23860_1_gram17_checked box23860_1_gram24_checked

def box23860_1_gram0 : Tree 12 := .split 13 0x2153213032102153715280515021213032102153614021303210 1 11 (109151191377454) box23860_1_gram1 box23860_1_gram16
private theorem box23860_1_gram0_checked : box23860_1_gram0.checkToFrom row23860Orientation.signs (fun _ => false) box23860_1_start = true :=
  Tree.checkToFrom_split_eq box23860_1_gram0_run box23860_1_gram0_left_eq box23860_1_gram0_right_eq box23860_1_gram1_checked box23860_1_gram16_checked

def box23860_1 : CoherenceTree 12 := .box box23860_1_gram0

theorem box23860_1_checked : box23860_1.withAngles row23860Pattern row23860Orientation.signs row23860Cuts
    (fun _ _ => false) (203972601091980, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23860Pattern) (s := row23860Orientation.signs) (cuts := row23860Cuts)
    (finish := (fun _ _ => false)) (b := (203972601091980, 204157319045446)) (t := box23860_1_gram0)
    box23860_1_start_eq box23860_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
