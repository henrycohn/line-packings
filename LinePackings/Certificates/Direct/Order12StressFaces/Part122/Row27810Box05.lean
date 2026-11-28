module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27810Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27810Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27810 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27810_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27810Pattern row27810Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box27810_5_start : Option (Grid 12) := box27810_5_startRows.map Grid.ofRows
private theorem box27810_5_start_eq : (some (angleStart row27810Pattern row27810Cuts (207482242207841, 207851678114774))) = box27810_5_start := by decide +kernel

private def box27810_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_5_start.bind (run row27810Orientation.signs 4 0x70317395715473a1))).map Grid.toRows)
private def box27810_5_gram0_run0 : Option (Grid 12) := box27810_5_gram0_run0Rows.map Grid.ofRows
private theorem box27810_5_gram0_run0_eq : (box27810_5_start.bind (run row27810Orientation.signs 4 0x70317395715473a1)) = box27810_5_gram0_run0 := by decide +kernel

private theorem box27810_5_gram0_run : box27810_5_start.bind (run row27810Orientation.signs 4 0x70317395715473a1) = box27810_5_gram0_run0 :=
  box27810_5_gram0_run0_eq

private def box27810_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_5_gram0_run0 0 0 0 7 (141353776773519) false).map Grid.toRows)
private def box27810_5_gram0_left : Option (Grid 12) := box27810_5_gram0_leftRows.map Grid.ofRows
private theorem box27810_5_gram0_left_eq : splitChild? row27810Orientation.signs box27810_5_gram0_run0 0 0 0 7 (141353776773519) false = box27810_5_gram0_left := by decide +kernel

private def box27810_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_5_gram0_run0 0 0 0 7 (141353776773519) true).map Grid.toRows)
private def box27810_5_gram0_right : Option (Grid 12) := box27810_5_gram0_rightRows.map Grid.ofRows
private theorem box27810_5_gram0_right_eq : splitChild? row27810Orientation.signs box27810_5_gram0_run0 0 0 0 7 (141353776773519) true = box27810_5_gram0_right := by decide +kernel

private def box27810_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_5_gram0_left.bind (run row27810Orientation.signs 9 0x731073959574703253719731703132707310))).map Grid.toRows)
private def box27810_5_gram1_run0 : Option (Grid 12) := box27810_5_gram1_run0Rows.map Grid.ofRows
private theorem box27810_5_gram1_run0_eq : (box27810_5_gram0_left.bind (run row27810Orientation.signs 9 0x731073959574703253719731703132707310)) = box27810_5_gram1_run0 := by decide +kernel

private theorem box27810_5_gram1_run : box27810_5_gram0_left.bind (run row27810Orientation.signs 9 0x731073959574703253719731703132707310) = box27810_5_gram1_run0 :=
  box27810_5_gram1_run0_eq

def box27810_5_gram1 : Tree 12 := .close 9 0x731073959574703253719731703132707310
private theorem box27810_5_gram1_checked : box27810_5_gram1.checkToFrom row27810Orientation.signs (fun _ => false) box27810_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box27810_5_gram1_run (by decide +kernel)

private def box27810_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_5_gram0_right.bind (run row27810Orientation.signs 25 0x8193987487a184a18193987487a184a1739581937642537142712130632073957094987487a184a153714071973132707320))).map Grid.toRows)
private def box27810_5_gram2_run0 : Option (Grid 12) := box27810_5_gram2_run0Rows.map Grid.ofRows
private theorem box27810_5_gram2_run0_eq : (box27810_5_gram0_right.bind (run row27810Orientation.signs 25 0x8193987487a184a18193987487a184a1739581937642537142712130632073957094987487a184a153714071973132707320)) = box27810_5_gram2_run0 := by decide +kernel

private theorem box27810_5_gram2_run : box27810_5_gram0_right.bind (run row27810Orientation.signs 25 0x8193987487a184a18193987487a184a1739581937642537142712130632073957094987487a184a153714071973132707320) = box27810_5_gram2_run0 :=
  box27810_5_gram2_run0_eq

private def box27810_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_5_gram2_run0 0 0 0 7 (161828722975536) false).map Grid.toRows)
private def box27810_5_gram2_left : Option (Grid 12) := box27810_5_gram2_leftRows.map Grid.ofRows
private theorem box27810_5_gram2_left_eq : splitChild? row27810Orientation.signs box27810_5_gram2_run0 0 0 0 7 (161828722975536) false = box27810_5_gram2_left := by decide +kernel

private def box27810_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_5_gram2_run0 0 0 0 7 (161828722975536) true).map Grid.toRows)
private def box27810_5_gram2_right : Option (Grid 12) := box27810_5_gram2_rightRows.map Grid.ofRows
private theorem box27810_5_gram2_right_eq : splitChild? row27810Orientation.signs box27810_5_gram2_run0 0 0 0 7 (161828722975536) true = box27810_5_gram2_right := by decide +kernel

private def box27810_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_5_gram2_left.bind (run row27810Orientation.signs 14 0x819398748073607287a184a18193987487a184a18193987487a184a1))).map Grid.toRows)
private def box27810_5_gram3_run0 : Option (Grid 12) := box27810_5_gram3_run0Rows.map Grid.ofRows
private theorem box27810_5_gram3_run0_eq : (box27810_5_gram2_left.bind (run row27810Orientation.signs 14 0x819398748073607287a184a18193987487a184a18193987487a184a1)) = box27810_5_gram3_run0 := by decide +kernel

private theorem box27810_5_gram3_run : box27810_5_gram2_left.bind (run row27810Orientation.signs 14 0x819398748073607287a184a18193987487a184a18193987487a184a1) = box27810_5_gram3_run0 :=
  box27810_5_gram3_run0_eq

private def box27810_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_5_gram3_run0 0 0 0 7 (151591249874527) false).map Grid.toRows)
private def box27810_5_gram3_left : Option (Grid 12) := box27810_5_gram3_leftRows.map Grid.ofRows
private theorem box27810_5_gram3_left_eq : splitChild? row27810Orientation.signs box27810_5_gram3_run0 0 0 0 7 (151591249874527) false = box27810_5_gram3_left := by decide +kernel

private def box27810_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_5_gram3_run0 0 0 0 7 (151591249874527) true).map Grid.toRows)
private def box27810_5_gram3_right : Option (Grid 12) := box27810_5_gram3_rightRows.map Grid.ofRows
private theorem box27810_5_gram3_right_eq : splitChild? row27810Orientation.signs box27810_5_gram3_run0 0 0 0 7 (151591249874527) true = box27810_5_gram3_right := by decide +kernel

private def box27810_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_5_gram3_left.bind (run row27810Orientation.signs 1 0x7310))).map Grid.toRows)
private def box27810_5_gram4_run0 : Option (Grid 12) := box27810_5_gram4_run0Rows.map Grid.ofRows
private theorem box27810_5_gram4_run0_eq : (box27810_5_gram3_left.bind (run row27810Orientation.signs 1 0x7310)) = box27810_5_gram4_run0 := by decide +kernel

private theorem box27810_5_gram4_run : box27810_5_gram3_left.bind (run row27810Orientation.signs 1 0x7310) = box27810_5_gram4_run0 :=
  box27810_5_gram4_run0_eq

def box27810_5_gram4 : Tree 12 := .close 1 0x7310
private theorem box27810_5_gram4_checked : box27810_5_gram4.checkToFrom row27810Orientation.signs (fun _ => false) box27810_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box27810_5_gram4_run (by decide +kernel)

private def box27810_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_5_gram3_right.bind (run row27810Orientation.signs 28 0x706276856084807387a185a184a1857186b996b898748193975353719640864073956084987480739753607287a184a15371407186407320))).map Grid.toRows)
private def box27810_5_gram5_run0 : Option (Grid 12) := box27810_5_gram5_run0Rows.map Grid.ofRows
private theorem box27810_5_gram5_run0_eq : (box27810_5_gram3_right.bind (run row27810Orientation.signs 28 0x706276856084807387a185a184a1857186b996b898748193975353719640864073956084987480739753607287a184a15371407186407320)) = box27810_5_gram5_run0 := by decide +kernel

private theorem box27810_5_gram5_run : box27810_5_gram3_right.bind (run row27810Orientation.signs 28 0x706276856084807387a185a184a1857186b996b898748193975353719640864073956084987480739753607287a184a15371407186407320) = box27810_5_gram5_run0 :=
  box27810_5_gram5_run0_eq

def box27810_5_gram5 : Tree 12 := .close 28 0x706276856084807387a185a184a1857186b996b898748193975353719640864073956084987480739753607287a184a15371407186407320
private theorem box27810_5_gram5_checked : box27810_5_gram5.checkToFrom row27810Orientation.signs (fun _ => false) box27810_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box27810_5_gram5_run (by decide +kernel)

def box27810_5_gram3 : Tree 12 := .split 14 0x819398748073607287a184a18193987487a184a18193987487a184a1 0 7 (151591249874527) box27810_5_gram4 box27810_5_gram5
private theorem box27810_5_gram3_checked : box27810_5_gram3.checkToFrom row27810Orientation.signs (fun _ => false) box27810_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box27810_5_gram3_run box27810_5_gram3_left_eq box27810_5_gram3_right_eq box27810_5_gram4_checked box27810_5_gram5_checked

private def box27810_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_5_gram2_right.bind (run row27810Orientation.signs 32 0x806480736072763287a184a1768186b963b9b3a996b8b39861a57395a6856084a9749874957481939783a65361528571a37153719640864063402130a395739543756084987495745273217380739753607287a184a15371407132707320))).map Grid.toRows)
private def box27810_5_gram6_run0 : Option (Grid 12) := box27810_5_gram6_run0Rows.map Grid.ofRows
private theorem box27810_5_gram6_run0_eq : (box27810_5_gram2_right.bind (run row27810Orientation.signs 32 0x806480736072763287a184a1768186b963b9b3a996b8b39861a57395a6856084a9749874957481939783a65361528571a37153719640864063402130a395739543756084987495745273217380739753607287a184a15371407132707320)) = box27810_5_gram6_run0 := by decide +kernel

private def box27810_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_5_gram6_run0.bind (run row27810Orientation.signs 15 0x806480736072763287a184a1768186b963b9b3a996b8b39861a57395a685))).map Grid.toRows)
private def box27810_5_gram6_run32 : Option (Grid 12) := box27810_5_gram6_run32Rows.map Grid.ofRows
private theorem box27810_5_gram6_run32_eq : (box27810_5_gram6_run0.bind (run row27810Orientation.signs 15 0x806480736072763287a184a1768186b963b9b3a996b8b39861a57395a685)) = box27810_5_gram6_run32 := by decide +kernel

private theorem box27810_5_gram6_run : box27810_5_gram2_right.bind (run row27810Orientation.signs 47 0x806480736072763287a184a1768186b963b9b3a996b8b39861a57395a6856084a9749874957481939783a65361528571a37153719640864063402130a395739543756084987495745273217380739753607287a184a15371407132707320) = box27810_5_gram6_run32 :=
  run_from_eq row27810Orientation.signs 32 15 0x806480736072763287a184a1768186b963b9b3a996b8b39861a57395a6856084a9749874957481939783a65361528571a37153719640864063402130a395739543756084987495745273217380739753607287a184a15371407132707320 box27810_5_gram6_run0_eq (box27810_5_gram6_run32_eq)

def box27810_5_gram6 : Tree 12 := .close 47 0x806480736072763287a184a1768186b963b9b3a996b8b39861a57395a6856084a9749874957481939783a65361528571a37153719640864063402130a395739543756084987495745273217380739753607287a184a15371407132707320
private theorem box27810_5_gram6_checked : box27810_5_gram6.checkToFrom row27810Orientation.signs (fun _ => false) box27810_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box27810_5_gram6_run (by decide +kernel)

def box27810_5_gram2 : Tree 12 := .split 25 0x8193987487a184a18193987487a184a1739581937642537142712130632073957094987487a184a153714071973132707320 0 7 (161828722975536) box27810_5_gram3 box27810_5_gram6
private theorem box27810_5_gram2_checked : box27810_5_gram2.checkToFrom row27810Orientation.signs (fun _ => false) box27810_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27810_5_gram2_run box27810_5_gram2_left_eq box27810_5_gram2_right_eq box27810_5_gram3_checked box27810_5_gram6_checked

def box27810_5_gram0 : Tree 12 := .split 4 0x70317395715473a1 0 7 (141353776773519) box27810_5_gram1 box27810_5_gram2
private theorem box27810_5_gram0_checked : box27810_5_gram0.checkToFrom row27810Orientation.signs (fun _ => false) box27810_5_start = true :=
  Tree.checkToFrom_split_eq box27810_5_gram0_run box27810_5_gram0_left_eq box27810_5_gram0_right_eq box27810_5_gram1_checked box27810_5_gram2_checked

def box27810_5 : CoherenceTree 12 := .box box27810_5_gram0

theorem box27810_5_checked : box27810_5.withAngles row27810Pattern row27810Orientation.signs row27810Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27810Pattern) (s := row27810Orientation.signs) (cuts := row27810Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27810_5_gram0)
    box27810_5_start_eq box27810_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
