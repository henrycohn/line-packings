module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram2004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2003_left.bind (run row17503Orientation.signs 3 0x904140a1a081))).map Grid.toRows)
private def box17503_14_gram2004_run0 : Option (Grid 11) := box17503_14_gram2004_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2004_run0_eq : (box17503_14_gram2003_left.bind (run row17503Orientation.signs 3 0x904140a1a081)) = box17503_14_gram2004_run0 := by decide +kernel

private theorem box17503_14_gram2004_run : box17503_14_gram2003_left.bind (run row17503Orientation.signs 3 0x904140a1a081) = box17503_14_gram2004_run0 :=
  box17503_14_gram2004_run0_eq

private def box17503_14_gram2004_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2004_run0 0 0 8 10 (-40397740279893) false).map Grid.toRows)
private def box17503_14_gram2004_left : Option (Grid 11) := box17503_14_gram2004_leftRows.map Grid.ofRows
private theorem box17503_14_gram2004_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2004_run0 0 0 8 10 (-40397740279893) false = box17503_14_gram2004_left := by decide +kernel

private def box17503_14_gram2004_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2004_run0 0 0 8 10 (-40397740279893) true).map Grid.toRows)
private def box17503_14_gram2004_right : Option (Grid 11) := box17503_14_gram2004_rightRows.map Grid.ofRows
private theorem box17503_14_gram2004_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2004_run0 0 0 8 10 (-40397740279893) true = box17503_14_gram2004_right := by decide +kernel

private def box17503_14_gram2005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2004_left.bind (run row17503Orientation.signs 2 0x54a151a8))).map Grid.toRows)
private def box17503_14_gram2005_run0 : Option (Grid 11) := box17503_14_gram2005_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2005_run0_eq : (box17503_14_gram2004_left.bind (run row17503Orientation.signs 2 0x54a151a8)) = box17503_14_gram2005_run0 := by decide +kernel

private theorem box17503_14_gram2005_run : box17503_14_gram2004_left.bind (run row17503Orientation.signs 2 0x54a151a8) = box17503_14_gram2005_run0 :=
  box17503_14_gram2005_run0_eq

private def box17503_14_gram2005_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2005_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram2005_left : Option (Grid 11) := box17503_14_gram2005_leftRows.map Grid.ofRows
private theorem box17503_14_gram2005_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2005_run0 0 0 1 8 (164730420639040) false = box17503_14_gram2005_left := by decide +kernel

private def box17503_14_gram2005_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2005_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram2005_right : Option (Grid 11) := box17503_14_gram2005_rightRows.map Grid.ofRows
private theorem box17503_14_gram2005_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2005_run0 0 0 1 8 (164730420639040) true = box17503_14_gram2005_right := by decide +kernel

private def box17503_14_gram2006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2005_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285928582a0a28582a0a285938182a091839543938154a143817451a25175a853a851a850a8918487a3918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_14_gram2006_run0 : Option (Grid 11) := box17503_14_gram2006_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2006_run0_eq : (box17503_14_gram2005_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285928582a0a28582a0a285938182a091839543938154a143817451a25175a853a851a850a8918487a3918384a1a3819381a0818031)) = box17503_14_gram2006_run0 := by decide +kernel

private def box17503_14_gram2006_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2006_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285928582a0a28582a0a285938182a091839543938154a143817451a25175a853a851a850a8))).map Grid.toRows)
private def box17503_14_gram2006_run8 : Option (Grid 11) := box17503_14_gram2006_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2006_run8_eq : (box17503_14_gram2006_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285928582a0a28582a0a285938182a091839543938154a143817451a25175a853a851a850a8)) = box17503_14_gram2006_run8 := by decide +kernel

private def box17503_14_gram2006_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2006_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285928582a0a28582a0a285938182a0918395439381))).map Grid.toRows)
private def box17503_14_gram2006_run16 : Option (Grid 11) := box17503_14_gram2006_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2006_run16_eq : (box17503_14_gram2006_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285928582a0a28582a0a285938182a0918395439381)) = box17503_14_gram2006_run16 := by decide +kernel

private def box17503_14_gram2006_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2006_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285928582a0))).map Grid.toRows)
private def box17503_14_gram2006_run24 : Option (Grid 11) := box17503_14_gram2006_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2006_run24_eq : (box17503_14_gram2006_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a285928582a0)) = box17503_14_gram2006_run24 := by decide +kernel

private def box17503_14_gram2006_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2006_run24.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_14_gram2006_run32 : Option (Grid 11) := box17503_14_gram2006_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2006_run32_eq : (box17503_14_gram2006_run24.bind (run row17503Orientation.signs 1 0xa285)) = box17503_14_gram2006_run32 := by decide +kernel

private theorem box17503_14_gram2006_run : box17503_14_gram2005_left.bind (run row17503Orientation.signs 33 0xa28582a0a28582a0a28582a0a285928582a0a28582a0a285938182a091839543938154a143817451a25175a853a851a850a8918487a3918384a1a3819381a0818031) = box17503_14_gram2006_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa28582a0a28582a0a28582a0a285928582a0a28582a0a285938182a091839543938154a143817451a25175a853a851a850a8918487a3918384a1a3819381a0818031 box17503_14_gram2006_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa28582a0a28582a0a28582a0a285928582a0a28582a0a285938182a091839543938154a143817451a25175a853a851a850a8 box17503_14_gram2006_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa28582a0a28582a0a28582a0a285928582a0a28582a0a285938182a0918395439381 box17503_14_gram2006_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a28582a0a285928582a0 box17503_14_gram2006_run24_eq (box17503_14_gram2006_run32_eq))))

private def box17503_14_gram2006_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2006_run32 0 0 1 10 (132860030457040) false).map Grid.toRows)
private def box17503_14_gram2006_left : Option (Grid 11) := box17503_14_gram2006_leftRows.map Grid.ofRows
private theorem box17503_14_gram2006_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2006_run32 0 0 1 10 (132860030457040) false = box17503_14_gram2006_left := by decide +kernel

private def box17503_14_gram2006_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2006_run32 0 0 1 10 (132860030457040) true).map Grid.toRows)
private def box17503_14_gram2006_right : Option (Grid 11) := box17503_14_gram2006_rightRows.map Grid.ofRows
private theorem box17503_14_gram2006_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2006_run32 0 0 1 10 (132860030457040) true = box17503_14_gram2006_right := by decide +kernel

private def box17503_14_gram2007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2006_left.bind (run row17503Orientation.signs 8 0x9276928597a482944293954342a1725121a0a980324093a84298a28592859543905275a154a1a98193814381408182a0a92053a851a850a8a2859285918490849543905284a174a154a140a1a381a08182a042a0))).map Grid.toRows)
private def box17503_14_gram2007_run0 : Option (Grid 11) := box17503_14_gram2007_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2007_run0_eq : (box17503_14_gram2006_left.bind (run row17503Orientation.signs 8 0x9276928597a482944293954342a1725121a0a980324093a84298a28592859543905275a154a1a98193814381408182a0a92053a851a850a8a2859285918490849543905284a174a154a140a1a381a08182a042a0)) = box17503_14_gram2007_run0 := by decide +kernel

private def box17503_14_gram2007_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2007_run0.bind (run row17503Orientation.signs 8 0x9276928597a482944293954342a1725121a0a980324093a84298a28592859543905275a154a1a98193814381408182a0a92053a851a850a8a28592859184908495439052))).map Grid.toRows)
private def box17503_14_gram2007_run8 : Option (Grid 11) := box17503_14_gram2007_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2007_run8_eq : (box17503_14_gram2007_run0.bind (run row17503Orientation.signs 8 0x9276928597a482944293954342a1725121a0a980324093a84298a28592859543905275a154a1a98193814381408182a0a92053a851a850a8a28592859184908495439052)) = box17503_14_gram2007_run8 := by decide +kernel

private def box17503_14_gram2007_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2007_run8.bind (run row17503Orientation.signs 8 0x9276928597a482944293954342a1725121a0a980324093a84298a28592859543905275a154a1a98193814381408182a0a92053a8))).map Grid.toRows)
private def box17503_14_gram2007_run16 : Option (Grid 11) := box17503_14_gram2007_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2007_run16_eq : (box17503_14_gram2007_run8.bind (run row17503Orientation.signs 8 0x9276928597a482944293954342a1725121a0a980324093a84298a28592859543905275a154a1a98193814381408182a0a92053a8)) = box17503_14_gram2007_run16 := by decide +kernel

private def box17503_14_gram2007_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2007_run16.bind (run row17503Orientation.signs 8 0x9276928597a482944293954342a1725121a0a980324093a84298a28592859543905275a1))).map Grid.toRows)
private def box17503_14_gram2007_run24 : Option (Grid 11) := box17503_14_gram2007_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2007_run24_eq : (box17503_14_gram2007_run16.bind (run row17503Orientation.signs 8 0x9276928597a482944293954342a1725121a0a980324093a84298a28592859543905275a1)) = box17503_14_gram2007_run24 := by decide +kernel

private def box17503_14_gram2007_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2007_run24.bind (run row17503Orientation.signs 8 0x9276928597a482944293954342a1725121a0a980))).map Grid.toRows)
private def box17503_14_gram2007_run32 : Option (Grid 11) := box17503_14_gram2007_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2007_run32_eq : (box17503_14_gram2007_run24.bind (run row17503Orientation.signs 8 0x9276928597a482944293954342a1725121a0a980)) = box17503_14_gram2007_run32 := by decide +kernel

private def box17503_14_gram2007_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2007_run32.bind (run row17503Orientation.signs 2 0x92769285))).map Grid.toRows)
private def box17503_14_gram2007_run40 : Option (Grid 11) := box17503_14_gram2007_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2007_run40_eq : (box17503_14_gram2007_run32.bind (run row17503Orientation.signs 2 0x92769285)) = box17503_14_gram2007_run40 := by decide +kernel

private theorem box17503_14_gram2007_run : box17503_14_gram2006_left.bind (run row17503Orientation.signs 42 0x9276928597a482944293954342a1725121a0a980324093a84298a28592859543905275a154a1a98193814381408182a0a92053a851a850a8a2859285918490849543905284a174a154a140a1a381a08182a042a0) = box17503_14_gram2007_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x9276928597a482944293954342a1725121a0a980324093a84298a28592859543905275a154a1a98193814381408182a0a92053a851a850a8a2859285918490849543905284a174a154a140a1a381a08182a042a0 box17503_14_gram2007_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x9276928597a482944293954342a1725121a0a980324093a84298a28592859543905275a154a1a98193814381408182a0a92053a851a850a8a28592859184908495439052 box17503_14_gram2007_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x9276928597a482944293954342a1725121a0a980324093a84298a28592859543905275a154a1a98193814381408182a0a92053a8 box17503_14_gram2007_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x9276928597a482944293954342a1725121a0a980324093a84298a28592859543905275a1 box17503_14_gram2007_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x9276928597a482944293954342a1725121a0a980 box17503_14_gram2007_run32_eq (box17503_14_gram2007_run40_eq)))))

def box17503_14_gram2007 : Tree 11 := .close 42 0x9276928597a482944293954342a1725121a0a980324093a84298a28592859543905275a154a1a98193814381408182a0a92053a851a850a8a2859285918490849543905284a174a154a140a1a381a08182a042a0
private theorem box17503_14_gram2007_checked : box17503_14_gram2007.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2006_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2007_run (by decide +kernel)

private def box17503_14_gram2008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2006_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a9409543905293a8928591849084954384a154a140a1a981a081))).map Grid.toRows)
private def box17503_14_gram2008_run0 : Option (Grid 11) := box17503_14_gram2008_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2008_run0_eq : (box17503_14_gram2006_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a9409543905293a8928591849084954384a154a140a1a981a081)) = box17503_14_gram2008_run0 := by decide +kernel

private def box17503_14_gram2008_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2008_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a9409543905293a89285))).map Grid.toRows)
private def box17503_14_gram2008_run8 : Option (Grid 11) := box17503_14_gram2008_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2008_run8_eq : (box17503_14_gram2008_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a9409543905293a89285)) = box17503_14_gram2008_run8 := by decide +kernel

private def box17503_14_gram2008_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2008_run8.bind (run row17503Orientation.signs 3 0x809490a29052))).map Grid.toRows)
private def box17503_14_gram2008_run16 : Option (Grid 11) := box17503_14_gram2008_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2008_run16_eq : (box17503_14_gram2008_run8.bind (run row17503Orientation.signs 3 0x809490a29052)) = box17503_14_gram2008_run16 := by decide +kernel

private theorem box17503_14_gram2008_run : box17503_14_gram2006_right.bind (run row17503Orientation.signs 19 0x809490a2905292a121a0a980a9409543905293a8928591849084954384a154a140a1a981a081) = box17503_14_gram2008_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x809490a2905292a121a0a980a9409543905293a8928591849084954384a154a140a1a981a081 box17503_14_gram2008_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x809490a2905292a121a0a980a9409543905293a89285 box17503_14_gram2008_run8_eq (box17503_14_gram2008_run16_eq))

def box17503_14_gram2008 : Tree 11 := .close 19 0x809490a2905292a121a0a980a9409543905293a8928591849084954384a154a140a1a981a081
private theorem box17503_14_gram2008_checked : box17503_14_gram2008.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2006_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2008_run (by decide +kernel)

def box17503_14_gram2006 : Tree 11 := .split 33 0xa28582a0a28582a0a28582a0a285928582a0a28582a0a285938182a091839543938154a143817451a25175a853a851a850a8918487a3918384a1a3819381a0818031 1 10 (132860030457040) box17503_14_gram2007 box17503_14_gram2008
private theorem box17503_14_gram2006_checked : box17503_14_gram2006.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2005_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2006_run box17503_14_gram2006_left_eq box17503_14_gram2006_right_eq box17503_14_gram2007_checked box17503_14_gram2008_checked

private def box17503_14_gram2009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2005_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a0a251a0818031))).map Grid.toRows)
private def box17503_14_gram2009_run0 : Option (Grid 11) := box17503_14_gram2009_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2009_run0_eq : (box17503_14_gram2005_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a0a251a0818031)) = box17503_14_gram2009_run0 := by decide +kernel

private def box17503_14_gram2009_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2009_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a2859183938182a0a28591839381))).map Grid.toRows)
private def box17503_14_gram2009_run8 : Option (Grid 11) := box17503_14_gram2009_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2009_run8_eq : (box17503_14_gram2009_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a2859183938182a0a28591839381)) = box17503_14_gram2009_run8 := by decide +kernel

private def box17503_14_gram2009_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2009_run8.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_14_gram2009_run16 : Option (Grid 11) := box17503_14_gram2009_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2009_run16_eq : (box17503_14_gram2009_run8.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a285)) = box17503_14_gram2009_run16 := by decide +kernel

private theorem box17503_14_gram2009_run : box17503_14_gram2005_right.bind (run row17503Orientation.signs 23 0xa28582a0a28582a0a28582a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a0a251a0818031) = box17503_14_gram2009_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa28582a0a28582a0a28582a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a0a251a0818031 box17503_14_gram2009_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28582a0a28582a0a28582a0a2859183938182a0a28591839381 box17503_14_gram2009_run8_eq (box17503_14_gram2009_run16_eq))

private def box17503_14_gram2009_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2009_run16 0 0 1 10 (132860030457040) false).map Grid.toRows)
private def box17503_14_gram2009_left : Option (Grid 11) := box17503_14_gram2009_leftRows.map Grid.ofRows
private theorem box17503_14_gram2009_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2009_run16 0 0 1 10 (132860030457040) false = box17503_14_gram2009_left := by decide +kernel

private def box17503_14_gram2009_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2009_run16 0 0 1 10 (132860030457040) true).map Grid.toRows)
private def box17503_14_gram2009_right : Option (Grid 11) := box17503_14_gram2009_rightRows.map Grid.ofRows
private theorem box17503_14_gram2009_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2009_run16 0 0 1 10 (132860030457040) true = box17503_14_gram2009_right := by decide +kernel

private def box17503_14_gram2010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2009_left.bind (run row17503Orientation.signs 8 0x908490a240a1a0418490a9404098a28592859543905282a093a8a2859285a943954354a1a9819381438182a053a851a850a8a2859184908484a140a1a381a08182a0))).map Grid.toRows)
private def box17503_14_gram2010_run0 : Option (Grid 11) := box17503_14_gram2010_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2010_run0_eq : (box17503_14_gram2009_left.bind (run row17503Orientation.signs 8 0x908490a240a1a0418490a9404098a28592859543905282a093a8a2859285a943954354a1a9819381438182a053a851a850a8a2859184908484a140a1a381a08182a0)) = box17503_14_gram2010_run0 := by decide +kernel

private def box17503_14_gram2010_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2010_run0.bind (run row17503Orientation.signs 8 0x908490a240a1a0418490a9404098a28592859543905282a093a8a2859285a943954354a1a9819381438182a053a851a850a8))).map Grid.toRows)
private def box17503_14_gram2010_run8 : Option (Grid 11) := box17503_14_gram2010_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2010_run8_eq : (box17503_14_gram2010_run0.bind (run row17503Orientation.signs 8 0x908490a240a1a0418490a9404098a28592859543905282a093a8a2859285a943954354a1a9819381438182a053a851a850a8)) = box17503_14_gram2010_run8 := by decide +kernel

private def box17503_14_gram2010_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2010_run8.bind (run row17503Orientation.signs 8 0x908490a240a1a0418490a9404098a28592859543905282a093a8a2859285a9439543))).map Grid.toRows)
private def box17503_14_gram2010_run16 : Option (Grid 11) := box17503_14_gram2010_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2010_run16_eq : (box17503_14_gram2010_run8.bind (run row17503Orientation.signs 8 0x908490a240a1a0418490a9404098a28592859543905282a093a8a2859285a9439543)) = box17503_14_gram2010_run16 := by decide +kernel

private def box17503_14_gram2010_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2010_run16.bind (run row17503Orientation.signs 8 0x908490a240a1a0418490a9404098a2859285))).map Grid.toRows)
private def box17503_14_gram2010_run24 : Option (Grid 11) := box17503_14_gram2010_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2010_run24_eq : (box17503_14_gram2010_run16.bind (run row17503Orientation.signs 8 0x908490a240a1a0418490a9404098a2859285)) = box17503_14_gram2010_run24 := by decide +kernel

private def box17503_14_gram2010_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2010_run24.bind (run row17503Orientation.signs 1 0x9084))).map Grid.toRows)
private def box17503_14_gram2010_run32 : Option (Grid 11) := box17503_14_gram2010_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2010_run32_eq : (box17503_14_gram2010_run24.bind (run row17503Orientation.signs 1 0x9084)) = box17503_14_gram2010_run32 := by decide +kernel

private theorem box17503_14_gram2010_run : box17503_14_gram2009_left.bind (run row17503Orientation.signs 33 0x908490a240a1a0418490a9404098a28592859543905282a093a8a2859285a943954354a1a9819381438182a053a851a850a8a2859184908484a140a1a381a08182a0) = box17503_14_gram2010_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x908490a240a1a0418490a9404098a28592859543905282a093a8a2859285a943954354a1a9819381438182a053a851a850a8a2859184908484a140a1a381a08182a0 box17503_14_gram2010_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x908490a240a1a0418490a9404098a28592859543905282a093a8a2859285a943954354a1a9819381438182a053a851a850a8 box17503_14_gram2010_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x908490a240a1a0418490a9404098a28592859543905282a093a8a2859285a9439543 box17503_14_gram2010_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x908490a240a1a0418490a9404098a2859285 box17503_14_gram2010_run24_eq (box17503_14_gram2010_run32_eq))))

def box17503_14_gram2010 : Tree 11 := .close 33 0x908490a240a1a0418490a9404098a28592859543905282a093a8a2859285a943954354a1a9819381438182a053a851a850a8a2859184908484a140a1a381a08182a0
private theorem box17503_14_gram2010_checked : box17503_14_gram2010.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2009_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2010_run (by decide +kernel)

private def box17503_14_gram2011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2009_right.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980a940913095a840989285a9439543905293a89285a943954354a1a9819381438182a053a851a850a89184908484a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2011_run0 : Option (Grid 11) := box17503_14_gram2011_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2011_run0_eq : (box17503_14_gram2009_right.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980a940913095a840989285a9439543905293a89285a943954354a1a9819381438182a053a851a850a89184908484a140a1a381a081)) = box17503_14_gram2011_run0 := by decide +kernel

private def box17503_14_gram2011_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2011_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980a940913095a840989285a9439543905293a89285a943954354a1a9819381438182a053a8))).map Grid.toRows)
private def box17503_14_gram2011_run8 : Option (Grid 11) := box17503_14_gram2011_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2011_run8_eq : (box17503_14_gram2011_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980a940913095a840989285a9439543905293a89285a943954354a1a9819381438182a053a8)) = box17503_14_gram2011_run8 := by decide +kernel

private def box17503_14_gram2011_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2011_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980a940913095a840989285a9439543905293a89285))).map Grid.toRows)
private def box17503_14_gram2011_run16 : Option (Grid 11) := box17503_14_gram2011_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2011_run16_eq : (box17503_14_gram2011_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980a940913095a840989285a9439543905293a89285)) = box17503_14_gram2011_run16 := by decide +kernel

private def box17503_14_gram2011_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2011_run16.bind (run row17503Orientation.signs 7 0x905290a150a1a041a980a9409130))).map Grid.toRows)
private def box17503_14_gram2011_run24 : Option (Grid 11) := box17503_14_gram2011_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2011_run24_eq : (box17503_14_gram2011_run16.bind (run row17503Orientation.signs 7 0x905290a150a1a041a980a9409130)) = box17503_14_gram2011_run24 := by decide +kernel

private theorem box17503_14_gram2011_run : box17503_14_gram2009_right.bind (run row17503Orientation.signs 31 0x905290a150a1a041a980a940913095a840989285a9439543905293a89285a943954354a1a9819381438182a053a851a850a89184908484a140a1a381a081) = box17503_14_gram2011_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x905290a150a1a041a980a940913095a840989285a9439543905293a89285a943954354a1a9819381438182a053a851a850a89184908484a140a1a381a081 box17503_14_gram2011_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x905290a150a1a041a980a940913095a840989285a9439543905293a89285a943954354a1a9819381438182a053a8 box17503_14_gram2011_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x905290a150a1a041a980a940913095a840989285a9439543905293a89285 box17503_14_gram2011_run16_eq (box17503_14_gram2011_run24_eq)))

def box17503_14_gram2011 : Tree 11 := .close 31 0x905290a150a1a041a980a940913095a840989285a9439543905293a89285a943954354a1a9819381438182a053a851a850a89184908484a140a1a381a081
private theorem box17503_14_gram2011_checked : box17503_14_gram2011.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2009_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2011_run (by decide +kernel)

def box17503_14_gram2009 : Tree 11 := .split 23 0xa28582a0a28582a0a28582a0a28582a0a2859183938182a0a2859183938182a0a2859183938182a0a251a0818031 1 10 (132860030457040) box17503_14_gram2010 box17503_14_gram2011
private theorem box17503_14_gram2009_checked : box17503_14_gram2009.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2005_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2009_run box17503_14_gram2009_left_eq box17503_14_gram2009_right_eq box17503_14_gram2010_checked box17503_14_gram2011_checked

def box17503_14_gram2005 : Tree 11 := .split 2 0x54a151a8 1 8 (164730420639040) box17503_14_gram2006 box17503_14_gram2009
private theorem box17503_14_gram2005_checked : box17503_14_gram2005.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2004_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2005_run box17503_14_gram2005_left_eq box17503_14_gram2005_right_eq box17503_14_gram2006_checked box17503_14_gram2009_checked

private def box17503_14_gram2012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2004_right.bind (run row17503Orientation.signs 3 0x54a195a851a8))).map Grid.toRows)
private def box17503_14_gram2012_run0 : Option (Grid 11) := box17503_14_gram2012_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2012_run0_eq : (box17503_14_gram2004_right.bind (run row17503Orientation.signs 3 0x54a195a851a8)) = box17503_14_gram2012_run0 := by decide +kernel

private theorem box17503_14_gram2012_run : box17503_14_gram2004_right.bind (run row17503Orientation.signs 3 0x54a195a851a8) = box17503_14_gram2012_run0 :=
  box17503_14_gram2012_run0_eq

private def box17503_14_gram2012_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2012_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram2012_left : Option (Grid 11) := box17503_14_gram2012_leftRows.map Grid.ofRows
private theorem box17503_14_gram2012_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2012_run0 0 0 1 8 (164730420639040) false = box17503_14_gram2012_left := by decide +kernel

private def box17503_14_gram2012_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2012_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram2012_right : Option (Grid 11) := box17503_14_gram2012_rightRows.map Grid.ofRows
private theorem box17503_14_gram2012_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2012_run0 0 0 1 8 (164730420639040) true = box17503_14_gram2012_right := by decide +kernel

private def box17503_14_gram2013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2012_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a28582a0a28582a070a887a17451a25175a851a8918487a3918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_14_gram2013_run0 : Option (Grid 11) := box17503_14_gram2013_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2013_run0_eq : (box17503_14_gram2012_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a28582a0a28582a070a887a17451a25175a851a8918487a3918384a1a3819381a0818031)) = box17503_14_gram2013_run0 := by decide +kernel

private def box17503_14_gram2013_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2013_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a28582a0a28582a070a887a17451a25175a851a8))).map Grid.toRows)
private def box17503_14_gram2013_run8 : Option (Grid 11) := box17503_14_gram2013_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2013_run8_eq : (box17503_14_gram2013_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a28582a0a28582a070a887a17451a25175a851a8)) = box17503_14_gram2013_run8 := by decide +kernel

private def box17503_14_gram2013_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2013_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a28582a0))).map Grid.toRows)
private def box17503_14_gram2013_run16 : Option (Grid 11) := box17503_14_gram2013_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2013_run16_eq : (box17503_14_gram2013_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a28582a0)) = box17503_14_gram2013_run16 := by decide +kernel

private def box17503_14_gram2013_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2013_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_14_gram2013_run24 : Option (Grid 11) := box17503_14_gram2013_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2013_run24_eq : (box17503_14_gram2013_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0)) = box17503_14_gram2013_run24 := by decide +kernel

private def box17503_14_gram2013_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2013_run24.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_14_gram2013_run32 : Option (Grid 11) := box17503_14_gram2013_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2013_run32_eq : (box17503_14_gram2013_run24.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_14_gram2013_run32 := by decide +kernel

private theorem box17503_14_gram2013_run : box17503_14_gram2012_left.bind (run row17503Orientation.signs 34 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a28582a0a28582a070a887a17451a25175a851a8918487a3918384a1a3819381a0818031) = box17503_14_gram2013_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a28582a0a28582a070a887a17451a25175a851a8918487a3918384a1a3819381a0818031 box17503_14_gram2013_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a28582a0a28582a070a887a17451a25175a851a8 box17503_14_gram2013_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a28582a0 box17503_14_gram2013_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa28582a0a28582a0a28582a0a28582a0a28582a0 box17503_14_gram2013_run24_eq (box17503_14_gram2013_run32_eq))))

private def box17503_14_gram2013_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2013_run32 0 0 1 10 (132860030457040) false).map Grid.toRows)
private def box17503_14_gram2013_left : Option (Grid 11) := box17503_14_gram2013_leftRows.map Grid.ofRows
private theorem box17503_14_gram2013_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2013_run32 0 0 1 10 (132860030457040) false = box17503_14_gram2013_left := by decide +kernel

private def box17503_14_gram2013_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2013_run32 0 0 1 10 (132860030457040) true).map Grid.toRows)
private def box17503_14_gram2013_right : Option (Grid 11) := box17503_14_gram2013_rightRows.map Grid.ofRows
private theorem box17503_14_gram2013_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2013_run32 0 0 1 10 (132860030457040) true = box17503_14_gram2013_right := by decide +kernel

private def box17503_14_gram2014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2013_left.bind (run row17503Orientation.signs 8 0x4098907660729762725121a07296a2859285954375a154a1978193814381408184a082a053a851a870a8918487a184a140a1a081))).map Grid.toRows)
private def box17503_14_gram2014_run0 : Option (Grid 11) := box17503_14_gram2014_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2014_run0_eq : (box17503_14_gram2013_left.bind (run row17503Orientation.signs 8 0x4098907660729762725121a07296a2859285954375a154a1978193814381408184a082a053a851a870a8918487a184a140a1a081)) = box17503_14_gram2014_run0 := by decide +kernel

private def box17503_14_gram2014_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2014_run0.bind (run row17503Orientation.signs 8 0x4098907660729762725121a07296a2859285954375a154a1978193814381408184a082a0))).map Grid.toRows)
private def box17503_14_gram2014_run8 : Option (Grid 11) := box17503_14_gram2014_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2014_run8_eq : (box17503_14_gram2014_run0.bind (run row17503Orientation.signs 8 0x4098907660729762725121a07296a2859285954375a154a1978193814381408184a082a0)) = box17503_14_gram2014_run8 := by decide +kernel

private def box17503_14_gram2014_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2014_run8.bind (run row17503Orientation.signs 8 0x4098907660729762725121a07296a28592859543))).map Grid.toRows)
private def box17503_14_gram2014_run16 : Option (Grid 11) := box17503_14_gram2014_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2014_run16_eq : (box17503_14_gram2014_run8.bind (run row17503Orientation.signs 8 0x4098907660729762725121a07296a28592859543)) = box17503_14_gram2014_run16 := by decide +kernel

private def box17503_14_gram2014_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2014_run16.bind (run row17503Orientation.signs 2 0x40989076))).map Grid.toRows)
private def box17503_14_gram2014_run24 : Option (Grid 11) := box17503_14_gram2014_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2014_run24_eq : (box17503_14_gram2014_run16.bind (run row17503Orientation.signs 2 0x40989076)) = box17503_14_gram2014_run24 := by decide +kernel

private theorem box17503_14_gram2014_run : box17503_14_gram2013_left.bind (run row17503Orientation.signs 26 0x4098907660729762725121a07296a2859285954375a154a1978193814381408184a082a053a851a870a8918487a184a140a1a081) = box17503_14_gram2014_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x4098907660729762725121a07296a2859285954375a154a1978193814381408184a082a053a851a870a8918487a184a140a1a081 box17503_14_gram2014_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x4098907660729762725121a07296a2859285954375a154a1978193814381408184a082a0 box17503_14_gram2014_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x4098907660729762725121a07296a28592859543 box17503_14_gram2014_run16_eq (box17503_14_gram2014_run24_eq)))

def box17503_14_gram2014 : Tree 11 := .close 26 0x4098907660729762725121a07296a2859285954375a154a1978193814381408184a082a053a851a870a8918487a184a140a1a081
private theorem box17503_14_gram2014_checked : box17503_14_gram2014.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2013_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2014_run (by decide +kernel)

private def box17503_14_gram2015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2013_right.bind (run row17503Orientation.signs 8 0x40989076605465925092976297a172519231903121a0a980a940324097a895a893a842987296a28597a491a4905282a042a0a9809580a940a28592859543905282a093a8a28592859084954375a154a1a98193814381408182a053a851a850a8a285918484a174a1a381a08182a0))).map Grid.toRows)
private def box17503_14_gram2015_run0 : Option (Grid 11) := box17503_14_gram2015_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2015_run0_eq : (box17503_14_gram2013_right.bind (run row17503Orientation.signs 8 0x40989076605465925092976297a172519231903121a0a980a940324097a895a893a842987296a28597a491a4905282a042a0a9809580a940a28592859543905282a093a8a28592859084954375a154a1a98193814381408182a053a851a850a8a285918484a174a1a381a08182a0)) = box17503_14_gram2015_run0 := by decide +kernel

private def box17503_14_gram2015_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2015_run0.bind (run row17503Orientation.signs 8 0x40989076605465925092976297a172519231903121a0a980a940324097a895a893a842987296a28597a491a4905282a042a0a9809580a940a28592859543905282a093a8a28592859084954375a154a1a98193814381408182a053a851a8))).map Grid.toRows)
private def box17503_14_gram2015_run8 : Option (Grid 11) := box17503_14_gram2015_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2015_run8_eq : (box17503_14_gram2015_run0.bind (run row17503Orientation.signs 8 0x40989076605465925092976297a172519231903121a0a980a940324097a895a893a842987296a28597a491a4905282a042a0a9809580a940a28592859543905282a093a8a28592859084954375a154a1a98193814381408182a053a851a8)) = box17503_14_gram2015_run8 := by decide +kernel

private def box17503_14_gram2015_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2015_run8.bind (run row17503Orientation.signs 8 0x40989076605465925092976297a172519231903121a0a980a940324097a895a893a842987296a28597a491a4905282a042a0a9809580a940a28592859543905282a093a8a28592859084954375a1))).map Grid.toRows)
private def box17503_14_gram2015_run16 : Option (Grid 11) := box17503_14_gram2015_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2015_run16_eq : (box17503_14_gram2015_run8.bind (run row17503Orientation.signs 8 0x40989076605465925092976297a172519231903121a0a980a940324097a895a893a842987296a28597a491a4905282a042a0a9809580a940a28592859543905282a093a8a28592859084954375a1)) = box17503_14_gram2015_run16 := by decide +kernel

private def box17503_14_gram2015_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2015_run16.bind (run row17503Orientation.signs 8 0x40989076605465925092976297a172519231903121a0a980a940324097a895a893a842987296a28597a491a4905282a042a0a9809580a940a28592859543))).map Grid.toRows)
private def box17503_14_gram2015_run24 : Option (Grid 11) := box17503_14_gram2015_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2015_run24_eq : (box17503_14_gram2015_run16.bind (run row17503Orientation.signs 8 0x40989076605465925092976297a172519231903121a0a980a940324097a895a893a842987296a28597a491a4905282a042a0a9809580a940a28592859543)) = box17503_14_gram2015_run24 := by decide +kernel

private def box17503_14_gram2015_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2015_run24.bind (run row17503Orientation.signs 8 0x40989076605465925092976297a172519231903121a0a980a940324097a895a893a842987296a28597a491a49052))).map Grid.toRows)
private def box17503_14_gram2015_run32 : Option (Grid 11) := box17503_14_gram2015_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2015_run32_eq : (box17503_14_gram2015_run24.bind (run row17503Orientation.signs 8 0x40989076605465925092976297a172519231903121a0a980a940324097a895a893a842987296a28597a491a49052)) = box17503_14_gram2015_run32 := by decide +kernel

private def box17503_14_gram2015_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2015_run32.bind (run row17503Orientation.signs 8 0x40989076605465925092976297a172519231903121a0a980a940324097a8))).map Grid.toRows)
private def box17503_14_gram2015_run40 : Option (Grid 11) := box17503_14_gram2015_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2015_run40_eq : (box17503_14_gram2015_run32.bind (run row17503Orientation.signs 8 0x40989076605465925092976297a172519231903121a0a980a940324097a8)) = box17503_14_gram2015_run40 := by decide +kernel

private def box17503_14_gram2015_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2015_run40.bind (run row17503Orientation.signs 7 0x40989076605465925092976297a1))).map Grid.toRows)
private def box17503_14_gram2015_run48 : Option (Grid 11) := box17503_14_gram2015_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2015_run48_eq : (box17503_14_gram2015_run40.bind (run row17503Orientation.signs 7 0x40989076605465925092976297a1)) = box17503_14_gram2015_run48 := by decide +kernel

private theorem box17503_14_gram2015_run : box17503_14_gram2013_right.bind (run row17503Orientation.signs 55 0x40989076605465925092976297a172519231903121a0a980a940324097a895a893a842987296a28597a491a4905282a042a0a9809580a940a28592859543905282a093a8a28592859084954375a154a1a98193814381408182a053a851a850a8a285918484a174a1a381a08182a0) = box17503_14_gram2015_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x40989076605465925092976297a172519231903121a0a980a940324097a895a893a842987296a28597a491a4905282a042a0a9809580a940a28592859543905282a093a8a28592859084954375a154a1a98193814381408182a053a851a850a8a285918484a174a1a381a08182a0 box17503_14_gram2015_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x40989076605465925092976297a172519231903121a0a980a940324097a895a893a842987296a28597a491a4905282a042a0a9809580a940a28592859543905282a093a8a28592859084954375a154a1a98193814381408182a053a851a8 box17503_14_gram2015_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x40989076605465925092976297a172519231903121a0a980a940324097a895a893a842987296a28597a491a4905282a042a0a9809580a940a28592859543905282a093a8a28592859084954375a1 box17503_14_gram2015_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x40989076605465925092976297a172519231903121a0a980a940324097a895a893a842987296a28597a491a4905282a042a0a9809580a940a28592859543 box17503_14_gram2015_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x40989076605465925092976297a172519231903121a0a980a940324097a895a893a842987296a28597a491a49052 box17503_14_gram2015_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x40989076605465925092976297a172519231903121a0a980a940324097a8 box17503_14_gram2015_run40_eq (box17503_14_gram2015_run48_eq))))))

def box17503_14_gram2015 : Tree 11 := .close 55 0x40989076605465925092976297a172519231903121a0a980a940324097a895a893a842987296a28597a491a4905282a042a0a9809580a940a28592859543905282a093a8a28592859084954375a154a1a98193814381408182a053a851a850a8a285918484a174a1a381a08182a0
private theorem box17503_14_gram2015_checked : box17503_14_gram2015.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2013_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2015_run (by decide +kernel)

def box17503_14_gram2013 : Tree 11 := .split 34 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a28582a0a28582a070a887a17451a25175a851a8918487a3918384a1a3819381a0818031 1 10 (132860030457040) box17503_14_gram2014 box17503_14_gram2015
private theorem box17503_14_gram2013_checked : box17503_14_gram2013.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2012_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2013_run box17503_14_gram2013_left_eq box17503_14_gram2013_right_eq box17503_14_gram2014_checked box17503_14_gram2015_checked

private def box17503_14_gram2016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2012_right.bind (run row17503Orientation.signs 8 0x9381918487a3918384a1a38193818031))).map Grid.toRows)
private def box17503_14_gram2016_run0 : Option (Grid 11) := box17503_14_gram2016_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2016_run0_eq : (box17503_14_gram2012_right.bind (run row17503Orientation.signs 8 0x9381918487a3918384a1a38193818031)) = box17503_14_gram2016_run0 := by decide +kernel

private theorem box17503_14_gram2016_run : box17503_14_gram2012_right.bind (run row17503Orientation.signs 8 0x9381918487a3918384a1a38193818031) = box17503_14_gram2016_run0 :=
  box17503_14_gram2016_run0_eq

private def box17503_14_gram2016_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2016_run0 0 0 1 10 (132860030457040) false).map Grid.toRows)
private def box17503_14_gram2016_left : Option (Grid 11) := box17503_14_gram2016_leftRows.map Grid.ofRows
private theorem box17503_14_gram2016_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2016_run0 0 0 1 10 (132860030457040) false = box17503_14_gram2016_left := by decide +kernel

private def box17503_14_gram2016_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2016_run0 0 0 1 10 (132860030457040) true).map Grid.toRows)
private def box17503_14_gram2016_right : Option (Grid 11) := box17503_14_gram2016_rightRows.map Grid.ofRows
private theorem box17503_14_gram2016_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2016_run0 0 0 1 10 (132860030457040) true = box17503_14_gram2016_right := by decide +kernel

private def box17503_14_gram2017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2016_left.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a285918382a093a8a28582a0a285a94182a0a28582a0a28582a0a25151a89184918384a1a381a081))).map Grid.toRows)
private def box17503_14_gram2017_run0 : Option (Grid 11) := box17503_14_gram2017_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2017_run0_eq : (box17503_14_gram2016_left.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a285918382a093a8a28582a0a285a94182a0a28582a0a28582a0a25151a89184918384a1a381a081)) = box17503_14_gram2017_run0 := by decide +kernel

private def box17503_14_gram2017_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2017_run0.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a285918382a093a8a28582a0a285a94182a0a28582a0a285))).map Grid.toRows)
private def box17503_14_gram2017_run8 : Option (Grid 11) := box17503_14_gram2017_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2017_run8_eq : (box17503_14_gram2017_run0.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a285918382a093a8a28582a0a285a94182a0a28582a0a285)) = box17503_14_gram2017_run8 := by decide +kernel

private def box17503_14_gram2017_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2017_run8.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a285918382a093a8))).map Grid.toRows)
private def box17503_14_gram2017_run16 : Option (Grid 11) := box17503_14_gram2017_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2017_run16_eq : (box17503_14_gram2017_run8.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a285918382a093a8)) = box17503_14_gram2017_run16 := by decide +kernel

private def box17503_14_gram2017_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2017_run16.bind (run row17503Orientation.signs 3 0xa285918382a0))).map Grid.toRows)
private def box17503_14_gram2017_run24 : Option (Grid 11) := box17503_14_gram2017_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2017_run24_eq : (box17503_14_gram2017_run16.bind (run row17503Orientation.signs 3 0xa285918382a0)) = box17503_14_gram2017_run24 := by decide +kernel

private theorem box17503_14_gram2017_run : box17503_14_gram2016_left.bind (run row17503Orientation.signs 27 0xa285918382a093a8a285a94182a0a285918382a093a8a28582a0a285a94182a0a28582a0a28582a0a25151a89184918384a1a381a081) = box17503_14_gram2017_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa285918382a093a8a285a94182a0a285918382a093a8a28582a0a285a94182a0a28582a0a28582a0a25151a89184918384a1a381a081 box17503_14_gram2017_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa285918382a093a8a285a94182a0a285918382a093a8a28582a0a285a94182a0a28582a0a285 box17503_14_gram2017_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa285918382a093a8a285a94182a0a285918382a093a8 box17503_14_gram2017_run16_eq (box17503_14_gram2017_run24_eq)))

private def box17503_14_gram2017_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2017_run24 0 0 8 10 (-34233587601417) false).map Grid.toRows)
private def box17503_14_gram2017_left : Option (Grid 11) := box17503_14_gram2017_leftRows.map Grid.ofRows
private theorem box17503_14_gram2017_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2017_run24 0 0 8 10 (-34233587601417) false = box17503_14_gram2017_left := by decide +kernel

private def box17503_14_gram2017_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2017_run24 0 0 8 10 (-34233587601417) true).map Grid.toRows)
private def box17503_14_gram2017_right : Option (Grid 11) := box17503_14_gram2017_rightRows.map Grid.ofRows
private theorem box17503_14_gram2017_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2017_run24 0 0 8 10 (-34233587601417) true = box17503_14_gram2017_right := by decide +kernel

private def box17503_14_gram2018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2017_left.bind (run row17503Orientation.signs 8 0x809490529285954354a1438182a095a893a853a851a850a8a28584a140a1a381a081a94182a0))).map Grid.toRows)
private def box17503_14_gram2018_run0 : Option (Grid 11) := box17503_14_gram2018_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2018_run0_eq : (box17503_14_gram2017_left.bind (run row17503Orientation.signs 8 0x809490529285954354a1438182a095a893a853a851a850a8a28584a140a1a381a081a94182a0)) = box17503_14_gram2018_run0 := by decide +kernel

private def box17503_14_gram2018_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2018_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a1438182a095a893a853a851a8))).map Grid.toRows)
private def box17503_14_gram2018_run8 : Option (Grid 11) := box17503_14_gram2018_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2018_run8_eq : (box17503_14_gram2018_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a1438182a095a893a853a851a8)) = box17503_14_gram2018_run8 := by decide +kernel

private def box17503_14_gram2018_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2018_run8.bind (run row17503Orientation.signs 3 0x809490529285))).map Grid.toRows)
private def box17503_14_gram2018_run16 : Option (Grid 11) := box17503_14_gram2018_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2018_run16_eq : (box17503_14_gram2018_run8.bind (run row17503Orientation.signs 3 0x809490529285)) = box17503_14_gram2018_run16 := by decide +kernel

private theorem box17503_14_gram2018_run : box17503_14_gram2017_left.bind (run row17503Orientation.signs 19 0x809490529285954354a1438182a095a893a853a851a850a8a28584a140a1a381a081a94182a0) = box17503_14_gram2018_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x809490529285954354a1438182a095a893a853a851a850a8a28584a140a1a381a081a94182a0 box17503_14_gram2018_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x809490529285954354a1438182a095a893a853a851a8 box17503_14_gram2018_run8_eq (box17503_14_gram2018_run16_eq))

def box17503_14_gram2018 : Tree 11 := .close 19 0x809490529285954354a1438182a095a893a853a851a850a8a28584a140a1a381a081a94182a0
private theorem box17503_14_gram2018_checked : box17503_14_gram2018.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2017_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2018_run (by decide +kernel)

private def box17503_14_gram2019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2017_right.bind (run row17503Orientation.signs 8 0x4098907660729762725121a097a87296a2859285954375a154a197814381a94182a053a851a870a8918487a184a140a1a081))).map Grid.toRows)
private def box17503_14_gram2019_run0 : Option (Grid 11) := box17503_14_gram2019_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2019_run0_eq : (box17503_14_gram2017_right.bind (run row17503Orientation.signs 8 0x4098907660729762725121a097a87296a2859285954375a154a197814381a94182a053a851a870a8918487a184a140a1a081)) = box17503_14_gram2019_run0 := by decide +kernel

private def box17503_14_gram2019_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2019_run0.bind (run row17503Orientation.signs 8 0x4098907660729762725121a097a87296a2859285954375a154a197814381a94182a0))).map Grid.toRows)
private def box17503_14_gram2019_run8 : Option (Grid 11) := box17503_14_gram2019_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2019_run8_eq : (box17503_14_gram2019_run0.bind (run row17503Orientation.signs 8 0x4098907660729762725121a097a87296a2859285954375a154a197814381a94182a0)) = box17503_14_gram2019_run8 := by decide +kernel

private def box17503_14_gram2019_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2019_run8.bind (run row17503Orientation.signs 8 0x4098907660729762725121a097a87296a285))).map Grid.toRows)
private def box17503_14_gram2019_run16 : Option (Grid 11) := box17503_14_gram2019_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2019_run16_eq : (box17503_14_gram2019_run8.bind (run row17503Orientation.signs 8 0x4098907660729762725121a097a87296a285)) = box17503_14_gram2019_run16 := by decide +kernel

private def box17503_14_gram2019_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2019_run16.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_14_gram2019_run24 : Option (Grid 11) := box17503_14_gram2019_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2019_run24_eq : (box17503_14_gram2019_run16.bind (run row17503Orientation.signs 1 0x4098)) = box17503_14_gram2019_run24 := by decide +kernel

private theorem box17503_14_gram2019_run : box17503_14_gram2017_right.bind (run row17503Orientation.signs 25 0x4098907660729762725121a097a87296a2859285954375a154a197814381a94182a053a851a870a8918487a184a140a1a081) = box17503_14_gram2019_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x4098907660729762725121a097a87296a2859285954375a154a197814381a94182a053a851a870a8918487a184a140a1a081 box17503_14_gram2019_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x4098907660729762725121a097a87296a2859285954375a154a197814381a94182a0 box17503_14_gram2019_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x4098907660729762725121a097a87296a285 box17503_14_gram2019_run16_eq (box17503_14_gram2019_run24_eq)))

def box17503_14_gram2019 : Tree 11 := .close 25 0x4098907660729762725121a097a87296a2859285954375a154a197814381a94182a053a851a870a8918487a184a140a1a081
private theorem box17503_14_gram2019_checked : box17503_14_gram2019.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2017_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2019_run (by decide +kernel)

def box17503_14_gram2017 : Tree 11 := .split 27 0xa285918382a093a8a285a94182a0a285918382a093a8a28582a0a285a94182a0a28582a0a28582a0a25151a89184918384a1a381a081 8 10 (-34233587601417) box17503_14_gram2018 box17503_14_gram2019
private theorem box17503_14_gram2017_checked : box17503_14_gram2017.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2016_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2017_run box17503_14_gram2017_left_eq box17503_14_gram2017_right_eq box17503_14_gram2018_checked box17503_14_gram2019_checked

private def box17503_14_gram2020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2016_right.bind (run row17503Orientation.signs 8 0x95a8a2859285905282a0a980a2859285905282a0a285928582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285954382a093a8a94354a14381a251a94193a853a851a850a8918384a1a381a081a941))).map Grid.toRows)
private def box17503_14_gram2020_run0 : Option (Grid 11) := box17503_14_gram2020_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2020_run0_eq : (box17503_14_gram2016_right.bind (run row17503Orientation.signs 8 0x95a8a2859285905282a0a980a2859285905282a0a285928582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285954382a093a8a94354a14381a251a94193a853a851a850a8918384a1a381a081a941)) = box17503_14_gram2020_run0 := by decide +kernel

private def box17503_14_gram2020_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2020_run0.bind (run row17503Orientation.signs 8 0x95a8a2859285905282a0a980a2859285905282a0a285928582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285954382a093a8a94354a14381a251a94193a8))).map Grid.toRows)
private def box17503_14_gram2020_run8 : Option (Grid 11) := box17503_14_gram2020_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2020_run8_eq : (box17503_14_gram2020_run0.bind (run row17503Orientation.signs 8 0x95a8a2859285905282a0a980a2859285905282a0a285928582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285954382a093a8a94354a14381a251a94193a8)) = box17503_14_gram2020_run8 := by decide +kernel

private def box17503_14_gram2020_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2020_run8.bind (run row17503Orientation.signs 8 0x95a8a2859285905282a0a980a2859285905282a0a285928582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859543))).map Grid.toRows)
private def box17503_14_gram2020_run16 : Option (Grid 11) := box17503_14_gram2020_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2020_run16_eq : (box17503_14_gram2020_run8.bind (run row17503Orientation.signs 8 0x95a8a2859285905282a0a980a2859285905282a0a285928582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859543)) = box17503_14_gram2020_run16 := by decide +kernel

private def box17503_14_gram2020_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2020_run16.bind (run row17503Orientation.signs 8 0x95a8a2859285905282a0a980a2859285905282a0a285928582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_14_gram2020_run24 : Option (Grid 11) := box17503_14_gram2020_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2020_run24_eq : (box17503_14_gram2020_run16.bind (run row17503Orientation.signs 8 0x95a8a2859285905282a0a980a2859285905282a0a285928582a0a28582a0a28582a0a28582a0)) = box17503_14_gram2020_run24 := by decide +kernel

private def box17503_14_gram2020_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2020_run24.bind (run row17503Orientation.signs 8 0x95a8a2859285905282a0a980a2859285905282a0a285))).map Grid.toRows)
private def box17503_14_gram2020_run32 : Option (Grid 11) := box17503_14_gram2020_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2020_run32_eq : (box17503_14_gram2020_run24.bind (run row17503Orientation.signs 8 0x95a8a2859285905282a0a980a2859285905282a0a285)) = box17503_14_gram2020_run32 := by decide +kernel

private def box17503_14_gram2020_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2020_run32.bind (run row17503Orientation.signs 3 0x95a8a2859285))).map Grid.toRows)
private def box17503_14_gram2020_run40 : Option (Grid 11) := box17503_14_gram2020_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2020_run40_eq : (box17503_14_gram2020_run32.bind (run row17503Orientation.signs 3 0x95a8a2859285)) = box17503_14_gram2020_run40 := by decide +kernel

private theorem box17503_14_gram2020_run : box17503_14_gram2016_right.bind (run row17503Orientation.signs 43 0x95a8a2859285905282a0a980a2859285905282a0a285928582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285954382a093a8a94354a14381a251a94193a853a851a850a8918384a1a381a081a941) = box17503_14_gram2020_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x95a8a2859285905282a0a980a2859285905282a0a285928582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285954382a093a8a94354a14381a251a94193a853a851a850a8918384a1a381a081a941 box17503_14_gram2020_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x95a8a2859285905282a0a980a2859285905282a0a285928582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285954382a093a8a94354a14381a251a94193a8 box17503_14_gram2020_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x95a8a2859285905282a0a980a2859285905282a0a285928582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a2859543 box17503_14_gram2020_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x95a8a2859285905282a0a980a2859285905282a0a285928582a0a28582a0a28582a0a28582a0 box17503_14_gram2020_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x95a8a2859285905282a0a980a2859285905282a0a285 box17503_14_gram2020_run32_eq (box17503_14_gram2020_run40_eq)))))

private def box17503_14_gram2020_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2020_run40 0 0 8 10 (-34233587601417) false).map Grid.toRows)
private def box17503_14_gram2020_left : Option (Grid 11) := box17503_14_gram2020_leftRows.map Grid.ofRows
private theorem box17503_14_gram2020_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2020_run40 0 0 8 10 (-34233587601417) false = box17503_14_gram2020_left := by decide +kernel

private def box17503_14_gram2020_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2020_run40 0 0 8 10 (-34233587601417) true).map Grid.toRows)
private def box17503_14_gram2020_right : Option (Grid 11) := box17503_14_gram2020_rightRows.map Grid.ofRows
private theorem box17503_14_gram2020_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2020_run40 0 0 8 10 (-34233587601417) true = box17503_14_gram2020_right := by decide +kernel

private def box17503_14_gram2021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2020_left.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980958040989285a9439543905254a1438182a053a892a851a850a8a28591849084a94384a1a381a081))).map Grid.toRows)
private def box17503_14_gram2021_run0 : Option (Grid 11) := box17503_14_gram2021_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2021_run0_eq : (box17503_14_gram2020_left.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980958040989285a9439543905254a1438182a053a892a851a850a8a28591849084a94384a1a381a081)) = box17503_14_gram2021_run0 := by decide +kernel

private def box17503_14_gram2021_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2021_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980958040989285a9439543905254a1438182a053a892a851a8))).map Grid.toRows)
private def box17503_14_gram2021_run8 : Option (Grid 11) := box17503_14_gram2021_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2021_run8_eq : (box17503_14_gram2021_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980958040989285a9439543905254a1438182a053a892a851a8)) = box17503_14_gram2021_run8 := by decide +kernel

private def box17503_14_gram2021_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2021_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980958040989285a943))).map Grid.toRows)
private def box17503_14_gram2021_run16 : Option (Grid 11) := box17503_14_gram2021_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2021_run16_eq : (box17503_14_gram2021_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a041a980958040989285a943)) = box17503_14_gram2021_run16 := by decide +kernel

private def box17503_14_gram2021_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2021_run16.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_14_gram2021_run24 : Option (Grid 11) := box17503_14_gram2021_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2021_run24_eq : (box17503_14_gram2021_run16.bind (run row17503Orientation.signs 1 0x9052)) = box17503_14_gram2021_run24 := by decide +kernel

private theorem box17503_14_gram2021_run : box17503_14_gram2020_left.bind (run row17503Orientation.signs 25 0x905290a150a1a041a980958040989285a9439543905254a1438182a053a892a851a850a8a28591849084a94384a1a381a081) = box17503_14_gram2021_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x905290a150a1a041a980958040989285a9439543905254a1438182a053a892a851a850a8a28591849084a94384a1a381a081 box17503_14_gram2021_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x905290a150a1a041a980958040989285a9439543905254a1438182a053a892a851a8 box17503_14_gram2021_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x905290a150a1a041a980958040989285a943 box17503_14_gram2021_run16_eq (box17503_14_gram2021_run24_eq)))

def box17503_14_gram2021 : Tree 11 := .close 25 0x905290a150a1a041a980958040989285a9439543905254a1438182a053a892a851a850a8a28591849084a94384a1a381a081
private theorem box17503_14_gram2021_checked : box17503_14_gram2021.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2020_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2021_run (by decide +kernel)

private def box17503_14_gram2022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2020_right.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809580a9404098928591a495435092905254a182a0a98095a853a851a890a850a8a2859285a943905284a140a1a381a08182a0a980))).map Grid.toRows)
private def box17503_14_gram2022_run0 : Option (Grid 11) := box17503_14_gram2022_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2022_run0_eq : (box17503_14_gram2020_right.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809580a9404098928591a495435092905254a182a0a98095a853a851a890a850a8a2859285a943905284a140a1a381a08182a0a980)) = box17503_14_gram2022_run0 := by decide +kernel

private def box17503_14_gram2022_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2022_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809580a9404098928591a495435092905254a182a0a98095a853a851a890a850a8a2859285))).map Grid.toRows)
private def box17503_14_gram2022_run8 : Option (Grid 11) := box17503_14_gram2022_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2022_run8_eq : (box17503_14_gram2022_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809580a9404098928591a495435092905254a182a0a98095a853a851a890a850a8a2859285)) = box17503_14_gram2022_run8 := by decide +kernel

private def box17503_14_gram2022_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2022_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809580a9404098928591a495435092905254a182a0))).map Grid.toRows)
private def box17503_14_gram2022_run16 : Option (Grid 11) := box17503_14_gram2022_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2022_run16_eq : (box17503_14_gram2022_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809580a9404098928591a495435092905254a182a0)) = box17503_14_gram2022_run16 := by decide +kernel

private def box17503_14_gram2022_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2022_run16.bind (run row17503Orientation.signs 7 0x905290a150a1a041a9809580a940))).map Grid.toRows)
private def box17503_14_gram2022_run24 : Option (Grid 11) := box17503_14_gram2022_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2022_run24_eq : (box17503_14_gram2022_run16.bind (run row17503Orientation.signs 7 0x905290a150a1a041a9809580a940)) = box17503_14_gram2022_run24 := by decide +kernel

private theorem box17503_14_gram2022_run : box17503_14_gram2020_right.bind (run row17503Orientation.signs 31 0x905290a150a1a041a9809580a9404098928591a495435092905254a182a0a98095a853a851a890a850a8a2859285a943905284a140a1a381a08182a0a980) = box17503_14_gram2022_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x905290a150a1a041a9809580a9404098928591a495435092905254a182a0a98095a853a851a890a850a8a2859285a943905284a140a1a381a08182a0a980 box17503_14_gram2022_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x905290a150a1a041a9809580a9404098928591a495435092905254a182a0a98095a853a851a890a850a8a2859285 box17503_14_gram2022_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x905290a150a1a041a9809580a9404098928591a495435092905254a182a0 box17503_14_gram2022_run16_eq (box17503_14_gram2022_run24_eq)))

def box17503_14_gram2022 : Tree 11 := .close 31 0x905290a150a1a041a9809580a9404098928591a495435092905254a182a0a98095a853a851a890a850a8a2859285a943905284a140a1a381a08182a0a980
private theorem box17503_14_gram2022_checked : box17503_14_gram2022.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2020_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2022_run (by decide +kernel)

def box17503_14_gram2020 : Tree 11 := .split 43 0x95a8a2859285905282a0a980a2859285905282a0a285928582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285954382a093a8a94354a14381a251a94193a853a851a850a8918384a1a381a081a941 8 10 (-34233587601417) box17503_14_gram2021 box17503_14_gram2022
private theorem box17503_14_gram2020_checked : box17503_14_gram2020.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2016_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2020_run box17503_14_gram2020_left_eq box17503_14_gram2020_right_eq box17503_14_gram2021_checked box17503_14_gram2022_checked

def box17503_14_gram2016 : Tree 11 := .split 8 0x9381918487a3918384a1a38193818031 1 10 (132860030457040) box17503_14_gram2017 box17503_14_gram2020
private theorem box17503_14_gram2016_checked : box17503_14_gram2016.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2012_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2016_run box17503_14_gram2016_left_eq box17503_14_gram2016_right_eq box17503_14_gram2017_checked box17503_14_gram2020_checked

def box17503_14_gram2012 : Tree 11 := .split 3 0x54a195a851a8 1 8 (164730420639040) box17503_14_gram2013 box17503_14_gram2016
private theorem box17503_14_gram2012_checked : box17503_14_gram2012.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2004_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2012_run box17503_14_gram2012_left_eq box17503_14_gram2012_right_eq box17503_14_gram2013_checked box17503_14_gram2016_checked

def box17503_14_gram2004 : Tree 11 := .split 3 0x904140a1a081 8 10 (-40397740279893) box17503_14_gram2005 box17503_14_gram2012
theorem box17503_14_gram2004_checked : box17503_14_gram2004.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2003_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2004_run box17503_14_gram2004_left_eq box17503_14_gram2004_right_eq box17503_14_gram2005_checked box17503_14_gram2012_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
