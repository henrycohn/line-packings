module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17479 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17479_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17479Pattern row17479Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box17479_9_start : Option (Grid 12) := box17479_9_startRows.map Grid.ofRows
private theorem box17479_9_start_eq : (some (angleStart row17479Pattern row17479Cuts (207112806300908, 207482242207841))) = box17479_9_start := by decide +kernel

private def box17479_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_start.bind (run row17479Orientation.signs 2 0xa8754253))).map Grid.toRows)
private def box17479_9_gram0_run0 : Option (Grid 12) := box17479_9_gram0_run0Rows.map Grid.ofRows
private theorem box17479_9_gram0_run0_eq : (box17479_9_start.bind (run row17479Orientation.signs 2 0xa8754253)) = box17479_9_gram0_run0 := by decide +kernel

private theorem box17479_9_gram0_run : box17479_9_start.bind (run row17479Orientation.signs 2 0xa8754253) = box17479_9_gram0_run0 :=
  box17479_9_gram0_run0_eq

private def box17479_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_9_gram0_run0 0 0 1 5 (117528569079968) false).map Grid.toRows)
private def box17479_9_gram0_left : Option (Grid 12) := box17479_9_gram0_leftRows.map Grid.ofRows
private theorem box17479_9_gram0_left_eq : splitChild? row17479Orientation.signs box17479_9_gram0_run0 0 0 1 5 (117528569079968) false = box17479_9_gram0_left := by decide +kernel

private def box17479_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_9_gram0_run0 0 0 1 5 (117528569079968) true).map Grid.toRows)
private def box17479_9_gram0_right : Option (Grid 12) := box17479_9_gram0_rightRows.map Grid.ofRows
private theorem box17479_9_gram0_right_eq : splitChild? row17479Orientation.signs box17479_9_gram0_run0 0 0 1 5 (117528569079968) true = box17479_9_gram0_right := by decide +kernel

private def box17479_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram0_left.bind (run row17479Orientation.signs 1 0xa154))).map Grid.toRows)
private def box17479_9_gram1_run0 : Option (Grid 12) := box17479_9_gram1_run0Rows.map Grid.ofRows
private theorem box17479_9_gram1_run0_eq : (box17479_9_gram0_left.bind (run row17479Orientation.signs 1 0xa154)) = box17479_9_gram1_run0 := by decide +kernel

private theorem box17479_9_gram1_run : box17479_9_gram0_left.bind (run row17479Orientation.signs 1 0xa154) = box17479_9_gram1_run0 :=
  box17479_9_gram1_run0_eq

private def box17479_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_9_gram1_run0 0 0 0 5 (115545919763295) false).map Grid.toRows)
private def box17479_9_gram1_left : Option (Grid 12) := box17479_9_gram1_leftRows.map Grid.ofRows
private theorem box17479_9_gram1_left_eq : splitChild? row17479Orientation.signs box17479_9_gram1_run0 0 0 0 5 (115545919763295) false = box17479_9_gram1_left := by decide +kernel

private def box17479_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_9_gram1_run0 0 0 0 5 (115545919763295) true).map Grid.toRows)
private def box17479_9_gram1_right : Option (Grid 12) := box17479_9_gram1_rightRows.map Grid.ofRows
private theorem box17479_9_gram1_right_eq : splitChild? row17479Orientation.signs box17479_9_gram1_run0 0 0 0 5 (115545919763295) true = box17479_9_gram1_right := by decide +kernel

private theorem box17479_9_gram2_run : box17479_9_gram1_left.bind (run row17479Orientation.signs 0 0x0) = box17479_9_gram1_left :=
  run_from_zero row17479Orientation.signs 0 box17479_9_gram1_left

private def box17479_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_9_gram1_left 0 0 1 5 (72551732516032) false).map Grid.toRows)
private def box17479_9_gram2_left : Option (Grid 12) := box17479_9_gram2_leftRows.map Grid.ofRows
private theorem box17479_9_gram2_left_eq : splitChild? row17479Orientation.signs box17479_9_gram1_left 0 0 1 5 (72551732516032) false = box17479_9_gram2_left := by decide +kernel

private def box17479_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_9_gram1_left 0 0 1 5 (72551732516032) true).map Grid.toRows)
private def box17479_9_gram2_right : Option (Grid 12) := box17479_9_gram2_rightRows.map Grid.ofRows
private theorem box17479_9_gram2_right_eq : splitChild? row17479Orientation.signs box17479_9_gram1_left 0 0 1 5 (72551732516032) true = box17479_9_gram2_right := by decide +kernel

private def box17479_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram2_left.bind (run row17479Orientation.signs 12 0xa690a650a5b4a051ba41b541a1b451b4b154a154b581ba51))).map Grid.toRows)
private def box17479_9_gram3_run0 : Option (Grid 12) := box17479_9_gram3_run0Rows.map Grid.ofRows
private theorem box17479_9_gram3_run0_eq : (box17479_9_gram2_left.bind (run row17479Orientation.signs 12 0xa690a650a5b4a051ba41b541a1b451b4b154a154b581ba51)) = box17479_9_gram3_run0 := by decide +kernel

private theorem box17479_9_gram3_run : box17479_9_gram2_left.bind (run row17479Orientation.signs 12 0xa690a650a5b4a051ba41b541a1b451b4b154a154b581ba51) = box17479_9_gram3_run0 :=
  box17479_9_gram3_run0_eq

def box17479_9_gram3 : Tree 12 := .close 12 0xa690a650a5b4a051ba41b541a1b451b4b154a154b581ba51
private theorem box17479_9_gram3_checked : box17479_9_gram3.checkToFrom row17479Orientation.signs (fun _ => false) box17479_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box17479_9_gram3_run (by decide +kernel)

private theorem box17479_9_gram4_run : box17479_9_gram2_right.bind (run row17479Orientation.signs 0 0x0) = box17479_9_gram2_right :=
  run_from_zero row17479Orientation.signs 0 box17479_9_gram2_right

private def box17479_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_9_gram2_right 0 0 0 5 (71560407857695) false).map Grid.toRows)
private def box17479_9_gram4_left : Option (Grid 12) := box17479_9_gram4_leftRows.map Grid.ofRows
private theorem box17479_9_gram4_left_eq : splitChild? row17479Orientation.signs box17479_9_gram2_right 0 0 0 5 (71560407857695) false = box17479_9_gram4_left := by decide +kernel

private def box17479_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_9_gram2_right 0 0 0 5 (71560407857695) true).map Grid.toRows)
private def box17479_9_gram4_right : Option (Grid 12) := box17479_9_gram4_rightRows.map Grid.ofRows
private theorem box17479_9_gram4_right_eq : splitChild? row17479Orientation.signs box17479_9_gram2_right 0 0 0 5 (71560407857695) true = box17479_9_gram4_right := by decide +kernel

private def box17479_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram4_left.bind (run row17479Orientation.signs 13 0x9265956295329231213053203210915021303210926595602150))).map Grid.toRows)
private def box17479_9_gram5_run0 : Option (Grid 12) := box17479_9_gram5_run0Rows.map Grid.ofRows
private theorem box17479_9_gram5_run0_eq : (box17479_9_gram4_left.bind (run row17479Orientation.signs 13 0x9265956295329231213053203210915021303210926595602150)) = box17479_9_gram5_run0 := by decide +kernel

private theorem box17479_9_gram5_run : box17479_9_gram4_left.bind (run row17479Orientation.signs 13 0x9265956295329231213053203210915021303210926595602150) = box17479_9_gram5_run0 :=
  box17479_9_gram5_run0_eq

def box17479_9_gram5 : Tree 12 := .close 13 0x9265956295329231213053203210915021303210926595602150
private theorem box17479_9_gram5_checked : box17479_9_gram5.checkToFrom row17479Orientation.signs (fun _ => false) box17479_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box17479_9_gram5_run (by decide +kernel)

private def box17479_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram4_right.bind (run row17479Orientation.signs 12 0x7095a35097a5a095956095a4a04194607120605240512150))).map Grid.toRows)
private def box17479_9_gram6_run0 : Option (Grid 12) := box17479_9_gram6_run0Rows.map Grid.ofRows
private theorem box17479_9_gram6_run0_eq : (box17479_9_gram4_right.bind (run row17479Orientation.signs 12 0x7095a35097a5a095956095a4a04194607120605240512150)) = box17479_9_gram6_run0 := by decide +kernel

private theorem box17479_9_gram6_run : box17479_9_gram4_right.bind (run row17479Orientation.signs 12 0x7095a35097a5a095956095a4a04194607120605240512150) = box17479_9_gram6_run0 :=
  box17479_9_gram6_run0_eq

private def box17479_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_9_gram6_run0 0 0 1 5 (95040150798000) false).map Grid.toRows)
private def box17479_9_gram6_left : Option (Grid 12) := box17479_9_gram6_leftRows.map Grid.ofRows
private theorem box17479_9_gram6_left_eq : splitChild? row17479Orientation.signs box17479_9_gram6_run0 0 0 1 5 (95040150798000) false = box17479_9_gram6_left := by decide +kernel

private def box17479_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_9_gram6_run0 0 0 1 5 (95040150798000) true).map Grid.toRows)
private def box17479_9_gram6_right : Option (Grid 12) := box17479_9_gram6_rightRows.map Grid.ofRows
private theorem box17479_9_gram6_right_eq : splitChild? row17479Orientation.signs box17479_9_gram6_run0 0 0 1 5 (95040150798000) true = box17479_9_gram6_right := by decide +kernel

private def box17479_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram6_left.bind (run row17479Orientation.signs 32 0xb9a797a57195b571975170519031956071507195917570519031715097a57195917595609751705190319560715097a57195917570519031956097a571959175903195609175ba5197519031715091759751705171959751b287b154a154b58191507150))).map Grid.toRows)
private def box17479_9_gram7_run0 : Option (Grid 12) := box17479_9_gram7_run0Rows.map Grid.ofRows
private theorem box17479_9_gram7_run0_eq : (box17479_9_gram6_left.bind (run row17479Orientation.signs 32 0xb9a797a57195b571975170519031956071507195917570519031715097a57195917595609751705190319560715097a57195917570519031956097a571959175903195609175ba5197519031715091759751705171959751b287b154a154b58191507150)) = box17479_9_gram7_run0 := by decide +kernel

private def box17479_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram7_run0.bind (run row17479Orientation.signs 18 0xb9a797a57195b571975170519031956071507195917570519031715097a5719591759560))).map Grid.toRows)
private def box17479_9_gram7_run32 : Option (Grid 12) := box17479_9_gram7_run32Rows.map Grid.ofRows
private theorem box17479_9_gram7_run32_eq : (box17479_9_gram7_run0.bind (run row17479Orientation.signs 18 0xb9a797a57195b571975170519031956071507195917570519031715097a5719591759560)) = box17479_9_gram7_run32 := by decide +kernel

private theorem box17479_9_gram7_run : box17479_9_gram6_left.bind (run row17479Orientation.signs 50 0xb9a797a57195b571975170519031956071507195917570519031715097a57195917595609751705190319560715097a57195917570519031956097a571959175903195609175ba5197519031715091759751705171959751b287b154a154b58191507150) = box17479_9_gram7_run32 :=
  run_from_eq row17479Orientation.signs 32 18 0xb9a797a57195b571975170519031956071507195917570519031715097a57195917595609751705190319560715097a57195917570519031956097a571959175903195609175ba5197519031715091759751705171959751b287b154a154b58191507150 box17479_9_gram7_run0_eq (box17479_9_gram7_run32_eq)

private def box17479_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_9_gram7_run32 0 0 0 5 (93553163810495) false).map Grid.toRows)
private def box17479_9_gram7_left : Option (Grid 12) := box17479_9_gram7_leftRows.map Grid.ofRows
private theorem box17479_9_gram7_left_eq : splitChild? row17479Orientation.signs box17479_9_gram7_run32 0 0 0 5 (93553163810495) false = box17479_9_gram7_left := by decide +kernel

private def box17479_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_9_gram7_run32 0 0 0 5 (93553163810495) true).map Grid.toRows)
private def box17479_9_gram7_right : Option (Grid 12) := box17479_9_gram7_rightRows.map Grid.ofRows
private theorem box17479_9_gram7_right_eq : splitChild? row17479Orientation.signs box17479_9_gram7_run32 0 0 0 5 (93553163810495) true = box17479_9_gram7_right := by decide +kernel

private def box17479_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram7_left.bind (run row17479Orientation.signs 17 0xb1a7ba9797a571a5b195a195b985a1759175a5b49853b571ba519560975071505310))).map Grid.toRows)
private def box17479_9_gram8_run0 : Option (Grid 12) := box17479_9_gram8_run0Rows.map Grid.ofRows
private theorem box17479_9_gram8_run0_eq : (box17479_9_gram7_left.bind (run row17479Orientation.signs 17 0xb1a7ba9797a571a5b195a195b985a1759175a5b49853b571ba519560975071505310)) = box17479_9_gram8_run0 := by decide +kernel

private theorem box17479_9_gram8_run : box17479_9_gram7_left.bind (run row17479Orientation.signs 17 0xb1a7ba9797a571a5b195a195b985a1759175a5b49853b571ba519560975071505310) = box17479_9_gram8_run0 :=
  box17479_9_gram8_run0_eq

def box17479_9_gram8 : Tree 12 := .close 17 0xb1a7ba9797a571a5b195a195b985a1759175a5b49853b571ba519560975071505310
private theorem box17479_9_gram8_checked : box17479_9_gram8.checkToFrom row17479Orientation.signs (fun _ => false) box17479_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box17479_9_gram8_run (by decide +kernel)

private def box17479_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram7_right.bind (run row17479Orientation.signs 22 0x512021b992b8b298b9a797a5b195b9859265a5b498539832b571b271ba519751953195609250715021505310))).map Grid.toRows)
private def box17479_9_gram9_run0 : Option (Grid 12) := box17479_9_gram9_run0Rows.map Grid.ofRows
private theorem box17479_9_gram9_run0_eq : (box17479_9_gram7_right.bind (run row17479Orientation.signs 22 0x512021b992b8b298b9a797a5b195b9859265a5b498539832b571b271ba519751953195609250715021505310)) = box17479_9_gram9_run0 := by decide +kernel

private theorem box17479_9_gram9_run : box17479_9_gram7_right.bind (run row17479Orientation.signs 22 0x512021b992b8b298b9a797a5b195b9859265a5b498539832b571b271ba519751953195609250715021505310) = box17479_9_gram9_run0 :=
  box17479_9_gram9_run0_eq

def box17479_9_gram9 : Tree 12 := .close 22 0x512021b992b8b298b9a797a5b195b9859265a5b498539832b571b271ba519751953195609250715021505310
private theorem box17479_9_gram9_checked : box17479_9_gram9.checkToFrom row17479Orientation.signs (fun _ => false) box17479_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box17479_9_gram9_run (by decide +kernel)

def box17479_9_gram7 : Tree 12 := .split 50 0xb9a797a57195b571975170519031956071507195917570519031715097a57195917595609751705190319560715097a57195917570519031956097a571959175903195609175ba5197519031715091759751705171959751b287b154a154b58191507150 0 5 (93553163810495) box17479_9_gram8 box17479_9_gram9
private theorem box17479_9_gram7_checked : box17479_9_gram7.checkToFrom row17479Orientation.signs (fun _ => false) box17479_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box17479_9_gram7_run box17479_9_gram7_left_eq box17479_9_gram7_right_eq box17479_9_gram8_checked box17479_9_gram9_checked

private def box17479_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram6_right.bind (run row17479Orientation.signs 15 0xa075a04343212130321042512130321021303210a3954253405121505310))).map Grid.toRows)
private def box17479_9_gram10_run0 : Option (Grid 12) := box17479_9_gram10_run0Rows.map Grid.ofRows
private theorem box17479_9_gram10_run0_eq : (box17479_9_gram6_right.bind (run row17479Orientation.signs 15 0xa075a04343212130321042512130321021303210a3954253405121505310)) = box17479_9_gram10_run0 := by decide +kernel

private theorem box17479_9_gram10_run : box17479_9_gram6_right.bind (run row17479Orientation.signs 15 0xa075a04343212130321042512130321021303210a3954253405121505310) = box17479_9_gram10_run0 :=
  box17479_9_gram10_run0_eq

private def box17479_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_9_gram10_run0 0 0 0 5 (93553163810495) false).map Grid.toRows)
private def box17479_9_gram10_left : Option (Grid 12) := box17479_9_gram10_leftRows.map Grid.ofRows
private theorem box17479_9_gram10_left_eq : splitChild? row17479Orientation.signs box17479_9_gram10_run0 0 0 0 5 (93553163810495) false = box17479_9_gram10_left := by decide +kernel

private def box17479_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_9_gram10_run0 0 0 0 5 (93553163810495) true).map Grid.toRows)
private def box17479_9_gram10_right : Option (Grid 12) := box17479_9_gram10_rightRows.map Grid.ofRows
private theorem box17479_9_gram10_right_eq : splitChild? row17479Orientation.signs box17479_9_gram10_run0 0 0 0 5 (93553163810495) true = box17479_9_gram10_right := by decide +kernel

private def box17479_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram10_left.bind (run row17479Orientation.signs 32 0xb29898b7b9a7b29797a587959265b9a498537592b982b942ba32983287b1b2719231b321956094609750213071203210a297b28797a5a3957195926594a3985342539053605243219560975064509150715021505310))).map Grid.toRows)
private def box17479_9_gram11_run0 : Option (Grid 12) := box17479_9_gram11_run0Rows.map Grid.ofRows
private theorem box17479_9_gram11_run0_eq : (box17479_9_gram10_left.bind (run row17479Orientation.signs 32 0xb29898b7b9a7b29797a587959265b9a498537592b982b942ba32983287b1b2719231b321956094609750213071203210a297b28797a5a3957195926594a3985342539053605243219560975064509150715021505310)) = box17479_9_gram11_run0 := by decide +kernel

private def box17479_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram11_run0.bind (run row17479Orientation.signs 11 0xb29898b7b9a7b29797a587959265b9a498537592b982))).map Grid.toRows)
private def box17479_9_gram11_run32 : Option (Grid 12) := box17479_9_gram11_run32Rows.map Grid.ofRows
private theorem box17479_9_gram11_run32_eq : (box17479_9_gram11_run0.bind (run row17479Orientation.signs 11 0xb29898b7b9a7b29797a587959265b9a498537592b982)) = box17479_9_gram11_run32 := by decide +kernel

private theorem box17479_9_gram11_run : box17479_9_gram10_left.bind (run row17479Orientation.signs 43 0xb29898b7b9a7b29797a587959265b9a498537592b982b942ba32983287b1b2719231b321956094609750213071203210a297b28797a5a3957195926594a3985342539053605243219560975064509150715021505310) = box17479_9_gram11_run32 :=
  run_from_eq row17479Orientation.signs 32 11 0xb29898b7b9a7b29797a587959265b9a498537592b982b942ba32983287b1b2719231b321956094609750213071203210a297b28797a5a3957195926594a3985342539053605243219560975064509150715021505310 box17479_9_gram11_run0_eq (box17479_9_gram11_run32_eq)

def box17479_9_gram11 : Tree 12 := .close 43 0xb29898b7b9a7b29797a587959265b9a498537592b982b942ba32983287b1b2719231b321956094609750213071203210a297b28797a5a3957195926594a3985342539053605243219560975064509150715021505310
private theorem box17479_9_gram11_checked : box17479_9_gram11.checkToFrom row17479Orientation.signs (fun _ => false) box17479_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box17479_9_gram11_run (by decide +kernel)

private def box17479_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram10_right.bind (run row17479Orientation.signs 32 0x20a7a297a09797a590a5a0957095a075a2659265a6b4a5b4b6a4ba64b593b5837592b382ba32b681b690a69095609750b9a7b297a29797a5b685a0759265b3a4b064619390537592b982b072ba329832b571b271b64195609750925071506310b9a7a29797a5a3957195709592656193b98398539053b3829832b27186514321956064509250615063403210b28797a57195b3a4905361526052ba5142514321956097504250a1509150715021505310))).map Grid.toRows)
private def box17479_9_gram12_run0 : Option (Grid 12) := box17479_9_gram12_run0Rows.map Grid.ofRows
private theorem box17479_9_gram12_run0_eq : (box17479_9_gram10_right.bind (run row17479Orientation.signs 32 0x20a7a297a09797a590a5a0957095a075a2659265a6b4a5b4b6a4ba64b593b5837592b382ba32b681b690a69095609750b9a7b297a29797a5b685a0759265b3a4b064619390537592b982b072ba329832b571b271b64195609750925071506310b9a7a29797a5a3957195709592656193b98398539053b3829832b27186514321956064509250615063403210b28797a57195b3a4905361526052ba5142514321956097504250a1509150715021505310)) = box17479_9_gram12_run0 := by decide +kernel

private def box17479_9_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram12_run0.bind (run row17479Orientation.signs 32 0x20a7a297a09797a590a5a0957095a075a2659265a6b4a5b4b6a4ba64b593b5837592b382ba32b681b690a69095609750b9a7b297a29797a5b685a0759265b3a4b064619390537592b982b072ba329832b571b271b64195609750925071506310b9a7a29797a5a3957195709592656193))).map Grid.toRows)
private def box17479_9_gram12_run32 : Option (Grid 12) := box17479_9_gram12_run32Rows.map Grid.ofRows
private theorem box17479_9_gram12_run32_eq : (box17479_9_gram12_run0.bind (run row17479Orientation.signs 32 0x20a7a297a09797a590a5a0957095a075a2659265a6b4a5b4b6a4ba64b593b5837592b382ba32b681b690a69095609750b9a7b297a29797a5b685a0759265b3a4b064619390537592b982b072ba329832b571b271b64195609750925071506310b9a7a29797a5a3957195709592656193)) = box17479_9_gram12_run32 := by decide +kernel

private def box17479_9_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram12_run32.bind (run row17479Orientation.signs 24 0x20a7a297a09797a590a5a0957095a075a2659265a6b4a5b4b6a4ba64b593b5837592b382ba32b681b690a69095609750))).map Grid.toRows)
private def box17479_9_gram12_run64 : Option (Grid 12) := box17479_9_gram12_run64Rows.map Grid.ofRows
private theorem box17479_9_gram12_run64_eq : (box17479_9_gram12_run32.bind (run row17479Orientation.signs 24 0x20a7a297a09797a590a5a0957095a075a2659265a6b4a5b4b6a4ba64b593b5837592b382ba32b681b690a69095609750)) = box17479_9_gram12_run64 := by decide +kernel

private theorem box17479_9_gram12_run : box17479_9_gram10_right.bind (run row17479Orientation.signs 88 0x20a7a297a09797a590a5a0957095a075a2659265a6b4a5b4b6a4ba64b593b5837592b382ba32b681b690a69095609750b9a7b297a29797a5b685a0759265b3a4b064619390537592b982b072ba329832b571b271b64195609750925071506310b9a7a29797a5a3957195709592656193b98398539053b3829832b27186514321956064509250615063403210b28797a57195b3a4905361526052ba5142514321956097504250a1509150715021505310) = box17479_9_gram12_run64 :=
  run_from_eq row17479Orientation.signs 32 56 0x20a7a297a09797a590a5a0957095a075a2659265a6b4a5b4b6a4ba64b593b5837592b382ba32b681b690a69095609750b9a7b297a29797a5b685a0759265b3a4b064619390537592b982b072ba329832b571b271b64195609750925071506310b9a7a29797a5a3957195709592656193b98398539053b3829832b27186514321956064509250615063403210b28797a57195b3a4905361526052ba5142514321956097504250a1509150715021505310 box17479_9_gram12_run0_eq (run_from_eq row17479Orientation.signs 32 24 0x20a7a297a09797a590a5a0957095a075a2659265a6b4a5b4b6a4ba64b593b5837592b382ba32b681b690a69095609750b9a7b297a29797a5b685a0759265b3a4b064619390537592b982b072ba329832b571b271b64195609750925071506310b9a7a29797a5a3957195709592656193 box17479_9_gram12_run32_eq (box17479_9_gram12_run64_eq))

def box17479_9_gram12 : Tree 12 := .close 88 0x20a7a297a09797a590a5a0957095a075a2659265a6b4a5b4b6a4ba64b593b5837592b382ba32b681b690a69095609750b9a7b297a29797a5b685a0759265b3a4b064619390537592b982b072ba329832b571b271b64195609750925071506310b9a7a29797a5a3957195709592656193b98398539053b3829832b27186514321956064509250615063403210b28797a57195b3a4905361526052ba5142514321956097504250a1509150715021505310
private theorem box17479_9_gram12_checked : box17479_9_gram12.checkToFrom row17479Orientation.signs (fun _ => false) box17479_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box17479_9_gram12_run (by decide +kernel)

def box17479_9_gram10 : Tree 12 := .split 15 0xa075a04343212130321042512130321021303210a3954253405121505310 0 5 (93553163810495) box17479_9_gram11 box17479_9_gram12
private theorem box17479_9_gram10_checked : box17479_9_gram10.checkToFrom row17479Orientation.signs (fun _ => false) box17479_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box17479_9_gram10_run box17479_9_gram10_left_eq box17479_9_gram10_right_eq box17479_9_gram11_checked box17479_9_gram12_checked

def box17479_9_gram6 : Tree 12 := .split 12 0x7095a35097a5a095956095a4a04194607120605240512150 1 5 (95040150798000) box17479_9_gram7 box17479_9_gram10
private theorem box17479_9_gram6_checked : box17479_9_gram6.checkToFrom row17479Orientation.signs (fun _ => false) box17479_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box17479_9_gram6_run box17479_9_gram6_left_eq box17479_9_gram6_right_eq box17479_9_gram7_checked box17479_9_gram10_checked

def box17479_9_gram4 : Tree 12 := .split 0 0x0 0 5 (71560407857695) box17479_9_gram5 box17479_9_gram6
private theorem box17479_9_gram4_checked : box17479_9_gram4.checkToFrom row17479Orientation.signs (fun _ => false) box17479_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box17479_9_gram4_run box17479_9_gram4_left_eq box17479_9_gram4_right_eq box17479_9_gram5_checked box17479_9_gram6_checked

def box17479_9_gram2 : Tree 12 := .split 0 0x0 1 5 (72551732516032) box17479_9_gram3 box17479_9_gram4
private theorem box17479_9_gram2_checked : box17479_9_gram2.checkToFrom row17479Orientation.signs (fun _ => false) box17479_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box17479_9_gram2_run box17479_9_gram2_left_eq box17479_9_gram2_right_eq box17479_9_gram3_checked box17479_9_gram4_checked

private def box17479_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram1_right.bind (run row17479Orientation.signs 5 0x40314310403143104051))).map Grid.toRows)
private def box17479_9_gram13_run0 : Option (Grid 12) := box17479_9_gram13_run0Rows.map Grid.ofRows
private theorem box17479_9_gram13_run0_eq : (box17479_9_gram1_right.bind (run row17479Orientation.signs 5 0x40314310403143104051)) = box17479_9_gram13_run0 := by decide +kernel

private theorem box17479_9_gram13_run : box17479_9_gram1_right.bind (run row17479Orientation.signs 5 0x40314310403143104051) = box17479_9_gram13_run0 :=
  box17479_9_gram13_run0_eq

private def box17479_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_9_gram13_run0 0 0 1 5 (72551732516032) false).map Grid.toRows)
private def box17479_9_gram13_left : Option (Grid 12) := box17479_9_gram13_leftRows.map Grid.ofRows
private theorem box17479_9_gram13_left_eq : splitChild? row17479Orientation.signs box17479_9_gram13_run0 0 0 1 5 (72551732516032) false = box17479_9_gram13_left := by decide +kernel

private def box17479_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_9_gram13_run0 0 0 1 5 (72551732516032) true).map Grid.toRows)
private def box17479_9_gram13_right : Option (Grid 12) := box17479_9_gram13_rightRows.map Grid.ofRows
private theorem box17479_9_gram13_right_eq : splitChild? row17479Orientation.signs box17479_9_gram13_run0 0 0 1 5 (72551732516032) true = box17479_9_gram13_right := by decide +kernel

private def box17479_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram13_left.bind (run row17479Orientation.signs 9 0x946064509430431060524051504140314310))).map Grid.toRows)
private def box17479_9_gram14_run0 : Option (Grid 12) := box17479_9_gram14_run0Rows.map Grid.ofRows
private theorem box17479_9_gram14_run0_eq : (box17479_9_gram13_left.bind (run row17479Orientation.signs 9 0x946064509430431060524051504140314310)) = box17479_9_gram14_run0 := by decide +kernel

private theorem box17479_9_gram14_run : box17479_9_gram13_left.bind (run row17479Orientation.signs 9 0x946064509430431060524051504140314310) = box17479_9_gram14_run0 :=
  box17479_9_gram14_run0_eq

def box17479_9_gram14 : Tree 12 := .close 9 0x946064509430431060524051504140314310
private theorem box17479_9_gram14_checked : box17479_9_gram14.checkToFrom row17479Orientation.signs (fun _ => false) box17479_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box17479_9_gram14_run (by decide +kernel)

private def box17479_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram13_right.bind (run row17479Orientation.signs 7 0x6052504140314310405140314310))).map Grid.toRows)
private def box17479_9_gram15_run0 : Option (Grid 12) := box17479_9_gram15_run0Rows.map Grid.ofRows
private theorem box17479_9_gram15_run0_eq : (box17479_9_gram13_right.bind (run row17479Orientation.signs 7 0x6052504140314310405140314310)) = box17479_9_gram15_run0 := by decide +kernel

private theorem box17479_9_gram15_run : box17479_9_gram13_right.bind (run row17479Orientation.signs 7 0x6052504140314310405140314310) = box17479_9_gram15_run0 :=
  box17479_9_gram15_run0_eq

private def box17479_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_9_gram15_run0 0 0 0 5 (148609018615377) false).map Grid.toRows)
private def box17479_9_gram15_left : Option (Grid 12) := box17479_9_gram15_leftRows.map Grid.ofRows
private theorem box17479_9_gram15_left_eq : splitChild? row17479Orientation.signs box17479_9_gram15_run0 0 0 0 5 (148609018615377) false = box17479_9_gram15_left := by decide +kernel

private def box17479_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_9_gram15_run0 0 0 0 5 (148609018615377) true).map Grid.toRows)
private def box17479_9_gram15_right : Option (Grid 12) := box17479_9_gram15_rightRows.map Grid.ofRows
private theorem box17479_9_gram15_right_eq : splitChild? row17479Orientation.signs box17479_9_gram15_run0 0 0 0 5 (148609018615377) true = box17479_9_gram15_right := by decide +kernel

private def box17479_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram15_left.bind (run row17479Orientation.signs 6 0x956095406052403194604310))).map Grid.toRows)
private def box17479_9_gram16_run0 : Option (Grid 12) := box17479_9_gram16_run0Rows.map Grid.ofRows
private theorem box17479_9_gram16_run0_eq : (box17479_9_gram15_left.bind (run row17479Orientation.signs 6 0x956095406052403194604310)) = box17479_9_gram16_run0 := by decide +kernel

private theorem box17479_9_gram16_run : box17479_9_gram15_left.bind (run row17479Orientation.signs 6 0x956095406052403194604310) = box17479_9_gram16_run0 :=
  box17479_9_gram16_run0_eq

private def box17479_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_9_gram16_run0 0 0 1 5 (95040150798000) false).map Grid.toRows)
private def box17479_9_gram16_left : Option (Grid 12) := box17479_9_gram16_leftRows.map Grid.ofRows
private theorem box17479_9_gram16_left_eq : splitChild? row17479Orientation.signs box17479_9_gram16_run0 0 0 1 5 (95040150798000) false = box17479_9_gram16_left := by decide +kernel

private def box17479_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_9_gram16_run0 0 0 1 5 (95040150798000) true).map Grid.toRows)
private def box17479_9_gram16_right : Option (Grid 12) := box17479_9_gram16_rightRows.map Grid.ofRows
private theorem box17479_9_gram16_right_eq : splitChild? row17479Orientation.signs box17479_9_gram16_run0 0 0 1 5 (95040150798000) true = box17479_9_gram16_right := by decide +kernel

private def box17479_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram16_left.bind (run row17479Orientation.signs 6 0x209592659065953191505310))).map Grid.toRows)
private def box17479_9_gram17_run0 : Option (Grid 12) := box17479_9_gram17_run0Rows.map Grid.ofRows
private theorem box17479_9_gram17_run0_eq : (box17479_9_gram16_left.bind (run row17479Orientation.signs 6 0x209592659065953191505310)) = box17479_9_gram17_run0 := by decide +kernel

private theorem box17479_9_gram17_run : box17479_9_gram16_left.bind (run row17479Orientation.signs 6 0x209592659065953191505310) = box17479_9_gram17_run0 :=
  box17479_9_gram17_run0_eq

def box17479_9_gram17 : Tree 12 := .close 6 0x209592659065953191505310
private theorem box17479_9_gram17_checked : box17479_9_gram17.checkToFrom row17479Orientation.signs (fun _ => false) box17479_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box17479_9_gram17_run (by decide +kernel)

private theorem box17479_9_gram18_run : box17479_9_gram16_right.bind (run row17479Orientation.signs 0 0x0) = box17479_9_gram16_right :=
  run_from_zero row17479Orientation.signs 0 box17479_9_gram16_right

private def box17479_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_9_gram16_right 0 0 0 5 (132077469189336) false).map Grid.toRows)
private def box17479_9_gram18_left : Option (Grid 12) := box17479_9_gram18_leftRows.map Grid.ofRows
private theorem box17479_9_gram18_left_eq : splitChild? row17479Orientation.signs box17479_9_gram16_right 0 0 0 5 (132077469189336) false = box17479_9_gram18_left := by decide +kernel

private def box17479_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_9_gram16_right 0 0 0 5 (132077469189336) true).map Grid.toRows)
private def box17479_9_gram18_right : Option (Grid 12) := box17479_9_gram18_rightRows.map Grid.ofRows
private theorem box17479_9_gram18_right_eq : splitChild? row17479Orientation.signs box17479_9_gram16_right 0 0 0 5 (132077469189336) true = box17479_9_gram18_right := by decide +kernel

private def box17479_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram18_left.bind (run row17479Orientation.signs 13 0x9351953153909560915051939053956090536052956091505310))).map Grid.toRows)
private def box17479_9_gram19_run0 : Option (Grid 12) := box17479_9_gram19_run0Rows.map Grid.ofRows
private theorem box17479_9_gram19_run0_eq : (box17479_9_gram18_left.bind (run row17479Orientation.signs 13 0x9351953153909560915051939053956090536052956091505310)) = box17479_9_gram19_run0 := by decide +kernel

private theorem box17479_9_gram19_run : box17479_9_gram18_left.bind (run row17479Orientation.signs 13 0x9351953153909560915051939053956090536052956091505310) = box17479_9_gram19_run0 :=
  box17479_9_gram19_run0_eq

def box17479_9_gram19 : Tree 12 := .close 13 0x9351953153909560915051939053956090536052956091505310
private theorem box17479_9_gram19_checked : box17479_9_gram19.checkToFrom row17479Orientation.signs (fun _ => false) box17479_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box17479_9_gram19_run (by decide +kernel)

private def box17479_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram18_right.bind (run row17479Orientation.signs 8 0x20959265906560529531956091505310))).map Grid.toRows)
private def box17479_9_gram20_run0 : Option (Grid 12) := box17479_9_gram20_run0Rows.map Grid.ofRows
private theorem box17479_9_gram20_run0_eq : (box17479_9_gram18_right.bind (run row17479Orientation.signs 8 0x20959265906560529531956091505310)) = box17479_9_gram20_run0 := by decide +kernel

private theorem box17479_9_gram20_run : box17479_9_gram18_right.bind (run row17479Orientation.signs 8 0x20959265906560529531956091505310) = box17479_9_gram20_run0 :=
  box17479_9_gram20_run0_eq

def box17479_9_gram20 : Tree 12 := .close 8 0x20959265906560529531956091505310
private theorem box17479_9_gram20_checked : box17479_9_gram20.checkToFrom row17479Orientation.signs (fun _ => false) box17479_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box17479_9_gram20_run (by decide +kernel)

def box17479_9_gram18 : Tree 12 := .split 0 0x0 0 5 (132077469189336) box17479_9_gram19 box17479_9_gram20
private theorem box17479_9_gram18_checked : box17479_9_gram18.checkToFrom row17479Orientation.signs (fun _ => false) box17479_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box17479_9_gram18_run box17479_9_gram18_left_eq box17479_9_gram18_right_eq box17479_9_gram19_checked box17479_9_gram20_checked

def box17479_9_gram16 : Tree 12 := .split 6 0x956095406052403194604310 1 5 (95040150798000) box17479_9_gram17 box17479_9_gram18
private theorem box17479_9_gram16_checked : box17479_9_gram16.checkToFrom row17479Orientation.signs (fun _ => false) box17479_9_gram15_left = true :=
  Tree.checkToFrom_split_eq box17479_9_gram16_run box17479_9_gram16_left_eq box17479_9_gram16_right_eq box17479_9_gram17_checked box17479_9_gram18_checked

private def box17479_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram15_right.bind (run row17479Orientation.signs 27 0x905250419231403195602150324095309130431092659543914390436052504140319460425095305310431060524051504140314350))).map Grid.toRows)
private def box17479_9_gram21_run0 : Option (Grid 12) := box17479_9_gram21_run0Rows.map Grid.ofRows
private theorem box17479_9_gram21_run0_eq : (box17479_9_gram15_right.bind (run row17479Orientation.signs 27 0x905250419231403195602150324095309130431092659543914390436052504140319460425095305310431060524051504140314350)) = box17479_9_gram21_run0 := by decide +kernel

private theorem box17479_9_gram21_run : box17479_9_gram15_right.bind (run row17479Orientation.signs 27 0x905250419231403195602150324095309130431092659543914390436052504140319460425095305310431060524051504140314350) = box17479_9_gram21_run0 :=
  box17479_9_gram21_run0_eq

def box17479_9_gram21 : Tree 12 := .close 27 0x905250419231403195602150324095309130431092659543914390436052504140319460425095305310431060524051504140314350
private theorem box17479_9_gram21_checked : box17479_9_gram21.checkToFrom row17479Orientation.signs (fun _ => false) box17479_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box17479_9_gram21_run (by decide +kernel)

def box17479_9_gram15 : Tree 12 := .split 7 0x6052504140314310405140314310 0 5 (148609018615377) box17479_9_gram16 box17479_9_gram21
private theorem box17479_9_gram15_checked : box17479_9_gram15.checkToFrom row17479Orientation.signs (fun _ => false) box17479_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box17479_9_gram15_run box17479_9_gram15_left_eq box17479_9_gram15_right_eq box17479_9_gram16_checked box17479_9_gram21_checked

def box17479_9_gram13 : Tree 12 := .split 5 0x40314310403143104051 1 5 (72551732516032) box17479_9_gram14 box17479_9_gram15
private theorem box17479_9_gram13_checked : box17479_9_gram13.checkToFrom row17479Orientation.signs (fun _ => false) box17479_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box17479_9_gram13_run box17479_9_gram13_left_eq box17479_9_gram13_right_eq box17479_9_gram14_checked box17479_9_gram15_checked

def box17479_9_gram1 : Tree 12 := .split 1 0xa154 0 5 (115545919763295) box17479_9_gram2 box17479_9_gram13
private theorem box17479_9_gram1_checked : box17479_9_gram1.checkToFrom row17479Orientation.signs (fun _ => false) box17479_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box17479_9_gram1_run box17479_9_gram1_left_eq box17479_9_gram1_right_eq box17479_9_gram2_checked box17479_9_gram13_checked

private def box17479_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram0_right.bind (run row17479Orientation.signs 10 0x21303210b154518221303210213032102185b581))).map Grid.toRows)
private def box17479_9_gram22_run0 : Option (Grid 12) := box17479_9_gram22_run0Rows.map Grid.ofRows
private theorem box17479_9_gram22_run0_eq : (box17479_9_gram0_right.bind (run row17479Orientation.signs 10 0x21303210b154518221303210213032102185b581)) = box17479_9_gram22_run0 := by decide +kernel

private theorem box17479_9_gram22_run : box17479_9_gram0_right.bind (run row17479Orientation.signs 10 0x21303210b154518221303210213032102185b581) = box17479_9_gram22_run0 :=
  box17479_9_gram22_run0_eq

private def box17479_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_9_gram22_run0 0 0 0 5 (121629861583681) false).map Grid.toRows)
private def box17479_9_gram22_left : Option (Grid 12) := box17479_9_gram22_leftRows.map Grid.ofRows
private theorem box17479_9_gram22_left_eq : splitChild? row17479Orientation.signs box17479_9_gram22_run0 0 0 0 5 (121629861583681) false = box17479_9_gram22_left := by decide +kernel

private def box17479_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_9_gram22_run0 0 0 0 5 (121629861583681) true).map Grid.toRows)
private def box17479_9_gram22_right : Option (Grid 12) := box17479_9_gram22_rightRows.map Grid.ofRows
private theorem box17479_9_gram22_right_eq : splitChild? row17479Orientation.signs box17479_9_gram22_run0 0 0 0 5 (121629861583681) true = box17479_9_gram22_right := by decide +kernel

private theorem box17479_9_gram23_run : box17479_9_gram22_left.bind (run row17479Orientation.signs 0 0x0) = box17479_9_gram22_left :=
  run_from_zero row17479Orientation.signs 0 box17479_9_gram22_left

private def box17479_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_9_gram22_left 0 0 0 5 (82000305232152) false).map Grid.toRows)
private def box17479_9_gram23_left : Option (Grid 12) := box17479_9_gram23_leftRows.map Grid.ofRows
private theorem box17479_9_gram23_left_eq : splitChild? row17479Orientation.signs box17479_9_gram22_left 0 0 0 5 (82000305232152) false = box17479_9_gram23_left := by decide +kernel

private def box17479_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_9_gram22_left 0 0 0 5 (82000305232152) true).map Grid.toRows)
private def box17479_9_gram23_right : Option (Grid 12) := box17479_9_gram23_rightRows.map Grid.ofRows
private theorem box17479_9_gram23_right_eq : splitChild? row17479Orientation.signs box17479_9_gram22_left 0 0 0 5 (82000305232152) true = box17479_9_gram23_right := by decide +kernel

private def box17479_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram23_left.bind (run row17479Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box17479_9_gram24_run0 : Option (Grid 12) := box17479_9_gram24_run0Rows.map Grid.ofRows
private theorem box17479_9_gram24_run0_eq : (box17479_9_gram23_left.bind (run row17479Orientation.signs 2 0x31202150)) = box17479_9_gram24_run0 := by decide +kernel

private theorem box17479_9_gram24_run : box17479_9_gram23_left.bind (run row17479Orientation.signs 2 0x31202150) = box17479_9_gram24_run0 :=
  box17479_9_gram24_run0_eq

def box17479_9_gram24 : Tree 12 := .close 2 0x31202150
private theorem box17479_9_gram24_checked : box17479_9_gram24.checkToFrom row17479Orientation.signs (fun _ => false) box17479_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box17479_9_gram24_run (by decide +kernel)

private def box17479_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram23_right.bind (run row17479Orientation.signs 16 0x21303210a39570959750a35097a5a09595609540a04194606052405121505310))).map Grid.toRows)
private def box17479_9_gram25_run0 : Option (Grid 12) := box17479_9_gram25_run0Rows.map Grid.ofRows
private theorem box17479_9_gram25_run0_eq : (box17479_9_gram23_right.bind (run row17479Orientation.signs 16 0x21303210a39570959750a35097a5a09595609540a04194606052405121505310)) = box17479_9_gram25_run0 := by decide +kernel

private theorem box17479_9_gram25_run : box17479_9_gram23_right.bind (run row17479Orientation.signs 16 0x21303210a39570959750a35097a5a09595609540a04194606052405121505310) = box17479_9_gram25_run0 :=
  box17479_9_gram25_run0_eq

private def box17479_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_9_gram25_run0 0 0 1 5 (146253562682886) false).map Grid.toRows)
private def box17479_9_gram25_left : Option (Grid 12) := box17479_9_gram25_leftRows.map Grid.ofRows
private theorem box17479_9_gram25_left_eq : splitChild? row17479Orientation.signs box17479_9_gram25_run0 0 0 1 5 (146253562682886) false = box17479_9_gram25_left := by decide +kernel

private def box17479_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_9_gram25_run0 0 0 1 5 (146253562682886) true).map Grid.toRows)
private def box17479_9_gram25_right : Option (Grid 12) := box17479_9_gram25_rightRows.map Grid.ofRows
private theorem box17479_9_gram25_right_eq : splitChild? row17479Orientation.signs box17479_9_gram25_run0 0 0 1 5 (146253562682886) true = box17479_9_gram25_right := by decide +kernel

private def box17479_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram25_left.bind (run row17479Orientation.signs 9 0xa690a075a072b685a2438651432161524251))).map Grid.toRows)
private def box17479_9_gram26_run0 : Option (Grid 12) := box17479_9_gram26_run0Rows.map Grid.ofRows
private theorem box17479_9_gram26_run0_eq : (box17479_9_gram25_left.bind (run row17479Orientation.signs 9 0xa690a075a072b685a2438651432161524251)) = box17479_9_gram26_run0 := by decide +kernel

private theorem box17479_9_gram26_run : box17479_9_gram25_left.bind (run row17479Orientation.signs 9 0xa690a075a072b685a2438651432161524251) = box17479_9_gram26_run0 :=
  box17479_9_gram26_run0_eq

private def box17479_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_9_gram26_run0 0 0 0 5 (101815083407916) false).map Grid.toRows)
private def box17479_9_gram26_left : Option (Grid 12) := box17479_9_gram26_leftRows.map Grid.ofRows
private theorem box17479_9_gram26_left_eq : splitChild? row17479Orientation.signs box17479_9_gram26_run0 0 0 0 5 (101815083407916) false = box17479_9_gram26_left := by decide +kernel

private def box17479_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_9_gram26_run0 0 0 0 5 (101815083407916) true).map Grid.toRows)
private def box17479_9_gram26_right : Option (Grid 12) := box17479_9_gram26_rightRows.map Grid.ofRows
private theorem box17479_9_gram26_right_eq : splitChild? row17479Orientation.signs box17479_9_gram26_run0 0 0 0 5 (101815083407916) true = box17479_9_gram26_right := by decide +kernel

private def box17479_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram26_left.bind (run row17479Orientation.signs 32 0x20a7a297a097709697a590a5a095a0759265a543a24376927592425192314321956097507650915021305320321097a5a3959265425360524251956021505310))).map Grid.toRows)
private def box17479_9_gram27_run0 : Option (Grid 12) := box17479_9_gram27_run0Rows.map Grid.ofRows
private theorem box17479_9_gram27_run0_eq : (box17479_9_gram26_left.bind (run row17479Orientation.signs 32 0x20a7a297a097709697a590a5a095a0759265a543a24376927592425192314321956097507650915021305320321097a5a3959265425360524251956021505310)) = box17479_9_gram27_run0 := by decide +kernel

private theorem box17479_9_gram27_run : box17479_9_gram26_left.bind (run row17479Orientation.signs 32 0x20a7a297a097709697a590a5a095a0759265a543a24376927592425192314321956097507650915021305320321097a5a3959265425360524251956021505310) = box17479_9_gram27_run0 :=
  box17479_9_gram27_run0_eq

def box17479_9_gram27 : Tree 12 := .close 32 0x20a7a297a097709697a590a5a095a0759265a543a24376927592425192314321956097507650915021305320321097a5a3959265425360524251956021505310
private theorem box17479_9_gram27_checked : box17479_9_gram27.checkToFrom row17479Orientation.signs (fun _ => false) box17479_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box17479_9_gram27_run (by decide +kernel)

private def box17479_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram26_right.bind (run row17479Orientation.signs 32 0xb84384b243b2b382843282b1b2814251b3214321213032b8b2a7b3a4ba648193ba43a24398b2b982b382ba329132b68142514321b690a6903210b9a7b297a29797a5a395a0759265b983b2837592b382813298b1b96098609560925021303210b9a7b6a7b2a797a5b3a48093b983a24376927592b3829052983291328132b68142514321ba609750a6507650925021303210b2a797a5a395a095709592658065b3a4a2438132b681b061865142514321a690ba6095609150615021303210a075b0546052b681b0514051615021505310))).map Grid.toRows)
private def box17479_9_gram28_run0 : Option (Grid 12) := box17479_9_gram28_run0Rows.map Grid.ofRows
private theorem box17479_9_gram28_run0_eq : (box17479_9_gram26_right.bind (run row17479Orientation.signs 32 0xb84384b243b2b382843282b1b2814251b3214321213032b8b2a7b3a4ba648193ba43a24398b2b982b382ba329132b68142514321b690a6903210b9a7b297a29797a5a395a0759265b983b2837592b382813298b1b96098609560925021303210b9a7b6a7b2a797a5b3a48093b983a24376927592b3829052983291328132b68142514321ba609750a6507650925021303210b2a797a5a395a095709592658065b3a4a2438132b681b061865142514321a690ba6095609150615021303210a075b0546052b681b0514051615021505310)) = box17479_9_gram28_run0 := by decide +kernel

private def box17479_9_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram28_run0.bind (run row17479Orientation.signs 32 0xb84384b243b2b382843282b1b2814251b3214321213032b8b2a7b3a4ba648193ba43a24398b2b982b382ba329132b68142514321b690a6903210b9a7b297a29797a5a395a0759265b983b2837592b382813298b1b96098609560925021303210b9a7b6a7b2a797a5b3a48093b983a24376927592b3829052983291328132b68142514321ba609750a650765092502130))).map Grid.toRows)
private def box17479_9_gram28_run32 : Option (Grid 12) := box17479_9_gram28_run32Rows.map Grid.ofRows
private theorem box17479_9_gram28_run32_eq : (box17479_9_gram28_run0.bind (run row17479Orientation.signs 32 0xb84384b243b2b382843282b1b2814251b3214321213032b8b2a7b3a4ba648193ba43a24398b2b982b382ba329132b68142514321b690a6903210b9a7b297a29797a5a395a0759265b983b2837592b382813298b1b96098609560925021303210b9a7b6a7b2a797a5b3a48093b983a24376927592b3829052983291328132b68142514321ba609750a650765092502130)) = box17479_9_gram28_run32 := by decide +kernel

private def box17479_9_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram28_run32.bind (run row17479Orientation.signs 32 0xb84384b243b2b382843282b1b2814251b3214321213032b8b2a7b3a4ba648193ba43a24398b2b982b382ba329132b68142514321b690a6903210b9a7b297a29797a5a395a0759265b983b2837592b382))).map Grid.toRows)
private def box17479_9_gram28_run64 : Option (Grid 12) := box17479_9_gram28_run64Rows.map Grid.ofRows
private theorem box17479_9_gram28_run64_eq : (box17479_9_gram28_run32.bind (run row17479Orientation.signs 32 0xb84384b243b2b382843282b1b2814251b3214321213032b8b2a7b3a4ba648193ba43a24398b2b982b382ba329132b68142514321b690a6903210b9a7b297a29797a5a395a0759265b983b2837592b382)) = box17479_9_gram28_run64 := by decide +kernel

private def box17479_9_gram28_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram28_run64.bind (run row17479Orientation.signs 8 0xb84384b243b2b382843282b1b2814251))).map Grid.toRows)
private def box17479_9_gram28_run96 : Option (Grid 12) := box17479_9_gram28_run96Rows.map Grid.ofRows
private theorem box17479_9_gram28_run96_eq : (box17479_9_gram28_run64.bind (run row17479Orientation.signs 8 0xb84384b243b2b382843282b1b2814251)) = box17479_9_gram28_run96 := by decide +kernel

private theorem box17479_9_gram28_run : box17479_9_gram26_right.bind (run row17479Orientation.signs 104 0xb84384b243b2b382843282b1b2814251b3214321213032b8b2a7b3a4ba648193ba43a24398b2b982b382ba329132b68142514321b690a6903210b9a7b297a29797a5a395a0759265b983b2837592b382813298b1b96098609560925021303210b9a7b6a7b2a797a5b3a48093b983a24376927592b3829052983291328132b68142514321ba609750a6507650925021303210b2a797a5a395a095709592658065b3a4a2438132b681b061865142514321a690ba6095609150615021303210a075b0546052b681b0514051615021505310) = box17479_9_gram28_run96 :=
  run_from_eq row17479Orientation.signs 32 72 0xb84384b243b2b382843282b1b2814251b3214321213032b8b2a7b3a4ba648193ba43a24398b2b982b382ba329132b68142514321b690a6903210b9a7b297a29797a5a395a0759265b983b2837592b382813298b1b96098609560925021303210b9a7b6a7b2a797a5b3a48093b983a24376927592b3829052983291328132b68142514321ba609750a6507650925021303210b2a797a5a395a095709592658065b3a4a2438132b681b061865142514321a690ba6095609150615021303210a075b0546052b681b0514051615021505310 box17479_9_gram28_run0_eq (run_from_eq row17479Orientation.signs 32 40 0xb84384b243b2b382843282b1b2814251b3214321213032b8b2a7b3a4ba648193ba43a24398b2b982b382ba329132b68142514321b690a6903210b9a7b297a29797a5a395a0759265b983b2837592b382813298b1b96098609560925021303210b9a7b6a7b2a797a5b3a48093b983a24376927592b3829052983291328132b68142514321ba609750a650765092502130 box17479_9_gram28_run32_eq (run_from_eq row17479Orientation.signs 32 8 0xb84384b243b2b382843282b1b2814251b3214321213032b8b2a7b3a4ba648193ba43a24398b2b982b382ba329132b68142514321b690a6903210b9a7b297a29797a5a395a0759265b983b2837592b382 box17479_9_gram28_run64_eq (box17479_9_gram28_run96_eq)))

def box17479_9_gram28 : Tree 12 := .close 104 0xb84384b243b2b382843282b1b2814251b3214321213032b8b2a7b3a4ba648193ba43a24398b2b982b382ba329132b68142514321b690a6903210b9a7b297a29797a5a395a0759265b983b2837592b382813298b1b96098609560925021303210b9a7b6a7b2a797a5b3a48093b983a24376927592b3829052983291328132b68142514321ba609750a6507650925021303210b2a797a5a395a095709592658065b3a4a2438132b681b061865142514321a690ba6095609150615021303210a075b0546052b681b0514051615021505310
private theorem box17479_9_gram28_checked : box17479_9_gram28.checkToFrom row17479Orientation.signs (fun _ => false) box17479_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box17479_9_gram28_run (by decide +kernel)

def box17479_9_gram26 : Tree 12 := .split 9 0xa690a075a072b685a2438651432161524251 0 5 (101815083407916) box17479_9_gram27 box17479_9_gram28
private theorem box17479_9_gram26_checked : box17479_9_gram26.checkToFrom row17479Orientation.signs (fun _ => false) box17479_9_gram25_left = true :=
  Tree.checkToFrom_split_eq box17479_9_gram26_run box17479_9_gram26_left_eq box17479_9_gram26_right_eq box17479_9_gram27_checked box17479_9_gram28_checked

private def box17479_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram25_right.bind (run row17479Orientation.signs 1 0x2185))).map Grid.toRows)
private def box17479_9_gram29_run0 : Option (Grid 12) := box17479_9_gram29_run0Rows.map Grid.ofRows
private theorem box17479_9_gram29_run0_eq : (box17479_9_gram25_right.bind (run row17479Orientation.signs 1 0x2185)) = box17479_9_gram29_run0 := by decide +kernel

private theorem box17479_9_gram29_run : box17479_9_gram25_right.bind (run row17479Orientation.signs 1 0x2185) = box17479_9_gram29_run0 :=
  box17479_9_gram29_run0_eq

def box17479_9_gram29 : Tree 12 := .close 1 0x2185
private theorem box17479_9_gram29_checked : box17479_9_gram29.checkToFrom row17479Orientation.signs (fun _ => false) box17479_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box17479_9_gram29_run (by decide +kernel)

def box17479_9_gram25 : Tree 12 := .split 16 0x21303210a39570959750a35097a5a09595609540a04194606052405121505310 1 5 (146253562682886) box17479_9_gram26 box17479_9_gram29
private theorem box17479_9_gram25_checked : box17479_9_gram25.checkToFrom row17479Orientation.signs (fun _ => false) box17479_9_gram23_right = true :=
  Tree.checkToFrom_split_eq box17479_9_gram25_run box17479_9_gram25_left_eq box17479_9_gram25_right_eq box17479_9_gram26_checked box17479_9_gram29_checked

def box17479_9_gram23 : Tree 12 := .split 0 0x0 0 5 (82000305232152) box17479_9_gram24 box17479_9_gram25
private theorem box17479_9_gram23_checked : box17479_9_gram23.checkToFrom row17479Orientation.signs (fun _ => false) box17479_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box17479_9_gram23_run box17479_9_gram23_left_eq box17479_9_gram23_right_eq box17479_9_gram24_checked box17479_9_gram25_checked

private def box17479_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram22_right.bind (run row17479Orientation.signs 2 0x43104053))).map Grid.toRows)
private def box17479_9_gram30_run0 : Option (Grid 12) := box17479_9_gram30_run0Rows.map Grid.ofRows
private theorem box17479_9_gram30_run0_eq : (box17479_9_gram22_right.bind (run row17479Orientation.signs 2 0x43104053)) = box17479_9_gram30_run0 := by decide +kernel

private theorem box17479_9_gram30_run : box17479_9_gram22_right.bind (run row17479Orientation.signs 2 0x43104053) = box17479_9_gram30_run0 :=
  box17479_9_gram30_run0_eq

private def box17479_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_9_gram30_run0 0 0 0 5 (161897256673023) false).map Grid.toRows)
private def box17479_9_gram30_left : Option (Grid 12) := box17479_9_gram30_leftRows.map Grid.ofRows
private theorem box17479_9_gram30_left_eq : splitChild? row17479Orientation.signs box17479_9_gram30_run0 0 0 0 5 (161897256673023) false = box17479_9_gram30_left := by decide +kernel

private def box17479_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_9_gram30_run0 0 0 0 5 (161897256673023) true).map Grid.toRows)
private def box17479_9_gram30_right : Option (Grid 12) := box17479_9_gram30_rightRows.map Grid.ofRows
private theorem box17479_9_gram30_right_eq : splitChild? row17479Orientation.signs box17479_9_gram30_run0 0 0 0 5 (161897256673023) true = box17479_9_gram30_right := by decide +kernel

private def box17479_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram30_left.bind (run row17479Orientation.signs 10 0x9460403143214250403143214250605240315310))).map Grid.toRows)
private def box17479_9_gram31_run0 : Option (Grid 12) := box17479_9_gram31_run0Rows.map Grid.ofRows
private theorem box17479_9_gram31_run0_eq : (box17479_9_gram30_left.bind (run row17479Orientation.signs 10 0x9460403143214250403143214250605240315310)) = box17479_9_gram31_run0 := by decide +kernel

private theorem box17479_9_gram31_run : box17479_9_gram30_left.bind (run row17479Orientation.signs 10 0x9460403143214250403143214250605240315310) = box17479_9_gram31_run0 :=
  box17479_9_gram31_run0_eq

private def box17479_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_9_gram31_run0 0 0 1 5 (150785087471237) false).map Grid.toRows)
private def box17479_9_gram31_left : Option (Grid 12) := box17479_9_gram31_leftRows.map Grid.ofRows
private theorem box17479_9_gram31_left_eq : splitChild? row17479Orientation.signs box17479_9_gram31_run0 0 0 1 5 (150785087471237) false = box17479_9_gram31_left := by decide +kernel

private def box17479_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_9_gram31_run0 0 0 1 5 (150785087471237) true).map Grid.toRows)
private def box17479_9_gram31_right : Option (Grid 12) := box17479_9_gram31_rightRows.map Grid.ofRows
private theorem box17479_9_gram31_right_eq : splitChild? row17479Orientation.signs box17479_9_gram31_run0 0 0 1 5 (150785087471237) true = box17479_9_gram31_right := by decide +kernel

private def box17479_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram31_left.bind (run row17479Orientation.signs 4 0x9560954343214251))).map Grid.toRows)
private def box17479_9_gram32_run0 : Option (Grid 12) := box17479_9_gram32_run0Rows.map Grid.ofRows
private theorem box17479_9_gram32_run0_eq : (box17479_9_gram31_left.bind (run row17479Orientation.signs 4 0x9560954343214251)) = box17479_9_gram32_run0 := by decide +kernel

private theorem box17479_9_gram32_run : box17479_9_gram31_left.bind (run row17479Orientation.signs 4 0x9560954343214251) = box17479_9_gram32_run0 :=
  box17479_9_gram32_run0_eq

private def box17479_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_9_gram32_run0 0 0 0 5 (141763559128352) false).map Grid.toRows)
private def box17479_9_gram32_left : Option (Grid 12) := box17479_9_gram32_leftRows.map Grid.ofRows
private theorem box17479_9_gram32_left_eq : splitChild? row17479Orientation.signs box17479_9_gram32_run0 0 0 0 5 (141763559128352) false = box17479_9_gram32_left := by decide +kernel

private def box17479_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_9_gram32_run0 0 0 0 5 (141763559128352) true).map Grid.toRows)
private def box17479_9_gram32_right : Option (Grid 12) := box17479_9_gram32_rightRows.map Grid.ofRows
private theorem box17479_9_gram32_right_eq : splitChild? row17479Orientation.signs box17479_9_gram32_run0 0 0 0 5 (141763559128352) true = box17479_9_gram32_right := by decide +kernel

private def box17479_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram32_left.bind (run row17479Orientation.signs 32 0x312032b821b8b2a7a287a865a265a6b4b6a4b3a4b1a4ba64a1646193a543a6906390a180ba60a8b7b6a7a087a096a895a3957095a685b083a543a243879276927592b08287b1b6817681a690869095609250715098307198a8b7b29797a5a895a3957095ba85a0759265b3a46193a54387927592905287b1b98195609750925071509830913081306310a8b7b9a797a5a895a3957095b985926582658093a5438792905287b1ba61a890a69086909860956097509250a1507120861097a5a3956395a095b685a075926561939853a543a14390529560861063108795a395639570959265619398539052432195604250615097a56395926580656193a05390536352605240519560915021505310))).map Grid.toRows)
private def box17479_9_gram33_run0 : Option (Grid 12) := box17479_9_gram33_run0Rows.map Grid.ofRows
private theorem box17479_9_gram33_run0_eq : (box17479_9_gram32_left.bind (run row17479Orientation.signs 32 0x312032b821b8b2a7a287a865a265a6b4b6a4b3a4b1a4ba64a1646193a543a6906390a180ba60a8b7b6a7a087a096a895a3957095a685b083a543a243879276927592b08287b1b6817681a690869095609250715098307198a8b7b29797a5a895a3957095ba85a0759265b3a46193a54387927592905287b1b98195609750925071509830913081306310a8b7b9a797a5a895a3957095b985926582658093a5438792905287b1ba61a890a69086909860956097509250a1507120861097a5a3956395a095b685a075926561939853a543a14390529560861063108795a395639570959265619398539052432195604250615097a56395926580656193a05390536352605240519560915021505310)) = box17479_9_gram33_run0 := by decide +kernel

private def box17479_9_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram33_run0.bind (run row17479Orientation.signs 32 0x312032b821b8b2a7a287a865a265a6b4b6a4b3a4b1a4ba64a1646193a543a6906390a180ba60a8b7b6a7a087a096a895a3957095a685b083a543a243879276927592b08287b1b6817681a690869095609250715098307198a8b7b29797a5a895a3957095ba85a0759265b3a46193a54387927592905287b1b98195609750925071509830913081306310a8b7b9a797a5a895a3957095b985926582658093a5438792905287b1ba61a890a69086909860956097509250a1507120861097a5a3956395a095b685a075926561939853))).map Grid.toRows)
private def box17479_9_gram33_run32 : Option (Grid 12) := box17479_9_gram33_run32Rows.map Grid.ofRows
private theorem box17479_9_gram33_run32_eq : (box17479_9_gram33_run0.bind (run row17479Orientation.signs 32 0x312032b821b8b2a7a287a865a265a6b4b6a4b3a4b1a4ba64a1646193a543a6906390a180ba60a8b7b6a7a087a096a895a3957095a685b083a543a243879276927592b08287b1b6817681a690869095609250715098307198a8b7b29797a5a895a3957095ba85a0759265b3a46193a54387927592905287b1b98195609750925071509830913081306310a8b7b9a797a5a895a3957095b985926582658093a5438792905287b1ba61a890a69086909860956097509250a1507120861097a5a3956395a095b685a075926561939853)) = box17479_9_gram33_run32 := by decide +kernel

private def box17479_9_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram33_run32.bind (run row17479Orientation.signs 32 0x312032b821b8b2a7a287a865a265a6b4b6a4b3a4b1a4ba64a1646193a543a6906390a180ba60a8b7b6a7a087a096a895a3957095a685b083a543a243879276927592b08287b1b6817681a690869095609250715098307198a8b7b29797a5a895a3957095ba85a0759265b3a46193a54387927592905287b1b98195609750925071509830913081306310a8b7b9a7))).map Grid.toRows)
private def box17479_9_gram33_run64 : Option (Grid 12) := box17479_9_gram33_run64Rows.map Grid.ofRows
private theorem box17479_9_gram33_run64_eq : (box17479_9_gram33_run32.bind (run row17479Orientation.signs 32 0x312032b821b8b2a7a287a865a265a6b4b6a4b3a4b1a4ba64a1646193a543a6906390a180ba60a8b7b6a7a087a096a895a3957095a685b083a543a243879276927592b08287b1b6817681a690869095609250715098307198a8b7b29797a5a895a3957095ba85a0759265b3a46193a54387927592905287b1b98195609750925071509830913081306310a8b7b9a7)) = box17479_9_gram33_run64 := by decide +kernel

private def box17479_9_gram33_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram33_run64.bind (run row17479Orientation.signs 32 0x312032b821b8b2a7a287a865a265a6b4b6a4b3a4b1a4ba64a1646193a543a6906390a180ba60a8b7b6a7a087a096a895a3957095a685b083a543a243879276927592b08287b1b6817681a6908690))).map Grid.toRows)
private def box17479_9_gram33_run96 : Option (Grid 12) := box17479_9_gram33_run96Rows.map Grid.ofRows
private theorem box17479_9_gram33_run96_eq : (box17479_9_gram33_run64.bind (run row17479Orientation.signs 32 0x312032b821b8b2a7a287a865a265a6b4b6a4b3a4b1a4ba64a1646193a543a6906390a180ba60a8b7b6a7a087a096a895a3957095a685b083a543a243879276927592b08287b1b6817681a6908690)) = box17479_9_gram33_run96 := by decide +kernel

private def box17479_9_gram33_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram33_run96.bind (run row17479Orientation.signs 7 0x312032b821b8b2a7a287a865a265))).map Grid.toRows)
private def box17479_9_gram33_run128 : Option (Grid 12) := box17479_9_gram33_run128Rows.map Grid.ofRows
private theorem box17479_9_gram33_run128_eq : (box17479_9_gram33_run96.bind (run row17479Orientation.signs 7 0x312032b821b8b2a7a287a865a265)) = box17479_9_gram33_run128 := by decide +kernel

private theorem box17479_9_gram33_run : box17479_9_gram32_left.bind (run row17479Orientation.signs 135 0x312032b821b8b2a7a287a865a265a6b4b6a4b3a4b1a4ba64a1646193a543a6906390a180ba60a8b7b6a7a087a096a895a3957095a685b083a543a243879276927592b08287b1b6817681a690869095609250715098307198a8b7b29797a5a895a3957095ba85a0759265b3a46193a54387927592905287b1b98195609750925071509830913081306310a8b7b9a797a5a895a3957095b985926582658093a5438792905287b1ba61a890a69086909860956097509250a1507120861097a5a3956395a095b685a075926561939853a543a14390529560861063108795a395639570959265619398539052432195604250615097a56395926580656193a05390536352605240519560915021505310) = box17479_9_gram33_run128 :=
  run_from_eq row17479Orientation.signs 32 103 0x312032b821b8b2a7a287a865a265a6b4b6a4b3a4b1a4ba64a1646193a543a6906390a180ba60a8b7b6a7a087a096a895a3957095a685b083a543a243879276927592b08287b1b6817681a690869095609250715098307198a8b7b29797a5a895a3957095ba85a0759265b3a46193a54387927592905287b1b98195609750925071509830913081306310a8b7b9a797a5a895a3957095b985926582658093a5438792905287b1ba61a890a69086909860956097509250a1507120861097a5a3956395a095b685a075926561939853a543a14390529560861063108795a395639570959265619398539052432195604250615097a56395926580656193a05390536352605240519560915021505310 box17479_9_gram33_run0_eq (run_from_eq row17479Orientation.signs 32 71 0x312032b821b8b2a7a287a865a265a6b4b6a4b3a4b1a4ba64a1646193a543a6906390a180ba60a8b7b6a7a087a096a895a3957095a685b083a543a243879276927592b08287b1b6817681a690869095609250715098307198a8b7b29797a5a895a3957095ba85a0759265b3a46193a54387927592905287b1b98195609750925071509830913081306310a8b7b9a797a5a895a3957095b985926582658093a5438792905287b1ba61a890a69086909860956097509250a1507120861097a5a3956395a095b685a075926561939853 box17479_9_gram33_run32_eq (run_from_eq row17479Orientation.signs 32 39 0x312032b821b8b2a7a287a865a265a6b4b6a4b3a4b1a4ba64a1646193a543a6906390a180ba60a8b7b6a7a087a096a895a3957095a685b083a543a243879276927592b08287b1b6817681a690869095609250715098307198a8b7b29797a5a895a3957095ba85a0759265b3a46193a54387927592905287b1b98195609750925071509830913081306310a8b7b9a7 box17479_9_gram33_run64_eq (run_from_eq row17479Orientation.signs 32 7 0x312032b821b8b2a7a287a865a265a6b4b6a4b3a4b1a4ba64a1646193a543a6906390a180ba60a8b7b6a7a087a096a895a3957095a685b083a543a243879276927592b08287b1b6817681a6908690 box17479_9_gram33_run96_eq (box17479_9_gram33_run128_eq))))

def box17479_9_gram33 : Tree 12 := .close 135 0x312032b821b8b2a7a287a865a265a6b4b6a4b3a4b1a4ba64a1646193a543a6906390a180ba60a8b7b6a7a087a096a895a3957095a685b083a543a243879276927592b08287b1b6817681a690869095609250715098307198a8b7b29797a5a895a3957095ba85a0759265b3a46193a54387927592905287b1b98195609750925071509830913081306310a8b7b9a797a5a895a3957095b985926582658093a5438792905287b1ba61a890a69086909860956097509250a1507120861097a5a3956395a095b685a075926561939853a543a14390529560861063108795a395639570959265619398539052432195604250615097a56395926580656193a05390536352605240519560915021505310
private theorem box17479_9_gram33_checked : box17479_9_gram33.checkToFrom row17479Orientation.signs (fun _ => false) box17479_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box17479_9_gram33_run (by decide +kernel)

private def box17479_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram32_right.bind (run row17479Orientation.signs 3 0x529692509530))).map Grid.toRows)
private def box17479_9_gram34_run0 : Option (Grid 12) := box17479_9_gram34_run0Rows.map Grid.ofRows
private theorem box17479_9_gram34_run0_eq : (box17479_9_gram32_right.bind (run row17479Orientation.signs 3 0x529692509530)) = box17479_9_gram34_run0 := by decide +kernel

private theorem box17479_9_gram34_run : box17479_9_gram32_right.bind (run row17479Orientation.signs 3 0x529692509530) = box17479_9_gram34_run0 :=
  box17479_9_gram34_run0_eq

def box17479_9_gram34 : Tree 12 := .close 3 0x529692509530
private theorem box17479_9_gram34_checked : box17479_9_gram34.checkToFrom row17479Orientation.signs (fun _ => false) box17479_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box17479_9_gram34_run (by decide +kernel)

def box17479_9_gram32 : Tree 12 := .split 4 0x9560954343214251 0 5 (141763559128352) box17479_9_gram33 box17479_9_gram34
private theorem box17479_9_gram32_checked : box17479_9_gram32.checkToFrom row17479Orientation.signs (fun _ => false) box17479_9_gram31_left = true :=
  Tree.checkToFrom_split_eq box17479_9_gram32_run box17479_9_gram32_left_eq box17479_9_gram32_right_eq box17479_9_gram33_checked box17479_9_gram34_checked

private def box17479_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram31_right.bind (run row17479Orientation.signs 1 0x2185))).map Grid.toRows)
private def box17479_9_gram35_run0 : Option (Grid 12) := box17479_9_gram35_run0Rows.map Grid.ofRows
private theorem box17479_9_gram35_run0_eq : (box17479_9_gram31_right.bind (run row17479Orientation.signs 1 0x2185)) = box17479_9_gram35_run0 := by decide +kernel

private theorem box17479_9_gram35_run : box17479_9_gram31_right.bind (run row17479Orientation.signs 1 0x2185) = box17479_9_gram35_run0 :=
  box17479_9_gram35_run0_eq

def box17479_9_gram35 : Tree 12 := .close 1 0x2185
private theorem box17479_9_gram35_checked : box17479_9_gram35.checkToFrom row17479Orientation.signs (fun _ => false) box17479_9_gram31_right = true :=
  Tree.checkToFrom_close_eq box17479_9_gram35_run (by decide +kernel)

def box17479_9_gram31 : Tree 12 := .split 10 0x9460403143214250403143214250605240315310 1 5 (150785087471237) box17479_9_gram32 box17479_9_gram35
private theorem box17479_9_gram31_checked : box17479_9_gram31.checkToFrom row17479Orientation.signs (fun _ => false) box17479_9_gram30_left = true :=
  Tree.checkToFrom_split_eq box17479_9_gram31_run box17479_9_gram31_left_eq box17479_9_gram31_right_eq box17479_9_gram32_checked box17479_9_gram35_checked

private def box17479_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_9_gram30_right.bind (run row17479Orientation.signs 1 0x1053))).map Grid.toRows)
private def box17479_9_gram36_run0 : Option (Grid 12) := box17479_9_gram36_run0Rows.map Grid.ofRows
private theorem box17479_9_gram36_run0_eq : (box17479_9_gram30_right.bind (run row17479Orientation.signs 1 0x1053)) = box17479_9_gram36_run0 := by decide +kernel

private theorem box17479_9_gram36_run : box17479_9_gram30_right.bind (run row17479Orientation.signs 1 0x1053) = box17479_9_gram36_run0 :=
  box17479_9_gram36_run0_eq

def box17479_9_gram36 : Tree 12 := .close 1 0x1053
private theorem box17479_9_gram36_checked : box17479_9_gram36.checkToFrom row17479Orientation.signs (fun _ => false) box17479_9_gram30_right = true :=
  Tree.checkToFrom_close_eq box17479_9_gram36_run (by decide +kernel)

def box17479_9_gram30 : Tree 12 := .split 2 0x43104053 0 5 (161897256673023) box17479_9_gram31 box17479_9_gram36
private theorem box17479_9_gram30_checked : box17479_9_gram30.checkToFrom row17479Orientation.signs (fun _ => false) box17479_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box17479_9_gram30_run box17479_9_gram30_left_eq box17479_9_gram30_right_eq box17479_9_gram31_checked box17479_9_gram36_checked

def box17479_9_gram22 : Tree 12 := .split 10 0x21303210b154518221303210213032102185b581 0 5 (121629861583681) box17479_9_gram23 box17479_9_gram30
private theorem box17479_9_gram22_checked : box17479_9_gram22.checkToFrom row17479Orientation.signs (fun _ => false) box17479_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box17479_9_gram22_run box17479_9_gram22_left_eq box17479_9_gram22_right_eq box17479_9_gram23_checked box17479_9_gram30_checked

def box17479_9_gram0 : Tree 12 := .split 2 0xa8754253 1 5 (117528569079968) box17479_9_gram1 box17479_9_gram22
private theorem box17479_9_gram0_checked : box17479_9_gram0.checkToFrom row17479Orientation.signs (fun _ => false) box17479_9_start = true :=
  Tree.checkToFrom_split_eq box17479_9_gram0_run box17479_9_gram0_left_eq box17479_9_gram0_right_eq box17479_9_gram1_checked box17479_9_gram22_checked

def box17479_9 : CoherenceTree 12 := .box box17479_9_gram0

theorem box17479_9_checked : box17479_9.withAngles row17479Pattern row17479Orientation.signs row17479Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17479Pattern) (s := row17479Orientation.signs) (cuts := row17479Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box17479_9_gram0)
    box17479_9_start_eq box17479_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
