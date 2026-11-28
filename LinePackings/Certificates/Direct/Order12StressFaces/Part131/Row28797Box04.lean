module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28797Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28797Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28797 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28797_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28797Pattern row28797Cuts (208221114021707, 208959985835573)))).map Grid.toRows)
private def box28797_4_start : Option (Grid 12) := box28797_4_startRows.map Grid.ofRows
private theorem box28797_4_start_eq : (some (angleStart row28797Pattern row28797Cuts (208221114021707, 208959985835573))) = box28797_4_start := by decide +kernel

private def box28797_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_4_start.bind (run row28797Orientation.signs 21 0x528121909273928132812190521092a8a6848493a2739273907391435043879154814281947071407130))).map Grid.toRows)
private def box28797_4_gram0_run0 : Option (Grid 12) := box28797_4_gram0_run0Rows.map Grid.ofRows
private theorem box28797_4_gram0_run0_eq : (box28797_4_start.bind (run row28797Orientation.signs 21 0x528121909273928132812190521092a8a6848493a2739273907391435043879154814281947071407130)) = box28797_4_gram0_run0 := by decide +kernel

private theorem box28797_4_gram0_run : box28797_4_start.bind (run row28797Orientation.signs 21 0x528121909273928132812190521092a8a6848493a2739273907391435043879154814281947071407130) = box28797_4_gram0_run0 :=
  box28797_4_gram0_run0_eq

private def box28797_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28797Orientation.signs box28797_4_gram0_run0 0 0 2 4 (-92189248807276) false).map Grid.toRows)
private def box28797_4_gram0_left : Option (Grid 12) := box28797_4_gram0_leftRows.map Grid.ofRows
private theorem box28797_4_gram0_left_eq : splitChild? row28797Orientation.signs box28797_4_gram0_run0 0 0 2 4 (-92189248807276) false = box28797_4_gram0_left := by decide +kernel

private def box28797_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28797Orientation.signs box28797_4_gram0_run0 0 0 2 4 (-92189248807276) true).map Grid.toRows)
private def box28797_4_gram0_right : Option (Grid 12) := box28797_4_gram0_rightRows.map Grid.ofRows
private theorem box28797_4_gram0_right_eq : splitChild? row28797Orientation.signs box28797_4_gram0_run0 0 0 2 4 (-92189248807276) true = box28797_4_gram0_right := by decide +kernel

private def box28797_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_4_gram0_left.bind (run row28797Orientation.signs 1 0xa284))).map Grid.toRows)
private def box28797_4_gram1_run0 : Option (Grid 12) := box28797_4_gram1_run0Rows.map Grid.ofRows
private theorem box28797_4_gram1_run0_eq : (box28797_4_gram0_left.bind (run row28797Orientation.signs 1 0xa284)) = box28797_4_gram1_run0 := by decide +kernel

private theorem box28797_4_gram1_run : box28797_4_gram0_left.bind (run row28797Orientation.signs 1 0xa284) = box28797_4_gram1_run0 :=
  box28797_4_gram1_run0_eq

private def box28797_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28797Orientation.signs box28797_4_gram1_run0 0 0 2 4 (-113742295982347) false).map Grid.toRows)
private def box28797_4_gram1_left : Option (Grid 12) := box28797_4_gram1_leftRows.map Grid.ofRows
private theorem box28797_4_gram1_left_eq : splitChild? row28797Orientation.signs box28797_4_gram1_run0 0 0 2 4 (-113742295982347) false = box28797_4_gram1_left := by decide +kernel

private def box28797_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28797Orientation.signs box28797_4_gram1_run0 0 0 2 4 (-113742295982347) true).map Grid.toRows)
private def box28797_4_gram1_right : Option (Grid 12) := box28797_4_gram1_rightRows.map Grid.ofRows
private theorem box28797_4_gram1_right_eq : splitChild? row28797Orientation.signs box28797_4_gram1_run0 0 0 2 4 (-113742295982347) true = box28797_4_gram1_right := by decide +kernel

private def box28797_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_4_gram1_left.bind (run row28797Orientation.signs 32 0x918696b595b28672b291658192819861b2619261526187419521714065b995b696b5b185218461749273954391437082867271629681658192813281b861874184215321947098407340714065b9b8a996b5b165658452842184617487649073954391437082867271627642ba919681658154815281428187418621842153219470984073407140a186a68452842184617487647082a67286728742764281428042874184213240))).map Grid.toRows)
private def box28797_4_gram2_run0 : Option (Grid 12) := box28797_4_gram2_run0Rows.map Grid.ofRows
private theorem box28797_4_gram2_run0_eq : (box28797_4_gram1_left.bind (run row28797Orientation.signs 32 0x918696b595b28672b291658192819861b2619261526187419521714065b995b696b5b185218461749273954391437082867271629681658192813281b861874184215321947098407340714065b9b8a996b5b165658452842184617487649073954391437082867271627642ba919681658154815281428187418621842153219470984073407140a186a68452842184617487647082a67286728742764281428042874184213240)) = box28797_4_gram2_run0 := by decide +kernel

private def box28797_4_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_4_gram2_run0.bind (run row28797Orientation.signs 32 0x918696b595b28672b291658192819861b2619261526187419521714065b995b696b5b185218461749273954391437082867271629681658192813281b861874184215321947098407340714065b9b8a996b5b1656584528421846174876490739543914370828672))).map Grid.toRows)
private def box28797_4_gram2_run32 : Option (Grid 12) := box28797_4_gram2_run32Rows.map Grid.ofRows
private theorem box28797_4_gram2_run32_eq : (box28797_4_gram2_run0.bind (run row28797Orientation.signs 32 0x918696b595b28672b291658192819861b2619261526187419521714065b995b696b5b185218461749273954391437082867271629681658192813281b861874184215321947098407340714065b9b8a996b5b1656584528421846174876490739543914370828672)) = box28797_4_gram2_run32 := by decide +kernel

private def box28797_4_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_4_gram2_run32.bind (run row28797Orientation.signs 20 0x918696b595b28672b291658192819861b2619261526187419521714065b995b696b5b18521846174))).map Grid.toRows)
private def box28797_4_gram2_run64 : Option (Grid 12) := box28797_4_gram2_run64Rows.map Grid.ofRows
private theorem box28797_4_gram2_run64_eq : (box28797_4_gram2_run32.bind (run row28797Orientation.signs 20 0x918696b595b28672b291658192819861b2619261526187419521714065b995b696b5b18521846174)) = box28797_4_gram2_run64 := by decide +kernel

private theorem box28797_4_gram2_run : box28797_4_gram1_left.bind (run row28797Orientation.signs 84 0x918696b595b28672b291658192819861b2619261526187419521714065b995b696b5b185218461749273954391437082867271629681658192813281b861874184215321947098407340714065b9b8a996b5b165658452842184617487649073954391437082867271627642ba919681658154815281428187418621842153219470984073407140a186a68452842184617487647082a67286728742764281428042874184213240) = box28797_4_gram2_run64 :=
  run_from_eq row28797Orientation.signs 32 52 0x918696b595b28672b291658192819861b2619261526187419521714065b995b696b5b185218461749273954391437082867271629681658192813281b861874184215321947098407340714065b9b8a996b5b165658452842184617487649073954391437082867271627642ba919681658154815281428187418621842153219470984073407140a186a68452842184617487647082a67286728742764281428042874184213240 box28797_4_gram2_run0_eq (run_from_eq row28797Orientation.signs 32 20 0x918696b595b28672b291658192819861b2619261526187419521714065b995b696b5b185218461749273954391437082867271629681658192813281b861874184215321947098407340714065b9b8a996b5b1656584528421846174876490739543914370828672 box28797_4_gram2_run32_eq (box28797_4_gram2_run64_eq))

def box28797_4_gram2 : Tree 12 := .close 84 0x918696b595b28672b291658192819861b2619261526187419521714065b995b696b5b185218461749273954391437082867271629681658192813281b861874184215321947098407340714065b9b8a996b5b165658452842184617487649073954391437082867271627642ba919681658154815281428187418621842153219470984073407140a186a68452842184617487647082a67286728742764281428042874184213240
private theorem box28797_4_gram2_checked : box28797_4_gram2.checkToFrom row28797Orientation.signs (fun _ => false) box28797_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box28797_4_gram2_run (by decide +kernel)

private def box28797_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_4_gram1_right.bind (run row28797Orientation.signs 32 0xb18585b4b192b46292b1b891b2919281b8619861b26196218621b485b1856174b192719296b192b1b891b2919281b861b261b18561747192b891b861b185617484939143719254819281b861982186219470b8a9b165658461748493927390739143ba91658198218621947073407140a186617492737192a672867287427642714270429281924032402140))).map Grid.toRows)
private def box28797_4_gram3_run0 : Option (Grid 12) := box28797_4_gram3_run0Rows.map Grid.ofRows
private theorem box28797_4_gram3_run0_eq : (box28797_4_gram1_right.bind (run row28797Orientation.signs 32 0xb18585b4b192b46292b1b891b2919281b8619861b26196218621b485b1856174b192719296b192b1b891b2919281b861b261b18561747192b891b861b185617484939143719254819281b861982186219470b8a9b165658461748493927390739143ba91658198218621947073407140a186617492737192a672867287427642714270429281924032402140)) = box28797_4_gram3_run0 := by decide +kernel

private def box28797_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_4_gram3_run0.bind (run row28797Orientation.signs 32 0xb18585b4b192b46292b1b891b2919281b8619861b26196218621b485b1856174b192719296b192b1b891b2919281b861b261b18561747192b891b861b185617484939143719254819281b861))).map Grid.toRows)
private def box28797_4_gram3_run32 : Option (Grid 12) := box28797_4_gram3_run32Rows.map Grid.ofRows
private theorem box28797_4_gram3_run32_eq : (box28797_4_gram3_run0.bind (run row28797Orientation.signs 32 0xb18585b4b192b46292b1b891b2919281b8619861b26196218621b485b1856174b192719296b192b1b891b2919281b861b261b18561747192b891b861b185617484939143719254819281b861)) = box28797_4_gram3_run32 := by decide +kernel

private def box28797_4_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_4_gram3_run32.bind (run row28797Orientation.signs 6 0xb18585b4b192b46292b1b891))).map Grid.toRows)
private def box28797_4_gram3_run64 : Option (Grid 12) := box28797_4_gram3_run64Rows.map Grid.ofRows
private theorem box28797_4_gram3_run64_eq : (box28797_4_gram3_run32.bind (run row28797Orientation.signs 6 0xb18585b4b192b46292b1b891)) = box28797_4_gram3_run64 := by decide +kernel

private theorem box28797_4_gram3_run : box28797_4_gram1_right.bind (run row28797Orientation.signs 70 0xb18585b4b192b46292b1b891b2919281b8619861b26196218621b485b1856174b192719296b192b1b891b2919281b861b261b18561747192b891b861b185617484939143719254819281b861982186219470b8a9b165658461748493927390739143ba91658198218621947073407140a186617492737192a672867287427642714270429281924032402140) = box28797_4_gram3_run64 :=
  run_from_eq row28797Orientation.signs 32 38 0xb18585b4b192b46292b1b891b2919281b8619861b26196218621b485b1856174b192719296b192b1b891b2919281b861b261b18561747192b891b861b185617484939143719254819281b861982186219470b8a9b165658461748493927390739143ba91658198218621947073407140a186617492737192a672867287427642714270429281924032402140 box28797_4_gram3_run0_eq (run_from_eq row28797Orientation.signs 32 6 0xb18585b4b192b46292b1b891b2919281b8619861b26196218621b485b1856174b192719296b192b1b891b2919281b861b261b18561747192b891b861b185617484939143719254819281b861 box28797_4_gram3_run32_eq (box28797_4_gram3_run64_eq))

def box28797_4_gram3 : Tree 12 := .close 70 0xb18585b4b192b46292b1b891b2919281b8619861b26196218621b485b1856174b192719296b192b1b891b2919281b861b261b18561747192b891b861b185617484939143719254819281b861982186219470b8a9b165658461748493927390739143ba91658198218621947073407140a186617492737192a672867287427642714270429281924032402140
private theorem box28797_4_gram3_checked : box28797_4_gram3.checkToFrom row28797Orientation.signs (fun _ => false) box28797_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box28797_4_gram3_run (by decide +kernel)

def box28797_4_gram1 : Tree 12 := .split 1 0xa284 2 4 (-113742295982347) box28797_4_gram2 box28797_4_gram3
private theorem box28797_4_gram1_checked : box28797_4_gram1.checkToFrom row28797Orientation.signs (fun _ => false) box28797_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box28797_4_gram1_run box28797_4_gram1_left_eq box28797_4_gram1_right_eq box28797_4_gram2_checked box28797_4_gram3_checked

private def box28797_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_4_gram0_right.bind (run row28797Orientation.signs 5 0x31203240324121909240))).map Grid.toRows)
private def box28797_4_gram4_run0 : Option (Grid 12) := box28797_4_gram4_run0Rows.map Grid.ofRows
private theorem box28797_4_gram4_run0_eq : (box28797_4_gram0_right.bind (run row28797Orientation.signs 5 0x31203240324121909240)) = box28797_4_gram4_run0 := by decide +kernel

private theorem box28797_4_gram4_run : box28797_4_gram0_right.bind (run row28797Orientation.signs 5 0x31203240324121909240) = box28797_4_gram4_run0 :=
  box28797_4_gram4_run0_eq

def box28797_4_gram4 : Tree 12 := .close 5 0x31203240324121909240
private theorem box28797_4_gram4_checked : box28797_4_gram4.checkToFrom row28797Orientation.signs (fun _ => false) box28797_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box28797_4_gram4_run (by decide +kernel)

def box28797_4_gram0 : Tree 12 := .split 21 0x528121909273928132812190521092a8a6848493a2739273907391435043879154814281947071407130 2 4 (-92189248807276) box28797_4_gram1 box28797_4_gram4
private theorem box28797_4_gram0_checked : box28797_4_gram0.checkToFrom row28797Orientation.signs (fun _ => false) box28797_4_start = true :=
  Tree.checkToFrom_split_eq box28797_4_gram0_run box28797_4_gram0_left_eq box28797_4_gram0_right_eq box28797_4_gram1_checked box28797_4_gram4_checked

def box28797_4 : CoherenceTree 12 := .box box28797_4_gram0

theorem box28797_4_checked : box28797_4.withAngles row28797Pattern row28797Orientation.signs row28797Cuts
    (fun _ _ => false) (208221114021707, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28797Pattern) (s := row28797Orientation.signs) (cuts := row28797Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208959985835573)) (t := box28797_4_gram0)
    box28797_4_start_eq box28797_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
