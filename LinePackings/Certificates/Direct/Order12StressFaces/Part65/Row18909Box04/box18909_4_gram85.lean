module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box04.Bounds

/-! # Gram checks for row 18909 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_4_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram84_left.bind (run row18909Orientation.signs 2 0x63979083))).map Grid.toRows)
private def box18909_4_gram85_run0 : Option (Grid 12) := box18909_4_gram85_run0Rows.map Grid.ofRows
private theorem box18909_4_gram85_run0_eq : (box18909_4_gram84_left.bind (run row18909Orientation.signs 2 0x63979083)) = box18909_4_gram85_run0 := by decide +kernel

private theorem box18909_4_gram85_run : box18909_4_gram84_left.bind (run row18909Orientation.signs 2 0x63979083) = box18909_4_gram85_run0 :=
  box18909_4_gram85_run0_eq

private def box18909_4_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram85_run0 0 0 5 9 (125683957027611) false).map Grid.toRows)
private def box18909_4_gram85_left : Option (Grid 12) := box18909_4_gram85_leftRows.map Grid.ofRows
private theorem box18909_4_gram85_left_eq : splitChild? row18909Orientation.signs box18909_4_gram85_run0 0 0 5 9 (125683957027611) false = box18909_4_gram85_left := by decide +kernel

private def box18909_4_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram85_run0 0 0 5 9 (125683957027611) true).map Grid.toRows)
private def box18909_4_gram85_right : Option (Grid 12) := box18909_4_gram85_rightRows.map Grid.ofRows
private theorem box18909_4_gram85_right_eq : splitChild? row18909Orientation.signs box18909_4_gram85_run0 0 0 5 9 (125683957027611) true = box18909_4_gram85_right := by decide +kernel

private theorem box18909_4_gram86_run : box18909_4_gram85_left.bind (run row18909Orientation.signs 0 0x0) = box18909_4_gram85_left :=
  run_from_zero row18909Orientation.signs 0 box18909_4_gram85_left

private def box18909_4_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram85_left 0 0 1 9 (78410930595548) false).map Grid.toRows)
private def box18909_4_gram86_left : Option (Grid 12) := box18909_4_gram86_leftRows.map Grid.ofRows
private theorem box18909_4_gram86_left_eq : splitChild? row18909Orientation.signs box18909_4_gram85_left 0 0 1 9 (78410930595548) false = box18909_4_gram86_left := by decide +kernel

private def box18909_4_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram85_left 0 0 1 9 (78410930595548) true).map Grid.toRows)
private def box18909_4_gram86_right : Option (Grid 12) := box18909_4_gram86_rightRows.map Grid.ofRows
private theorem box18909_4_gram86_right_eq : splitChild? row18909Orientation.signs box18909_4_gram85_left 0 0 1 9 (78410930595548) true = box18909_4_gram86_right := by decide +kernel

private theorem box18909_4_gram87_run : box18909_4_gram86_left.bind (run row18909Orientation.signs 0 0x0) = box18909_4_gram86_left :=
  run_from_zero row18909Orientation.signs 0 box18909_4_gram86_left

private def box18909_4_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram86_left 0 0 3 9 (-158702531986861) false).map Grid.toRows)
private def box18909_4_gram87_left : Option (Grid 12) := box18909_4_gram87_leftRows.map Grid.ofRows
private theorem box18909_4_gram87_left_eq : splitChild? row18909Orientation.signs box18909_4_gram86_left 0 0 3 9 (-158702531986861) false = box18909_4_gram87_left := by decide +kernel

private def box18909_4_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram86_left 0 0 3 9 (-158702531986861) true).map Grid.toRows)
private def box18909_4_gram87_right : Option (Grid 12) := box18909_4_gram87_rightRows.map Grid.ofRows
private theorem box18909_4_gram87_right_eq : splitChild? row18909Orientation.signs box18909_4_gram86_left 0 0 3 9 (-158702531986861) true = box18909_4_gram87_right := by decide +kernel

private def box18909_4_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram87_left.bind (run row18909Orientation.signs 1 0x9043))).map Grid.toRows)
private def box18909_4_gram88_run0 : Option (Grid 12) := box18909_4_gram88_run0Rows.map Grid.ofRows
private theorem box18909_4_gram88_run0_eq : (box18909_4_gram87_left.bind (run row18909Orientation.signs 1 0x9043)) = box18909_4_gram88_run0 := by decide +kernel

private theorem box18909_4_gram88_run : box18909_4_gram87_left.bind (run row18909Orientation.signs 1 0x9043) = box18909_4_gram88_run0 :=
  box18909_4_gram88_run0_eq

def box18909_4_gram88 : Tree 12 := .close 1 0x9043
private theorem box18909_4_gram88_checked : box18909_4_gram88.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram87_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram88_run (by decide +kernel)

private theorem box18909_4_gram89_run : box18909_4_gram87_right.bind (run row18909Orientation.signs 0 0x0) = box18909_4_gram87_right :=
  run_from_zero row18909Orientation.signs 0 box18909_4_gram87_right

private def box18909_4_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram87_right 0 0 5 9 (89711986830237) false).map Grid.toRows)
private def box18909_4_gram89_left : Option (Grid 12) := box18909_4_gram89_leftRows.map Grid.ofRows
private theorem box18909_4_gram89_left_eq : splitChild? row18909Orientation.signs box18909_4_gram87_right 0 0 5 9 (89711986830237) false = box18909_4_gram89_left := by decide +kernel

private def box18909_4_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram87_right 0 0 5 9 (89711986830237) true).map Grid.toRows)
private def box18909_4_gram89_right : Option (Grid 12) := box18909_4_gram89_rightRows.map Grid.ofRows
private theorem box18909_4_gram89_right_eq : splitChild? row18909Orientation.signs box18909_4_gram87_right 0 0 5 9 (89711986830237) true = box18909_4_gram89_right := by decide +kernel

private def box18909_4_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram89_left.bind (run row18909Orientation.signs 22 0x539775a172a5a1956052a971a25150315397a19575a1a971a195a971a195a971a195a971a195a971a1957593))).map Grid.toRows)
private def box18909_4_gram90_run0 : Option (Grid 12) := box18909_4_gram90_run0Rows.map Grid.ofRows
private theorem box18909_4_gram90_run0_eq : (box18909_4_gram89_left.bind (run row18909Orientation.signs 22 0x539775a172a5a1956052a971a25150315397a19575a1a971a195a971a195a971a195a971a195a971a1957593)) = box18909_4_gram90_run0 := by decide +kernel

private theorem box18909_4_gram90_run : box18909_4_gram89_left.bind (run row18909Orientation.signs 22 0x539775a172a5a1956052a971a25150315397a19575a1a971a195a971a195a971a195a971a195a971a1957593) = box18909_4_gram90_run0 :=
  box18909_4_gram90_run0_eq

private def box18909_4_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram90_run0 0 0 1 9 (48157935261729) false).map Grid.toRows)
private def box18909_4_gram90_left : Option (Grid 12) := box18909_4_gram90_leftRows.map Grid.ofRows
private theorem box18909_4_gram90_left_eq : splitChild? row18909Orientation.signs box18909_4_gram90_run0 0 0 1 9 (48157935261729) false = box18909_4_gram90_left := by decide +kernel

private def box18909_4_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram90_run0 0 0 1 9 (48157935261729) true).map Grid.toRows)
private def box18909_4_gram90_right : Option (Grid 12) := box18909_4_gram90_rightRows.map Grid.ofRows
private theorem box18909_4_gram90_right_eq : splitChild? row18909Orientation.signs box18909_4_gram90_run0 0 0 1 9 (48157935261729) true = box18909_4_gram90_right := by decide +kernel

private def box18909_4_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram90_left.bind (run row18909Orientation.signs 32 0x549664532153814363726532769143515431438021303210549672a56195756364532153637265327691435140515431438021303210549672a5619575636453215363726532769143514051543150314380213032105397549672a561957563645321536372653275a17691a971405154314380213032105496a195619564532153637265327691a971a95140515431a19561956372653272a17691213032105397619572632153637265327263637275a172a17691a291a971a9519251213032105397a19521536152653275a1a971a9516390213032105397a1952153605275a16591a971a95190515031213061203210a1956194215360527591659154914391a9716120))).map Grid.toRows)
private def box18909_4_gram91_run0 : Option (Grid 12) := box18909_4_gram91_run0Rows.map Grid.ofRows
private theorem box18909_4_gram91_run0_eq : (box18909_4_gram90_left.bind (run row18909Orientation.signs 32 0x549664532153814363726532769143515431438021303210549672a56195756364532153637265327691435140515431438021303210549672a5619575636453215363726532769143514051543150314380213032105397549672a561957563645321536372653275a17691a971405154314380213032105496a195619564532153637265327691a971a95140515431a19561956372653272a17691213032105397619572632153637265327263637275a172a17691a291a971a9519251213032105397a19521536152653275a1a971a9516390213032105397a1952153605275a16591a971a95190515031213061203210a1956194215360527591659154914391a9716120)) = box18909_4_gram91_run0 := by decide +kernel

private def box18909_4_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram91_run0.bind (run row18909Orientation.signs 32 0x549664532153814363726532769143515431438021303210549672a56195756364532153637265327691435140515431438021303210549672a5619575636453215363726532769143514051543150314380213032105397549672a561957563645321536372653275a17691a971405154314380213032105496a195619564532153637265327691a971a95140515431a19561956372653272a17691213032105397619572632153637265327263637275a172a17691a291a971a9519251213032105397a195))).map Grid.toRows)
private def box18909_4_gram91_run32 : Option (Grid 12) := box18909_4_gram91_run32Rows.map Grid.ofRows
private theorem box18909_4_gram91_run32_eq : (box18909_4_gram91_run0.bind (run row18909Orientation.signs 32 0x549664532153814363726532769143515431438021303210549672a56195756364532153637265327691435140515431438021303210549672a5619575636453215363726532769143514051543150314380213032105397549672a561957563645321536372653275a17691a971405154314380213032105496a195619564532153637265327691a971a95140515431a19561956372653272a17691213032105397619572632153637265327263637275a172a17691a291a971a9519251213032105397a195)) = box18909_4_gram91_run32 := by decide +kernel

private def box18909_4_gram91_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram91_run32.bind (run row18909Orientation.signs 32 0x549664532153814363726532769143515431438021303210549672a56195756364532153637265327691435140515431438021303210549672a5619575636453215363726532769143514051543150314380213032105397549672a561957563645321536372653275a17691a971405154314380213032105496a19561956453215363726532))).map Grid.toRows)
private def box18909_4_gram91_run64 : Option (Grid 12) := box18909_4_gram91_run64Rows.map Grid.ofRows
private theorem box18909_4_gram91_run64_eq : (box18909_4_gram91_run32.bind (run row18909Orientation.signs 32 0x549664532153814363726532769143515431438021303210549672a56195756364532153637265327691435140515431438021303210549672a5619575636453215363726532769143514051543150314380213032105397549672a561957563645321536372653275a17691a971405154314380213032105496a19561956453215363726532)) = box18909_4_gram91_run64 := by decide +kernel

private def box18909_4_gram91_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram91_run64.bind (run row18909Orientation.signs 32 0x549664532153814363726532769143515431438021303210549672a56195756364532153637265327691435140515431438021303210549672a5619575636453215363726532))).map Grid.toRows)
private def box18909_4_gram91_run96 : Option (Grid 12) := box18909_4_gram91_run96Rows.map Grid.ofRows
private theorem box18909_4_gram91_run96_eq : (box18909_4_gram91_run64.bind (run row18909Orientation.signs 32 0x549664532153814363726532769143515431438021303210549672a56195756364532153637265327691435140515431438021303210549672a5619575636453215363726532)) = box18909_4_gram91_run96 := by decide +kernel

private def box18909_4_gram91_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram91_run96.bind (run row18909Orientation.signs 3 0x549664532153))).map Grid.toRows)
private def box18909_4_gram91_run128 : Option (Grid 12) := box18909_4_gram91_run128Rows.map Grid.ofRows
private theorem box18909_4_gram91_run128_eq : (box18909_4_gram91_run96.bind (run row18909Orientation.signs 3 0x549664532153)) = box18909_4_gram91_run128 := by decide +kernel

private theorem box18909_4_gram91_run : box18909_4_gram90_left.bind (run row18909Orientation.signs 131 0x549664532153814363726532769143515431438021303210549672a56195756364532153637265327691435140515431438021303210549672a5619575636453215363726532769143514051543150314380213032105397549672a561957563645321536372653275a17691a971405154314380213032105496a195619564532153637265327691a971a95140515431a19561956372653272a17691213032105397619572632153637265327263637275a172a17691a291a971a9519251213032105397a19521536152653275a1a971a9516390213032105397a1952153605275a16591a971a95190515031213061203210a1956194215360527591659154914391a9716120) = box18909_4_gram91_run128 :=
  run_from_eq row18909Orientation.signs 32 99 0x549664532153814363726532769143515431438021303210549672a56195756364532153637265327691435140515431438021303210549672a5619575636453215363726532769143514051543150314380213032105397549672a561957563645321536372653275a17691a971405154314380213032105496a195619564532153637265327691a971a95140515431a19561956372653272a17691213032105397619572632153637265327263637275a172a17691a291a971a9519251213032105397a19521536152653275a1a971a9516390213032105397a1952153605275a16591a971a95190515031213061203210a1956194215360527591659154914391a9716120 box18909_4_gram91_run0_eq (run_from_eq row18909Orientation.signs 32 67 0x549664532153814363726532769143515431438021303210549672a56195756364532153637265327691435140515431438021303210549672a5619575636453215363726532769143514051543150314380213032105397549672a561957563645321536372653275a17691a971405154314380213032105496a195619564532153637265327691a971a95140515431a19561956372653272a17691213032105397619572632153637265327263637275a172a17691a291a971a9519251213032105397a195 box18909_4_gram91_run32_eq (run_from_eq row18909Orientation.signs 32 35 0x549664532153814363726532769143515431438021303210549672a56195756364532153637265327691435140515431438021303210549672a5619575636453215363726532769143514051543150314380213032105397549672a561957563645321536372653275a17691a971405154314380213032105496a19561956453215363726532 box18909_4_gram91_run64_eq (run_from_eq row18909Orientation.signs 32 3 0x549664532153814363726532769143515431438021303210549672a56195756364532153637265327691435140515431438021303210549672a5619575636453215363726532 box18909_4_gram91_run96_eq (box18909_4_gram91_run128_eq))))

private def box18909_4_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram91_run128 0 0 3 9 (-135236266643703) false).map Grid.toRows)
private def box18909_4_gram91_left : Option (Grid 12) := box18909_4_gram91_leftRows.map Grid.ofRows
private theorem box18909_4_gram91_left_eq : splitChild? row18909Orientation.signs box18909_4_gram91_run128 0 0 3 9 (-135236266643703) false = box18909_4_gram91_left := by decide +kernel

private def box18909_4_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram91_run128 0 0 3 9 (-135236266643703) true).map Grid.toRows)
private def box18909_4_gram91_right : Option (Grid 12) := box18909_4_gram91_rightRows.map Grid.ofRows
private theorem box18909_4_gram91_right_eq : splitChild? row18909Orientation.signs box18909_4_gram91_run128 0 0 3 9 (-135236266643703) true = box18909_4_gram91_right := by decide +kernel

private def box18909_4_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram91_left.bind (run row18909Orientation.signs 23 0x60848064645360526532435140515431503186baa6b863975397a8b6869598538543a891a6918591439185419831))).map Grid.toRows)
private def box18909_4_gram92_run0 : Option (Grid 12) := box18909_4_gram92_run0Rows.map Grid.ofRows
private theorem box18909_4_gram92_run0_eq : (box18909_4_gram91_left.bind (run row18909Orientation.signs 23 0x60848064645360526532435140515431503186baa6b863975397a8b6869598538543a891a6918591439185419831)) = box18909_4_gram92_run0 := by decide +kernel

private theorem box18909_4_gram92_run : box18909_4_gram91_left.bind (run row18909Orientation.signs 23 0x60848064645360526532435140515431503186baa6b863975397a8b6869598538543a891a6918591439185419831) = box18909_4_gram92_run0 :=
  box18909_4_gram92_run0_eq

def box18909_4_gram92 : Tree 12 := .close 23 0x60848064645360526532435140515431503186baa6b863975397a8b6869598538543a891a6918591439185419831
private theorem box18909_4_gram92_checked : box18909_4_gram92.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram91_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram92_run (by decide +kernel)

private def box18909_4_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram91_right.bind (run row18909Orientation.signs 32 0x61a9a6b891a8a8b6a895986561848653852086baa6b8a8b682b6b2658653b5626532a8918541823186baa6b8a8b65496649563959853865365328132a891a6918541823186baa8b682b6549663956195b2659853865364538143b5626532a891a6914351854132105496639561959853215381436532435185413210549663956453215381436532435121303210))).map Grid.toRows)
private def box18909_4_gram93_run0 : Option (Grid 12) := box18909_4_gram93_run0Rows.map Grid.ofRows
private theorem box18909_4_gram93_run0_eq : (box18909_4_gram91_right.bind (run row18909Orientation.signs 32 0x61a9a6b891a8a8b6a895986561848653852086baa6b8a8b682b6b2658653b5626532a8918541823186baa6b8a8b65496649563959853865365328132a891a6918541823186baa8b682b6549663956195b2659853865364538143b5626532a891a6914351854132105496639561959853215381436532435185413210549663956453215381436532435121303210)) = box18909_4_gram93_run0 := by decide +kernel

private def box18909_4_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram93_run0.bind (run row18909Orientation.signs 32 0x61a9a6b891a8a8b6a895986561848653852086baa6b8a8b682b6b2658653b5626532a8918541823186baa6b8a8b65496649563959853865365328132a891a6918541823186baa8b682b654966395))).map Grid.toRows)
private def box18909_4_gram93_run32 : Option (Grid 12) := box18909_4_gram93_run32Rows.map Grid.ofRows
private theorem box18909_4_gram93_run32_eq : (box18909_4_gram93_run0.bind (run row18909Orientation.signs 32 0x61a9a6b891a8a8b6a895986561848653852086baa6b8a8b682b6b2658653b5626532a8918541823186baa6b8a8b65496649563959853865365328132a891a6918541823186baa8b682b654966395)) = box18909_4_gram93_run32 := by decide +kernel

private def box18909_4_gram93_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram93_run32.bind (run row18909Orientation.signs 7 0x61a9a6b891a8a8b6a89598656184))).map Grid.toRows)
private def box18909_4_gram93_run64 : Option (Grid 12) := box18909_4_gram93_run64Rows.map Grid.ofRows
private theorem box18909_4_gram93_run64_eq : (box18909_4_gram93_run32.bind (run row18909Orientation.signs 7 0x61a9a6b891a8a8b6a89598656184)) = box18909_4_gram93_run64 := by decide +kernel

private theorem box18909_4_gram93_run : box18909_4_gram91_right.bind (run row18909Orientation.signs 71 0x61a9a6b891a8a8b6a895986561848653852086baa6b8a8b682b6b2658653b5626532a8918541823186baa6b8a8b65496649563959853865365328132a891a6918541823186baa8b682b6549663956195b2659853865364538143b5626532a891a6914351854132105496639561959853215381436532435185413210549663956453215381436532435121303210) = box18909_4_gram93_run64 :=
  run_from_eq row18909Orientation.signs 32 39 0x61a9a6b891a8a8b6a895986561848653852086baa6b8a8b682b6b2658653b5626532a8918541823186baa6b8a8b65496649563959853865365328132a891a6918541823186baa8b682b6549663956195b2659853865364538143b5626532a891a6914351854132105496639561959853215381436532435185413210549663956453215381436532435121303210 box18909_4_gram93_run0_eq (run_from_eq row18909Orientation.signs 32 7 0x61a9a6b891a8a8b6a895986561848653852086baa6b8a8b682b6b2658653b5626532a8918541823186baa6b8a8b65496649563959853865365328132a891a6918541823186baa8b682b654966395 box18909_4_gram93_run32_eq (box18909_4_gram93_run64_eq))

def box18909_4_gram93 : Tree 12 := .close 71 0x61a9a6b891a8a8b6a895986561848653852086baa6b8a8b682b6b2658653b5626532a8918541823186baa6b8a8b65496649563959853865365328132a891a6918541823186baa8b682b6549663956195b2659853865364538143b5626532a891a6914351854132105496639561959853215381436532435185413210549663956453215381436532435121303210
private theorem box18909_4_gram93_checked : box18909_4_gram93.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram91_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram93_run (by decide +kernel)

def box18909_4_gram91 : Tree 12 := .split 131 0x549664532153814363726532769143515431438021303210549672a56195756364532153637265327691435140515431438021303210549672a5619575636453215363726532769143514051543150314380213032105397549672a561957563645321536372653275a17691a971405154314380213032105496a195619564532153637265327691a971a95140515431a19561956372653272a17691213032105397619572632153637265327263637275a172a17691a291a971a9519251213032105397a19521536152653275a1a971a9516390213032105397a1952153605275a16591a971a95190515031213061203210a1956194215360527591659154914391a9716120 3 9 (-135236266643703) box18909_4_gram92 box18909_4_gram93
private theorem box18909_4_gram91_checked : box18909_4_gram91.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram90_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram91_run box18909_4_gram91_left_eq box18909_4_gram91_right_eq box18909_4_gram92_checked box18909_4_gram93_checked

private def box18909_4_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram90_right.bind (run row18909Orientation.signs 32 0x60536372536250626052653272a1769165916391a2917291926160515031213032105397639561956194759364539253725321536152653275a1639032105397a1956052653275a1a9714351639021303210a195215354914391a97190515031))).map Grid.toRows)
private def box18909_4_gram94_run0 : Option (Grid 12) := box18909_4_gram94_run0Rows.map Grid.ofRows
private theorem box18909_4_gram94_run0_eq : (box18909_4_gram90_right.bind (run row18909Orientation.signs 32 0x60536372536250626052653272a1769165916391a2917291926160515031213032105397639561956194759364539253725321536152653275a1639032105397a1956052653275a1a9714351639021303210a195215354914391a97190515031)) = box18909_4_gram94_run0 := by decide +kernel

private def box18909_4_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram94_run0.bind (run row18909Orientation.signs 16 0x60536372536250626052653272a1769165916391a29172919261605150312130))).map Grid.toRows)
private def box18909_4_gram94_run32 : Option (Grid 12) := box18909_4_gram94_run32Rows.map Grid.ofRows
private theorem box18909_4_gram94_run32_eq : (box18909_4_gram94_run0.bind (run row18909Orientation.signs 16 0x60536372536250626052653272a1769165916391a29172919261605150312130)) = box18909_4_gram94_run32 := by decide +kernel

private theorem box18909_4_gram94_run : box18909_4_gram90_right.bind (run row18909Orientation.signs 48 0x60536372536250626052653272a1769165916391a2917291926160515031213032105397639561956194759364539253725321536152653275a1639032105397a1956052653275a1a9714351639021303210a195215354914391a97190515031) = box18909_4_gram94_run32 :=
  run_from_eq row18909Orientation.signs 32 16 0x60536372536250626052653272a1769165916391a2917291926160515031213032105397639561956194759364539253725321536152653275a1639032105397a1956052653275a1a9714351639021303210a195215354914391a97190515031 box18909_4_gram94_run0_eq (box18909_4_gram94_run32_eq)

def box18909_4_gram94 : Tree 12 := .close 48 0x60536372536250626052653272a1769165916391a2917291926160515031213032105397639561956194759364539253725321536152653275a1639032105397a1956052653275a1a9714351639021303210a195215354914391a97190515031
private theorem box18909_4_gram94_checked : box18909_4_gram94.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram90_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram94_run (by decide +kernel)

def box18909_4_gram90 : Tree 12 := .split 22 0x539775a172a5a1956052a971a25150315397a19575a1a971a195a971a195a971a195a971a195a971a1957593 1 9 (48157935261729) box18909_4_gram91 box18909_4_gram94
private theorem box18909_4_gram90_checked : box18909_4_gram90.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram89_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram90_run box18909_4_gram90_left_eq box18909_4_gram90_right_eq box18909_4_gram91_checked box18909_4_gram94_checked

private def box18909_4_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram89_right.bind (run row18909Orientation.signs 30 0xa3972153a9515397a195a093a073a35275a1a291a97170939253a95190515031a3975397a19575a1a971a951a195a971a951a195a971a951a1957593))).map Grid.toRows)
private def box18909_4_gram95_run0 : Option (Grid 12) := box18909_4_gram95_run0Rows.map Grid.ofRows
private theorem box18909_4_gram95_run0_eq : (box18909_4_gram89_right.bind (run row18909Orientation.signs 30 0xa3972153a9515397a195a093a073a35275a1a291a97170939253a95190515031a3975397a19575a1a971a951a195a971a951a195a971a951a1957593)) = box18909_4_gram95_run0 := by decide +kernel

private theorem box18909_4_gram95_run : box18909_4_gram89_right.bind (run row18909Orientation.signs 30 0xa3972153a9515397a195a093a073a35275a1a291a97170939253a95190515031a3975397a19575a1a971a951a195a971a951a195a971a951a1957593) = box18909_4_gram95_run0 :=
  box18909_4_gram95_run0_eq

private def box18909_4_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram95_run0 0 0 1 9 (48157935261729) false).map Grid.toRows)
private def box18909_4_gram95_left : Option (Grid 12) := box18909_4_gram95_leftRows.map Grid.ofRows
private theorem box18909_4_gram95_left_eq : splitChild? row18909Orientation.signs box18909_4_gram95_run0 0 0 1 9 (48157935261729) false = box18909_4_gram95_left := by decide +kernel

private def box18909_4_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram95_run0 0 0 1 9 (48157935261729) true).map Grid.toRows)
private def box18909_4_gram95_right : Option (Grid 12) := box18909_4_gram95_rightRows.map Grid.ofRows
private theorem box18909_4_gram95_right_eq : splitChild? row18909Orientation.signs box18909_4_gram95_run0 0 0 1 9 (48157935261729) true = box18909_4_gram95_right := by decide +kernel

private def box18909_4_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram95_left.bind (run row18909Orientation.signs 9 0xa130a397a195a052a291a971a9519251a031))).map Grid.toRows)
private def box18909_4_gram96_run0 : Option (Grid 12) := box18909_4_gram96_run0Rows.map Grid.ofRows
private theorem box18909_4_gram96_run0_eq : (box18909_4_gram95_left.bind (run row18909Orientation.signs 9 0xa130a397a195a052a291a971a9519251a031)) = box18909_4_gram96_run0 := by decide +kernel

private theorem box18909_4_gram96_run : box18909_4_gram95_left.bind (run row18909Orientation.signs 9 0xa130a397a195a052a291a971a9519251a031) = box18909_4_gram96_run0 :=
  box18909_4_gram96_run0_eq

def box18909_4_gram96 : Tree 12 := .close 9 0xa130a397a195a052a291a971a9519251a031
private theorem box18909_4_gram96_checked : box18909_4_gram96.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram95_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram96_run (by decide +kernel)

private def box18909_4_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram95_right.bind (run row18909Orientation.signs 11 0x312032a5a2313210a397a1952153a971a95121303210))).map Grid.toRows)
private def box18909_4_gram97_run0 : Option (Grid 12) := box18909_4_gram97_run0Rows.map Grid.ofRows
private theorem box18909_4_gram97_run0_eq : (box18909_4_gram95_right.bind (run row18909Orientation.signs 11 0x312032a5a2313210a397a1952153a971a95121303210)) = box18909_4_gram97_run0 := by decide +kernel

private theorem box18909_4_gram97_run : box18909_4_gram95_right.bind (run row18909Orientation.signs 11 0x312032a5a2313210a397a1952153a971a95121303210) = box18909_4_gram97_run0 :=
  box18909_4_gram97_run0_eq

def box18909_4_gram97 : Tree 12 := .close 11 0x312032a5a2313210a397a1952153a971a95121303210
private theorem box18909_4_gram97_checked : box18909_4_gram97.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram95_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram97_run (by decide +kernel)

def box18909_4_gram95 : Tree 12 := .split 30 0xa3972153a9515397a195a093a073a35275a1a291a97170939253a95190515031a3975397a19575a1a971a951a195a971a951a195a971a951a1957593 1 9 (48157935261729) box18909_4_gram96 box18909_4_gram97
private theorem box18909_4_gram95_checked : box18909_4_gram95.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram89_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram95_run box18909_4_gram95_left_eq box18909_4_gram95_right_eq box18909_4_gram96_checked box18909_4_gram97_checked

def box18909_4_gram89 : Tree 12 := .split 0 0x0 5 9 (89711986830237) box18909_4_gram90 box18909_4_gram95
private theorem box18909_4_gram89_checked : box18909_4_gram89.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram87_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram89_run box18909_4_gram89_left_eq box18909_4_gram89_right_eq box18909_4_gram90_checked box18909_4_gram95_checked

def box18909_4_gram87 : Tree 12 := .split 0 0x0 3 9 (-158702531986861) box18909_4_gram88 box18909_4_gram89
private theorem box18909_4_gram87_checked : box18909_4_gram87.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram86_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram87_run box18909_4_gram87_left_eq box18909_4_gram87_right_eq box18909_4_gram88_checked box18909_4_gram89_checked

private def box18909_4_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram86_right.bind (run row18909Orientation.signs 32 0x312032a5a27172a57293a231a195a97575a1a195a97575a1a195a975759375a193515341a19554914391913090317290a397709392539153a971935190519531))).map Grid.toRows)
private def box18909_4_gram98_run0 : Option (Grid 12) := box18909_4_gram98_run0Rows.map Grid.ofRows
private theorem box18909_4_gram98_run0_eq : (box18909_4_gram86_right.bind (run row18909Orientation.signs 32 0x312032a5a27172a57293a231a195a97575a1a195a97575a1a195a975759375a193515341a19554914391913090317290a397709392539153a971935190519531)) = box18909_4_gram98_run0 := by decide +kernel

private theorem box18909_4_gram98_run : box18909_4_gram86_right.bind (run row18909Orientation.signs 32 0x312032a5a27172a57293a231a195a97575a1a195a97575a1a195a975759375a193515341a19554914391913090317290a397709392539153a971935190519531) = box18909_4_gram98_run0 :=
  box18909_4_gram98_run0_eq

def box18909_4_gram98 : Tree 12 := .close 32 0x312032a5a27172a57293a231a195a97575a1a195a97575a1a195a975759375a193515341a19554914391913090317290a397709392539153a971935190519531
private theorem box18909_4_gram98_checked : box18909_4_gram98.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram86_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram98_run (by decide +kernel)

def box18909_4_gram86 : Tree 12 := .split 0 0x0 1 9 (78410930595548) box18909_4_gram87 box18909_4_gram98
private theorem box18909_4_gram86_checked : box18909_4_gram86.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram85_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram86_run box18909_4_gram86_left_eq box18909_4_gram86_right_eq box18909_4_gram87_checked box18909_4_gram98_checked

private theorem box18909_4_gram99_run : box18909_4_gram85_right.bind (run row18909Orientation.signs 0 0x0) = box18909_4_gram85_right :=
  run_from_zero row18909Orientation.signs 0 box18909_4_gram85_right

private def box18909_4_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram85_right 0 0 1 9 (72614804724731) false).map Grid.toRows)
private def box18909_4_gram99_left : Option (Grid 12) := box18909_4_gram99_leftRows.map Grid.ofRows
private theorem box18909_4_gram99_left_eq : splitChild? row18909Orientation.signs box18909_4_gram85_right 0 0 1 9 (72614804724731) false = box18909_4_gram99_left := by decide +kernel

private def box18909_4_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram85_right 0 0 1 9 (72614804724731) true).map Grid.toRows)
private def box18909_4_gram99_right : Option (Grid 12) := box18909_4_gram99_rightRows.map Grid.ofRows
private theorem box18909_4_gram99_right_eq : splitChild? row18909Orientation.signs box18909_4_gram85_right 0 0 1 9 (72614804724731) true = box18909_4_gram99_right := by decide +kernel

private theorem box18909_4_gram100_run : box18909_4_gram99_left.bind (run row18909Orientation.signs 0 0x0) = box18909_4_gram99_left :=
  run_from_zero row18909Orientation.signs 0 box18909_4_gram99_left

private def box18909_4_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram99_left 0 0 3 9 (-158702531986861) false).map Grid.toRows)
private def box18909_4_gram100_left : Option (Grid 12) := box18909_4_gram100_leftRows.map Grid.ofRows
private theorem box18909_4_gram100_left_eq : splitChild? row18909Orientation.signs box18909_4_gram99_left 0 0 3 9 (-158702531986861) false = box18909_4_gram100_left := by decide +kernel

private def box18909_4_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram99_left 0 0 3 9 (-158702531986861) true).map Grid.toRows)
private def box18909_4_gram100_right : Option (Grid 12) := box18909_4_gram100_rightRows.map Grid.ofRows
private theorem box18909_4_gram100_right_eq : splitChild? row18909Orientation.signs box18909_4_gram99_left 0 0 3 9 (-158702531986861) true = box18909_4_gram100_right := by decide +kernel

private def box18909_4_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram100_left.bind (run row18909Orientation.signs 1 0x9043))).map Grid.toRows)
private def box18909_4_gram101_run0 : Option (Grid 12) := box18909_4_gram101_run0Rows.map Grid.ofRows
private theorem box18909_4_gram101_run0_eq : (box18909_4_gram100_left.bind (run row18909Orientation.signs 1 0x9043)) = box18909_4_gram101_run0 := by decide +kernel

private theorem box18909_4_gram101_run : box18909_4_gram100_left.bind (run row18909Orientation.signs 1 0x9043) = box18909_4_gram101_run0 :=
  box18909_4_gram101_run0_eq

def box18909_4_gram101 : Tree 12 := .close 1 0x9043
private theorem box18909_4_gram101_checked : box18909_4_gram101.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram100_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram101_run (by decide +kernel)

private def box18909_4_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram100_right.bind (run row18909Orientation.signs 2 0xa9519532))).map Grid.toRows)
private def box18909_4_gram102_run0 : Option (Grid 12) := box18909_4_gram102_run0Rows.map Grid.ofRows
private theorem box18909_4_gram102_run0_eq : (box18909_4_gram100_right.bind (run row18909Orientation.signs 2 0xa9519532)) = box18909_4_gram102_run0 := by decide +kernel

private theorem box18909_4_gram102_run : box18909_4_gram100_right.bind (run row18909Orientation.signs 2 0xa9519532) = box18909_4_gram102_run0 :=
  box18909_4_gram102_run0_eq

private def box18909_4_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram102_run0 0 0 5 9 (158900991041298) false).map Grid.toRows)
private def box18909_4_gram102_left : Option (Grid 12) := box18909_4_gram102_leftRows.map Grid.ofRows
private theorem box18909_4_gram102_left_eq : splitChild? row18909Orientation.signs box18909_4_gram102_run0 0 0 5 9 (158900991041298) false = box18909_4_gram102_left := by decide +kernel

private def box18909_4_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram102_run0 0 0 5 9 (158900991041298) true).map Grid.toRows)
private def box18909_4_gram102_right : Option (Grid 12) := box18909_4_gram102_rightRows.map Grid.ofRows
private theorem box18909_4_gram102_right_eq : splitChild? row18909Orientation.signs box18909_4_gram102_run0 0 0 5 9 (158900991041298) true = box18909_4_gram102_right := by decide +kernel

private def box18909_4_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram102_left.bind (run row18909Orientation.signs 7 0xa253a231a397a195a971a951a195))).map Grid.toRows)
private def box18909_4_gram103_run0 : Option (Grid 12) := box18909_4_gram103_run0Rows.map Grid.ofRows
private theorem box18909_4_gram103_run0_eq : (box18909_4_gram102_left.bind (run row18909Orientation.signs 7 0xa253a231a397a195a971a951a195)) = box18909_4_gram103_run0 := by decide +kernel

private theorem box18909_4_gram103_run : box18909_4_gram102_left.bind (run row18909Orientation.signs 7 0xa253a231a397a195a971a951a195) = box18909_4_gram103_run0 :=
  box18909_4_gram103_run0_eq

def box18909_4_gram103 : Tree 12 := .close 7 0xa253a231a397a195a971a951a195
private theorem box18909_4_gram103_checked : box18909_4_gram103.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram102_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram103_run (by decide +kernel)

private def box18909_4_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram102_right.bind (run row18909Orientation.signs 2 0x31202195))).map Grid.toRows)
private def box18909_4_gram104_run0 : Option (Grid 12) := box18909_4_gram104_run0Rows.map Grid.ofRows
private theorem box18909_4_gram104_run0_eq : (box18909_4_gram102_right.bind (run row18909Orientation.signs 2 0x31202195)) = box18909_4_gram104_run0 := by decide +kernel

private theorem box18909_4_gram104_run : box18909_4_gram102_right.bind (run row18909Orientation.signs 2 0x31202195) = box18909_4_gram104_run0 :=
  box18909_4_gram104_run0_eq

def box18909_4_gram104 : Tree 12 := .close 2 0x31202195
private theorem box18909_4_gram104_checked : box18909_4_gram104.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram102_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram104_run (by decide +kernel)

def box18909_4_gram102 : Tree 12 := .split 2 0xa9519532 5 9 (158900991041298) box18909_4_gram103 box18909_4_gram104
private theorem box18909_4_gram102_checked : box18909_4_gram102.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram100_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram102_run box18909_4_gram102_left_eq box18909_4_gram102_right_eq box18909_4_gram103_checked box18909_4_gram104_checked

def box18909_4_gram100 : Tree 12 := .split 0 0x0 3 9 (-158702531986861) box18909_4_gram101 box18909_4_gram102
private theorem box18909_4_gram100_checked : box18909_4_gram100.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram99_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram100_run box18909_4_gram100_left_eq box18909_4_gram100_right_eq box18909_4_gram101_checked box18909_4_gram102_checked

private theorem box18909_4_gram105_run : box18909_4_gram99_right.bind (run row18909Orientation.signs 0 0x0) = box18909_4_gram99_right :=
  run_from_zero row18909Orientation.signs 0 box18909_4_gram99_right

private def box18909_4_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram99_right 0 0 3 9 (-150269357672890) false).map Grid.toRows)
private def box18909_4_gram105_left : Option (Grid 12) := box18909_4_gram105_leftRows.map Grid.ofRows
private theorem box18909_4_gram105_left_eq : splitChild? row18909Orientation.signs box18909_4_gram99_right 0 0 3 9 (-150269357672890) false = box18909_4_gram105_left := by decide +kernel

private def box18909_4_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram99_right 0 0 3 9 (-150269357672890) true).map Grid.toRows)
private def box18909_4_gram105_right : Option (Grid 12) := box18909_4_gram105_rightRows.map Grid.ofRows
private theorem box18909_4_gram105_right_eq : splitChild? row18909Orientation.signs box18909_4_gram99_right 0 0 3 9 (-150269357672890) true = box18909_4_gram105_right := by decide +kernel

private def box18909_4_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram105_left.bind (run row18909Orientation.signs 1 0x9031))).map Grid.toRows)
private def box18909_4_gram106_run0 : Option (Grid 12) := box18909_4_gram106_run0Rows.map Grid.ofRows
private theorem box18909_4_gram106_run0_eq : (box18909_4_gram105_left.bind (run row18909Orientation.signs 1 0x9031)) = box18909_4_gram106_run0 := by decide +kernel

private theorem box18909_4_gram106_run : box18909_4_gram105_left.bind (run row18909Orientation.signs 1 0x9031) = box18909_4_gram106_run0 :=
  box18909_4_gram106_run0_eq

def box18909_4_gram106 : Tree 12 := .close 1 0x9031
private theorem box18909_4_gram106_checked : box18909_4_gram106.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram105_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram106_run (by decide +kernel)

private def box18909_4_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram105_right.bind (run row18909Orientation.signs 3 0x913292539532))).map Grid.toRows)
private def box18909_4_gram107_run0 : Option (Grid 12) := box18909_4_gram107_run0Rows.map Grid.ofRows
private theorem box18909_4_gram107_run0_eq : (box18909_4_gram105_right.bind (run row18909Orientation.signs 3 0x913292539532)) = box18909_4_gram107_run0 := by decide +kernel

private theorem box18909_4_gram107_run : box18909_4_gram105_right.bind (run row18909Orientation.signs 3 0x913292539532) = box18909_4_gram107_run0 :=
  box18909_4_gram107_run0_eq

private def box18909_4_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram107_run0 0 0 5 9 (158405964314183) false).map Grid.toRows)
private def box18909_4_gram107_left : Option (Grid 12) := box18909_4_gram107_leftRows.map Grid.ofRows
private theorem box18909_4_gram107_left_eq : splitChild? row18909Orientation.signs box18909_4_gram107_run0 0 0 5 9 (158405964314183) false = box18909_4_gram107_left := by decide +kernel

private def box18909_4_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram107_run0 0 0 5 9 (158405964314183) true).map Grid.toRows)
private def box18909_4_gram107_right : Option (Grid 12) := box18909_4_gram107_rightRows.map Grid.ofRows
private theorem box18909_4_gram107_right_eq : splitChild? row18909Orientation.signs box18909_4_gram107_run0 0 0 5 9 (158405964314183) true = box18909_4_gram107_right := by decide +kernel

private def box18909_4_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram107_left.bind (run row18909Orientation.signs 1 0xa195))).map Grid.toRows)
private def box18909_4_gram108_run0 : Option (Grid 12) := box18909_4_gram108_run0Rows.map Grid.ofRows
private theorem box18909_4_gram108_run0_eq : (box18909_4_gram107_left.bind (run row18909Orientation.signs 1 0xa195)) = box18909_4_gram108_run0 := by decide +kernel

private theorem box18909_4_gram108_run : box18909_4_gram107_left.bind (run row18909Orientation.signs 1 0xa195) = box18909_4_gram108_run0 :=
  box18909_4_gram108_run0_eq

private def box18909_4_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram108_run0 0 0 1 9 (98914894212116) false).map Grid.toRows)
private def box18909_4_gram108_left : Option (Grid 12) := box18909_4_gram108_leftRows.map Grid.ofRows
private theorem box18909_4_gram108_left_eq : splitChild? row18909Orientation.signs box18909_4_gram108_run0 0 0 1 9 (98914894212116) false = box18909_4_gram108_left := by decide +kernel

private def box18909_4_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram108_run0 0 0 1 9 (98914894212116) true).map Grid.toRows)
private def box18909_4_gram108_right : Option (Grid 12) := box18909_4_gram108_rightRows.map Grid.ofRows
private theorem box18909_4_gram108_right_eq : splitChild? row18909Orientation.signs box18909_4_gram108_run0 0 0 1 9 (98914894212116) true = box18909_4_gram108_right := by decide +kernel

private def box18909_4_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram108_left.bind (run row18909Orientation.signs 11 0x10a3a352a052a231a397a097a1957093a971a9519031))).map Grid.toRows)
private def box18909_4_gram109_run0 : Option (Grid 12) := box18909_4_gram109_run0Rows.map Grid.ofRows
private theorem box18909_4_gram109_run0_eq : (box18909_4_gram108_left.bind (run row18909Orientation.signs 11 0x10a3a352a052a231a397a097a1957093a971a9519031)) = box18909_4_gram109_run0 := by decide +kernel

private theorem box18909_4_gram109_run : box18909_4_gram108_left.bind (run row18909Orientation.signs 11 0x10a3a352a052a231a397a097a1957093a971a9519031) = box18909_4_gram109_run0 :=
  box18909_4_gram109_run0_eq

def box18909_4_gram109 : Tree 12 := .close 11 0x10a3a352a052a231a397a097a1957093a971a9519031
private theorem box18909_4_gram109_checked : box18909_4_gram109.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram108_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram109_run (by decide +kernel)

private def box18909_4_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram108_right.bind (run row18909Orientation.signs 1 0x9031))).map Grid.toRows)
private def box18909_4_gram110_run0 : Option (Grid 12) := box18909_4_gram110_run0Rows.map Grid.ofRows
private theorem box18909_4_gram110_run0_eq : (box18909_4_gram108_right.bind (run row18909Orientation.signs 1 0x9031)) = box18909_4_gram110_run0 := by decide +kernel

private theorem box18909_4_gram110_run : box18909_4_gram108_right.bind (run row18909Orientation.signs 1 0x9031) = box18909_4_gram110_run0 :=
  box18909_4_gram110_run0_eq

def box18909_4_gram110 : Tree 12 := .close 1 0x9031
private theorem box18909_4_gram110_checked : box18909_4_gram110.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram108_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram110_run (by decide +kernel)

def box18909_4_gram108 : Tree 12 := .split 1 0xa195 1 9 (98914894212116) box18909_4_gram109 box18909_4_gram110
private theorem box18909_4_gram108_checked : box18909_4_gram108.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram107_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram108_run box18909_4_gram108_left_eq box18909_4_gram108_right_eq box18909_4_gram109_checked box18909_4_gram110_checked

private def box18909_4_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram107_right.bind (run row18909Orientation.signs 12 0xa293a253925353623210a3976395219565929132a9519251))).map Grid.toRows)
private def box18909_4_gram111_run0 : Option (Grid 12) := box18909_4_gram111_run0Rows.map Grid.ofRows
private theorem box18909_4_gram111_run0_eq : (box18909_4_gram107_right.bind (run row18909Orientation.signs 12 0xa293a253925353623210a3976395219565929132a9519251)) = box18909_4_gram111_run0 := by decide +kernel

private theorem box18909_4_gram111_run : box18909_4_gram107_right.bind (run row18909Orientation.signs 12 0xa293a253925353623210a3976395219565929132a9519251) = box18909_4_gram111_run0 :=
  box18909_4_gram111_run0_eq

def box18909_4_gram111 : Tree 12 := .close 12 0xa293a253925353623210a3976395219565929132a9519251
private theorem box18909_4_gram111_checked : box18909_4_gram111.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram107_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram111_run (by decide +kernel)

def box18909_4_gram107 : Tree 12 := .split 3 0x913292539532 5 9 (158405964314183) box18909_4_gram108 box18909_4_gram111
private theorem box18909_4_gram107_checked : box18909_4_gram107.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram105_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram107_run box18909_4_gram107_left_eq box18909_4_gram107_right_eq box18909_4_gram108_checked box18909_4_gram111_checked

def box18909_4_gram105 : Tree 12 := .split 0 0x0 3 9 (-150269357672890) box18909_4_gram106 box18909_4_gram107
private theorem box18909_4_gram105_checked : box18909_4_gram105.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram99_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram105_run box18909_4_gram105_left_eq box18909_4_gram105_right_eq box18909_4_gram106_checked box18909_4_gram107_checked

def box18909_4_gram99 : Tree 12 := .split 0 0x0 1 9 (72614804724731) box18909_4_gram100 box18909_4_gram105
private theorem box18909_4_gram99_checked : box18909_4_gram99.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram85_right = true :=
  Tree.checkToFrom_split_eq box18909_4_gram99_run box18909_4_gram99_left_eq box18909_4_gram99_right_eq box18909_4_gram100_checked box18909_4_gram105_checked

def box18909_4_gram85 : Tree 12 := .split 2 0x63979083 5 9 (125683957027611) box18909_4_gram86 box18909_4_gram99
theorem box18909_4_gram85_checked : box18909_4_gram85.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram84_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram85_run box18909_4_gram85_left_eq box18909_4_gram85_right_eq box18909_4_gram86_checked box18909_4_gram99_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
