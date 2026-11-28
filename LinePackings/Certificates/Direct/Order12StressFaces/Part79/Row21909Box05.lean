module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21909Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21909Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21909 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21909_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21909Pattern row21909Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box21909_5_start : Option (Grid 12) := box21909_5_startRows.map Grid.ofRows
private theorem box21909_5_start_eq : (some (angleStart row21909Pattern row21909Cuts (206004498580110, 206373934487043))) = box21909_5_start := by decide +kernel

private def box21909_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_5_start.bind (run row21909Orientation.signs 32 0xb7549783b391987153719761a05154315031619021303210738596b491b461b4b094a164b8939783215392838253b491b39143915021321091b461b4b394215386a2b491537182719831b03121303210738591b4a1949764b8532153b49173519640914021303210))).map Grid.toRows)
private def box21909_5_gram0_run0 : Option (Grid 12) := box21909_5_gram0_run0Rows.map Grid.ofRows
private theorem box21909_5_gram0_run0_eq : (box21909_5_start.bind (run row21909Orientation.signs 32 0xb7549783b391987153719761a05154315031619021303210738596b491b461b4b094a164b8939783215392838253b491b39143915021321091b461b4b394215386a2b491537182719831b03121303210738591b4a1949764b8532153b49173519640914021303210)) = box21909_5_gram0_run0 := by decide +kernel

private def box21909_5_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_5_gram0_run0.bind (run row21909Orientation.signs 20 0xb7549783b391987153719761a05154315031619021303210738596b491b461b4b094a164b8939783))).map Grid.toRows)
private def box21909_5_gram0_run32 : Option (Grid 12) := box21909_5_gram0_run32Rows.map Grid.ofRows
private theorem box21909_5_gram0_run32_eq : (box21909_5_gram0_run0.bind (run row21909Orientation.signs 20 0xb7549783b391987153719761a05154315031619021303210738596b491b461b4b094a164b8939783)) = box21909_5_gram0_run32 := by decide +kernel

private theorem box21909_5_gram0_run : box21909_5_start.bind (run row21909Orientation.signs 52 0xb7549783b391987153719761a05154315031619021303210738596b491b461b4b094a164b8939783215392838253b491b39143915021321091b461b4b394215386a2b491537182719831b03121303210738591b4a1949764b8532153b49173519640914021303210) = box21909_5_gram0_run32 :=
  run_from_eq row21909Orientation.signs 32 20 0xb7549783b391987153719761a05154315031619021303210738596b491b461b4b094a164b8939783215392838253b491b39143915021321091b461b4b394215386a2b491537182719831b03121303210738591b4a1949764b8532153b49173519640914021303210 box21909_5_gram0_run0_eq (box21909_5_gram0_run32_eq)

private def box21909_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21909Orientation.signs box21909_5_gram0_run32 0 0 7 11 (-71142236664342) false).map Grid.toRows)
private def box21909_5_gram0_left : Option (Grid 12) := box21909_5_gram0_leftRows.map Grid.ofRows
private theorem box21909_5_gram0_left_eq : splitChild? row21909Orientation.signs box21909_5_gram0_run32 0 0 7 11 (-71142236664342) false = box21909_5_gram0_left := by decide +kernel

private def box21909_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21909Orientation.signs box21909_5_gram0_run32 0 0 7 11 (-71142236664342) true).map Grid.toRows)
private def box21909_5_gram0_right : Option (Grid 12) := box21909_5_gram0_rightRows.map Grid.ofRows
private theorem box21909_5_gram0_right_eq : splitChild? row21909Orientation.signs box21909_5_gram0_run32 0 0 7 11 (-71142236664342) true = box21909_5_gram0_right := by decide +kernel

private def box21909_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_5_gram0_left.bind (run row21909Orientation.signs 3 0xb781b871b821))).map Grid.toRows)
private def box21909_5_gram1_run0 : Option (Grid 12) := box21909_5_gram1_run0Rows.map Grid.ofRows
private theorem box21909_5_gram1_run0_eq : (box21909_5_gram0_left.bind (run row21909Orientation.signs 3 0xb781b871b821)) = box21909_5_gram1_run0 := by decide +kernel

private theorem box21909_5_gram1_run : box21909_5_gram0_left.bind (run row21909Orientation.signs 3 0xb781b871b821) = box21909_5_gram1_run0 :=
  box21909_5_gram1_run0_eq

def box21909_5_gram1 : Tree 12 := .close 3 0xb781b871b821
private theorem box21909_5_gram1_checked : box21909_5_gram1.checkToFrom row21909Orientation.signs (fun _ => false) box21909_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box21909_5_gram1_run (by decide +kernel)

private def box21909_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_5_gram0_right.bind (run row21909Orientation.signs 20 0xba21b82176212130921032102153b261213032108253215321303210215321303210215321303210))).map Grid.toRows)
private def box21909_5_gram2_run0 : Option (Grid 12) := box21909_5_gram2_run0Rows.map Grid.ofRows
private theorem box21909_5_gram2_run0_eq : (box21909_5_gram0_right.bind (run row21909Orientation.signs 20 0xba21b82176212130921032102153b261213032108253215321303210215321303210215321303210)) = box21909_5_gram2_run0 := by decide +kernel

private theorem box21909_5_gram2_run : box21909_5_gram0_right.bind (run row21909Orientation.signs 20 0xba21b82176212130921032102153b261213032108253215321303210215321303210215321303210) = box21909_5_gram2_run0 :=
  box21909_5_gram2_run0_eq

private def box21909_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21909Orientation.signs box21909_5_gram2_run0 0 0 0 10 (13434476706681) false).map Grid.toRows)
private def box21909_5_gram2_left : Option (Grid 12) := box21909_5_gram2_leftRows.map Grid.ofRows
private theorem box21909_5_gram2_left_eq : splitChild? row21909Orientation.signs box21909_5_gram2_run0 0 0 0 10 (13434476706681) false = box21909_5_gram2_left := by decide +kernel

private def box21909_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21909Orientation.signs box21909_5_gram2_run0 0 0 0 10 (13434476706681) true).map Grid.toRows)
private def box21909_5_gram2_right : Option (Grid 12) := box21909_5_gram2_rightRows.map Grid.ofRows
private theorem box21909_5_gram2_right_eq : splitChild? row21909Orientation.signs box21909_5_gram2_run0 0 0 0 10 (13434476706681) true = box21909_5_gram2_right := by decide +kernel

private def box21909_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_5_gram2_left.bind (run row21909Orientation.signs 18 0xb94191b0b190b0a9a0b591b4b052b460ba40b2a9b0a992b6b052b2a1ba2196a0a190ba40))).map Grid.toRows)
private def box21909_5_gram3_run0 : Option (Grid 12) := box21909_5_gram3_run0Rows.map Grid.ofRows
private theorem box21909_5_gram3_run0_eq : (box21909_5_gram2_left.bind (run row21909Orientation.signs 18 0xb94191b0b190b0a9a0b591b4b052b460ba40b2a9b0a992b6b052b2a1ba2196a0a190ba40)) = box21909_5_gram3_run0 := by decide +kernel

private theorem box21909_5_gram3_run : box21909_5_gram2_left.bind (run row21909Orientation.signs 18 0xb94191b0b190b0a9a0b591b4b052b460ba40b2a9b0a992b6b052b2a1ba2196a0a190ba40) = box21909_5_gram3_run0 :=
  box21909_5_gram3_run0_eq

def box21909_5_gram3 : Tree 12 := .close 18 0xb94191b0b190b0a9a0b591b4b052b460ba40b2a9b0a992b6b052b2a1ba2196a0a190ba40
private theorem box21909_5_gram3_checked : box21909_5_gram3.checkToFrom row21909Orientation.signs (fun _ => false) box21909_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box21909_5_gram3_run (by decide +kernel)

private def box21909_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_5_gram2_right.bind (run row21909Orientation.signs 2 0xa732a340))).map Grid.toRows)
private def box21909_5_gram4_run0 : Option (Grid 12) := box21909_5_gram4_run0Rows.map Grid.ofRows
private theorem box21909_5_gram4_run0_eq : (box21909_5_gram2_right.bind (run row21909Orientation.signs 2 0xa732a340)) = box21909_5_gram4_run0 := by decide +kernel

private theorem box21909_5_gram4_run : box21909_5_gram2_right.bind (run row21909Orientation.signs 2 0xa732a340) = box21909_5_gram4_run0 :=
  box21909_5_gram4_run0_eq

private def box21909_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21909Orientation.signs box21909_5_gram4_run0 0 0 6 8 (53355930220198) false).map Grid.toRows)
private def box21909_5_gram4_left : Option (Grid 12) := box21909_5_gram4_leftRows.map Grid.ofRows
private theorem box21909_5_gram4_left_eq : splitChild? row21909Orientation.signs box21909_5_gram4_run0 0 0 6 8 (53355930220198) false = box21909_5_gram4_left := by decide +kernel

private def box21909_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21909Orientation.signs box21909_5_gram4_run0 0 0 6 8 (53355930220198) true).map Grid.toRows)
private def box21909_5_gram4_right : Option (Grid 12) := box21909_5_gram4_rightRows.map Grid.ofRows
private theorem box21909_5_gram4_right_eq : splitChild? row21909Orientation.signs box21909_5_gram4_run0 0 0 6 8 (53355930220198) true = box21909_5_gram4_right := by decide +kernel

private def box21909_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_5_gram4_left.bind (run row21909Orientation.signs 32 0x65b8659895b798a6b875b7949674b8939573b7629762b352753286917691b78197819681b28195719861976196b02190b460321092b682b5b893b352b052b291968165819861b8212190b2a992b682a696819861))).map Grid.toRows)
private def box21909_5_gram5_run0 : Option (Grid 12) := box21909_5_gram5_run0Rows.map Grid.ofRows
private theorem box21909_5_gram5_run0_eq : (box21909_5_gram4_left.bind (run row21909Orientation.signs 32 0x65b8659895b798a6b875b7949674b8939573b7629762b352753286917691b78197819681b28195719861976196b02190b460321092b682b5b893b352b052b291968165819861b8212190b2a992b682a696819861)) = box21909_5_gram5_run0 := by decide +kernel

private def box21909_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_5_gram5_run0.bind (run row21909Orientation.signs 10 0x65b8659895b798a6b875b7949674b8939573b762))).map Grid.toRows)
private def box21909_5_gram5_run32 : Option (Grid 12) := box21909_5_gram5_run32Rows.map Grid.ofRows
private theorem box21909_5_gram5_run32_eq : (box21909_5_gram5_run0.bind (run row21909Orientation.signs 10 0x65b8659895b798a6b875b7949674b8939573b762)) = box21909_5_gram5_run32 := by decide +kernel

private theorem box21909_5_gram5_run : box21909_5_gram4_left.bind (run row21909Orientation.signs 42 0x65b8659895b798a6b875b7949674b8939573b7629762b352753286917691b78197819681b28195719861976196b02190b460321092b682b5b893b352b052b291968165819861b8212190b2a992b682a696819861) = box21909_5_gram5_run32 :=
  run_from_eq row21909Orientation.signs 32 10 0x65b8659895b798a6b875b7949674b8939573b7629762b352753286917691b78197819681b28195719861976196b02190b460321092b682b5b893b352b052b291968165819861b8212190b2a992b682a696819861 box21909_5_gram5_run0_eq (box21909_5_gram5_run32_eq)

def box21909_5_gram5 : Tree 12 := .close 42 0x65b8659895b798a6b875b7949674b8939573b7629762b352753286917691b78197819681b28195719861976196b02190b460321092b682b5b893b352b052b291968165819861b8212190b2a992b682a696819861
private theorem box21909_5_gram5_checked : box21909_5_gram5.checkToFrom row21909Orientation.signs (fun _ => false) box21909_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box21909_5_gram5_run (by decide +kernel)

private def box21909_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_5_gram4_right.bind (run row21909Orientation.signs 32 0x943294b192b1b2913251b421432142902190b24091204297428792b684a6967486749762b052b291b09197819871976196b06190b2a976a892b691b4b09486749783b05284b176919871976196b0b460b2a992b684a68674b052b2a992b684a6b2656581))).map Grid.toRows)
private def box21909_5_gram6_run0 : Option (Grid 12) := box21909_5_gram6_run0Rows.map Grid.ofRows
private theorem box21909_5_gram6_run0_eq : (box21909_5_gram4_right.bind (run row21909Orientation.signs 32 0x943294b192b1b2913251b421432142902190b24091204297428792b684a6967486749762b052b291b09197819871976196b06190b2a976a892b691b4b09486749783b05284b176919871976196b0b460b2a992b684a68674b052b2a992b684a6b2656581)) = box21909_5_gram6_run0 := by decide +kernel

private def box21909_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21909_5_gram6_run0.bind (run row21909Orientation.signs 18 0x943294b192b1b2913251b421432142902190b24091204297428792b684a6967486749762))).map Grid.toRows)
private def box21909_5_gram6_run32 : Option (Grid 12) := box21909_5_gram6_run32Rows.map Grid.ofRows
private theorem box21909_5_gram6_run32_eq : (box21909_5_gram6_run0.bind (run row21909Orientation.signs 18 0x943294b192b1b2913251b421432142902190b24091204297428792b684a6967486749762)) = box21909_5_gram6_run32 := by decide +kernel

private theorem box21909_5_gram6_run : box21909_5_gram4_right.bind (run row21909Orientation.signs 50 0x943294b192b1b2913251b421432142902190b24091204297428792b684a6967486749762b052b291b09197819871976196b06190b2a976a892b691b4b09486749783b05284b176919871976196b0b460b2a992b684a68674b052b2a992b684a6b2656581) = box21909_5_gram6_run32 :=
  run_from_eq row21909Orientation.signs 32 18 0x943294b192b1b2913251b421432142902190b24091204297428792b684a6967486749762b052b291b09197819871976196b06190b2a976a892b691b4b09486749783b05284b176919871976196b0b460b2a992b684a68674b052b2a992b684a6b2656581 box21909_5_gram6_run0_eq (box21909_5_gram6_run32_eq)

def box21909_5_gram6 : Tree 12 := .close 50 0x943294b192b1b2913251b421432142902190b24091204297428792b684a6967486749762b052b291b09197819871976196b06190b2a976a892b691b4b09486749783b05284b176919871976196b0b460b2a992b684a68674b052b2a992b684a6b2656581
private theorem box21909_5_gram6_checked : box21909_5_gram6.checkToFrom row21909Orientation.signs (fun _ => false) box21909_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box21909_5_gram6_run (by decide +kernel)

def box21909_5_gram4 : Tree 12 := .split 2 0xa732a340 6 8 (53355930220198) box21909_5_gram5 box21909_5_gram6
private theorem box21909_5_gram4_checked : box21909_5_gram4.checkToFrom row21909Orientation.signs (fun _ => false) box21909_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box21909_5_gram4_run box21909_5_gram4_left_eq box21909_5_gram4_right_eq box21909_5_gram5_checked box21909_5_gram6_checked

def box21909_5_gram2 : Tree 12 := .split 20 0xba21b82176212130921032102153b261213032108253215321303210215321303210215321303210 0 10 (13434476706681) box21909_5_gram3 box21909_5_gram4
private theorem box21909_5_gram2_checked : box21909_5_gram2.checkToFrom row21909Orientation.signs (fun _ => false) box21909_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box21909_5_gram2_run box21909_5_gram2_left_eq box21909_5_gram2_right_eq box21909_5_gram3_checked box21909_5_gram4_checked

def box21909_5_gram0 : Tree 12 := .split 52 0xb7549783b391987153719761a05154315031619021303210738596b491b461b4b094a164b8939783215392838253b491b39143915021321091b461b4b394215386a2b491537182719831b03121303210738591b4a1949764b8532153b49173519640914021303210 7 11 (-71142236664342) box21909_5_gram1 box21909_5_gram2
private theorem box21909_5_gram0_checked : box21909_5_gram0.checkToFrom row21909Orientation.signs (fun _ => false) box21909_5_start = true :=
  Tree.checkToFrom_split_eq box21909_5_gram0_run box21909_5_gram0_left_eq box21909_5_gram0_right_eq box21909_5_gram1_checked box21909_5_gram2_checked

def box21909_5 : CoherenceTree 12 := .box box21909_5_gram0

theorem box21909_5_checked : box21909_5.withAngles row21909Pattern row21909Orientation.signs row21909Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21909Pattern) (s := row21909Orientation.signs) (cuts := row21909Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box21909_5_gram0)
    box21909_5_start_eq box21909_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
