module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22773Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22773Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22773 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22773_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22773Pattern row22773Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box22773_3_start : Option (Grid 12) := box22773_3_startRows.map Grid.ofRows
private theorem box22773_3_start_eq : (some (angleStart row22773Pattern row22773Cuts (205265626766245, 205635062673177))) = box22773_3_start := by decide +kernel

private def box22773_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_3_start.bind (run row22773Orientation.signs 16 0x843021538051502121303210ba85b1752153b781857153716490439021303210))).map Grid.toRows)
private def box22773_3_gram0_run0 : Option (Grid 12) := box22773_3_gram0_run0Rows.map Grid.ofRows
private theorem box22773_3_gram0_run0_eq : (box22773_3_start.bind (run row22773Orientation.signs 16 0x843021538051502121303210ba85b1752153b781857153716490439021303210)) = box22773_3_gram0_run0 := by decide +kernel

private theorem box22773_3_gram0_run : box22773_3_start.bind (run row22773Orientation.signs 16 0x843021538051502121303210ba85b1752153b781857153716490439021303210) = box22773_3_gram0_run0 :=
  box22773_3_gram0_run0_eq

private def box22773_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_3_gram0_run0 0 0 4 8 (-110597893155513) false).map Grid.toRows)
private def box22773_3_gram0_left : Option (Grid 12) := box22773_3_gram0_leftRows.map Grid.ofRows
private theorem box22773_3_gram0_left_eq : splitChild? row22773Orientation.signs box22773_3_gram0_run0 0 0 4 8 (-110597893155513) false = box22773_3_gram0_left := by decide +kernel

private def box22773_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_3_gram0_run0 0 0 4 8 (-110597893155513) true).map Grid.toRows)
private def box22773_3_gram0_right : Option (Grid 12) := box22773_3_gram0_rightRows.map Grid.ofRows
private theorem box22773_3_gram0_right_eq : splitChild? row22773Orientation.signs box22773_3_gram0_run0 0 0 4 8 (-110597893155513) true = box22773_3_gram0_right := by decide +kernel

private def box22773_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_3_gram0_left.bind (run row22773Orientation.signs 32 0xb152b142b27121303210b4a842b721b571b4b26484b121303210b4a84287b296b974976492a3215384b1827121303210b4a876b4215384b121303210b4a8b481))).map Grid.toRows)
private def box22773_3_gram1_run0 : Option (Grid 12) := box22773_3_gram1_run0Rows.map Grid.ofRows
private theorem box22773_3_gram1_run0_eq : (box22773_3_gram0_left.bind (run row22773Orientation.signs 32 0xb152b142b27121303210b4a842b721b571b4b26484b121303210b4a84287b296b974976492a3215384b1827121303210b4a876b4215384b121303210b4a8b481)) = box22773_3_gram1_run0 := by decide +kernel

private theorem box22773_3_gram1_run : box22773_3_gram0_left.bind (run row22773Orientation.signs 32 0xb152b142b27121303210b4a842b721b571b4b26484b121303210b4a84287b296b974976492a3215384b1827121303210b4a876b4215384b121303210b4a8b481) = box22773_3_gram1_run0 :=
  box22773_3_gram1_run0_eq

def box22773_3_gram1 : Tree 12 := .close 32 0xb152b142b27121303210b4a842b721b571b4b26484b121303210b4a84287b296b974976492a3215384b1827121303210b4a876b4215384b121303210b4a8b481
private theorem box22773_3_gram1_checked : box22773_3_gram1.checkToFrom row22773Orientation.signs (fun _ => false) box22773_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box22773_3_gram1_run (by decide +kernel)

private def box22773_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_3_gram0_right.bind (run row22773Orientation.signs 21 0xa05192a343a2a132b2515021213032102153213032102153213032102153213032105487215321303210))).map Grid.toRows)
private def box22773_3_gram2_run0 : Option (Grid 12) := box22773_3_gram2_run0Rows.map Grid.ofRows
private theorem box22773_3_gram2_run0_eq : (box22773_3_gram0_right.bind (run row22773Orientation.signs 21 0xa05192a343a2a132b2515021213032102153213032102153213032102153213032105487215321303210)) = box22773_3_gram2_run0 := by decide +kernel

private theorem box22773_3_gram2_run : box22773_3_gram0_right.bind (run row22773Orientation.signs 21 0xa05192a343a2a132b2515021213032102153213032102153213032102153213032105487215321303210) = box22773_3_gram2_run0 :=
  box22773_3_gram2_run0_eq

private def box22773_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_3_gram2_run0 0 0 3 4 (113411515413265) false).map Grid.toRows)
private def box22773_3_gram2_left : Option (Grid 12) := box22773_3_gram2_leftRows.map Grid.ofRows
private theorem box22773_3_gram2_left_eq : splitChild? row22773Orientation.signs box22773_3_gram2_run0 0 0 3 4 (113411515413265) false = box22773_3_gram2_left := by decide +kernel

private def box22773_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_3_gram2_run0 0 0 3 4 (113411515413265) true).map Grid.toRows)
private def box22773_3_gram2_right : Option (Grid 12) := box22773_3_gram2_rightRows.map Grid.ofRows
private theorem box22773_3_gram2_right_eq : splitChild? row22773Orientation.signs box22773_3_gram2_run0 0 0 3 4 (113411515413265) true = box22773_3_gram2_right := by decide +kernel

private def box22773_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_3_gram2_left.bind (run row22773Orientation.signs 7 0xb052b296b941b4a5b47591435431))).map Grid.toRows)
private def box22773_3_gram3_run0 : Option (Grid 12) := box22773_3_gram3_run0Rows.map Grid.ofRows
private theorem box22773_3_gram3_run0_eq : (box22773_3_gram2_left.bind (run row22773Orientation.signs 7 0xb052b296b941b4a5b47591435431)) = box22773_3_gram3_run0 := by decide +kernel

private theorem box22773_3_gram3_run : box22773_3_gram2_left.bind (run row22773Orientation.signs 7 0xb052b296b941b4a5b47591435431) = box22773_3_gram3_run0 :=
  box22773_3_gram3_run0_eq

private def box22773_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_3_gram3_run0 0 0 3 4 (78580728326716) false).map Grid.toRows)
private def box22773_3_gram3_left : Option (Grid 12) := box22773_3_gram3_leftRows.map Grid.ofRows
private theorem box22773_3_gram3_left_eq : splitChild? row22773Orientation.signs box22773_3_gram3_run0 0 0 3 4 (78580728326716) false = box22773_3_gram3_left := by decide +kernel

private def box22773_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_3_gram3_run0 0 0 3 4 (78580728326716) true).map Grid.toRows)
private def box22773_3_gram3_right : Option (Grid 12) := box22773_3_gram3_rightRows.map Grid.ofRows
private theorem box22773_3_gram3_right_eq : splitChild? row22773Orientation.signs box22773_3_gram3_run0 0 0 3 4 (78580728326716) true = box22773_3_gram3_right := by decide +kernel

private def box22773_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_3_gram3_left.bind (run row22773Orientation.signs 10 0x42b6b29642b5b9a5b4a5b47554a3954395415431))).map Grid.toRows)
private def box22773_3_gram4_run0 : Option (Grid 12) := box22773_3_gram4_run0Rows.map Grid.ofRows
private theorem box22773_3_gram4_run0_eq : (box22773_3_gram3_left.bind (run row22773Orientation.signs 10 0x42b6b29642b5b9a5b4a5b47554a3954395415431)) = box22773_3_gram4_run0 := by decide +kernel

private theorem box22773_3_gram4_run : box22773_3_gram3_left.bind (run row22773Orientation.signs 10 0x42b6b29642b5b9a5b4a5b47554a3954395415431) = box22773_3_gram4_run0 :=
  box22773_3_gram4_run0_eq

def box22773_3_gram4 : Tree 12 := .close 10 0x42b6b29642b5b9a5b4a5b47554a3954395415431
private theorem box22773_3_gram4_checked : box22773_3_gram4.checkToFrom row22773Orientation.signs (fun _ => false) box22773_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box22773_3_gram4_run (by decide +kernel)

private def box22773_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_3_gram3_right.bind (run row22773Orientation.signs 16 0xa640a0b6a096a6b5b083605250b165b0a640b340a0b8a6b580b4b06464904031))).map Grid.toRows)
private def box22773_3_gram5_run0 : Option (Grid 12) := box22773_3_gram5_run0Rows.map Grid.ofRows
private theorem box22773_3_gram5_run0_eq : (box22773_3_gram3_right.bind (run row22773Orientation.signs 16 0xa640a0b6a096a6b5b083605250b165b0a640b340a0b8a6b580b4b06464904031)) = box22773_3_gram5_run0 := by decide +kernel

private theorem box22773_3_gram5_run : box22773_3_gram3_right.bind (run row22773Orientation.signs 16 0xa640a0b6a096a6b5b083605250b165b0a640b340a0b8a6b580b4b06464904031) = box22773_3_gram5_run0 :=
  box22773_3_gram5_run0_eq

def box22773_3_gram5 : Tree 12 := .close 16 0xa640a0b6a096a6b5b083605250b165b0a640b340a0b8a6b580b4b06464904031
private theorem box22773_3_gram5_checked : box22773_3_gram5.checkToFrom row22773Orientation.signs (fun _ => false) box22773_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box22773_3_gram5_run (by decide +kernel)

def box22773_3_gram3 : Tree 12 := .split 7 0xb052b296b941b4a5b47591435431 3 4 (78580728326716) box22773_3_gram4 box22773_3_gram5
private theorem box22773_3_gram3_checked : box22773_3_gram3.checkToFrom row22773Orientation.signs (fun _ => false) box22773_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box22773_3_gram3_run box22773_3_gram3_left_eq box22773_3_gram3_right_eq box22773_3_gram4_checked box22773_3_gram5_checked

private def box22773_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_3_gram2_right.bind (run row22773Orientation.signs 32 0xa42042b6b2a642a6b296a6b5b974976465a3b462974276b1b25142a0a640924063a9a3b892a6b1a5a042a132b34142a0b460a940a120a3b8a0646193b08363a261a2b341b460a096a6b5b08365a2b3416490a6409140a6b5b4626152a042403164906540b4a8847554a342a3914343a242314031))).map Grid.toRows)
private def box22773_3_gram6_run0 : Option (Grid 12) := box22773_3_gram6_run0Rows.map Grid.ofRows
private theorem box22773_3_gram6_run0_eq : (box22773_3_gram2_right.bind (run row22773Orientation.signs 32 0xa42042b6b2a642a6b296a6b5b974976465a3b462974276b1b25142a0a640924063a9a3b892a6b1a5a042a132b34142a0b460a940a120a3b8a0646193b08363a261a2b341b460a096a6b5b08365a2b3416490a6409140a6b5b4626152a042403164906540b4a8847554a342a3914343a242314031)) = box22773_3_gram6_run0 := by decide +kernel

private def box22773_3_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_3_gram6_run0.bind (run row22773Orientation.signs 26 0xa42042b6b2a642a6b296a6b5b974976465a3b462974276b1b25142a0a640924063a9a3b892a6b1a5a042a132b34142a0b460a940))).map Grid.toRows)
private def box22773_3_gram6_run32 : Option (Grid 12) := box22773_3_gram6_run32Rows.map Grid.ofRows
private theorem box22773_3_gram6_run32_eq : (box22773_3_gram6_run0.bind (run row22773Orientation.signs 26 0xa42042b6b2a642a6b296a6b5b974976465a3b462974276b1b25142a0a640924063a9a3b892a6b1a5a042a132b34142a0b460a940)) = box22773_3_gram6_run32 := by decide +kernel

private theorem box22773_3_gram6_run : box22773_3_gram2_right.bind (run row22773Orientation.signs 58 0xa42042b6b2a642a6b296a6b5b974976465a3b462974276b1b25142a0a640924063a9a3b892a6b1a5a042a132b34142a0b460a940a120a3b8a0646193b08363a261a2b341b460a096a6b5b08365a2b3416490a6409140a6b5b4626152a042403164906540b4a8847554a342a3914343a242314031) = box22773_3_gram6_run32 :=
  run_from_eq row22773Orientation.signs 32 26 0xa42042b6b2a642a6b296a6b5b974976465a3b462974276b1b25142a0a640924063a9a3b892a6b1a5a042a132b34142a0b460a940a120a3b8a0646193b08363a261a2b341b460a096a6b5b08365a2b3416490a6409140a6b5b4626152a042403164906540b4a8847554a342a3914343a242314031 box22773_3_gram6_run0_eq (box22773_3_gram6_run32_eq)

def box22773_3_gram6 : Tree 12 := .close 58 0xa42042b6b2a642a6b296a6b5b974976465a3b462974276b1b25142a0a640924063a9a3b892a6b1a5a042a132b34142a0b460a940a120a3b8a0646193b08363a261a2b341b460a096a6b5b08365a2b3416490a6409140a6b5b4626152a042403164906540b4a8847554a342a3914343a242314031
private theorem box22773_3_gram6_checked : box22773_3_gram6.checkToFrom row22773Orientation.signs (fun _ => false) box22773_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box22773_3_gram6_run (by decide +kernel)

def box22773_3_gram2 : Tree 12 := .split 21 0xa05192a343a2a132b2515021213032102153213032102153213032102153213032105487215321303210 3 4 (113411515413265) box22773_3_gram3 box22773_3_gram6
private theorem box22773_3_gram2_checked : box22773_3_gram2.checkToFrom row22773Orientation.signs (fun _ => false) box22773_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box22773_3_gram2_run box22773_3_gram2_left_eq box22773_3_gram2_right_eq box22773_3_gram3_checked box22773_3_gram6_checked

def box22773_3_gram0 : Tree 12 := .split 16 0x843021538051502121303210ba85b1752153b781857153716490439021303210 4 8 (-110597893155513) box22773_3_gram1 box22773_3_gram2
private theorem box22773_3_gram0_checked : box22773_3_gram0.checkToFrom row22773Orientation.signs (fun _ => false) box22773_3_start = true :=
  Tree.checkToFrom_split_eq box22773_3_gram0_run box22773_3_gram0_left_eq box22773_3_gram0_right_eq box22773_3_gram1_checked box22773_3_gram2_checked

def box22773_3 : CoherenceTree 12 := .box box22773_3_gram0

theorem box22773_3_checked : box22773_3.withAngles row22773Pattern row22773Orientation.signs row22773Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22773Pattern) (s := row22773Orientation.signs) (cuts := row22773Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box22773_3_gram0)
    box22773_3_start_eq box22773_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
