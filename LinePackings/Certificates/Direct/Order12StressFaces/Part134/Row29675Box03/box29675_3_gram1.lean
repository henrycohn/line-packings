module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box03.Bounds

/-! # Gram checks for row 29675 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29675_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram0_left.bind (run row29675Orientation.signs 15 0xba40b45154834371b0515021731021b5b185718481306182b89180418721))).map Grid.toRows)
private def box29675_3_gram1_run0 : Option (Grid 12) := box29675_3_gram1_run0Rows.map Grid.ofRows
private theorem box29675_3_gram1_run0_eq : (box29675_3_gram0_left.bind (run row29675Orientation.signs 15 0xba40b45154834371b0515021731021b5b185718481306182b89180418721)) = box29675_3_gram1_run0 := by decide +kernel

private theorem box29675_3_gram1_run : box29675_3_gram0_left.bind (run row29675Orientation.signs 15 0xba40b45154834371b0515021731021b5b185718481306182b89180418721) = box29675_3_gram1_run0 :=
  box29675_3_gram1_run0_eq

private def box29675_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram1_run0 0 0 0 8 (84226834691250) false).map Grid.toRows)
private def box29675_3_gram1_left : Option (Grid 12) := box29675_3_gram1_leftRows.map Grid.ofRows
private theorem box29675_3_gram1_left_eq : splitChild? row29675Orientation.signs box29675_3_gram1_run0 0 0 0 8 (84226834691250) false = box29675_3_gram1_left := by decide +kernel

private def box29675_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram1_run0 0 0 0 8 (84226834691250) true).map Grid.toRows)
private def box29675_3_gram1_right : Option (Grid 12) := box29675_3_gram1_rightRows.map Grid.ofRows
private theorem box29675_3_gram1_right_eq : splitChild? row29675Orientation.signs box29675_3_gram1_run0 0 0 0 8 (84226834691250) true = box29675_3_gram1_right := by decide +kernel

private def box29675_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram1_left.bind (run row29675Orientation.signs 23 0xb172b762b781b281b871b271b761217081307620618721876087b7a6718461837082817280728371768087408720))).map Grid.toRows)
private def box29675_3_gram2_run0 : Option (Grid 12) := box29675_3_gram2_run0Rows.map Grid.ofRows
private theorem box29675_3_gram2_run0_eq : (box29675_3_gram1_left.bind (run row29675Orientation.signs 23 0xb172b762b781b281b871b271b761217081307620618721876087b7a6718461837082817280728371768087408720)) = box29675_3_gram2_run0 := by decide +kernel

private theorem box29675_3_gram2_run : box29675_3_gram1_left.bind (run row29675Orientation.signs 23 0xb172b762b781b281b871b271b761217081307620618721876087b7a6718461837082817280728371768087408720) = box29675_3_gram2_run0 :=
  box29675_3_gram2_run0_eq

def box29675_3_gram2 : Tree 12 := .close 23 0xb172b762b781b281b871b271b761217081307620618721876087b7a6718461837082817280728371768087408720
private theorem box29675_3_gram2_checked : box29675_3_gram2.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box29675_3_gram2_run (by decide +kernel)

private def box29675_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram1_right.bind (run row29675Orientation.signs 6 0xb7a0ba40b4855481b0818130))).map Grid.toRows)
private def box29675_3_gram3_run0 : Option (Grid 12) := box29675_3_gram3_run0Rows.map Grid.ofRows
private theorem box29675_3_gram3_run0_eq : (box29675_3_gram1_right.bind (run row29675Orientation.signs 6 0xb7a0ba40b4855481b0818130)) = box29675_3_gram3_run0 := by decide +kernel

private theorem box29675_3_gram3_run : box29675_3_gram1_right.bind (run row29675Orientation.signs 6 0xb7a0ba40b4855481b0818130) = box29675_3_gram3_run0 :=
  box29675_3_gram3_run0_eq

private def box29675_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram3_run0 0 0 0 8 (109241689073395) false).map Grid.toRows)
private def box29675_3_gram3_left : Option (Grid 12) := box29675_3_gram3_leftRows.map Grid.ofRows
private theorem box29675_3_gram3_left_eq : splitChild? row29675Orientation.signs box29675_3_gram3_run0 0 0 0 8 (109241689073395) false = box29675_3_gram3_left := by decide +kernel

private def box29675_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_3_gram3_run0 0 0 0 8 (109241689073395) true).map Grid.toRows)
private def box29675_3_gram3_right : Option (Grid 12) := box29675_3_gram3_rightRows.map Grid.ofRows
private theorem box29675_3_gram3_right_eq : splitChild? row29675Orientation.signs box29675_3_gram3_run0 0 0 0 8 (109241689073395) true = box29675_3_gram3_right := by decide +kernel

private def box29675_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram3_left.bind (run row29675Orientation.signs 21 0xb472b45242b1b271b2614251b470b7406187b7a661832183b7815481b851b45176803280874081308310))).map Grid.toRows)
private def box29675_3_gram4_run0 : Option (Grid 12) := box29675_3_gram4_run0Rows.map Grid.ofRows
private theorem box29675_3_gram4_run0_eq : (box29675_3_gram3_left.bind (run row29675Orientation.signs 21 0xb472b45242b1b271b2614251b470b7406187b7a661832183b7815481b851b45176803280874081308310)) = box29675_3_gram4_run0 := by decide +kernel

private theorem box29675_3_gram4_run : box29675_3_gram3_left.bind (run row29675Orientation.signs 21 0xb472b45242b1b271b2614251b470b7406187b7a661832183b7815481b851b45176803280874081308310) = box29675_3_gram4_run0 :=
  box29675_3_gram4_run0_eq

def box29675_3_gram4 : Tree 12 := .close 21 0xb472b45242b1b271b2614251b470b7406187b7a661832183b7815481b851b45176803280874081308310
private theorem box29675_3_gram4_checked : box29675_3_gram4.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box29675_3_gram4_run (by decide +kernel)

private def box29675_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_3_gram3_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_3_gram5_run0 : Option (Grid 12) := box29675_3_gram5_run0Rows.map Grid.ofRows
private theorem box29675_3_gram5_run0_eq : (box29675_3_gram3_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_3_gram5_run0 := by decide +kernel

private theorem box29675_3_gram5_run : box29675_3_gram3_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_3_gram5_run0 :=
  box29675_3_gram5_run0_eq

def box29675_3_gram5 : Tree 12 := .close 1 0x8210
private theorem box29675_3_gram5_checked : box29675_3_gram5.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box29675_3_gram5_run (by decide +kernel)

def box29675_3_gram3 : Tree 12 := .split 6 0xb7a0ba40b4855481b0818130 0 8 (109241689073395) box29675_3_gram4 box29675_3_gram5
private theorem box29675_3_gram3_checked : box29675_3_gram3.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box29675_3_gram3_run box29675_3_gram3_left_eq box29675_3_gram3_right_eq box29675_3_gram4_checked box29675_3_gram5_checked

def box29675_3_gram1 : Tree 12 := .split 15 0xba40b45154834371b0515021731021b5b185718481306182b89180418721 0 8 (84226834691250) box29675_3_gram2 box29675_3_gram3
theorem box29675_3_gram1_checked : box29675_3_gram1.checkToFrom row29675Orientation.signs (fun _ => false) box29675_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box29675_3_gram1_run box29675_3_gram1_left_eq box29675_3_gram1_right_eq box29675_3_gram2_checked box29675_3_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
