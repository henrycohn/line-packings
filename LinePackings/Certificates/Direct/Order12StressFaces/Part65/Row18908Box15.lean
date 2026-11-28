module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18908Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18908Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18908 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18908_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18908Pattern row18908Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box18908_15_start : Option (Grid 12) := box18908_15_startRows.map Grid.ofRows
private theorem box18908_15_start_eq : (some (angleStart row18908Pattern row18908Cuts (209329421742506, 209698857649439))) = box18908_15_start := by decide +kernel

private def box18908_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_15_start.bind (run row18908Orientation.signs 32 0x75a4215354712130321075a48174215354712130321075a4215387a154712130321075a4215354712130321075a4215321303210b4a872a5b1a5215375a15471a2512130321075a471a4a174215374a1a471547142512130321075a471a4a174215374a1a47121303210b1a7a1742153))).map Grid.toRows)
private def box18908_15_gram0_run0 : Option (Grid 12) := box18908_15_gram0_run0Rows.map Grid.ofRows
private theorem box18908_15_gram0_run0_eq : (box18908_15_start.bind (run row18908Orientation.signs 32 0x75a4215354712130321075a48174215354712130321075a4215387a154712130321075a4215354712130321075a4215321303210b4a872a5b1a5215375a15471a2512130321075a471a4a174215374a1a471547142512130321075a471a4a174215374a1a47121303210b1a7a1742153)) = box18908_15_gram0_run0 := by decide +kernel

private def box18908_15_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_15_gram0_run0.bind (run row18908Orientation.signs 24 0x75a4215354712130321075a48174215354712130321075a4215387a154712130321075a4215354712130321075a42153))).map Grid.toRows)
private def box18908_15_gram0_run32 : Option (Grid 12) := box18908_15_gram0_run32Rows.map Grid.ofRows
private theorem box18908_15_gram0_run32_eq : (box18908_15_gram0_run0.bind (run row18908Orientation.signs 24 0x75a4215354712130321075a48174215354712130321075a4215387a154712130321075a4215354712130321075a42153)) = box18908_15_gram0_run32 := by decide +kernel

private theorem box18908_15_gram0_run : box18908_15_start.bind (run row18908Orientation.signs 56 0x75a4215354712130321075a48174215354712130321075a4215387a154712130321075a4215354712130321075a4215321303210b4a872a5b1a5215375a15471a2512130321075a471a4a174215374a1a471547142512130321075a471a4a174215374a1a47121303210b1a7a1742153) = box18908_15_gram0_run32 :=
  run_from_eq row18908Orientation.signs 32 24 0x75a4215354712130321075a48174215354712130321075a4215387a154712130321075a4215354712130321075a4215321303210b4a872a5b1a5215375a15471a2512130321075a471a4a174215374a1a471547142512130321075a471a4a174215374a1a47121303210b1a7a1742153 box18908_15_gram0_run0_eq (box18908_15_gram0_run32_eq)

private def box18908_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_15_gram0_run32 0 0 2 7 (30196742668444) false).map Grid.toRows)
private def box18908_15_gram0_left : Option (Grid 12) := box18908_15_gram0_leftRows.map Grid.ofRows
private theorem box18908_15_gram0_left_eq : splitChild? row18908Orientation.signs box18908_15_gram0_run32 0 0 2 7 (30196742668444) false = box18908_15_gram0_left := by decide +kernel

private def box18908_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_15_gram0_run32 0 0 2 7 (30196742668444) true).map Grid.toRows)
private def box18908_15_gram0_right : Option (Grid 12) := box18908_15_gram0_rightRows.map Grid.ofRows
private theorem box18908_15_gram0_right_eq : splitChild? row18908Orientation.signs box18908_15_gram0_run32 0 0 2 7 (30196742668444) true = box18908_15_gram0_right := by decide +kernel

private def box18908_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_15_gram0_left.bind (run row18908Orientation.signs 20 0xa4212130321042b721b7a27472b3b472b17272a1b27142712130321021b7b17472b372a1b271a271))).map Grid.toRows)
private def box18908_15_gram1_run0 : Option (Grid 12) := box18908_15_gram1_run0Rows.map Grid.ofRows
private theorem box18908_15_gram1_run0_eq : (box18908_15_gram0_left.bind (run row18908Orientation.signs 20 0xa4212130321042b721b7a27472b3b472b17272a1b27142712130321021b7b17472b372a1b271a271)) = box18908_15_gram1_run0 := by decide +kernel

private theorem box18908_15_gram1_run : box18908_15_gram0_left.bind (run row18908Orientation.signs 20 0xa4212130321042b721b7a27472b3b472b17272a1b27142712130321021b7b17472b372a1b271a271) = box18908_15_gram1_run0 :=
  box18908_15_gram1_run0_eq

def box18908_15_gram1 : Tree 12 := .close 20 0xa4212130321042b721b7a27472b3b472b17272a1b27142712130321021b7b17472b372a1b271a271
private theorem box18908_15_gram1_checked : box18908_15_gram1.checkToFrom row18908Orientation.signs (fun _ => false) box18908_15_gram0_left = true :=
  Tree.checkToFrom_close_eq box18908_15_gram1_run (by decide +kernel)

private def box18908_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_15_gram0_right.bind (run row18908Orientation.signs 23 0x72baa2b872b3b2738253b732a25172512130321082ba217575a472b3b273827387a15471a271a251725121303210))).map Grid.toRows)
private def box18908_15_gram2_run0 : Option (Grid 12) := box18908_15_gram2_run0Rows.map Grid.ofRows
private theorem box18908_15_gram2_run0_eq : (box18908_15_gram0_right.bind (run row18908Orientation.signs 23 0x72baa2b872b3b2738253b732a25172512130321082ba217575a472b3b273827387a15471a271a251725121303210)) = box18908_15_gram2_run0 := by decide +kernel

private theorem box18908_15_gram2_run : box18908_15_gram0_right.bind (run row18908Orientation.signs 23 0x72baa2b872b3b2738253b732a25172512130321082ba217575a472b3b273827387a15471a271a251725121303210) = box18908_15_gram2_run0 :=
  box18908_15_gram2_run0_eq

def box18908_15_gram2 : Tree 12 := .close 23 0x72baa2b872b3b2738253b732a25172512130321082ba217575a472b3b273827387a15471a271a251725121303210
private theorem box18908_15_gram2_checked : box18908_15_gram2.checkToFrom row18908Orientation.signs (fun _ => false) box18908_15_gram0_right = true :=
  Tree.checkToFrom_close_eq box18908_15_gram2_run (by decide +kernel)

def box18908_15_gram0 : Tree 12 := .split 56 0x75a4215354712130321075a48174215354712130321075a4215387a154712130321075a4215354712130321075a4215321303210b4a872a5b1a5215375a15471a2512130321075a471a4a174215374a1a471547142512130321075a471a4a174215374a1a47121303210b1a7a1742153 2 7 (30196742668444) box18908_15_gram1 box18908_15_gram2
private theorem box18908_15_gram0_checked : box18908_15_gram0.checkToFrom row18908Orientation.signs (fun _ => false) box18908_15_start = true :=
  Tree.checkToFrom_split_eq box18908_15_gram0_run box18908_15_gram0_left_eq box18908_15_gram0_right_eq box18908_15_gram1_checked box18908_15_gram2_checked

def box18908_15 : CoherenceTree 12 := .box box18908_15_gram0

theorem box18908_15_checked : box18908_15.withAngles row18908Pattern row18908Orientation.signs row18908Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18908Pattern) (s := row18908Orientation.signs) (cuts := row18908Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box18908_15_gram0)
    box18908_15_start_eq box18908_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
