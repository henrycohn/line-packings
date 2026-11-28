module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23926 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23926_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23926Pattern row23926Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box23926_2_start : Option (Grid 12) := box23926_2_startRows.map Grid.ofRows
private theorem box23926_2_start_eq : (some (angleStart row23926Pattern row23926Cuts (205265626766245, 205635062673177))) = box23926_2_start := by decide +kernel

private def box23926_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_2_start.bind (run row23926Orientation.signs 14 0x502121303210213032102130321042b67385b0624061216021303210))).map Grid.toRows)
private def box23926_2_gram0_run0 : Option (Grid 12) := box23926_2_gram0_run0Rows.map Grid.ofRows
private theorem box23926_2_gram0_run0_eq : (box23926_2_start.bind (run row23926Orientation.signs 14 0x502121303210213032102130321042b67385b0624061216021303210)) = box23926_2_gram0_run0 := by decide +kernel

private theorem box23926_2_gram0_run : box23926_2_start.bind (run row23926Orientation.signs 14 0x502121303210213032102130321042b67385b0624061216021303210) = box23926_2_gram0_run0 :=
  box23926_2_gram0_run0_eq

private def box23926_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_2_gram0_run0 0 0 0 5 (165149978562896) false).map Grid.toRows)
private def box23926_2_gram0_left : Option (Grid 12) := box23926_2_gram0_leftRows.map Grid.ofRows
private theorem box23926_2_gram0_left_eq : splitChild? row23926Orientation.signs box23926_2_gram0_run0 0 0 0 5 (165149978562896) false = box23926_2_gram0_left := by decide +kernel

private def box23926_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_2_gram0_run0 0 0 0 5 (165149978562896) true).map Grid.toRows)
private def box23926_2_gram0_right : Option (Grid 12) := box23926_2_gram0_rightRows.map Grid.ofRows
private theorem box23926_2_gram0_right_eq : splitChild? row23926Orientation.signs box23926_2_gram0_run0 0 0 0 5 (165149978562896) true = box23926_2_gram0_right := by decide +kernel

private def box23926_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_2_gram0_left.bind (run row23926Orientation.signs 29 0x742074a994a797a4975370537532743242614061432142b09460216021306120531032107385b052605275324051502154602150213053103210))).map Grid.toRows)
private def box23926_2_gram1_run0 : Option (Grid 12) := box23926_2_gram1_run0Rows.map Grid.ofRows
private theorem box23926_2_gram1_run0_eq : (box23926_2_gram0_left.bind (run row23926Orientation.signs 29 0x742074a994a797a4975370537532743242614061432142b09460216021306120531032107385b052605275324051502154602150213053103210)) = box23926_2_gram1_run0 := by decide +kernel

private theorem box23926_2_gram1_run : box23926_2_gram0_left.bind (run row23926Orientation.signs 29 0x742074a994a797a4975370537532743242614061432142b09460216021306120531032107385b052605275324051502154602150213053103210) = box23926_2_gram1_run0 :=
  box23926_2_gram1_run0_eq

def box23926_2_gram1 : Tree 12 := .close 29 0x742074a994a797a4975370537532743242614061432142b09460216021306120531032107385b052605275324051502154602150213053103210
private theorem box23926_2_gram1_checked : box23926_2_gram1.checkToFrom row23926Orientation.signs (fun _ => false) box23926_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box23926_2_gram1_run (by decide +kernel)

private def box23926_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_2_gram0_right.bind (run row23926Orientation.signs 5 0x703242b02160b0526052))).map Grid.toRows)
private def box23926_2_gram2_run0 : Option (Grid 12) := box23926_2_gram2_run0Rows.map Grid.ofRows
private theorem box23926_2_gram2_run0_eq : (box23926_2_gram0_right.bind (run row23926Orientation.signs 5 0x703242b02160b0526052)) = box23926_2_gram2_run0 := by decide +kernel

private theorem box23926_2_gram2_run : box23926_2_gram0_right.bind (run row23926Orientation.signs 5 0x703242b02160b0526052) = box23926_2_gram2_run0 :=
  box23926_2_gram2_run0_eq

private def box23926_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_2_gram2_run0 0 0 0 5 (185392520618036) false).map Grid.toRows)
private def box23926_2_gram2_left : Option (Grid 12) := box23926_2_gram2_leftRows.map Grid.ofRows
private theorem box23926_2_gram2_left_eq : splitChild? row23926Orientation.signs box23926_2_gram2_run0 0 0 0 5 (185392520618036) false = box23926_2_gram2_left := by decide +kernel

private def box23926_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_2_gram2_run0 0 0 0 5 (185392520618036) true).map Grid.toRows)
private def box23926_2_gram2_right : Option (Grid 12) := box23926_2_gram2_rightRows.map Grid.ofRows
private theorem box23926_2_gram2_right_eq : splitChild? row23926Orientation.signs box23926_2_gram2_run0 0 0 0 5 (185392520618036) true = box23926_2_gram2_right := by decide +kernel

private def box23926_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_2_gram2_left.bind (run row23926Orientation.signs 22 0x94a797a497539460742074a9738597a497537532406194b064b042b0b9607420321073857053b05260525310))).map Grid.toRows)
private def box23926_2_gram3_run0 : Option (Grid 12) := box23926_2_gram3_run0Rows.map Grid.ofRows
private theorem box23926_2_gram3_run0_eq : (box23926_2_gram2_left.bind (run row23926Orientation.signs 22 0x94a797a497539460742074a9738597a497537532406194b064b042b0b9607420321073857053b05260525310)) = box23926_2_gram3_run0 := by decide +kernel

private theorem box23926_2_gram3_run : box23926_2_gram2_left.bind (run row23926Orientation.signs 22 0x94a797a497539460742074a9738597a497537532406194b064b042b0b9607420321073857053b05260525310) = box23926_2_gram3_run0 :=
  box23926_2_gram3_run0_eq

def box23926_2_gram3 : Tree 12 := .close 22 0x94a797a497539460742074a9738597a497537532406194b064b042b0b9607420321073857053b05260525310
private theorem box23926_2_gram3_checked : box23926_2_gram3.checkToFrom row23926Orientation.signs (fun _ => false) box23926_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box23926_2_gram3_run (by decide +kernel)

private def box23926_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_2_gram2_right.bind (run row23926Orientation.signs 32 0x74a994a797a497537342435194b0742074a994a797a4706476b254b2b732406194b064b042b07420b310321074a961b521b597a49753743270324061435194b064b043b042b0b960b1602160321061b5738554b2b152b0526052215054205310))).map Grid.toRows)
private def box23926_2_gram4_run0 : Option (Grid 12) := box23926_2_gram4_run0Rows.map Grid.ofRows
private theorem box23926_2_gram4_run0_eq : (box23926_2_gram2_right.bind (run row23926Orientation.signs 32 0x74a994a797a497537342435194b0742074a994a797a4706476b254b2b732406194b064b042b07420b310321074a961b521b597a49753743270324061435194b064b043b042b0b960b1602160321061b5738554b2b152b0526052215054205310)) = box23926_2_gram4_run0 := by decide +kernel

private def box23926_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_2_gram4_run0.bind (run row23926Orientation.signs 16 0x74a994a797a497537342435194b0742074a994a797a4706476b254b2b7324061))).map Grid.toRows)
private def box23926_2_gram4_run32 : Option (Grid 12) := box23926_2_gram4_run32Rows.map Grid.ofRows
private theorem box23926_2_gram4_run32_eq : (box23926_2_gram4_run0.bind (run row23926Orientation.signs 16 0x74a994a797a497537342435194b0742074a994a797a4706476b254b2b7324061)) = box23926_2_gram4_run32 := by decide +kernel

private theorem box23926_2_gram4_run : box23926_2_gram2_right.bind (run row23926Orientation.signs 48 0x74a994a797a497537342435194b0742074a994a797a4706476b254b2b732406194b064b042b07420b310321074a961b521b597a49753743270324061435194b064b043b042b0b960b1602160321061b5738554b2b152b0526052215054205310) = box23926_2_gram4_run32 :=
  run_from_eq row23926Orientation.signs 32 16 0x74a994a797a497537342435194b0742074a994a797a4706476b254b2b732406194b064b042b07420b310321074a961b521b597a49753743270324061435194b064b043b042b0b960b1602160321061b5738554b2b152b0526052215054205310 box23926_2_gram4_run0_eq (box23926_2_gram4_run32_eq)

def box23926_2_gram4 : Tree 12 := .close 48 0x74a994a797a497537342435194b0742074a994a797a4706476b254b2b732406194b064b042b07420b310321074a961b521b597a49753743270324061435194b064b043b042b0b960b1602160321061b5738554b2b152b0526052215054205310
private theorem box23926_2_gram4_checked : box23926_2_gram4.checkToFrom row23926Orientation.signs (fun _ => false) box23926_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box23926_2_gram4_run (by decide +kernel)

def box23926_2_gram2 : Tree 12 := .split 5 0x703242b02160b0526052 0 5 (185392520618036) box23926_2_gram3 box23926_2_gram4
private theorem box23926_2_gram2_checked : box23926_2_gram2.checkToFrom row23926Orientation.signs (fun _ => false) box23926_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box23926_2_gram2_run box23926_2_gram2_left_eq box23926_2_gram2_right_eq box23926_2_gram3_checked box23926_2_gram4_checked

def box23926_2_gram0 : Tree 12 := .split 14 0x502121303210213032102130321042b67385b0624061216021303210 0 5 (165149978562896) box23926_2_gram1 box23926_2_gram2
private theorem box23926_2_gram0_checked : box23926_2_gram0.checkToFrom row23926Orientation.signs (fun _ => false) box23926_2_start = true :=
  Tree.checkToFrom_split_eq box23926_2_gram0_run box23926_2_gram0_left_eq box23926_2_gram0_right_eq box23926_2_gram1_checked box23926_2_gram2_checked

def box23926_2 : CoherenceTree 12 := .box box23926_2_gram0

theorem box23926_2_checked : box23926_2.withAngles row23926Pattern row23926Orientation.signs row23926Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23926Pattern) (s := row23926Orientation.signs) (cuts := row23926Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box23926_2_gram0)
    box23926_2_start_eq box23926_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
