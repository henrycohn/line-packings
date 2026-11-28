module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23926 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23926_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23926Pattern row23926Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box23926_3_start : Option (Grid 12) := box23926_3_startRows.map Grid.ofRows
private theorem box23926_3_start_eq : (some (angleStart row23926Pattern row23926Cuts (205635062673177, 206004498580110))) = box23926_3_start := by decide +kernel

private def box23926_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_3_start.bind (run row23926Orientation.signs 12 0x502121303210213032102130321042b6b765b06240612160))).map Grid.toRows)
private def box23926_3_gram0_run0 : Option (Grid 12) := box23926_3_gram0_run0Rows.map Grid.ofRows
private theorem box23926_3_gram0_run0_eq : (box23926_3_start.bind (run row23926Orientation.signs 12 0x502121303210213032102130321042b6b765b06240612160)) = box23926_3_gram0_run0 := by decide +kernel

private theorem box23926_3_gram0_run : box23926_3_start.bind (run row23926Orientation.signs 12 0x502121303210213032102130321042b6b765b06240612160) = box23926_3_gram0_run0 :=
  box23926_3_gram0_run0_eq

private def box23926_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_3_gram0_run0 0 0 0 5 (165683652967840) false).map Grid.toRows)
private def box23926_3_gram0_left : Option (Grid 12) := box23926_3_gram0_leftRows.map Grid.ofRows
private theorem box23926_3_gram0_left_eq : splitChild? row23926Orientation.signs box23926_3_gram0_run0 0 0 0 5 (165683652967840) false = box23926_3_gram0_left := by decide +kernel

private def box23926_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_3_gram0_run0 0 0 0 5 (165683652967840) true).map Grid.toRows)
private def box23926_3_gram0_right : Option (Grid 12) := box23926_3_gram0_rightRows.map Grid.ofRows
private theorem box23926_3_gram0_right_eq : splitChild? row23926Orientation.signs box23926_3_gram0_run0 0 0 0 5 (165683652967840) true = box23926_3_gram0_right := by decide +kernel

private def box23926_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_3_gram0_left.bind (run row23926Orientation.signs 32 0x987597a49863975385b26352753286b182b18631853182315321946021602130742053206310321074a994a7738597a497537053b1526152605275327432426140614321502164b042b09460216021306120531032107385b05260524051502154602150213053103210))).map Grid.toRows)
private def box23926_3_gram1_run0 : Option (Grid 12) := box23926_3_gram1_run0Rows.map Grid.ofRows
private theorem box23926_3_gram1_run0_eq : (box23926_3_gram0_left.bind (run row23926Orientation.signs 32 0x987597a49863975385b26352753286b182b18631853182315321946021602130742053206310321074a994a7738597a497537053b1526152605275327432426140614321502164b042b09460216021306120531032107385b05260524051502154602150213053103210)) = box23926_3_gram1_run0 := by decide +kernel

private def box23926_3_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_3_gram1_run0.bind (run row23926Orientation.signs 21 0x987597a49863975385b26352753286b182b18631853182315321946021602130742053206310321074a9))).map Grid.toRows)
private def box23926_3_gram1_run32 : Option (Grid 12) := box23926_3_gram1_run32Rows.map Grid.ofRows
private theorem box23926_3_gram1_run32_eq : (box23926_3_gram1_run0.bind (run row23926Orientation.signs 21 0x987597a49863975385b26352753286b182b18631853182315321946021602130742053206310321074a9)) = box23926_3_gram1_run32 := by decide +kernel

private theorem box23926_3_gram1_run : box23926_3_gram0_left.bind (run row23926Orientation.signs 53 0x987597a49863975385b26352753286b182b18631853182315321946021602130742053206310321074a994a7738597a497537053b1526152605275327432426140614321502164b042b09460216021306120531032107385b05260524051502154602150213053103210) = box23926_3_gram1_run32 :=
  run_from_eq row23926Orientation.signs 32 21 0x987597a49863975385b26352753286b182b18631853182315321946021602130742053206310321074a994a7738597a497537053b1526152605275327432426140614321502164b042b09460216021306120531032107385b05260524051502154602150213053103210 box23926_3_gram1_run0_eq (box23926_3_gram1_run32_eq)

def box23926_3_gram1 : Tree 12 := .close 53 0x987597a49863975385b26352753286b182b18631853182315321946021602130742053206310321074a994a7738597a497537053b1526152605275327432426140614321502164b042b09460216021306120531032107385b05260524051502154602150213053103210
private theorem box23926_3_gram1_checked : box23926_3_gram1.checkToFrom row23926Orientation.signs (fun _ => false) box23926_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box23926_3_gram1_run (by decide +kernel)

private def box23926_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_3_gram0_right.bind (run row23926Orientation.signs 6 0x703242b021607385b0526052))).map Grid.toRows)
private def box23926_3_gram2_run0 : Option (Grid 12) := box23926_3_gram2_run0Rows.map Grid.ofRows
private theorem box23926_3_gram2_run0_eq : (box23926_3_gram0_right.bind (run row23926Orientation.signs 6 0x703242b021607385b0526052)) = box23926_3_gram2_run0 := by decide +kernel

private theorem box23926_3_gram2_run : box23926_3_gram0_right.bind (run row23926Orientation.signs 6 0x703242b021607385b0526052) = box23926_3_gram2_run0 :=
  box23926_3_gram2_run0_eq

private def box23926_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_3_gram2_run0 0 0 0 5 (185844075773975) false).map Grid.toRows)
private def box23926_3_gram2_left : Option (Grid 12) := box23926_3_gram2_leftRows.map Grid.ofRows
private theorem box23926_3_gram2_left_eq : splitChild? row23926Orientation.signs box23926_3_gram2_run0 0 0 0 5 (185844075773975) false = box23926_3_gram2_left := by decide +kernel

private def box23926_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_3_gram2_run0 0 0 0 5 (185844075773975) true).map Grid.toRows)
private def box23926_3_gram2_right : Option (Grid 12) := box23926_3_gram2_rightRows.map Grid.ofRows
private theorem box23926_3_gram2_right_eq : splitChild? row23926Orientation.signs box23926_3_gram2_run0 0 0 0 5 (185844075773975) true = box23926_3_gram2_right := by decide +kernel

private def box23926_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_3_gram2_left.bind (run row23926Orientation.signs 32 0x70627642704242b0764074a994a797a4975376b27532406194b064b094607420321074a961b5738597a49753b152b7327532406194b064b042b0b960b160216061507420321073857053b052605221505310))).map Grid.toRows)
private def box23926_3_gram3_run0 : Option (Grid 12) := box23926_3_gram3_run0Rows.map Grid.ofRows
private theorem box23926_3_gram3_run0_eq : (box23926_3_gram2_left.bind (run row23926Orientation.signs 32 0x70627642704242b0764074a994a797a4975376b27532406194b064b094607420321074a961b5738597a49753b152b7327532406194b064b042b0b960b160216061507420321073857053b052605221505310)) = box23926_3_gram3_run0 := by decide +kernel

private def box23926_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_3_gram3_run0.bind (run row23926Orientation.signs 9 0x70627642704242b0764074a994a797a49753))).map Grid.toRows)
private def box23926_3_gram3_run32 : Option (Grid 12) := box23926_3_gram3_run32Rows.map Grid.ofRows
private theorem box23926_3_gram3_run32_eq : (box23926_3_gram3_run0.bind (run row23926Orientation.signs 9 0x70627642704242b0764074a994a797a49753)) = box23926_3_gram3_run32 := by decide +kernel

private theorem box23926_3_gram3_run : box23926_3_gram2_left.bind (run row23926Orientation.signs 41 0x70627642704242b0764074a994a797a4975376b27532406194b064b094607420321074a961b5738597a49753b152b7327532406194b064b042b0b960b160216061507420321073857053b052605221505310) = box23926_3_gram3_run32 :=
  run_from_eq row23926Orientation.signs 32 9 0x70627642704242b0764074a994a797a4975376b27532406194b064b094607420321074a961b5738597a49753b152b7327532406194b064b042b0b960b160216061507420321073857053b052605221505310 box23926_3_gram3_run0_eq (box23926_3_gram3_run32_eq)

def box23926_3_gram3 : Tree 12 := .close 41 0x70627642704242b0764074a994a797a4975376b27532406194b064b094607420321074a961b5738597a49753b152b7327532406194b064b042b0b960b160216061507420321073857053b052605221505310
private theorem box23926_3_gram3_checked : box23926_3_gram3.checkToFrom row23926Orientation.signs (fun _ => false) box23926_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box23926_3_gram3_run (by decide +kernel)

private def box23926_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_3_gram2_right.bind (run row23926Orientation.signs 32 0x94a797a4975374a973b894a79576b795739597a47642946074a994a797a4742074a970b497a476b2406194b064b042b0742061b570b4b352b152b732406164b042b07420b310321061b521b59753b1527032406164b042b0b960b1602160321061b57385b152b052605221505310))).map Grid.toRows)
private def box23926_3_gram4_run0 : Option (Grid 12) := box23926_3_gram4_run0Rows.map Grid.ofRows
private theorem box23926_3_gram4_run0_eq : (box23926_3_gram2_right.bind (run row23926Orientation.signs 32 0x94a797a4975374a973b894a79576b795739597a47642946074a994a797a4742074a970b497a476b2406194b064b042b0742061b570b4b352b152b732406164b042b07420b310321061b521b59753b1527032406164b042b0b960b1602160321061b57385b152b052605221505310)) = box23926_3_gram4_run0 := by decide +kernel

private def box23926_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_3_gram4_run0.bind (run row23926Orientation.signs 23 0x94a797a4975374a973b894a79576b795739597a47642946074a994a797a4742074a970b497a476b2406194b064b0))).map Grid.toRows)
private def box23926_3_gram4_run32 : Option (Grid 12) := box23926_3_gram4_run32Rows.map Grid.ofRows
private theorem box23926_3_gram4_run32_eq : (box23926_3_gram4_run0.bind (run row23926Orientation.signs 23 0x94a797a4975374a973b894a79576b795739597a47642946074a994a797a4742074a970b497a476b2406194b064b0)) = box23926_3_gram4_run32 := by decide +kernel

private theorem box23926_3_gram4_run : box23926_3_gram2_right.bind (run row23926Orientation.signs 55 0x94a797a4975374a973b894a79576b795739597a47642946074a994a797a4742074a970b497a476b2406194b064b042b0742061b570b4b352b152b732406164b042b07420b310321061b521b59753b1527032406164b042b0b960b1602160321061b57385b152b052605221505310) = box23926_3_gram4_run32 :=
  run_from_eq row23926Orientation.signs 32 23 0x94a797a4975374a973b894a79576b795739597a47642946074a994a797a4742074a970b497a476b2406194b064b042b0742061b570b4b352b152b732406164b042b07420b310321061b521b59753b1527032406164b042b0b960b1602160321061b57385b152b052605221505310 box23926_3_gram4_run0_eq (box23926_3_gram4_run32_eq)

def box23926_3_gram4 : Tree 12 := .close 55 0x94a797a4975374a973b894a79576b795739597a47642946074a994a797a4742074a970b497a476b2406194b064b042b0742061b570b4b352b152b732406164b042b07420b310321061b521b59753b1527032406164b042b0b960b1602160321061b57385b152b052605221505310
private theorem box23926_3_gram4_checked : box23926_3_gram4.checkToFrom row23926Orientation.signs (fun _ => false) box23926_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box23926_3_gram4_run (by decide +kernel)

def box23926_3_gram2 : Tree 12 := .split 6 0x703242b021607385b0526052 0 5 (185844075773975) box23926_3_gram3 box23926_3_gram4
private theorem box23926_3_gram2_checked : box23926_3_gram2.checkToFrom row23926Orientation.signs (fun _ => false) box23926_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box23926_3_gram2_run box23926_3_gram2_left_eq box23926_3_gram2_right_eq box23926_3_gram3_checked box23926_3_gram4_checked

def box23926_3_gram0 : Tree 12 := .split 12 0x502121303210213032102130321042b6b765b06240612160 0 5 (165683652967840) box23926_3_gram1 box23926_3_gram2
private theorem box23926_3_gram0_checked : box23926_3_gram0.checkToFrom row23926Orientation.signs (fun _ => false) box23926_3_start = true :=
  Tree.checkToFrom_split_eq box23926_3_gram0_run box23926_3_gram0_left_eq box23926_3_gram0_right_eq box23926_3_gram1_checked box23926_3_gram2_checked

def box23926_3 : CoherenceTree 12 := .box box23926_3_gram0

theorem box23926_3_checked : box23926_3.withAngles row23926Pattern row23926Orientation.signs row23926Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23926Pattern) (s := row23926Orientation.signs) (cuts := row23926Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box23926_3_gram0)
    box23926_3_start_eq box23926_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
