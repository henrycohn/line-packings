module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27929 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27929_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27929Pattern row27929Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box27929_3_start : Option (Grid 12) := box27929_3_startRows.map Grid.ofRows
private theorem box27929_3_start_eq : (some (angleStart row27929Pattern row27929Cuts (205265626766245, 205635062673177))) = box27929_3_start := by decide +kernel

private def box27929_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_3_start.bind (run row27929Orientation.signs 12 0x321021303210a0412130321032b6a1847563b65370922130))).map Grid.toRows)
private def box27929_3_gram0_run0 : Option (Grid 12) := box27929_3_gram0_run0Rows.map Grid.ofRows
private theorem box27929_3_gram0_run0_eq : (box27929_3_start.bind (run row27929Orientation.signs 12 0x321021303210a0412130321032b6a1847563b65370922130)) = box27929_3_gram0_run0 := by decide +kernel

private theorem box27929_3_gram0_run : box27929_3_start.bind (run row27929Orientation.signs 12 0x321021303210a0412130321032b6a1847563b65370922130) = box27929_3_gram0_run0 :=
  box27929_3_gram0_run0_eq

private def box27929_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_3_gram0_run0 0 0 3 7 (111461335067535) false).map Grid.toRows)
private def box27929_3_gram0_left : Option (Grid 12) := box27929_3_gram0_leftRows.map Grid.ofRows
private theorem box27929_3_gram0_left_eq : splitChild? row27929Orientation.signs box27929_3_gram0_run0 0 0 3 7 (111461335067535) false = box27929_3_gram0_left := by decide +kernel

private def box27929_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_3_gram0_run0 0 0 3 7 (111461335067535) true).map Grid.toRows)
private def box27929_3_gram0_right : Option (Grid 12) := box27929_3_gram0_rightRows.map Grid.ofRows
private theorem box27929_3_gram0_right_eq : splitChild? row27929Orientation.signs box27929_3_gram0_run0 0 0 3 7 (111461335067535) true = box27929_3_gram0_right := by decide +kernel

private def box27929_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_3_gram0_left.bind (run row27929Orientation.signs 1 0x76b3))).map Grid.toRows)
private def box27929_3_gram1_run0 : Option (Grid 12) := box27929_3_gram1_run0Rows.map Grid.ofRows
private theorem box27929_3_gram1_run0_eq : (box27929_3_gram0_left.bind (run row27929Orientation.signs 1 0x76b3)) = box27929_3_gram1_run0 := by decide +kernel

private theorem box27929_3_gram1_run : box27929_3_gram0_left.bind (run row27929Orientation.signs 1 0x76b3) = box27929_3_gram1_run0 :=
  box27929_3_gram1_run0_eq

private def box27929_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_3_gram1_run0 0 0 0 7 (68056111677569) false).map Grid.toRows)
private def box27929_3_gram1_left : Option (Grid 12) := box27929_3_gram1_leftRows.map Grid.ofRows
private theorem box27929_3_gram1_left_eq : splitChild? row27929Orientation.signs box27929_3_gram1_run0 0 0 0 7 (68056111677569) false = box27929_3_gram1_left := by decide +kernel

private def box27929_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_3_gram1_run0 0 0 0 7 (68056111677569) true).map Grid.toRows)
private def box27929_3_gram1_right : Option (Grid 12) := box27929_3_gram1_rightRows.map Grid.ofRows
private theorem box27929_3_gram1_right_eq : splitChild? row27929Orientation.signs box27929_3_gram1_run0 0 0 0 7 (68056111677569) true = box27929_3_gram1_right := by decide +kernel

private def box27929_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_3_gram1_left.bind (run row27929Orientation.signs 28 0x75415470713054a885b7706476b375b350737632754171307320321064a954a885b794a6769475b32130321064a994a6213064a994703270))).map Grid.toRows)
private def box27929_3_gram2_run0 : Option (Grid 12) := box27929_3_gram2_run0Rows.map Grid.ofRows
private theorem box27929_3_gram2_run0_eq : (box27929_3_gram1_left.bind (run row27929Orientation.signs 28 0x75415470713054a885b7706476b375b350737632754171307320321064a954a885b794a6769475b32130321064a994a6213064a994703270)) = box27929_3_gram2_run0 := by decide +kernel

private theorem box27929_3_gram2_run : box27929_3_gram1_left.bind (run row27929Orientation.signs 28 0x75415470713054a885b7706476b375b350737632754171307320321064a954a885b794a6769475b32130321064a994a6213064a994703270) = box27929_3_gram2_run0 :=
  box27929_3_gram2_run0_eq

def box27929_3_gram2 : Tree 12 := .close 28 0x75415470713054a885b7706476b375b350737632754171307320321064a954a885b794a6769475b32130321064a994a6213064a994703270
private theorem box27929_3_gram2_checked : box27929_3_gram2.checkToFrom row27929Orientation.signs (fun _ => false) box27929_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box27929_3_gram2_run (by decide +kernel)

private def box27929_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_3_gram1_right.bind (run row27929Orientation.signs 3 0xb08760729470))).map Grid.toRows)
private def box27929_3_gram3_run0 : Option (Grid 12) := box27929_3_gram3_run0Rows.map Grid.ofRows
private theorem box27929_3_gram3_run0_eq : (box27929_3_gram1_right.bind (run row27929Orientation.signs 3 0xb08760729470)) = box27929_3_gram3_run0 := by decide +kernel

private theorem box27929_3_gram3_run : box27929_3_gram1_right.bind (run row27929Orientation.signs 3 0xb08760729470) = box27929_3_gram3_run0 :=
  box27929_3_gram3_run0_eq

private def box27929_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_3_gram3_run0 0 0 3 7 (66979655404004) false).map Grid.toRows)
private def box27929_3_gram3_left : Option (Grid 12) := box27929_3_gram3_leftRows.map Grid.ofRows
private theorem box27929_3_gram3_left_eq : splitChild? row27929Orientation.signs box27929_3_gram3_run0 0 0 3 7 (66979655404004) false = box27929_3_gram3_left := by decide +kernel

private def box27929_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_3_gram3_run0 0 0 3 7 (66979655404004) true).map Grid.toRows)
private def box27929_3_gram3_right : Option (Grid 12) := box27929_3_gram3_rightRows.map Grid.ofRows
private theorem box27929_3_gram3_right_eq : splitChild? row27929Orientation.signs box27929_3_gram3_run0 0 0 3 7 (66979655404004) true = box27929_3_gram3_right := by decide +kernel

private def box27929_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_3_gram3_left.bind (run row27929Orientation.signs 32 0x64314321213063104310321064a843b74297409721b694a6b4866175b16586a48694719461946174b6739173607364727642429064a8429794a68694719464724290947094a664724031429043b794a664724290b46064a864a994a0a062b132a29121909475917576b3b673867395736073607254a885b7329776b375b3b0737632768132707130))).map Grid.toRows)
private def box27929_3_gram4_run0 : Option (Grid 12) := box27929_3_gram4_run0Rows.map Grid.ofRows
private theorem box27929_3_gram4_run0_eq : (box27929_3_gram3_left.bind (run row27929Orientation.signs 32 0x64314321213063104310321064a843b74297409721b694a6b4866175b16586a48694719461946174b6739173607364727642429064a8429794a68694719464724290947094a664724031429043b794a664724290b46064a864a994a0a062b132a29121909475917576b3b673867395736073607254a885b7329776b375b3b0737632768132707130)) = box27929_3_gram4_run0 := by decide +kernel

private def box27929_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_3_gram4_run0.bind (run row27929Orientation.signs 32 0x64314321213063104310321064a843b74297409721b694a6b4866175b16586a48694719461946174b6739173607364727642429064a8429794a68694719464724290947094a66472))).map Grid.toRows)
private def box27929_3_gram4_run32 : Option (Grid 12) := box27929_3_gram4_run32Rows.map Grid.ofRows
private theorem box27929_3_gram4_run32_eq : (box27929_3_gram4_run0.bind (run row27929Orientation.signs 32 0x64314321213063104310321064a843b74297409721b694a6b4866175b16586a48694719461946174b6739173607364727642429064a8429794a68694719464724290947094a66472)) = box27929_3_gram4_run32 := by decide +kernel

private def box27929_3_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_3_gram4_run32.bind (run row27929Orientation.signs 4 0x6431432121306310))).map Grid.toRows)
private def box27929_3_gram4_run64 : Option (Grid 12) := box27929_3_gram4_run64Rows.map Grid.ofRows
private theorem box27929_3_gram4_run64_eq : (box27929_3_gram4_run32.bind (run row27929Orientation.signs 4 0x6431432121306310)) = box27929_3_gram4_run64 := by decide +kernel

private theorem box27929_3_gram4_run : box27929_3_gram3_left.bind (run row27929Orientation.signs 68 0x64314321213063104310321064a843b74297409721b694a6b4866175b16586a48694719461946174b6739173607364727642429064a8429794a68694719464724290947094a664724031429043b794a664724290b46064a864a994a0a062b132a29121909475917576b3b673867395736073607254a885b7329776b375b3b0737632768132707130) = box27929_3_gram4_run64 :=
  run_from_eq row27929Orientation.signs 32 36 0x64314321213063104310321064a843b74297409721b694a6b4866175b16586a48694719461946174b6739173607364727642429064a8429794a68694719464724290947094a664724031429043b794a664724290b46064a864a994a0a062b132a29121909475917576b3b673867395736073607254a885b7329776b375b3b0737632768132707130 box27929_3_gram4_run0_eq (run_from_eq row27929Orientation.signs 32 4 0x64314321213063104310321064a843b74297409721b694a6b4866175b16586a48694719461946174b6739173607364727642429064a8429794a68694719464724290947094a66472 box27929_3_gram4_run32_eq (box27929_3_gram4_run64_eq))

def box27929_3_gram4 : Tree 12 := .close 68 0x64314321213063104310321064a843b74297409721b694a6b4866175b16586a48694719461946174b6739173607364727642429064a8429794a68694719464724290947094a664724031429043b794a664724290b46064a864a994a0a062b132a29121909475917576b3b673867395736073607254a885b7329776b375b3b0737632768132707130
private theorem box27929_3_gram4_checked : box27929_3_gram4.checkToFrom row27929Orientation.signs (fun _ => false) box27929_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box27929_3_gram4_run (by decide +kernel)

private def box27929_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_3_gram3_right.bind (run row27929Orientation.signs 32 0xb087b0a570a5a07580a4ba74a0745074a75475b3807373927092a062a2815471a751b4514051754153219270a74071302130321060a954a885b7a5969576a175a084715475b352b3957385738273907380735073ba5370926072a0627632b1327681a28154715321827071302130321060a954a885b7ba65a08476b375b352b3857390738073b65370926072a062a281602121303297b38776b375b39783827361739073))).map Grid.toRows)
private def box27929_3_gram5_run0 : Option (Grid 12) := box27929_3_gram5_run0Rows.map Grid.ofRows
private theorem box27929_3_gram5_run0_eq : (box27929_3_gram3_right.bind (run row27929Orientation.signs 32 0xb087b0a570a5a07580a4ba74a0745074a75475b3807373927092a062a2815471a751b4514051754153219270a74071302130321060a954a885b7a5969576a175a084715475b352b3957385738273907380735073ba5370926072a0627632b1327681a28154715321827071302130321060a954a885b7ba65a08476b375b352b3857390738073b65370926072a062a281602121303297b38776b375b39783827361739073)) = box27929_3_gram5_run0 := by decide +kernel

private def box27929_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_3_gram5_run0.bind (run row27929Orientation.signs 32 0xb087b0a570a5a07580a4ba74a0745074a75475b3807373927092a062a2815471a751b4514051754153219270a74071302130321060a954a885b7a5969576a175a084715475b352b3957385738273907380735073ba5370926072a0627632b1327681a281))).map Grid.toRows)
private def box27929_3_gram5_run32 : Option (Grid 12) := box27929_3_gram5_run32Rows.map Grid.ofRows
private theorem box27929_3_gram5_run32_eq : (box27929_3_gram5_run0.bind (run row27929Orientation.signs 32 0xb087b0a570a5a07580a4ba74a0745074a75475b3807373927092a062a2815471a751b4514051754153219270a74071302130321060a954a885b7a5969576a175a084715475b352b3957385738273907380735073ba5370926072a0627632b1327681a281)) = box27929_3_gram5_run32 := by decide +kernel

private def box27929_3_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_3_gram5_run32.bind (run row27929Orientation.signs 18 0xb087b0a570a5a07580a4ba74a0745074a75475b3807373927092a062a2815471a751b451))).map Grid.toRows)
private def box27929_3_gram5_run64 : Option (Grid 12) := box27929_3_gram5_run64Rows.map Grid.ofRows
private theorem box27929_3_gram5_run64_eq : (box27929_3_gram5_run32.bind (run row27929Orientation.signs 18 0xb087b0a570a5a07580a4ba74a0745074a75475b3807373927092a062a2815471a751b451)) = box27929_3_gram5_run64 := by decide +kernel

private theorem box27929_3_gram5_run : box27929_3_gram3_right.bind (run row27929Orientation.signs 82 0xb087b0a570a5a07580a4ba74a0745074a75475b3807373927092a062a2815471a751b4514051754153219270a74071302130321060a954a885b7a5969576a175a084715475b352b3957385738273907380735073ba5370926072a0627632b1327681a28154715321827071302130321060a954a885b7ba65a08476b375b352b3857390738073b65370926072a062a281602121303297b38776b375b39783827361739073) = box27929_3_gram5_run64 :=
  run_from_eq row27929Orientation.signs 32 50 0xb087b0a570a5a07580a4ba74a0745074a75475b3807373927092a062a2815471a751b4514051754153219270a74071302130321060a954a885b7a5969576a175a084715475b352b3957385738273907380735073ba5370926072a0627632b1327681a28154715321827071302130321060a954a885b7ba65a08476b375b352b3857390738073b65370926072a062a281602121303297b38776b375b39783827361739073 box27929_3_gram5_run0_eq (run_from_eq row27929Orientation.signs 32 18 0xb087b0a570a5a07580a4ba74a0745074a75475b3807373927092a062a2815471a751b4514051754153219270a74071302130321060a954a885b7a5969576a175a084715475b352b3957385738273907380735073ba5370926072a0627632b1327681a281 box27929_3_gram5_run32_eq (box27929_3_gram5_run64_eq))

def box27929_3_gram5 : Tree 12 := .close 82 0xb087b0a570a5a07580a4ba74a0745074a75475b3807373927092a062a2815471a751b4514051754153219270a74071302130321060a954a885b7a5969576a175a084715475b352b3957385738273907380735073ba5370926072a0627632b1327681a28154715321827071302130321060a954a885b7ba65a08476b375b352b3857390738073b65370926072a062a281602121303297b38776b375b39783827361739073
private theorem box27929_3_gram5_checked : box27929_3_gram5.checkToFrom row27929Orientation.signs (fun _ => false) box27929_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box27929_3_gram5_run (by decide +kernel)

def box27929_3_gram3 : Tree 12 := .split 3 0xb08760729470 3 7 (66979655404004) box27929_3_gram4 box27929_3_gram5
private theorem box27929_3_gram3_checked : box27929_3_gram3.checkToFrom row27929Orientation.signs (fun _ => false) box27929_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box27929_3_gram3_run box27929_3_gram3_left_eq box27929_3_gram3_right_eq box27929_3_gram4_checked box27929_3_gram5_checked

def box27929_3_gram1 : Tree 12 := .split 1 0x76b3 0 7 (68056111677569) box27929_3_gram2 box27929_3_gram3
private theorem box27929_3_gram1_checked : box27929_3_gram1.checkToFrom row27929Orientation.signs (fun _ => false) box27929_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27929_3_gram1_run box27929_3_gram1_left_eq box27929_3_gram1_right_eq box27929_3_gram2_checked box27929_3_gram3_checked

private def box27929_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_3_gram0_right.bind (run row27929Orientation.signs 21 0x312032878293321032878293213032103287829321303287829332703210703221307320321021303270))).map Grid.toRows)
private def box27929_3_gram6_run0 : Option (Grid 12) := box27929_3_gram6_run0Rows.map Grid.ofRows
private theorem box27929_3_gram6_run0_eq : (box27929_3_gram0_right.bind (run row27929Orientation.signs 21 0x312032878293321032878293213032103287829321303287829332703210703221307320321021303270)) = box27929_3_gram6_run0 := by decide +kernel

private theorem box27929_3_gram6_run : box27929_3_gram0_right.bind (run row27929Orientation.signs 21 0x312032878293321032878293213032103287829321303287829332703210703221307320321021303270) = box27929_3_gram6_run0 :=
  box27929_3_gram6_run0_eq

def box27929_3_gram6 : Tree 12 := .close 21 0x312032878293321032878293213032103287829321303287829332703210703221307320321021303270
private theorem box27929_3_gram6_checked : box27929_3_gram6.checkToFrom row27929Orientation.signs (fun _ => false) box27929_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box27929_3_gram6_run (by decide +kernel)

def box27929_3_gram0 : Tree 12 := .split 12 0x321021303210a0412130321032b6a1847563b65370922130 3 7 (111461335067535) box27929_3_gram1 box27929_3_gram6
private theorem box27929_3_gram0_checked : box27929_3_gram0.checkToFrom row27929Orientation.signs (fun _ => false) box27929_3_start = true :=
  Tree.checkToFrom_split_eq box27929_3_gram0_run box27929_3_gram0_left_eq box27929_3_gram0_right_eq box27929_3_gram1_checked box27929_3_gram6_checked

def box27929_3 : CoherenceTree 12 := .box box27929_3_gram0

theorem box27929_3_checked : box27929_3.withAngles row27929Pattern row27929Orientation.signs row27929Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27929Pattern) (s := row27929Orientation.signs) (cuts := row27929Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27929_3_gram0)
    box27929_3_start_eq box27929_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
