module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

/-! # Gram checks for row 36647 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_14_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram212_left.bind (run row36647Orientation.signs 5 0x21a66154619491549564))).map Grid.toRows)
private def box36647_14_gram213_run0 : Option (Grid 11) := box36647_14_gram213_run0Rows.map Grid.ofRows
private theorem box36647_14_gram213_run0_eq : (box36647_14_gram212_left.bind (run row36647Orientation.signs 5 0x21a66154619491549564)) = box36647_14_gram213_run0 := by decide +kernel

private theorem box36647_14_gram213_run : box36647_14_gram212_left.bind (run row36647Orientation.signs 5 0x21a66154619491549564) = box36647_14_gram213_run0 :=
  box36647_14_gram213_run0_eq

private def box36647_14_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram213_run0 0 0 4 5 (65054350993799) false).map Grid.toRows)
private def box36647_14_gram213_left : Option (Grid 11) := box36647_14_gram213_leftRows.map Grid.ofRows
private theorem box36647_14_gram213_left_eq : splitChild? row36647Orientation.signs box36647_14_gram213_run0 0 0 4 5 (65054350993799) false = box36647_14_gram213_left := by decide +kernel

private def box36647_14_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram213_run0 0 0 4 5 (65054350993799) true).map Grid.toRows)
private def box36647_14_gram213_right : Option (Grid 11) := box36647_14_gram213_rightRows.map Grid.ofRows
private theorem box36647_14_gram213_right_eq : splitChild? row36647Orientation.signs box36647_14_gram213_run0 0 0 4 5 (65054350993799) true = box36647_14_gram213_right := by decide +kernel

private def box36647_14_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram213_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_14_gram214_run0 : Option (Grid 11) := box36647_14_gram214_run0Rows.map Grid.ofRows
private theorem box36647_14_gram214_run0_eq : (box36647_14_gram213_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_14_gram214_run0 := by decide +kernel

private theorem box36647_14_gram214_run : box36647_14_gram213_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_14_gram214_run0 :=
  box36647_14_gram214_run0_eq

private def box36647_14_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram214_run0 0 0 4 6 (-188337404563329) false).map Grid.toRows)
private def box36647_14_gram214_left : Option (Grid 11) := box36647_14_gram214_leftRows.map Grid.ofRows
private theorem box36647_14_gram214_left_eq : splitChild? row36647Orientation.signs box36647_14_gram214_run0 0 0 4 6 (-188337404563329) false = box36647_14_gram214_left := by decide +kernel

private def box36647_14_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram214_run0 0 0 4 6 (-188337404563329) true).map Grid.toRows)
private def box36647_14_gram214_right : Option (Grid 11) := box36647_14_gram214_rightRows.map Grid.ofRows
private theorem box36647_14_gram214_right_eq : splitChild? row36647Orientation.signs box36647_14_gram214_run0 0 0 4 6 (-188337404563329) true = box36647_14_gram214_right := by decide +kernel

private def box36647_14_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram214_left.bind (run row36647Orientation.signs 1 0x8694))).map Grid.toRows)
private def box36647_14_gram215_run0 : Option (Grid 11) := box36647_14_gram215_run0Rows.map Grid.ofRows
private theorem box36647_14_gram215_run0_eq : (box36647_14_gram214_left.bind (run row36647Orientation.signs 1 0x8694)) = box36647_14_gram215_run0 := by decide +kernel

private theorem box36647_14_gram215_run : box36647_14_gram214_left.bind (run row36647Orientation.signs 1 0x8694) = box36647_14_gram215_run0 :=
  box36647_14_gram215_run0_eq

private def box36647_14_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram215_run0 0 0 5 6 (65054350993799) false).map Grid.toRows)
private def box36647_14_gram215_left : Option (Grid 11) := box36647_14_gram215_leftRows.map Grid.ofRows
private theorem box36647_14_gram215_left_eq : splitChild? row36647Orientation.signs box36647_14_gram215_run0 0 0 5 6 (65054350993799) false = box36647_14_gram215_left := by decide +kernel

private def box36647_14_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram215_run0 0 0 5 6 (65054350993799) true).map Grid.toRows)
private def box36647_14_gram215_right : Option (Grid 11) := box36647_14_gram215_rightRows.map Grid.ofRows
private theorem box36647_14_gram215_right_eq : splitChild? row36647Orientation.signs box36647_14_gram215_run0 0 0 5 6 (65054350993799) true = box36647_14_gram215_right := by decide +kernel

private def box36647_14_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram215_left.bind (run row36647Orientation.signs 8 0x9864904186a4a9649254405150217495a465a2654265216595646154))).map Grid.toRows)
private def box36647_14_gram216_run0 : Option (Grid 11) := box36647_14_gram216_run0Rows.map Grid.ofRows
private theorem box36647_14_gram216_run0_eq : (box36647_14_gram215_left.bind (run row36647Orientation.signs 8 0x9864904186a4a9649254405150217495a465a2654265216595646154)) = box36647_14_gram216_run0 := by decide +kernel

private def box36647_14_gram216_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram216_run0.bind (run row36647Orientation.signs 6 0x9864904186a4a96492544051))).map Grid.toRows)
private def box36647_14_gram216_run8 : Option (Grid 11) := box36647_14_gram216_run8Rows.map Grid.ofRows
private theorem box36647_14_gram216_run8_eq : (box36647_14_gram216_run0.bind (run row36647Orientation.signs 6 0x9864904186a4a96492544051)) = box36647_14_gram216_run8 := by decide +kernel

private theorem box36647_14_gram216_run : box36647_14_gram215_left.bind (run row36647Orientation.signs 14 0x9864904186a4a9649254405150217495a465a2654265216595646154) = box36647_14_gram216_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x9864904186a4a9649254405150217495a465a2654265216595646154 box36647_14_gram216_run0_eq (box36647_14_gram216_run8_eq)

private def box36647_14_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram216_run8 0 0 4 5 (58890198315322) false).map Grid.toRows)
private def box36647_14_gram216_left : Option (Grid 11) := box36647_14_gram216_leftRows.map Grid.ofRows
private theorem box36647_14_gram216_left_eq : splitChild? row36647Orientation.signs box36647_14_gram216_run8 0 0 4 5 (58890198315322) false = box36647_14_gram216_left := by decide +kernel

private def box36647_14_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram216_run8 0 0 4 5 (58890198315322) true).map Grid.toRows)
private def box36647_14_gram216_right : Option (Grid 11) := box36647_14_gram216_rightRows.map Grid.ofRows
private theorem box36647_14_gram216_right_eq : splitChild? row36647Orientation.signs box36647_14_gram216_run8 0 0 4 5 (58890198315322) true = box36647_14_gram216_right := by decide +kernel

private def box36647_14_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram216_left.bind (run row36647Orientation.signs 8 0x721071547083749280929072874290a1702182a998647254715470837492874282a980a986a4a9649254725491547492a06290a160515021a4654265a1652165956492547254915461547492a0626052))).map Grid.toRows)
private def box36647_14_gram217_run0 : Option (Grid 11) := box36647_14_gram217_run0Rows.map Grid.ofRows
private theorem box36647_14_gram217_run0_eq : (box36647_14_gram216_left.bind (run row36647Orientation.signs 8 0x721071547083749280929072874290a1702182a998647254715470837492874282a980a986a4a9649254725491547492a06290a160515021a4654265a1652165956492547254915461547492a0626052)) = box36647_14_gram217_run0 := by decide +kernel

private def box36647_14_gram217_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram217_run0.bind (run row36647Orientation.signs 8 0x721071547083749280929072874290a1702182a998647254715470837492874282a980a986a4a9649254725491547492a06290a160515021a4654265a1652165))).map Grid.toRows)
private def box36647_14_gram217_run8 : Option (Grid 11) := box36647_14_gram217_run8Rows.map Grid.ofRows
private theorem box36647_14_gram217_run8_eq : (box36647_14_gram217_run0.bind (run row36647Orientation.signs 8 0x721071547083749280929072874290a1702182a998647254715470837492874282a980a986a4a9649254725491547492a06290a160515021a4654265a1652165)) = box36647_14_gram217_run8 := by decide +kernel

private def box36647_14_gram217_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram217_run8.bind (run row36647Orientation.signs 8 0x721071547083749280929072874290a1702182a998647254715470837492874282a980a986a4a9649254725491547492))).map Grid.toRows)
private def box36647_14_gram217_run16 : Option (Grid 11) := box36647_14_gram217_run16Rows.map Grid.ofRows
private theorem box36647_14_gram217_run16_eq : (box36647_14_gram217_run8.bind (run row36647Orientation.signs 8 0x721071547083749280929072874290a1702182a998647254715470837492874282a980a986a4a9649254725491547492)) = box36647_14_gram217_run16 := by decide +kernel

private def box36647_14_gram217_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram217_run16.bind (run row36647Orientation.signs 8 0x721071547083749280929072874290a1702182a9986472547154708374928742))).map Grid.toRows)
private def box36647_14_gram217_run24 : Option (Grid 11) := box36647_14_gram217_run24Rows.map Grid.ofRows
private theorem box36647_14_gram217_run24_eq : (box36647_14_gram217_run16.bind (run row36647Orientation.signs 8 0x721071547083749280929072874290a1702182a9986472547154708374928742)) = box36647_14_gram217_run24 := by decide +kernel

private def box36647_14_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram217_run24.bind (run row36647Orientation.signs 8 0x721071547083749280929072874290a1))).map Grid.toRows)
private def box36647_14_gram217_run32 : Option (Grid 11) := box36647_14_gram217_run32Rows.map Grid.ofRows
private theorem box36647_14_gram217_run32_eq : (box36647_14_gram217_run24.bind (run row36647Orientation.signs 8 0x721071547083749280929072874290a1)) = box36647_14_gram217_run32 := by decide +kernel

private theorem box36647_14_gram217_run : box36647_14_gram216_left.bind (run row36647Orientation.signs 40 0x721071547083749280929072874290a1702182a998647254715470837492874282a980a986a4a9649254725491547492a06290a160515021a4654265a1652165956492547254915461547492a0626052) = box36647_14_gram217_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x721071547083749280929072874290a1702182a998647254715470837492874282a980a986a4a9649254725491547492a06290a160515021a4654265a1652165956492547254915461547492a0626052 box36647_14_gram217_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x721071547083749280929072874290a1702182a998647254715470837492874282a980a986a4a9649254725491547492a06290a160515021a4654265a1652165 box36647_14_gram217_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x721071547083749280929072874290a1702182a998647254715470837492874282a980a986a4a9649254725491547492 box36647_14_gram217_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x721071547083749280929072874290a1702182a9986472547154708374928742 box36647_14_gram217_run24_eq (box36647_14_gram217_run32_eq))))

def box36647_14_gram217 : Tree 11 := .close 40 0x721071547083749280929072874290a1702182a998647254715470837492874282a980a986a4a9649254725491547492a06290a160515021a4654265a1652165956492547254915461547492a0626052
private theorem box36647_14_gram217_checked : box36647_14_gram217.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram216_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram217_run (by decide +kernel)

private def box36647_14_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram216_right.bind (run row36647Orientation.signs 8 0x72107154708374928092907287429864725470837492874290a182a980a986a4a9649254725491547492a0626052504290a140515021a4654265a1652165956492547254915461547492a062605250424251))).map Grid.toRows)
private def box36647_14_gram218_run0 : Option (Grid 11) := box36647_14_gram218_run0Rows.map Grid.ofRows
private theorem box36647_14_gram218_run0_eq : (box36647_14_gram216_right.bind (run row36647Orientation.signs 8 0x72107154708374928092907287429864725470837492874290a182a980a986a4a9649254725491547492a0626052504290a140515021a4654265a1652165956492547254915461547492a062605250424251)) = box36647_14_gram218_run0 := by decide +kernel

private def box36647_14_gram218_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram218_run0.bind (run row36647Orientation.signs 8 0x72107154708374928092907287429864725470837492874290a182a980a986a4a9649254725491547492a0626052504290a140515021a4654265a165216595649254))).map Grid.toRows)
private def box36647_14_gram218_run8 : Option (Grid 11) := box36647_14_gram218_run8Rows.map Grid.ofRows
private theorem box36647_14_gram218_run8_eq : (box36647_14_gram218_run0.bind (run row36647Orientation.signs 8 0x72107154708374928092907287429864725470837492874290a182a980a986a4a9649254725491547492a0626052504290a140515021a4654265a165216595649254)) = box36647_14_gram218_run8 := by decide +kernel

private def box36647_14_gram218_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram218_run8.bind (run row36647Orientation.signs 8 0x72107154708374928092907287429864725470837492874290a182a980a986a4a9649254725491547492a0626052504290a1))).map Grid.toRows)
private def box36647_14_gram218_run16 : Option (Grid 11) := box36647_14_gram218_run16Rows.map Grid.ofRows
private theorem box36647_14_gram218_run16_eq : (box36647_14_gram218_run8.bind (run row36647Orientation.signs 8 0x72107154708374928092907287429864725470837492874290a182a980a986a4a9649254725491547492a0626052504290a1)) = box36647_14_gram218_run16 := by decide +kernel

private def box36647_14_gram218_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram218_run16.bind (run row36647Orientation.signs 8 0x72107154708374928092907287429864725470837492874290a182a980a986a4a964))).map Grid.toRows)
private def box36647_14_gram218_run24 : Option (Grid 11) := box36647_14_gram218_run24Rows.map Grid.ofRows
private theorem box36647_14_gram218_run24_eq : (box36647_14_gram218_run16.bind (run row36647Orientation.signs 8 0x72107154708374928092907287429864725470837492874290a182a980a986a4a964)) = box36647_14_gram218_run24 := by decide +kernel

private def box36647_14_gram218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram218_run24.bind (run row36647Orientation.signs 8 0x721071547083749280929072874298647254))).map Grid.toRows)
private def box36647_14_gram218_run32 : Option (Grid 11) := box36647_14_gram218_run32Rows.map Grid.ofRows
private theorem box36647_14_gram218_run32_eq : (box36647_14_gram218_run24.bind (run row36647Orientation.signs 8 0x721071547083749280929072874298647254)) = box36647_14_gram218_run32 := by decide +kernel

private def box36647_14_gram218_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram218_run32.bind (run row36647Orientation.signs 1 0x7210))).map Grid.toRows)
private def box36647_14_gram218_run40 : Option (Grid 11) := box36647_14_gram218_run40Rows.map Grid.ofRows
private theorem box36647_14_gram218_run40_eq : (box36647_14_gram218_run32.bind (run row36647Orientation.signs 1 0x7210)) = box36647_14_gram218_run40 := by decide +kernel

private theorem box36647_14_gram218_run : box36647_14_gram216_right.bind (run row36647Orientation.signs 41 0x72107154708374928092907287429864725470837492874290a182a980a986a4a9649254725491547492a0626052504290a140515021a4654265a1652165956492547254915461547492a062605250424251) = box36647_14_gram218_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x72107154708374928092907287429864725470837492874290a182a980a986a4a9649254725491547492a0626052504290a140515021a4654265a1652165956492547254915461547492a062605250424251 box36647_14_gram218_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x72107154708374928092907287429864725470837492874290a182a980a986a4a9649254725491547492a0626052504290a140515021a4654265a165216595649254 box36647_14_gram218_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x72107154708374928092907287429864725470837492874290a182a980a986a4a9649254725491547492a0626052504290a1 box36647_14_gram218_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x72107154708374928092907287429864725470837492874290a182a980a986a4a964 box36647_14_gram218_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x721071547083749280929072874298647254 box36647_14_gram218_run32_eq (box36647_14_gram218_run40_eq)))))

def box36647_14_gram218 : Tree 11 := .close 41 0x72107154708374928092907287429864725470837492874290a182a980a986a4a9649254725491547492a0626052504290a140515021a4654265a1652165956492547254915461547492a062605250424251
private theorem box36647_14_gram218_checked : box36647_14_gram218.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram216_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram218_run (by decide +kernel)

def box36647_14_gram216 : Tree 11 := .split 14 0x9864904186a4a9649254405150217495a465a2654265216595646154 4 5 (58890198315322) box36647_14_gram217 box36647_14_gram218
private theorem box36647_14_gram216_checked : box36647_14_gram216.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram215_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram216_run box36647_14_gram216_left_eq box36647_14_gram216_right_eq box36647_14_gram217_checked box36647_14_gram218_checked

private def box36647_14_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram215_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_14_gram219_run0 : Option (Grid 11) := box36647_14_gram219_run0Rows.map Grid.ofRows
private theorem box36647_14_gram219_run0_eq : (box36647_14_gram215_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_14_gram219_run0 := by decide +kernel

private theorem box36647_14_gram219_run : box36647_14_gram215_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_14_gram219_run0 :=
  box36647_14_gram219_run0_eq

private def box36647_14_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram219_run0 0 0 4 5 (58890198315322) false).map Grid.toRows)
private def box36647_14_gram219_left : Option (Grid 11) := box36647_14_gram219_leftRows.map Grid.ofRows
private theorem box36647_14_gram219_left_eq : splitChild? row36647Orientation.signs box36647_14_gram219_run0 0 0 4 5 (58890198315322) false = box36647_14_gram219_left := by decide +kernel

private def box36647_14_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram219_run0 0 0 4 5 (58890198315322) true).map Grid.toRows)
private def box36647_14_gram219_right : Option (Grid 11) := box36647_14_gram219_rightRows.map Grid.ofRows
private theorem box36647_14_gram219_right_eq : splitChild? row36647Orientation.signs box36647_14_gram219_run0 0 0 4 5 (58890198315322) true = box36647_14_gram219_right := by decide +kernel

private def box36647_14_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram219_left.bind (run row36647Orientation.signs 8 0xa062605260a150a1a0988073907287427021712072547154708382737492874282a980a998647254749290a1904186a4a964925472549154a062605240525042405150217495a46542652165956461544251))).map Grid.toRows)
private def box36647_14_gram220_run0 : Option (Grid 11) := box36647_14_gram220_run0Rows.map Grid.ofRows
private theorem box36647_14_gram220_run0_eq : (box36647_14_gram219_left.bind (run row36647Orientation.signs 8 0xa062605260a150a1a0988073907287427021712072547154708382737492874282a980a998647254749290a1904186a4a964925472549154a062605240525042405150217495a46542652165956461544251)) = box36647_14_gram220_run0 := by decide +kernel

private def box36647_14_gram220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram220_run0.bind (run row36647Orientation.signs 8 0xa062605260a150a1a0988073907287427021712072547154708382737492874282a980a998647254749290a1904186a4a964925472549154a0626052405250424051))).map Grid.toRows)
private def box36647_14_gram220_run8 : Option (Grid 11) := box36647_14_gram220_run8Rows.map Grid.ofRows
private theorem box36647_14_gram220_run8_eq : (box36647_14_gram220_run0.bind (run row36647Orientation.signs 8 0xa062605260a150a1a0988073907287427021712072547154708382737492874282a980a998647254749290a1904186a4a964925472549154a0626052405250424051)) = box36647_14_gram220_run8 := by decide +kernel

private def box36647_14_gram220_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram220_run8.bind (run row36647Orientation.signs 8 0xa062605260a150a1a0988073907287427021712072547154708382737492874282a980a998647254749290a1904186a4a964))).map Grid.toRows)
private def box36647_14_gram220_run16 : Option (Grid 11) := box36647_14_gram220_run16Rows.map Grid.ofRows
private theorem box36647_14_gram220_run16_eq : (box36647_14_gram220_run8.bind (run row36647Orientation.signs 8 0xa062605260a150a1a0988073907287427021712072547154708382737492874282a980a998647254749290a1904186a4a964)) = box36647_14_gram220_run16 := by decide +kernel

private def box36647_14_gram220_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram220_run16.bind (run row36647Orientation.signs 8 0xa062605260a150a1a0988073907287427021712072547154708382737492874282a9))).map Grid.toRows)
private def box36647_14_gram220_run24 : Option (Grid 11) := box36647_14_gram220_run24Rows.map Grid.ofRows
private theorem box36647_14_gram220_run24_eq : (box36647_14_gram220_run16.bind (run row36647Orientation.signs 8 0xa062605260a150a1a0988073907287427021712072547154708382737492874282a9)) = box36647_14_gram220_run24 := by decide +kernel

private def box36647_14_gram220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram220_run24.bind (run row36647Orientation.signs 8 0xa062605260a150a1a0988073907287427021))).map Grid.toRows)
private def box36647_14_gram220_run32 : Option (Grid 11) := box36647_14_gram220_run32Rows.map Grid.ofRows
private theorem box36647_14_gram220_run32_eq : (box36647_14_gram220_run24.bind (run row36647Orientation.signs 8 0xa062605260a150a1a0988073907287427021)) = box36647_14_gram220_run32 := by decide +kernel

private def box36647_14_gram220_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram220_run32.bind (run row36647Orientation.signs 1 0xa062))).map Grid.toRows)
private def box36647_14_gram220_run40 : Option (Grid 11) := box36647_14_gram220_run40Rows.map Grid.ofRows
private theorem box36647_14_gram220_run40_eq : (box36647_14_gram220_run32.bind (run row36647Orientation.signs 1 0xa062)) = box36647_14_gram220_run40 := by decide +kernel

private theorem box36647_14_gram220_run : box36647_14_gram219_left.bind (run row36647Orientation.signs 41 0xa062605260a150a1a0988073907287427021712072547154708382737492874282a980a998647254749290a1904186a4a964925472549154a062605240525042405150217495a46542652165956461544251) = box36647_14_gram220_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0xa062605260a150a1a0988073907287427021712072547154708382737492874282a980a998647254749290a1904186a4a964925472549154a062605240525042405150217495a46542652165956461544251 box36647_14_gram220_run0_eq (run_from_eq row36647Orientation.signs 8 25 0xa062605260a150a1a0988073907287427021712072547154708382737492874282a980a998647254749290a1904186a4a964925472549154a0626052405250424051 box36647_14_gram220_run8_eq (run_from_eq row36647Orientation.signs 8 17 0xa062605260a150a1a0988073907287427021712072547154708382737492874282a980a998647254749290a1904186a4a964 box36647_14_gram220_run16_eq (run_from_eq row36647Orientation.signs 8 9 0xa062605260a150a1a0988073907287427021712072547154708382737492874282a9 box36647_14_gram220_run24_eq (run_from_eq row36647Orientation.signs 8 1 0xa062605260a150a1a0988073907287427021 box36647_14_gram220_run32_eq (box36647_14_gram220_run40_eq)))))

def box36647_14_gram220 : Tree 11 := .close 41 0xa062605260a150a1a0988073907287427021712072547154708382737492874282a980a998647254749290a1904186a4a964925472549154a062605240525042405150217495a46542652165956461544251
private theorem box36647_14_gram220_checked : box36647_14_gram220.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram219_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram220_run (by decide +kernel)

private def box36647_14_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram219_right.bind (run row36647Orientation.signs 8 0x706576947654708360a250a27492a0626052874260a150a17451712080a9a098708382738073907287427021327071207254715470838273749287427021327082a980a998647254715470837492874290a19041804182a681a686a4a964925472549154a06260525042405150217495a46542652165956461544251))).map Grid.toRows)
private def box36647_14_gram221_run0 : Option (Grid 11) := box36647_14_gram221_run0Rows.map Grid.ofRows
private theorem box36647_14_gram221_run0_eq : (box36647_14_gram219_right.bind (run row36647Orientation.signs 8 0x706576947654708360a250a27492a0626052874260a150a17451712080a9a098708382738073907287427021327071207254715470838273749287427021327082a980a998647254715470837492874290a19041804182a681a686a4a964925472549154a06260525042405150217495a46542652165956461544251)) = box36647_14_gram221_run0 := by decide +kernel

private def box36647_14_gram221_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram221_run0.bind (run row36647Orientation.signs 8 0x706576947654708360a250a27492a0626052874260a150a17451712080a9a098708382738073907287427021327071207254715470838273749287427021327082a980a998647254715470837492874290a19041804182a681a686a4a964925472549154a062605250424051))).map Grid.toRows)
private def box36647_14_gram221_run8 : Option (Grid 11) := box36647_14_gram221_run8Rows.map Grid.ofRows
private theorem box36647_14_gram221_run8_eq : (box36647_14_gram221_run0.bind (run row36647Orientation.signs 8 0x706576947654708360a250a27492a0626052874260a150a17451712080a9a098708382738073907287427021327071207254715470838273749287427021327082a980a998647254715470837492874290a19041804182a681a686a4a964925472549154a062605250424051)) = box36647_14_gram221_run8 := by decide +kernel

private def box36647_14_gram221_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram221_run8.bind (run row36647Orientation.signs 8 0x706576947654708360a250a27492a0626052874260a150a17451712080a9a098708382738073907287427021327071207254715470838273749287427021327082a980a998647254715470837492874290a19041804182a681a686a4))).map Grid.toRows)
private def box36647_14_gram221_run16 : Option (Grid 11) := box36647_14_gram221_run16Rows.map Grid.ofRows
private theorem box36647_14_gram221_run16_eq : (box36647_14_gram221_run8.bind (run row36647Orientation.signs 8 0x706576947654708360a250a27492a0626052874260a150a17451712080a9a098708382738073907287427021327071207254715470838273749287427021327082a980a998647254715470837492874290a19041804182a681a686a4)) = box36647_14_gram221_run16 := by decide +kernel

private def box36647_14_gram221_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram221_run16.bind (run row36647Orientation.signs 8 0x706576947654708360a250a27492a0626052874260a150a17451712080a9a098708382738073907287427021327071207254715470838273749287427021327082a980a99864725471547083))).map Grid.toRows)
private def box36647_14_gram221_run24 : Option (Grid 11) := box36647_14_gram221_run24Rows.map Grid.ofRows
private theorem box36647_14_gram221_run24_eq : (box36647_14_gram221_run16.bind (run row36647Orientation.signs 8 0x706576947654708360a250a27492a0626052874260a150a17451712080a9a098708382738073907287427021327071207254715470838273749287427021327082a980a99864725471547083)) = box36647_14_gram221_run24 := by decide +kernel

private def box36647_14_gram221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram221_run24.bind (run row36647Orientation.signs 8 0x706576947654708360a250a27492a0626052874260a150a17451712080a9a09870838273807390728742702132707120725471547083827374928742))).map Grid.toRows)
private def box36647_14_gram221_run32 : Option (Grid 11) := box36647_14_gram221_run32Rows.map Grid.ofRows
private theorem box36647_14_gram221_run32_eq : (box36647_14_gram221_run24.bind (run row36647Orientation.signs 8 0x706576947654708360a250a27492a0626052874260a150a17451712080a9a09870838273807390728742702132707120725471547083827374928742)) = box36647_14_gram221_run32 := by decide +kernel

private def box36647_14_gram221_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram221_run32.bind (run row36647Orientation.signs 8 0x706576947654708360a250a27492a0626052874260a150a17451712080a9a098708382738073907287427021))).map Grid.toRows)
private def box36647_14_gram221_run40 : Option (Grid 11) := box36647_14_gram221_run40Rows.map Grid.ofRows
private theorem box36647_14_gram221_run40_eq : (box36647_14_gram221_run32.bind (run row36647Orientation.signs 8 0x706576947654708360a250a27492a0626052874260a150a17451712080a9a098708382738073907287427021)) = box36647_14_gram221_run40 := by decide +kernel

private def box36647_14_gram221_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram221_run40.bind (run row36647Orientation.signs 8 0x706576947654708360a250a27492a0626052874260a150a174517120))).map Grid.toRows)
private def box36647_14_gram221_run48 : Option (Grid 11) := box36647_14_gram221_run48Rows.map Grid.ofRows
private theorem box36647_14_gram221_run48_eq : (box36647_14_gram221_run40.bind (run row36647Orientation.signs 8 0x706576947654708360a250a27492a0626052874260a150a174517120)) = box36647_14_gram221_run48 := by decide +kernel

private def box36647_14_gram221_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram221_run48.bind (run row36647Orientation.signs 6 0x706576947654708360a250a2))).map Grid.toRows)
private def box36647_14_gram221_run56 : Option (Grid 11) := box36647_14_gram221_run56Rows.map Grid.ofRows
private theorem box36647_14_gram221_run56_eq : (box36647_14_gram221_run48.bind (run row36647Orientation.signs 6 0x706576947654708360a250a2)) = box36647_14_gram221_run56 := by decide +kernel

private theorem box36647_14_gram221_run : box36647_14_gram219_right.bind (run row36647Orientation.signs 62 0x706576947654708360a250a27492a0626052874260a150a17451712080a9a098708382738073907287427021327071207254715470838273749287427021327082a980a998647254715470837492874290a19041804182a681a686a4a964925472549154a06260525042405150217495a46542652165956461544251) = box36647_14_gram221_run56 :=
  run_from_eq row36647Orientation.signs 8 54 0x706576947654708360a250a27492a0626052874260a150a17451712080a9a098708382738073907287427021327071207254715470838273749287427021327082a980a998647254715470837492874290a19041804182a681a686a4a964925472549154a06260525042405150217495a46542652165956461544251 box36647_14_gram221_run0_eq (run_from_eq row36647Orientation.signs 8 46 0x706576947654708360a250a27492a0626052874260a150a17451712080a9a098708382738073907287427021327071207254715470838273749287427021327082a980a998647254715470837492874290a19041804182a681a686a4a964925472549154a062605250424051 box36647_14_gram221_run8_eq (run_from_eq row36647Orientation.signs 8 38 0x706576947654708360a250a27492a0626052874260a150a17451712080a9a098708382738073907287427021327071207254715470838273749287427021327082a980a998647254715470837492874290a19041804182a681a686a4 box36647_14_gram221_run16_eq (run_from_eq row36647Orientation.signs 8 30 0x706576947654708360a250a27492a0626052874260a150a17451712080a9a098708382738073907287427021327071207254715470838273749287427021327082a980a99864725471547083 box36647_14_gram221_run24_eq (run_from_eq row36647Orientation.signs 8 22 0x706576947654708360a250a27492a0626052874260a150a17451712080a9a09870838273807390728742702132707120725471547083827374928742 box36647_14_gram221_run32_eq (run_from_eq row36647Orientation.signs 8 14 0x706576947654708360a250a27492a0626052874260a150a17451712080a9a098708382738073907287427021 box36647_14_gram221_run40_eq (run_from_eq row36647Orientation.signs 8 6 0x706576947654708360a250a27492a0626052874260a150a174517120 box36647_14_gram221_run48_eq (box36647_14_gram221_run56_eq)))))))

def box36647_14_gram221 : Tree 11 := .close 62 0x706576947654708360a250a27492a0626052874260a150a17451712080a9a098708382738073907287427021327071207254715470838273749287427021327082a980a998647254715470837492874290a19041804182a681a686a4a964925472549154a06260525042405150217495a46542652165956461544251
private theorem box36647_14_gram221_checked : box36647_14_gram221.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram219_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram221_run (by decide +kernel)

def box36647_14_gram219 : Tree 11 := .split 1 0xa265 4 5 (58890198315322) box36647_14_gram220 box36647_14_gram221
private theorem box36647_14_gram219_checked : box36647_14_gram219.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram215_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram219_run box36647_14_gram219_left_eq box36647_14_gram219_right_eq box36647_14_gram220_checked box36647_14_gram221_checked

def box36647_14_gram215 : Tree 11 := .split 1 0x8694 5 6 (65054350993799) box36647_14_gram216 box36647_14_gram219
private theorem box36647_14_gram215_checked : box36647_14_gram215.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram214_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram215_run box36647_14_gram215_left_eq box36647_14_gram215_right_eq box36647_14_gram216_checked box36647_14_gram219_checked

private def box36647_14_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram214_right.bind (run row36647Orientation.signs 4 0x9254749542659564))).map Grid.toRows)
private def box36647_14_gram222_run0 : Option (Grid 11) := box36647_14_gram222_run0Rows.map Grid.ofRows
private theorem box36647_14_gram222_run0_eq : (box36647_14_gram214_right.bind (run row36647Orientation.signs 4 0x9254749542659564)) = box36647_14_gram222_run0 := by decide +kernel

private theorem box36647_14_gram222_run : box36647_14_gram214_right.bind (run row36647Orientation.signs 4 0x9254749542659564) = box36647_14_gram222_run0 :=
  box36647_14_gram222_run0_eq

private def box36647_14_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram222_run0 0 0 5 6 (65054350993799) false).map Grid.toRows)
private def box36647_14_gram222_left : Option (Grid 11) := box36647_14_gram222_leftRows.map Grid.ofRows
private theorem box36647_14_gram222_left_eq : splitChild? row36647Orientation.signs box36647_14_gram222_run0 0 0 5 6 (65054350993799) false = box36647_14_gram222_left := by decide +kernel

private def box36647_14_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram222_run0 0 0 5 6 (65054350993799) true).map Grid.toRows)
private def box36647_14_gram222_right : Option (Grid 11) := box36647_14_gram222_rightRows.map Grid.ofRows
private theorem box36647_14_gram222_right_eq : splitChild? row36647Orientation.signs box36647_14_gram222_run0 0 0 5 6 (65054350993799) true = box36647_14_gram222_right := by decide +kernel

private def box36647_14_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram222_left.bind (run row36647Orientation.signs 8 0x65949574745171207254708374928742702182a980a9986472547154749290a1904186a4a9649254725491547492a0626052605140515021a465a2654265a165216595647254615474926152))).map Grid.toRows)
private def box36647_14_gram223_run0 : Option (Grid 11) := box36647_14_gram223_run0Rows.map Grid.ofRows
private theorem box36647_14_gram223_run0_eq : (box36647_14_gram222_left.bind (run row36647Orientation.signs 8 0x65949574745171207254708374928742702182a980a9986472547154749290a1904186a4a9649254725491547492a0626052605140515021a465a2654265a165216595647254615474926152)) = box36647_14_gram223_run0 := by decide +kernel

private def box36647_14_gram223_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram223_run0.bind (run row36647Orientation.signs 8 0x65949574745171207254708374928742702182a980a9986472547154749290a1904186a4a9649254725491547492a0626052605140515021a465a265))).map Grid.toRows)
private def box36647_14_gram223_run8 : Option (Grid 11) := box36647_14_gram223_run8Rows.map Grid.ofRows
private theorem box36647_14_gram223_run8_eq : (box36647_14_gram223_run0.bind (run row36647Orientation.signs 8 0x65949574745171207254708374928742702182a980a9986472547154749290a1904186a4a9649254725491547492a0626052605140515021a465a265)) = box36647_14_gram223_run8 := by decide +kernel

private def box36647_14_gram223_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram223_run8.bind (run row36647Orientation.signs 8 0x65949574745171207254708374928742702182a980a9986472547154749290a1904186a4a964925472549154))).map Grid.toRows)
private def box36647_14_gram223_run16 : Option (Grid 11) := box36647_14_gram223_run16Rows.map Grid.ofRows
private theorem box36647_14_gram223_run16_eq : (box36647_14_gram223_run8.bind (run row36647Orientation.signs 8 0x65949574745171207254708374928742702182a980a9986472547154749290a1904186a4a964925472549154)) = box36647_14_gram223_run16 := by decide +kernel

private def box36647_14_gram223_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram223_run16.bind (run row36647Orientation.signs 8 0x65949574745171207254708374928742702182a980a9986472547154))).map Grid.toRows)
private def box36647_14_gram223_run24 : Option (Grid 11) := box36647_14_gram223_run24Rows.map Grid.ofRows
private theorem box36647_14_gram223_run24_eq : (box36647_14_gram223_run16.bind (run row36647Orientation.signs 8 0x65949574745171207254708374928742702182a980a9986472547154)) = box36647_14_gram223_run24 := by decide +kernel

private def box36647_14_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram223_run24.bind (run row36647Orientation.signs 6 0x659495747451712072547083))).map Grid.toRows)
private def box36647_14_gram223_run32 : Option (Grid 11) := box36647_14_gram223_run32Rows.map Grid.ofRows
private theorem box36647_14_gram223_run32_eq : (box36647_14_gram223_run24.bind (run row36647Orientation.signs 6 0x659495747451712072547083)) = box36647_14_gram223_run32 := by decide +kernel

private theorem box36647_14_gram223_run : box36647_14_gram222_left.bind (run row36647Orientation.signs 38 0x65949574745171207254708374928742702182a980a9986472547154749290a1904186a4a9649254725491547492a0626052605140515021a465a2654265a165216595647254615474926152) = box36647_14_gram223_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x65949574745171207254708374928742702182a980a9986472547154749290a1904186a4a9649254725491547492a0626052605140515021a465a2654265a165216595647254615474926152 box36647_14_gram223_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x65949574745171207254708374928742702182a980a9986472547154749290a1904186a4a9649254725491547492a0626052605140515021a465a265 box36647_14_gram223_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x65949574745171207254708374928742702182a980a9986472547154749290a1904186a4a964925472549154 box36647_14_gram223_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x65949574745171207254708374928742702182a980a9986472547154 box36647_14_gram223_run24_eq (box36647_14_gram223_run32_eq))))

def box36647_14_gram223 : Tree 11 := .close 38 0x65949574745171207254708374928742702182a980a9986472547154749290a1904186a4a9649254725491547492a0626052605140515021a465a2654265a165216595647254615474926152
private theorem box36647_14_gram223_checked : box36647_14_gram223.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram222_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram223_run (by decide +kernel)

private def box36647_14_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram222_right.bind (run row36647Orientation.signs 8 0x81308120312080a990a8a098328482738073437290728742702132707120725471547083827374928742702182a980a99864725471547492a062605290a15061904186a4a964925472549154a0626052405250424051502182a67495a465a2654265a1652165956461546152))).map Grid.toRows)
private def box36647_14_gram224_run0 : Option (Grid 11) := box36647_14_gram224_run0Rows.map Grid.ofRows
private theorem box36647_14_gram224_run0_eq : (box36647_14_gram222_right.bind (run row36647Orientation.signs 8 0x81308120312080a990a8a098328482738073437290728742702132707120725471547083827374928742702182a980a99864725471547492a062605290a15061904186a4a964925472549154a0626052405250424051502182a67495a465a2654265a1652165956461546152)) = box36647_14_gram224_run0 := by decide +kernel

private def box36647_14_gram224_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram224_run0.bind (run row36647Orientation.signs 8 0x81308120312080a990a8a098328482738073437290728742702132707120725471547083827374928742702182a980a99864725471547492a062605290a15061904186a4a964925472549154a0626052405250424051502182a67495))).map Grid.toRows)
private def box36647_14_gram224_run8 : Option (Grid 11) := box36647_14_gram224_run8Rows.map Grid.ofRows
private theorem box36647_14_gram224_run8_eq : (box36647_14_gram224_run0.bind (run row36647Orientation.signs 8 0x81308120312080a990a8a098328482738073437290728742702132707120725471547083827374928742702182a980a99864725471547492a062605290a15061904186a4a964925472549154a0626052405250424051502182a67495)) = box36647_14_gram224_run8 := by decide +kernel

private def box36647_14_gram224_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram224_run8.bind (run row36647Orientation.signs 8 0x81308120312080a990a8a098328482738073437290728742702132707120725471547083827374928742702182a980a99864725471547492a062605290a15061904186a4a964925472549154))).map Grid.toRows)
private def box36647_14_gram224_run16 : Option (Grid 11) := box36647_14_gram224_run16Rows.map Grid.ofRows
private theorem box36647_14_gram224_run16_eq : (box36647_14_gram224_run8.bind (run row36647Orientation.signs 8 0x81308120312080a990a8a098328482738073437290728742702132707120725471547083827374928742702182a980a99864725471547492a062605290a15061904186a4a964925472549154)) = box36647_14_gram224_run16 := by decide +kernel

private def box36647_14_gram224_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram224_run16.bind (run row36647Orientation.signs 8 0x81308120312080a990a8a098328482738073437290728742702132707120725471547083827374928742702182a980a99864725471547492a0626052))).map Grid.toRows)
private def box36647_14_gram224_run24 : Option (Grid 11) := box36647_14_gram224_run24Rows.map Grid.ofRows
private theorem box36647_14_gram224_run24_eq : (box36647_14_gram224_run16.bind (run row36647Orientation.signs 8 0x81308120312080a990a8a098328482738073437290728742702132707120725471547083827374928742702182a980a99864725471547492a0626052)) = box36647_14_gram224_run24 := by decide +kernel

private def box36647_14_gram224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram224_run24.bind (run row36647Orientation.signs 8 0x81308120312080a990a8a0983284827380734372907287427021327071207254715470838273749287427021))).map Grid.toRows)
private def box36647_14_gram224_run32 : Option (Grid 11) := box36647_14_gram224_run32Rows.map Grid.ofRows
private theorem box36647_14_gram224_run32_eq : (box36647_14_gram224_run24.bind (run row36647Orientation.signs 8 0x81308120312080a990a8a0983284827380734372907287427021327071207254715470838273749287427021)) = box36647_14_gram224_run32 := by decide +kernel

private def box36647_14_gram224_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram224_run32.bind (run row36647Orientation.signs 8 0x81308120312080a990a8a09832848273807343729072874270213270))).map Grid.toRows)
private def box36647_14_gram224_run40 : Option (Grid 11) := box36647_14_gram224_run40Rows.map Grid.ofRows
private theorem box36647_14_gram224_run40_eq : (box36647_14_gram224_run32.bind (run row36647Orientation.signs 8 0x81308120312080a990a8a09832848273807343729072874270213270)) = box36647_14_gram224_run40 := by decide +kernel

private def box36647_14_gram224_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram224_run40.bind (run row36647Orientation.signs 6 0x81308120312080a990a8a098))).map Grid.toRows)
private def box36647_14_gram224_run48 : Option (Grid 11) := box36647_14_gram224_run48Rows.map Grid.ofRows
private theorem box36647_14_gram224_run48_eq : (box36647_14_gram224_run40.bind (run row36647Orientation.signs 6 0x81308120312080a990a8a098)) = box36647_14_gram224_run48 := by decide +kernel

private theorem box36647_14_gram224_run : box36647_14_gram222_right.bind (run row36647Orientation.signs 54 0x81308120312080a990a8a098328482738073437290728742702132707120725471547083827374928742702182a980a99864725471547492a062605290a15061904186a4a964925472549154a0626052405250424051502182a67495a465a2654265a1652165956461546152) = box36647_14_gram224_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0x81308120312080a990a8a098328482738073437290728742702132707120725471547083827374928742702182a980a99864725471547492a062605290a15061904186a4a964925472549154a0626052405250424051502182a67495a465a2654265a1652165956461546152 box36647_14_gram224_run0_eq (run_from_eq row36647Orientation.signs 8 38 0x81308120312080a990a8a098328482738073437290728742702132707120725471547083827374928742702182a980a99864725471547492a062605290a15061904186a4a964925472549154a0626052405250424051502182a67495 box36647_14_gram224_run8_eq (run_from_eq row36647Orientation.signs 8 30 0x81308120312080a990a8a098328482738073437290728742702132707120725471547083827374928742702182a980a99864725471547492a062605290a15061904186a4a964925472549154 box36647_14_gram224_run16_eq (run_from_eq row36647Orientation.signs 8 22 0x81308120312080a990a8a098328482738073437290728742702132707120725471547083827374928742702182a980a99864725471547492a0626052 box36647_14_gram224_run24_eq (run_from_eq row36647Orientation.signs 8 14 0x81308120312080a990a8a0983284827380734372907287427021327071207254715470838273749287427021 box36647_14_gram224_run32_eq (run_from_eq row36647Orientation.signs 8 6 0x81308120312080a990a8a09832848273807343729072874270213270 box36647_14_gram224_run40_eq (box36647_14_gram224_run48_eq))))))

def box36647_14_gram224 : Tree 11 := .close 54 0x81308120312080a990a8a098328482738073437290728742702132707120725471547083827374928742702182a980a99864725471547492a062605290a15061904186a4a964925472549154a0626052405250424051502182a67495a465a2654265a1652165956461546152
private theorem box36647_14_gram224_checked : box36647_14_gram224.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram222_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram224_run (by decide +kernel)

def box36647_14_gram222 : Tree 11 := .split 4 0x9254749542659564 5 6 (65054350993799) box36647_14_gram223 box36647_14_gram224
private theorem box36647_14_gram222_checked : box36647_14_gram222.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram214_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram222_run box36647_14_gram222_left_eq box36647_14_gram222_right_eq box36647_14_gram223_checked box36647_14_gram224_checked

def box36647_14_gram214 : Tree 11 := .split 1 0x4251 4 6 (-188337404563329) box36647_14_gram215 box36647_14_gram222
private theorem box36647_14_gram214_checked : box36647_14_gram214.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram213_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram214_run box36647_14_gram214_left_eq box36647_14_gram214_right_eq box36647_14_gram215_checked box36647_14_gram222_checked

private def box36647_14_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram213_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_14_gram225_run0 : Option (Grid 11) := box36647_14_gram225_run0Rows.map Grid.ofRows
private theorem box36647_14_gram225_run0_eq : (box36647_14_gram213_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_14_gram225_run0 := by decide +kernel

private theorem box36647_14_gram225_run : box36647_14_gram213_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_14_gram225_run0 :=
  box36647_14_gram225_run0_eq

private def box36647_14_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram225_run0 0 0 4 6 (-188337404563329) false).map Grid.toRows)
private def box36647_14_gram225_left : Option (Grid 11) := box36647_14_gram225_leftRows.map Grid.ofRows
private theorem box36647_14_gram225_left_eq : splitChild? row36647Orientation.signs box36647_14_gram225_run0 0 0 4 6 (-188337404563329) false = box36647_14_gram225_left := by decide +kernel

private def box36647_14_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram225_run0 0 0 4 6 (-188337404563329) true).map Grid.toRows)
private def box36647_14_gram225_right : Option (Grid 11) := box36647_14_gram225_rightRows.map Grid.ofRows
private theorem box36647_14_gram225_right_eq : splitChild? row36647Orientation.signs box36647_14_gram225_run0 0 0 4 6 (-188337404563329) true = box36647_14_gram225_right := by decide +kernel

private def box36647_14_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram225_left.bind (run row36647Orientation.signs 1 0x8694))).map Grid.toRows)
private def box36647_14_gram226_run0 : Option (Grid 11) := box36647_14_gram226_run0Rows.map Grid.ofRows
private theorem box36647_14_gram226_run0_eq : (box36647_14_gram225_left.bind (run row36647Orientation.signs 1 0x8694)) = box36647_14_gram226_run0 := by decide +kernel

private theorem box36647_14_gram226_run : box36647_14_gram225_left.bind (run row36647Orientation.signs 1 0x8694) = box36647_14_gram226_run0 :=
  box36647_14_gram226_run0_eq

private def box36647_14_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram226_run0 0 0 5 6 (65054350993799) false).map Grid.toRows)
private def box36647_14_gram226_left : Option (Grid 11) := box36647_14_gram226_leftRows.map Grid.ofRows
private theorem box36647_14_gram226_left_eq : splitChild? row36647Orientation.signs box36647_14_gram226_run0 0 0 5 6 (65054350993799) false = box36647_14_gram226_left := by decide +kernel

private def box36647_14_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram226_run0 0 0 5 6 (65054350993799) true).map Grid.toRows)
private def box36647_14_gram226_right : Option (Grid 11) := box36647_14_gram226_rightRows.map Grid.ofRows
private theorem box36647_14_gram226_right_eq : splitChild? row36647Orientation.signs box36647_14_gram226_run0 0 0 5 6 (65054350993799) true = box36647_14_gram226_right := by decide +kernel

private def box36647_14_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram226_left.bind (run row36647Orientation.signs 8 0x9864904186a4a96440515021a465a2654265216595646154))).map Grid.toRows)
private def box36647_14_gram227_run0 : Option (Grid 11) := box36647_14_gram227_run0Rows.map Grid.ofRows
private theorem box36647_14_gram227_run0_eq : (box36647_14_gram226_left.bind (run row36647Orientation.signs 8 0x9864904186a4a96440515021a465a2654265216595646154)) = box36647_14_gram227_run0 := by decide +kernel

private def box36647_14_gram227_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram227_run0.bind (run row36647Orientation.signs 4 0x9864904186a4a964))).map Grid.toRows)
private def box36647_14_gram227_run8 : Option (Grid 11) := box36647_14_gram227_run8Rows.map Grid.ofRows
private theorem box36647_14_gram227_run8_eq : (box36647_14_gram227_run0.bind (run row36647Orientation.signs 4 0x9864904186a4a964)) = box36647_14_gram227_run8 := by decide +kernel

private theorem box36647_14_gram227_run : box36647_14_gram226_left.bind (run row36647Orientation.signs 12 0x9864904186a4a96440515021a465a2654265216595646154) = box36647_14_gram227_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x9864904186a4a96440515021a465a2654265216595646154 box36647_14_gram227_run0_eq (box36647_14_gram227_run8_eq)

private def box36647_14_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram227_run8 0 0 4 5 (71218503672275) false).map Grid.toRows)
private def box36647_14_gram227_left : Option (Grid 11) := box36647_14_gram227_leftRows.map Grid.ofRows
private theorem box36647_14_gram227_left_eq : splitChild? row36647Orientation.signs box36647_14_gram227_run8 0 0 4 5 (71218503672275) false = box36647_14_gram227_left := by decide +kernel

private def box36647_14_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram227_run8 0 0 4 5 (71218503672275) true).map Grid.toRows)
private def box36647_14_gram227_right : Option (Grid 11) := box36647_14_gram227_rightRows.map Grid.ofRows
private theorem box36647_14_gram227_right_eq : splitChild? row36647Orientation.signs box36647_14_gram227_run8 0 0 4 5 (71218503672275) true = box36647_14_gram227_right := by decide +kernel

private def box36647_14_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram227_left.bind (run row36647Orientation.signs 8 0x2170712072107154708374928742702182a980a9986472547154749290a186a4a964925472549154a062605250217495a4654265a165216595646154504242514051))).map Grid.toRows)
private def box36647_14_gram228_run0 : Option (Grid 11) := box36647_14_gram228_run0Rows.map Grid.ofRows
private theorem box36647_14_gram228_run0_eq : (box36647_14_gram227_left.bind (run row36647Orientation.signs 8 0x2170712072107154708374928742702182a980a9986472547154749290a186a4a964925472549154a062605250217495a4654265a165216595646154504242514051)) = box36647_14_gram228_run0 := by decide +kernel

private def box36647_14_gram228_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram228_run0.bind (run row36647Orientation.signs 8 0x2170712072107154708374928742702182a980a9986472547154749290a186a4a964925472549154a062605250217495a465))).map Grid.toRows)
private def box36647_14_gram228_run8 : Option (Grid 11) := box36647_14_gram228_run8Rows.map Grid.ofRows
private theorem box36647_14_gram228_run8_eq : (box36647_14_gram228_run0.bind (run row36647Orientation.signs 8 0x2170712072107154708374928742702182a980a9986472547154749290a186a4a964925472549154a062605250217495a465)) = box36647_14_gram228_run8 := by decide +kernel

private def box36647_14_gram228_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram228_run8.bind (run row36647Orientation.signs 8 0x2170712072107154708374928742702182a980a9986472547154749290a186a4a964))).map Grid.toRows)
private def box36647_14_gram228_run16 : Option (Grid 11) := box36647_14_gram228_run16Rows.map Grid.ofRows
private theorem box36647_14_gram228_run16_eq : (box36647_14_gram228_run8.bind (run row36647Orientation.signs 8 0x2170712072107154708374928742702182a980a9986472547154749290a186a4a964)) = box36647_14_gram228_run16 := by decide +kernel

private def box36647_14_gram228_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram228_run16.bind (run row36647Orientation.signs 8 0x2170712072107154708374928742702182a9))).map Grid.toRows)
private def box36647_14_gram228_run24 : Option (Grid 11) := box36647_14_gram228_run24Rows.map Grid.ofRows
private theorem box36647_14_gram228_run24_eq : (box36647_14_gram228_run16.bind (run row36647Orientation.signs 8 0x2170712072107154708374928742702182a9)) = box36647_14_gram228_run24 := by decide +kernel

private def box36647_14_gram228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram228_run24.bind (run row36647Orientation.signs 1 0x2170))).map Grid.toRows)
private def box36647_14_gram228_run32 : Option (Grid 11) := box36647_14_gram228_run32Rows.map Grid.ofRows
private theorem box36647_14_gram228_run32_eq : (box36647_14_gram228_run24.bind (run row36647Orientation.signs 1 0x2170)) = box36647_14_gram228_run32 := by decide +kernel

private theorem box36647_14_gram228_run : box36647_14_gram227_left.bind (run row36647Orientation.signs 33 0x2170712072107154708374928742702182a980a9986472547154749290a186a4a964925472549154a062605250217495a4654265a165216595646154504242514051) = box36647_14_gram228_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x2170712072107154708374928742702182a980a9986472547154749290a186a4a964925472549154a062605250217495a4654265a165216595646154504242514051 box36647_14_gram228_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x2170712072107154708374928742702182a980a9986472547154749290a186a4a964925472549154a062605250217495a465 box36647_14_gram228_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x2170712072107154708374928742702182a980a9986472547154749290a186a4a964 box36647_14_gram228_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x2170712072107154708374928742702182a9 box36647_14_gram228_run24_eq (box36647_14_gram228_run32_eq))))

def box36647_14_gram228 : Tree 11 := .close 33 0x2170712072107154708374928742702182a980a9986472547154749290a186a4a964925472549154a062605250217495a4654265a165216595646154504242514051
private theorem box36647_14_gram228_checked : box36647_14_gram228.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram227_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram228_run (by decide +kernel)

private def box36647_14_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram227_right.bind (run row36647Orientation.signs 8 0x702121707120721071547083749287427021712082a980a998647254715470837492874290a182a980a986a4a964925472549154a0626052504290a1405150217495a4654265a1652165956491546154a062605250424251))).map Grid.toRows)
private def box36647_14_gram229_run0 : Option (Grid 11) := box36647_14_gram229_run0Rows.map Grid.ofRows
private theorem box36647_14_gram229_run0_eq : (box36647_14_gram227_right.bind (run row36647Orientation.signs 8 0x702121707120721071547083749287427021712082a980a998647254715470837492874290a182a980a986a4a964925472549154a0626052504290a1405150217495a4654265a1652165956491546154a062605250424251)) = box36647_14_gram229_run0 := by decide +kernel

private def box36647_14_gram229_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram229_run0.bind (run row36647Orientation.signs 8 0x702121707120721071547083749287427021712082a980a998647254715470837492874290a182a980a986a4a964925472549154a0626052504290a1405150217495a4654265a165))).map Grid.toRows)
private def box36647_14_gram229_run8 : Option (Grid 11) := box36647_14_gram229_run8Rows.map Grid.ofRows
private theorem box36647_14_gram229_run8_eq : (box36647_14_gram229_run0.bind (run row36647Orientation.signs 8 0x702121707120721071547083749287427021712082a980a998647254715470837492874290a182a980a986a4a964925472549154a0626052504290a1405150217495a4654265a165)) = box36647_14_gram229_run8 := by decide +kernel

private def box36647_14_gram229_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram229_run8.bind (run row36647Orientation.signs 8 0x702121707120721071547083749287427021712082a980a998647254715470837492874290a182a980a986a4a964925472549154a0626052))).map Grid.toRows)
private def box36647_14_gram229_run16 : Option (Grid 11) := box36647_14_gram229_run16Rows.map Grid.ofRows
private theorem box36647_14_gram229_run16_eq : (box36647_14_gram229_run8.bind (run row36647Orientation.signs 8 0x702121707120721071547083749287427021712082a980a998647254715470837492874290a182a980a986a4a964925472549154a0626052)) = box36647_14_gram229_run16 := by decide +kernel

private def box36647_14_gram229_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram229_run16.bind (run row36647Orientation.signs 8 0x702121707120721071547083749287427021712082a980a998647254715470837492874290a182a9))).map Grid.toRows)
private def box36647_14_gram229_run24 : Option (Grid 11) := box36647_14_gram229_run24Rows.map Grid.ofRows
private theorem box36647_14_gram229_run24_eq : (box36647_14_gram229_run16.bind (run row36647Orientation.signs 8 0x702121707120721071547083749287427021712082a980a998647254715470837492874290a182a9)) = box36647_14_gram229_run24 := by decide +kernel

private def box36647_14_gram229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram229_run24.bind (run row36647Orientation.signs 8 0x702121707120721071547083749287427021712082a980a9))).map Grid.toRows)
private def box36647_14_gram229_run32 : Option (Grid 11) := box36647_14_gram229_run32Rows.map Grid.ofRows
private theorem box36647_14_gram229_run32_eq : (box36647_14_gram229_run24.bind (run row36647Orientation.signs 8 0x702121707120721071547083749287427021712082a980a9)) = box36647_14_gram229_run32 := by decide +kernel

private def box36647_14_gram229_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram229_run32.bind (run row36647Orientation.signs 4 0x7021217071207210))).map Grid.toRows)
private def box36647_14_gram229_run40 : Option (Grid 11) := box36647_14_gram229_run40Rows.map Grid.ofRows
private theorem box36647_14_gram229_run40_eq : (box36647_14_gram229_run32.bind (run row36647Orientation.signs 4 0x7021217071207210)) = box36647_14_gram229_run40 := by decide +kernel

private theorem box36647_14_gram229_run : box36647_14_gram227_right.bind (run row36647Orientation.signs 44 0x702121707120721071547083749287427021712082a980a998647254715470837492874290a182a980a986a4a964925472549154a0626052504290a1405150217495a4654265a1652165956491546154a062605250424251) = box36647_14_gram229_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x702121707120721071547083749287427021712082a980a998647254715470837492874290a182a980a986a4a964925472549154a0626052504290a1405150217495a4654265a1652165956491546154a062605250424251 box36647_14_gram229_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x702121707120721071547083749287427021712082a980a998647254715470837492874290a182a980a986a4a964925472549154a0626052504290a1405150217495a4654265a165 box36647_14_gram229_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x702121707120721071547083749287427021712082a980a998647254715470837492874290a182a980a986a4a964925472549154a0626052 box36647_14_gram229_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x702121707120721071547083749287427021712082a980a998647254715470837492874290a182a9 box36647_14_gram229_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x702121707120721071547083749287427021712082a980a9 box36647_14_gram229_run32_eq (box36647_14_gram229_run40_eq)))))

def box36647_14_gram229 : Tree 11 := .close 44 0x702121707120721071547083749287427021712082a980a998647254715470837492874290a182a980a986a4a964925472549154a0626052504290a1405150217495a4654265a1652165956491546154a062605250424251
private theorem box36647_14_gram229_checked : box36647_14_gram229.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram227_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram229_run (by decide +kernel)

def box36647_14_gram227 : Tree 11 := .split 12 0x9864904186a4a96440515021a465a2654265216595646154 4 5 (71218503672275) box36647_14_gram228 box36647_14_gram229
private theorem box36647_14_gram227_checked : box36647_14_gram227.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram226_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram227_run box36647_14_gram227_left_eq box36647_14_gram227_right_eq box36647_14_gram228_checked box36647_14_gram229_checked

private def box36647_14_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram226_right.bind (run row36647Orientation.signs 2 0xa2656152))).map Grid.toRows)
private def box36647_14_gram230_run0 : Option (Grid 11) := box36647_14_gram230_run0Rows.map Grid.ofRows
private theorem box36647_14_gram230_run0_eq : (box36647_14_gram226_right.bind (run row36647Orientation.signs 2 0xa2656152)) = box36647_14_gram230_run0 := by decide +kernel

private theorem box36647_14_gram230_run : box36647_14_gram226_right.bind (run row36647Orientation.signs 2 0xa2656152) = box36647_14_gram230_run0 :=
  box36647_14_gram230_run0_eq

private def box36647_14_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram230_run0 0 0 4 5 (71218503672275) false).map Grid.toRows)
private def box36647_14_gram230_left : Option (Grid 11) := box36647_14_gram230_leftRows.map Grid.ofRows
private theorem box36647_14_gram230_left_eq : splitChild? row36647Orientation.signs box36647_14_gram230_run0 0 0 4 5 (71218503672275) false = box36647_14_gram230_left := by decide +kernel

private def box36647_14_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram230_run0 0 0 4 5 (71218503672275) true).map Grid.toRows)
private def box36647_14_gram230_right : Option (Grid 11) := box36647_14_gram230_rightRows.map Grid.ofRows
private theorem box36647_14_gram230_right_eq : splitChild? row36647Orientation.signs box36647_14_gram230_run0 0 0 4 5 (71218503672275) true = box36647_14_gram230_right := by decide +kernel

private def box36647_14_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram230_left.bind (run row36647Orientation.signs 8 0x70547083807380724072874270425042407174514051712050977083827390728742327080a9725471547083749290728742702171207254715470837492874282a980a998647254749290a1904182a686a4a964925472549154a062a05260525042405150217495a4654265a1652165956461544251))).map Grid.toRows)
private def box36647_14_gram231_run0 : Option (Grid 11) := box36647_14_gram231_run0Rows.map Grid.ofRows
private theorem box36647_14_gram231_run0_eq : (box36647_14_gram230_left.bind (run row36647Orientation.signs 8 0x70547083807380724072874270425042407174514051712050977083827390728742327080a9725471547083749290728742702171207254715470837492874282a980a998647254749290a1904182a686a4a964925472549154a062a05260525042405150217495a4654265a1652165956461544251)) = box36647_14_gram231_run0 := by decide +kernel

private def box36647_14_gram231_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram231_run0.bind (run row36647Orientation.signs 8 0x70547083807380724072874270425042407174514051712050977083827390728742327080a9725471547083749290728742702171207254715470837492874282a980a998647254749290a1904182a686a4a964925472549154a062a0526052504240515021))).map Grid.toRows)
private def box36647_14_gram231_run8 : Option (Grid 11) := box36647_14_gram231_run8Rows.map Grid.ofRows
private theorem box36647_14_gram231_run8_eq : (box36647_14_gram231_run0.bind (run row36647Orientation.signs 8 0x70547083807380724072874270425042407174514051712050977083827390728742327080a9725471547083749290728742702171207254715470837492874282a980a998647254749290a1904182a686a4a964925472549154a062a0526052504240515021)) = box36647_14_gram231_run8 := by decide +kernel

private def box36647_14_gram231_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram231_run8.bind (run row36647Orientation.signs 8 0x70547083807380724072874270425042407174514051712050977083827390728742327080a9725471547083749290728742702171207254715470837492874282a980a998647254749290a1904182a686a4a9649254))).map Grid.toRows)
private def box36647_14_gram231_run16 : Option (Grid 11) := box36647_14_gram231_run16Rows.map Grid.ofRows
private theorem box36647_14_gram231_run16_eq : (box36647_14_gram231_run8.bind (run row36647Orientation.signs 8 0x70547083807380724072874270425042407174514051712050977083827390728742327080a9725471547083749290728742702171207254715470837492874282a980a998647254749290a1904182a686a4a9649254)) = box36647_14_gram231_run16 := by decide +kernel

private def box36647_14_gram231_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram231_run16.bind (run row36647Orientation.signs 8 0x70547083807380724072874270425042407174514051712050977083827390728742327080a9725471547083749290728742702171207254715470837492874282a980a99864))).map Grid.toRows)
private def box36647_14_gram231_run24 : Option (Grid 11) := box36647_14_gram231_run24Rows.map Grid.ofRows
private theorem box36647_14_gram231_run24_eq : (box36647_14_gram231_run16.bind (run row36647Orientation.signs 8 0x70547083807380724072874270425042407174514051712050977083827390728742327080a9725471547083749290728742702171207254715470837492874282a980a99864)) = box36647_14_gram231_run24 := by decide +kernel

private def box36647_14_gram231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram231_run24.bind (run row36647Orientation.signs 8 0x70547083807380724072874270425042407174514051712050977083827390728742327080a972547154708374929072874270217120))).map Grid.toRows)
private def box36647_14_gram231_run32 : Option (Grid 11) := box36647_14_gram231_run32Rows.map Grid.ofRows
private theorem box36647_14_gram231_run32_eq : (box36647_14_gram231_run24.bind (run row36647Orientation.signs 8 0x70547083807380724072874270425042407174514051712050977083827390728742327080a972547154708374929072874270217120)) = box36647_14_gram231_run32 := by decide +kernel

private def box36647_14_gram231_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram231_run32.bind (run row36647Orientation.signs 8 0x70547083807380724072874270425042407174514051712050977083827390728742327080a9))).map Grid.toRows)
private def box36647_14_gram231_run40 : Option (Grid 11) := box36647_14_gram231_run40Rows.map Grid.ofRows
private theorem box36647_14_gram231_run40_eq : (box36647_14_gram231_run32.bind (run row36647Orientation.signs 8 0x70547083807380724072874270425042407174514051712050977083827390728742327080a9)) = box36647_14_gram231_run40 := by decide +kernel

private def box36647_14_gram231_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram231_run40.bind (run row36647Orientation.signs 8 0x70547083807380724072874270425042407174514051))).map Grid.toRows)
private def box36647_14_gram231_run48 : Option (Grid 11) := box36647_14_gram231_run48Rows.map Grid.ofRows
private theorem box36647_14_gram231_run48_eq : (box36647_14_gram231_run40.bind (run row36647Orientation.signs 8 0x70547083807380724072874270425042407174514051)) = box36647_14_gram231_run48 := by decide +kernel

private def box36647_14_gram231_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram231_run48.bind (run row36647Orientation.signs 3 0x705470838073))).map Grid.toRows)
private def box36647_14_gram231_run56 : Option (Grid 11) := box36647_14_gram231_run56Rows.map Grid.ofRows
private theorem box36647_14_gram231_run56_eq : (box36647_14_gram231_run48.bind (run row36647Orientation.signs 3 0x705470838073)) = box36647_14_gram231_run56 := by decide +kernel

private theorem box36647_14_gram231_run : box36647_14_gram230_left.bind (run row36647Orientation.signs 59 0x70547083807380724072874270425042407174514051712050977083827390728742327080a9725471547083749290728742702171207254715470837492874282a980a998647254749290a1904182a686a4a964925472549154a062a05260525042405150217495a4654265a1652165956461544251) = box36647_14_gram231_run56 :=
  run_from_eq row36647Orientation.signs 8 51 0x70547083807380724072874270425042407174514051712050977083827390728742327080a9725471547083749290728742702171207254715470837492874282a980a998647254749290a1904182a686a4a964925472549154a062a05260525042405150217495a4654265a1652165956461544251 box36647_14_gram231_run0_eq (run_from_eq row36647Orientation.signs 8 43 0x70547083807380724072874270425042407174514051712050977083827390728742327080a9725471547083749290728742702171207254715470837492874282a980a998647254749290a1904182a686a4a964925472549154a062a0526052504240515021 box36647_14_gram231_run8_eq (run_from_eq row36647Orientation.signs 8 35 0x70547083807380724072874270425042407174514051712050977083827390728742327080a9725471547083749290728742702171207254715470837492874282a980a998647254749290a1904182a686a4a9649254 box36647_14_gram231_run16_eq (run_from_eq row36647Orientation.signs 8 27 0x70547083807380724072874270425042407174514051712050977083827390728742327080a9725471547083749290728742702171207254715470837492874282a980a99864 box36647_14_gram231_run24_eq (run_from_eq row36647Orientation.signs 8 19 0x70547083807380724072874270425042407174514051712050977083827390728742327080a972547154708374929072874270217120 box36647_14_gram231_run32_eq (run_from_eq row36647Orientation.signs 8 11 0x70547083807380724072874270425042407174514051712050977083827390728742327080a9 box36647_14_gram231_run40_eq (run_from_eq row36647Orientation.signs 8 3 0x70547083807380724072874270425042407174514051 box36647_14_gram231_run48_eq (box36647_14_gram231_run56_eq)))))))

def box36647_14_gram231 : Tree 11 := .close 59 0x70547083807380724072874270425042407174514051712050977083827390728742327080a9725471547083749290728742702171207254715470837492874282a980a998647254749290a1904182a686a4a964925472549154a062a05260525042405150217495a4654265a1652165956461544251
private theorem box36647_14_gram231_checked : box36647_14_gram231.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram230_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram231_run (by decide +kernel)

private def box36647_14_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram230_right.bind (run row36647Orientation.signs 8 0x725490a1904186a4a9649154a06260525042405150217495a46542652165956461544251))).map Grid.toRows)
private def box36647_14_gram232_run0 : Option (Grid 11) := box36647_14_gram232_run0Rows.map Grid.ofRows
private theorem box36647_14_gram232_run0_eq : (box36647_14_gram230_right.bind (run row36647Orientation.signs 8 0x725490a1904186a4a9649154a06260525042405150217495a46542652165956461544251)) = box36647_14_gram232_run0 := by decide +kernel

private def box36647_14_gram232_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram232_run0.bind (run row36647Orientation.signs 8 0x725490a1904186a4a9649154a062605250424051))).map Grid.toRows)
private def box36647_14_gram232_run8 : Option (Grid 11) := box36647_14_gram232_run8Rows.map Grid.ofRows
private theorem box36647_14_gram232_run8_eq : (box36647_14_gram232_run0.bind (run row36647Orientation.signs 8 0x725490a1904186a4a9649154a062605250424051)) = box36647_14_gram232_run8 := by decide +kernel

private def box36647_14_gram232_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram232_run8.bind (run row36647Orientation.signs 2 0x725490a1))).map Grid.toRows)
private def box36647_14_gram232_run16 : Option (Grid 11) := box36647_14_gram232_run16Rows.map Grid.ofRows
private theorem box36647_14_gram232_run16_eq : (box36647_14_gram232_run8.bind (run row36647Orientation.signs 2 0x725490a1)) = box36647_14_gram232_run16 := by decide +kernel

private theorem box36647_14_gram232_run : box36647_14_gram230_right.bind (run row36647Orientation.signs 18 0x725490a1904186a4a9649154a06260525042405150217495a46542652165956461544251) = box36647_14_gram232_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x725490a1904186a4a9649154a06260525042405150217495a46542652165956461544251 box36647_14_gram232_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x725490a1904186a4a9649154a062605250424051 box36647_14_gram232_run8_eq (box36647_14_gram232_run16_eq))

private def box36647_14_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram232_run16 0 0 4 6 (-194501557241806) false).map Grid.toRows)
private def box36647_14_gram232_left : Option (Grid 11) := box36647_14_gram232_leftRows.map Grid.ofRows
private theorem box36647_14_gram232_left_eq : splitChild? row36647Orientation.signs box36647_14_gram232_run16 0 0 4 6 (-194501557241806) false = box36647_14_gram232_left := by decide +kernel

private def box36647_14_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram232_run16 0 0 4 6 (-194501557241806) true).map Grid.toRows)
private def box36647_14_gram232_right : Option (Grid 11) := box36647_14_gram232_rightRows.map Grid.ofRows
private theorem box36647_14_gram232_right_eq : splitChild? row36647Orientation.signs box36647_14_gram232_run16 0 0 4 6 (-194501557241806) true = box36647_14_gram232_right := by decide +kernel

private def box36647_14_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram232_left.bind (run row36647Orientation.signs 8 0x721072547154705470838742405180a982a642a67495a465a96498649564))).map Grid.toRows)
private def box36647_14_gram233_run0 : Option (Grid 11) := box36647_14_gram233_run0Rows.map Grid.ofRows
private theorem box36647_14_gram233_run0_eq : (box36647_14_gram232_left.bind (run row36647Orientation.signs 8 0x721072547154705470838742405180a982a642a67495a465a96498649564)) = box36647_14_gram233_run0 := by decide +kernel

private def box36647_14_gram233_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram233_run0.bind (run row36647Orientation.signs 7 0x7210725471547054708387424051))).map Grid.toRows)
private def box36647_14_gram233_run8 : Option (Grid 11) := box36647_14_gram233_run8Rows.map Grid.ofRows
private theorem box36647_14_gram233_run8_eq : (box36647_14_gram233_run0.bind (run row36647Orientation.signs 7 0x7210725471547054708387424051)) = box36647_14_gram233_run8 := by decide +kernel

private theorem box36647_14_gram233_run : box36647_14_gram232_left.bind (run row36647Orientation.signs 15 0x721072547154705470838742405180a982a642a67495a465a96498649564) = box36647_14_gram233_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x721072547154705470838742405180a982a642a67495a465a96498649564 box36647_14_gram233_run0_eq (box36647_14_gram233_run8_eq)

def box36647_14_gram233 : Tree 11 := .close 15 0x721072547154705470838742405180a982a642a67495a465a96498649564
private theorem box36647_14_gram233_checked : box36647_14_gram233.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram232_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram233_run (by decide +kernel)

private def box36647_14_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram232_right.bind (run row36647Orientation.signs 8 0xa098a075a7655074a9649864765470838073a7428742704290a14051502180a982a642a67495a465a165216586a4a964986495646154))).map Grid.toRows)
private def box36647_14_gram234_run0 : Option (Grid 11) := box36647_14_gram234_run0Rows.map Grid.ofRows
private theorem box36647_14_gram234_run0_eq : (box36647_14_gram232_right.bind (run row36647Orientation.signs 8 0xa098a075a7655074a9649864765470838073a7428742704290a14051502180a982a642a67495a465a165216586a4a964986495646154)) = box36647_14_gram234_run0 := by decide +kernel

private def box36647_14_gram234_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram234_run0.bind (run row36647Orientation.signs 8 0xa098a075a7655074a9649864765470838073a7428742704290a14051502180a982a642a67495))).map Grid.toRows)
private def box36647_14_gram234_run8 : Option (Grid 11) := box36647_14_gram234_run8Rows.map Grid.ofRows
private theorem box36647_14_gram234_run8_eq : (box36647_14_gram234_run0.bind (run row36647Orientation.signs 8 0xa098a075a7655074a9649864765470838073a7428742704290a14051502180a982a642a67495)) = box36647_14_gram234_run8 := by decide +kernel

private def box36647_14_gram234_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram234_run8.bind (run row36647Orientation.signs 8 0xa098a075a7655074a9649864765470838073a7428742))).map Grid.toRows)
private def box36647_14_gram234_run16 : Option (Grid 11) := box36647_14_gram234_run16Rows.map Grid.ofRows
private theorem box36647_14_gram234_run16_eq : (box36647_14_gram234_run8.bind (run row36647Orientation.signs 8 0xa098a075a7655074a9649864765470838073a7428742)) = box36647_14_gram234_run16 := by decide +kernel

private def box36647_14_gram234_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram234_run16.bind (run row36647Orientation.signs 3 0xa098a075a765))).map Grid.toRows)
private def box36647_14_gram234_run24 : Option (Grid 11) := box36647_14_gram234_run24Rows.map Grid.ofRows
private theorem box36647_14_gram234_run24_eq : (box36647_14_gram234_run16.bind (run row36647Orientation.signs 3 0xa098a075a765)) = box36647_14_gram234_run24 := by decide +kernel

private theorem box36647_14_gram234_run : box36647_14_gram232_right.bind (run row36647Orientation.signs 27 0xa098a075a7655074a9649864765470838073a7428742704290a14051502180a982a642a67495a465a165216586a4a964986495646154) = box36647_14_gram234_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0xa098a075a7655074a9649864765470838073a7428742704290a14051502180a982a642a67495a465a165216586a4a964986495646154 box36647_14_gram234_run0_eq (run_from_eq row36647Orientation.signs 8 11 0xa098a075a7655074a9649864765470838073a7428742704290a14051502180a982a642a67495 box36647_14_gram234_run8_eq (run_from_eq row36647Orientation.signs 8 3 0xa098a075a7655074a9649864765470838073a7428742 box36647_14_gram234_run16_eq (box36647_14_gram234_run24_eq)))

def box36647_14_gram234 : Tree 11 := .close 27 0xa098a075a7655074a9649864765470838073a7428742704290a14051502180a982a642a67495a465a165216586a4a964986495646154
private theorem box36647_14_gram234_checked : box36647_14_gram234.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram232_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram234_run (by decide +kernel)

def box36647_14_gram232 : Tree 11 := .split 18 0x725490a1904186a4a9649154a06260525042405150217495a46542652165956461544251 4 6 (-194501557241806) box36647_14_gram233 box36647_14_gram234
private theorem box36647_14_gram232_checked : box36647_14_gram232.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram230_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram232_run box36647_14_gram232_left_eq box36647_14_gram232_right_eq box36647_14_gram233_checked box36647_14_gram234_checked

def box36647_14_gram230 : Tree 11 := .split 2 0xa2656152 4 5 (71218503672275) box36647_14_gram231 box36647_14_gram232
private theorem box36647_14_gram230_checked : box36647_14_gram230.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram226_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram230_run box36647_14_gram230_left_eq box36647_14_gram230_right_eq box36647_14_gram231_checked box36647_14_gram232_checked

def box36647_14_gram226 : Tree 11 := .split 1 0x8694 5 6 (65054350993799) box36647_14_gram227 box36647_14_gram230
private theorem box36647_14_gram226_checked : box36647_14_gram226.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram225_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram226_run box36647_14_gram226_left_eq box36647_14_gram226_right_eq box36647_14_gram227_checked box36647_14_gram230_checked

private theorem box36647_14_gram235_run : box36647_14_gram225_right.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram225_right :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram225_right

private def box36647_14_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram225_right 0 0 5 6 (65054350993799) false).map Grid.toRows)
private def box36647_14_gram235_left : Option (Grid 11) := box36647_14_gram235_leftRows.map Grid.ofRows
private theorem box36647_14_gram235_left_eq : splitChild? row36647Orientation.signs box36647_14_gram225_right 0 0 5 6 (65054350993799) false = box36647_14_gram235_left := by decide +kernel

private def box36647_14_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram225_right 0 0 5 6 (65054350993799) true).map Grid.toRows)
private def box36647_14_gram235_right : Option (Grid 11) := box36647_14_gram235_rightRows.map Grid.ofRows
private theorem box36647_14_gram235_right_eq : splitChild? row36647Orientation.signs box36647_14_gram225_right 0 0 5 6 (65054350993799) true = box36647_14_gram235_right := by decide +kernel

private def box36647_14_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram235_left.bind (run row36647Orientation.signs 8 0x704240717451725121707120721072547154708374928742702182a980a9986472547154749290a14051904186a4a964925472549154a06260525042405150217495a465a2654265a165216595646154))).map Grid.toRows)
private def box36647_14_gram236_run0 : Option (Grid 11) := box36647_14_gram236_run0Rows.map Grid.ofRows
private theorem box36647_14_gram236_run0_eq : (box36647_14_gram235_left.bind (run row36647Orientation.signs 8 0x704240717451725121707120721072547154708374928742702182a980a9986472547154749290a14051904186a4a964925472549154a06260525042405150217495a465a2654265a165216595646154)) = box36647_14_gram236_run0 := by decide +kernel

private def box36647_14_gram236_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram236_run0.bind (run row36647Orientation.signs 8 0x704240717451725121707120721072547154708374928742702182a980a9986472547154749290a14051904186a4a964925472549154a0626052504240515021))).map Grid.toRows)
private def box36647_14_gram236_run8 : Option (Grid 11) := box36647_14_gram236_run8Rows.map Grid.ofRows
private theorem box36647_14_gram236_run8_eq : (box36647_14_gram236_run0.bind (run row36647Orientation.signs 8 0x704240717451725121707120721072547154708374928742702182a980a9986472547154749290a14051904186a4a964925472549154a0626052504240515021)) = box36647_14_gram236_run8 := by decide +kernel

private def box36647_14_gram236_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram236_run8.bind (run row36647Orientation.signs 8 0x704240717451725121707120721072547154708374928742702182a980a9986472547154749290a14051904186a4a964))).map Grid.toRows)
private def box36647_14_gram236_run16 : Option (Grid 11) := box36647_14_gram236_run16Rows.map Grid.ofRows
private theorem box36647_14_gram236_run16_eq : (box36647_14_gram236_run8.bind (run row36647Orientation.signs 8 0x704240717451725121707120721072547154708374928742702182a980a9986472547154749290a14051904186a4a964)) = box36647_14_gram236_run16 := by decide +kernel

private def box36647_14_gram236_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram236_run16.bind (run row36647Orientation.signs 8 0x704240717451725121707120721072547154708374928742702182a980a99864))).map Grid.toRows)
private def box36647_14_gram236_run24 : Option (Grid 11) := box36647_14_gram236_run24Rows.map Grid.ofRows
private theorem box36647_14_gram236_run24_eq : (box36647_14_gram236_run16.bind (run row36647Orientation.signs 8 0x704240717451725121707120721072547154708374928742702182a980a99864)) = box36647_14_gram236_run24 := by decide +kernel

private def box36647_14_gram236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram236_run24.bind (run row36647Orientation.signs 8 0x70424071745172512170712072107254))).map Grid.toRows)
private def box36647_14_gram236_run32 : Option (Grid 11) := box36647_14_gram236_run32Rows.map Grid.ofRows
private theorem box36647_14_gram236_run32_eq : (box36647_14_gram236_run24.bind (run row36647Orientation.signs 8 0x70424071745172512170712072107254)) = box36647_14_gram236_run32 := by decide +kernel

private theorem box36647_14_gram236_run : box36647_14_gram235_left.bind (run row36647Orientation.signs 40 0x704240717451725121707120721072547154708374928742702182a980a9986472547154749290a14051904186a4a964925472549154a06260525042405150217495a465a2654265a165216595646154) = box36647_14_gram236_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x704240717451725121707120721072547154708374928742702182a980a9986472547154749290a14051904186a4a964925472549154a06260525042405150217495a465a2654265a165216595646154 box36647_14_gram236_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x704240717451725121707120721072547154708374928742702182a980a9986472547154749290a14051904186a4a964925472549154a0626052504240515021 box36647_14_gram236_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x704240717451725121707120721072547154708374928742702182a980a9986472547154749290a14051904186a4a964 box36647_14_gram236_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x704240717451725121707120721072547154708374928742702182a980a99864 box36647_14_gram236_run24_eq (box36647_14_gram236_run32_eq))))

def box36647_14_gram236 : Tree 11 := .close 40 0x704240717451725121707120721072547154708374928742702182a980a9986472547154749290a14051904186a4a964925472549154a06260525042405150217495a465a2654265a165216595646154
private theorem box36647_14_gram236_checked : box36647_14_gram236.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram235_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram236_run (by decide +kernel)

private def box36647_14_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram235_right.bind (run row36647Orientation.signs 8 0x8140812080a940a990a840a8a098807390728742702171207254715470547083827374928742327082a980a9986472547054749290a1904182a686a4a964925472549154a06260525042405150217495a465a2654265a165216595646154))).map Grid.toRows)
private def box36647_14_gram237_run0 : Option (Grid 11) := box36647_14_gram237_run0Rows.map Grid.ofRows
private theorem box36647_14_gram237_run0_eq : (box36647_14_gram235_right.bind (run row36647Orientation.signs 8 0x8140812080a940a990a840a8a098807390728742702171207254715470547083827374928742327082a980a9986472547054749290a1904182a686a4a964925472549154a06260525042405150217495a465a2654265a165216595646154)) = box36647_14_gram237_run0 := by decide +kernel

private def box36647_14_gram237_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram237_run0.bind (run row36647Orientation.signs 8 0x8140812080a940a990a840a8a098807390728742702171207254715470547083827374928742327082a980a9986472547054749290a1904182a686a4a964925472549154a0626052504240515021))).map Grid.toRows)
private def box36647_14_gram237_run8 : Option (Grid 11) := box36647_14_gram237_run8Rows.map Grid.ofRows
private theorem box36647_14_gram237_run8_eq : (box36647_14_gram237_run0.bind (run row36647Orientation.signs 8 0x8140812080a940a990a840a8a098807390728742702171207254715470547083827374928742327082a980a9986472547054749290a1904182a686a4a964925472549154a0626052504240515021)) = box36647_14_gram237_run8 := by decide +kernel

private def box36647_14_gram237_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram237_run8.bind (run row36647Orientation.signs 8 0x8140812080a940a990a840a8a098807390728742702171207254715470547083827374928742327082a980a9986472547054749290a1904182a686a4a964))).map Grid.toRows)
private def box36647_14_gram237_run16 : Option (Grid 11) := box36647_14_gram237_run16Rows.map Grid.ofRows
private theorem box36647_14_gram237_run16_eq : (box36647_14_gram237_run8.bind (run row36647Orientation.signs 8 0x8140812080a940a990a840a8a098807390728742702171207254715470547083827374928742327082a980a9986472547054749290a1904182a686a4a964)) = box36647_14_gram237_run16 := by decide +kernel

private def box36647_14_gram237_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram237_run16.bind (run row36647Orientation.signs 8 0x8140812080a940a990a840a8a098807390728742702171207254715470547083827374928742327082a980a99864))).map Grid.toRows)
private def box36647_14_gram237_run24 : Option (Grid 11) := box36647_14_gram237_run24Rows.map Grid.ofRows
private theorem box36647_14_gram237_run24_eq : (box36647_14_gram237_run16.bind (run row36647Orientation.signs 8 0x8140812080a940a990a840a8a098807390728742702171207254715470547083827374928742327082a980a99864)) = box36647_14_gram237_run24 := by decide +kernel

private def box36647_14_gram237_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram237_run24.bind (run row36647Orientation.signs 8 0x8140812080a940a990a840a8a09880739072874270217120725471547054))).map Grid.toRows)
private def box36647_14_gram237_run32 : Option (Grid 11) := box36647_14_gram237_run32Rows.map Grid.ofRows
private theorem box36647_14_gram237_run32_eq : (box36647_14_gram237_run24.bind (run row36647Orientation.signs 8 0x8140812080a940a990a840a8a09880739072874270217120725471547054)) = box36647_14_gram237_run32 := by decide +kernel

private def box36647_14_gram237_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram237_run32.bind (run row36647Orientation.signs 7 0x8140812080a940a990a840a8a098))).map Grid.toRows)
private def box36647_14_gram237_run40 : Option (Grid 11) := box36647_14_gram237_run40Rows.map Grid.ofRows
private theorem box36647_14_gram237_run40_eq : (box36647_14_gram237_run32.bind (run row36647Orientation.signs 7 0x8140812080a940a990a840a8a098)) = box36647_14_gram237_run40 := by decide +kernel

private theorem box36647_14_gram237_run : box36647_14_gram235_right.bind (run row36647Orientation.signs 47 0x8140812080a940a990a840a8a098807390728742702171207254715470547083827374928742327082a980a9986472547054749290a1904182a686a4a964925472549154a06260525042405150217495a465a2654265a165216595646154) = box36647_14_gram237_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x8140812080a940a990a840a8a098807390728742702171207254715470547083827374928742327082a980a9986472547054749290a1904182a686a4a964925472549154a06260525042405150217495a465a2654265a165216595646154 box36647_14_gram237_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x8140812080a940a990a840a8a098807390728742702171207254715470547083827374928742327082a980a9986472547054749290a1904182a686a4a964925472549154a0626052504240515021 box36647_14_gram237_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x8140812080a940a990a840a8a098807390728742702171207254715470547083827374928742327082a980a9986472547054749290a1904182a686a4a964 box36647_14_gram237_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x8140812080a940a990a840a8a098807390728742702171207254715470547083827374928742327082a980a99864 box36647_14_gram237_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x8140812080a940a990a840a8a09880739072874270217120725471547054 box36647_14_gram237_run32_eq (box36647_14_gram237_run40_eq)))))

def box36647_14_gram237 : Tree 11 := .close 47 0x8140812080a940a990a840a8a098807390728742702171207254715470547083827374928742327082a980a9986472547054749290a1904182a686a4a964925472549154a06260525042405150217495a465a2654265a165216595646154
private theorem box36647_14_gram237_checked : box36647_14_gram237.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram235_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram237_run (by decide +kernel)

def box36647_14_gram235 : Tree 11 := .split 0 0x0 5 6 (65054350993799) box36647_14_gram236 box36647_14_gram237
private theorem box36647_14_gram235_checked : box36647_14_gram235.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram225_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram235_run box36647_14_gram235_left_eq box36647_14_gram235_right_eq box36647_14_gram236_checked box36647_14_gram237_checked

def box36647_14_gram225 : Tree 11 := .split 1 0x4251 4 6 (-188337404563329) box36647_14_gram226 box36647_14_gram235
private theorem box36647_14_gram225_checked : box36647_14_gram225.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram213_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram225_run box36647_14_gram225_left_eq box36647_14_gram225_right_eq box36647_14_gram226_checked box36647_14_gram235_checked

def box36647_14_gram213 : Tree 11 := .split 5 0x21a66154619491549564 4 5 (65054350993799) box36647_14_gram214 box36647_14_gram225
theorem box36647_14_gram213_checked : box36647_14_gram213.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram212_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram213_run box36647_14_gram213_left_eq box36647_14_gram213_right_eq box36647_14_gram214_checked box36647_14_gram225_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
