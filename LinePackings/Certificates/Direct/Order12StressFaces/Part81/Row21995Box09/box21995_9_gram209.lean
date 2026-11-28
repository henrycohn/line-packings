module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box09.Bounds

/-! # Gram checks for row 21995 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_9_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram161_right.bind (run row21995Orientation.signs 2 0x98b1b251))).map Grid.toRows)
private def box21995_9_gram209_run0 : Option (Grid 12) := box21995_9_gram209_run0Rows.map Grid.ofRows
private theorem box21995_9_gram209_run0_eq : (box21995_9_gram161_right.bind (run row21995Orientation.signs 2 0x98b1b251)) = box21995_9_gram209_run0 := by decide +kernel

private theorem box21995_9_gram209_run : box21995_9_gram161_right.bind (run row21995Orientation.signs 2 0x98b1b251) = box21995_9_gram209_run0 :=
  box21995_9_gram209_run0_eq

private def box21995_9_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram209_run0 0 0 0 5 (185989286465910) false).map Grid.toRows)
private def box21995_9_gram209_left : Option (Grid 12) := box21995_9_gram209_leftRows.map Grid.ofRows
private theorem box21995_9_gram209_left_eq : splitChild? row21995Orientation.signs box21995_9_gram209_run0 0 0 0 5 (185989286465910) false = box21995_9_gram209_left := by decide +kernel

private def box21995_9_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram209_run0 0 0 0 5 (185989286465910) true).map Grid.toRows)
private def box21995_9_gram209_right : Option (Grid 12) := box21995_9_gram209_rightRows.map Grid.ofRows
private theorem box21995_9_gram209_right_eq : splitChild? row21995Orientation.signs box21995_9_gram209_run0 0 0 0 5 (185989286465910) true = box21995_9_gram209_right := by decide +kernel

private def box21995_9_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram209_left.bind (run row21995Orientation.signs 11 0x321021303210a0b2703221303210b251b05121505310))).map Grid.toRows)
private def box21995_9_gram210_run0 : Option (Grid 12) := box21995_9_gram210_run0Rows.map Grid.ofRows
private theorem box21995_9_gram210_run0_eq : (box21995_9_gram209_left.bind (run row21995Orientation.signs 11 0x321021303210a0b2703221303210b251b05121505310)) = box21995_9_gram210_run0 := by decide +kernel

private theorem box21995_9_gram210_run : box21995_9_gram209_left.bind (run row21995Orientation.signs 11 0x321021303210a0b2703221303210b251b05121505310) = box21995_9_gram210_run0 :=
  box21995_9_gram210_run0_eq

private def box21995_9_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram210_run0 0 0 1 11 (149205463813218) false).map Grid.toRows)
private def box21995_9_gram210_left : Option (Grid 12) := box21995_9_gram210_leftRows.map Grid.ofRows
private theorem box21995_9_gram210_left_eq : splitChild? row21995Orientation.signs box21995_9_gram210_run0 0 0 1 11 (149205463813218) false = box21995_9_gram210_left := by decide +kernel

private def box21995_9_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram210_run0 0 0 1 11 (149205463813218) true).map Grid.toRows)
private def box21995_9_gram210_right : Option (Grid 12) := box21995_9_gram210_rightRows.map Grid.ofRows
private theorem box21995_9_gram210_right_eq : splitChild? row21995Orientation.signs box21995_9_gram210_run0 0 0 1 11 (149205463813218) true = box21995_9_gram210_right := by decide +kernel

private def box21995_9_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram210_left.bind (run row21995Orientation.signs 27 0x60b2b69060b2b69060b2b69060b2b69060b2b690b25360b2a091b310a1b9b253b09191b0b690b390b09191b0b09191b090b1b351b051))).map Grid.toRows)
private def box21995_9_gram211_run0 : Option (Grid 12) := box21995_9_gram211_run0Rows.map Grid.ofRows
private theorem box21995_9_gram211_run0_eq : (box21995_9_gram210_left.bind (run row21995Orientation.signs 27 0x60b2b69060b2b69060b2b69060b2b69060b2b690b25360b2a091b310a1b9b253b09191b0b690b390b09191b0b09191b090b1b351b051)) = box21995_9_gram211_run0 := by decide +kernel

private theorem box21995_9_gram211_run : box21995_9_gram210_left.bind (run row21995Orientation.signs 27 0x60b2b69060b2b69060b2b69060b2b69060b2b690b25360b2a091b310a1b9b253b09191b0b690b390b09191b0b09191b090b1b351b051) = box21995_9_gram211_run0 :=
  box21995_9_gram211_run0_eq

private def box21995_9_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram211_run0 0 0 0 5 (175242808594945) false).map Grid.toRows)
private def box21995_9_gram211_left : Option (Grid 12) := box21995_9_gram211_leftRows.map Grid.ofRows
private theorem box21995_9_gram211_left_eq : splitChild? row21995Orientation.signs box21995_9_gram211_run0 0 0 0 5 (175242808594945) false = box21995_9_gram211_left := by decide +kernel

private def box21995_9_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram211_run0 0 0 0 5 (175242808594945) true).map Grid.toRows)
private def box21995_9_gram211_right : Option (Grid 12) := box21995_9_gram211_rightRows.map Grid.ofRows
private theorem box21995_9_gram211_right_eq : splitChild? row21995Orientation.signs box21995_9_gram211_run0 0 0 0 5 (175242808594945) true = box21995_9_gram211_right := by decide +kernel

private def box21995_9_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram211_left.bind (run row21995Orientation.signs 32 0x749094709460974074ba70a997b8a097b7a4a094a06460b2b73298b17491b09140919781a6b091b0b690b490b390946081307120321074ba738598b38093b2537153705360b2b73290b1b351b251b051b46021505310))).map Grid.toRows)
private def box21995_9_gram212_run0 : Option (Grid 12) := box21995_9_gram212_run0Rows.map Grid.ofRows
private theorem box21995_9_gram212_run0_eq : (box21995_9_gram211_left.bind (run row21995Orientation.signs 32 0x749094709460974074ba70a997b8a097b7a4a094a06460b2b73298b17491b09140919781a6b091b0b690b490b390946081307120321074ba738598b38093b2537153705360b2b73290b1b351b251b051b46021505310)) = box21995_9_gram212_run0 := by decide +kernel

private def box21995_9_gram212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram212_run0.bind (run row21995Orientation.signs 11 0x749094709460974074ba70a997b8a097b7a4a094a064))).map Grid.toRows)
private def box21995_9_gram212_run32 : Option (Grid 12) := box21995_9_gram212_run32Rows.map Grid.ofRows
private theorem box21995_9_gram212_run32_eq : (box21995_9_gram212_run0.bind (run row21995Orientation.signs 11 0x749094709460974074ba70a997b8a097b7a4a094a064)) = box21995_9_gram212_run32 := by decide +kernel

private theorem box21995_9_gram212_run : box21995_9_gram211_left.bind (run row21995Orientation.signs 43 0x749094709460974074ba70a997b8a097b7a4a094a06460b2b73298b17491b09140919781a6b091b0b690b490b390946081307120321074ba738598b38093b2537153705360b2b73290b1b351b251b051b46021505310) = box21995_9_gram212_run32 :=
  run_from_eq row21995Orientation.signs 32 11 0x749094709460974074ba70a997b8a097b7a4a094a06460b2b73298b17491b09140919781a6b091b0b690b490b390946081307120321074ba738598b38093b2537153705360b2b73290b1b351b251b051b46021505310 box21995_9_gram212_run0_eq (box21995_9_gram212_run32_eq)

def box21995_9_gram212 : Tree 12 := .close 43 0x749094709460974074ba70a997b8a097b7a4a094a06460b2b73298b17491b09140919781a6b091b0b690b490b390946081307120321074ba738598b38093b2537153705360b2b73290b1b351b251b051b46021505310
private theorem box21995_9_gram212_checked : box21995_9_gram212.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram211_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram212_run (by decide +kernel)

private def box21995_9_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram211_right.bind (run row21995Orientation.signs 32 0x971071a970a997b891a7a097b7a471a4a194a094a164a064749194719741a6b0b6906190b460946074ba97b8a09798b360b2b732713291b0b690b460b7207120321097b8b398738598b3b253705360b2b732b351b251b051b690325021505310))).map Grid.toRows)
private def box21995_9_gram213_run0 : Option (Grid 12) := box21995_9_gram213_run0Rows.map Grid.ofRows
private theorem box21995_9_gram213_run0_eq : (box21995_9_gram211_right.bind (run row21995Orientation.signs 32 0x971071a970a997b891a7a097b7a471a4a194a094a164a064749194719741a6b0b6906190b460946074ba97b8a09798b360b2b732713291b0b690b460b7207120321097b8b398738598b3b253705360b2b732b351b251b051b690325021505310)) = box21995_9_gram213_run0 := by decide +kernel

private def box21995_9_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram213_run0.bind (run row21995Orientation.signs 16 0x971071a970a997b891a7a097b7a471a4a194a094a164a064749194719741a6b0))).map Grid.toRows)
private def box21995_9_gram213_run32 : Option (Grid 12) := box21995_9_gram213_run32Rows.map Grid.ofRows
private theorem box21995_9_gram213_run32_eq : (box21995_9_gram213_run0.bind (run row21995Orientation.signs 16 0x971071a970a997b891a7a097b7a471a4a194a094a164a064749194719741a6b0)) = box21995_9_gram213_run32 := by decide +kernel

private theorem box21995_9_gram213_run : box21995_9_gram211_right.bind (run row21995Orientation.signs 48 0x971071a970a997b891a7a097b7a471a4a194a094a164a064749194719741a6b0b6906190b460946074ba97b8a09798b360b2b732713291b0b690b460b7207120321097b8b398738598b3b253705360b2b732b351b251b051b690325021505310) = box21995_9_gram213_run32 :=
  run_from_eq row21995Orientation.signs 32 16 0x971071a970a997b891a7a097b7a471a4a194a094a164a064749194719741a6b0b6906190b460946074ba97b8a09798b360b2b732713291b0b690b460b7207120321097b8b398738598b3b253705360b2b732b351b251b051b690325021505310 box21995_9_gram213_run0_eq (box21995_9_gram213_run32_eq)

def box21995_9_gram213 : Tree 12 := .close 48 0x971071a970a997b891a7a097b7a471a4a194a094a164a064749194719741a6b0b6906190b460946074ba97b8a09798b360b2b732713291b0b690b460b7207120321097b8b398738598b3b253705360b2b732b351b251b051b690325021505310
private theorem box21995_9_gram213_checked : box21995_9_gram213.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram211_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram213_run (by decide +kernel)

def box21995_9_gram211 : Tree 12 := .split 27 0x60b2b69060b2b69060b2b69060b2b69060b2b690b25360b2a091b310a1b9b253b09191b0b690b390b09191b0b09191b090b1b351b051 0 5 (175242808594945) box21995_9_gram212 box21995_9_gram213
private theorem box21995_9_gram211_checked : box21995_9_gram211.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram210_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram211_run box21995_9_gram211_left_eq box21995_9_gram211_right_eq box21995_9_gram212_checked box21995_9_gram213_checked

private def box21995_9_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram210_right.bind (run row21995Orientation.signs 5 0x10b8809390b1b09191b0))).map Grid.toRows)
private def box21995_9_gram214_run0 : Option (Grid 12) := box21995_9_gram214_run0Rows.map Grid.ofRows
private theorem box21995_9_gram214_run0_eq : (box21995_9_gram210_right.bind (run row21995Orientation.signs 5 0x10b8809390b1b09191b0)) = box21995_9_gram214_run0 := by decide +kernel

private theorem box21995_9_gram214_run : box21995_9_gram210_right.bind (run row21995Orientation.signs 5 0x10b8809390b1b09191b0) = box21995_9_gram214_run0 :=
  box21995_9_gram214_run0_eq

def box21995_9_gram214 : Tree 12 := .close 5 0x10b8809390b1b09191b0
private theorem box21995_9_gram214_checked : box21995_9_gram214.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram210_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram214_run (by decide +kernel)

def box21995_9_gram210 : Tree 12 := .split 11 0x321021303210a0b2703221303210b251b05121505310 1 11 (149205463813218) box21995_9_gram211 box21995_9_gram214
private theorem box21995_9_gram210_checked : box21995_9_gram210.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram209_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram210_run box21995_9_gram210_left_eq box21995_9_gram210_right_eq box21995_9_gram211_checked box21995_9_gram214_checked

private def box21995_9_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram209_right.bind (run row21995Orientation.signs 4 0x3210738521535310))).map Grid.toRows)
private def box21995_9_gram215_run0 : Option (Grid 12) := box21995_9_gram215_run0Rows.map Grid.ofRows
private theorem box21995_9_gram215_run0_eq : (box21995_9_gram209_right.bind (run row21995Orientation.signs 4 0x3210738521535310)) = box21995_9_gram215_run0 := by decide +kernel

private theorem box21995_9_gram215_run : box21995_9_gram209_right.bind (run row21995Orientation.signs 4 0x3210738521535310) = box21995_9_gram215_run0 :=
  box21995_9_gram215_run0_eq

private def box21995_9_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram215_run0 0 0 1 11 (149205463813218) false).map Grid.toRows)
private def box21995_9_gram215_left : Option (Grid 12) := box21995_9_gram215_leftRows.map Grid.ofRows
private theorem box21995_9_gram215_left_eq : splitChild? row21995Orientation.signs box21995_9_gram215_run0 0 0 1 11 (149205463813218) false = box21995_9_gram215_left := by decide +kernel

private def box21995_9_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram215_run0 0 0 1 11 (149205463813218) true).map Grid.toRows)
private def box21995_9_gram215_right : Option (Grid 12) := box21995_9_gram215_rightRows.map Grid.ofRows
private theorem box21995_9_gram215_right_eq : splitChild? row21995Orientation.signs box21995_9_gram215_run0 0 0 1 11 (149205463813218) true = box21995_9_gram215_right := by decide +kernel

private def box21995_9_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram215_left.bind (run row21995Orientation.signs 4 0xb690b253b351b051))).map Grid.toRows)
private def box21995_9_gram216_run0 : Option (Grid 12) := box21995_9_gram216_run0Rows.map Grid.ofRows
private theorem box21995_9_gram216_run0_eq : (box21995_9_gram215_left.bind (run row21995Orientation.signs 4 0xb690b253b351b051)) = box21995_9_gram216_run0 := by decide +kernel

private theorem box21995_9_gram216_run : box21995_9_gram215_left.bind (run row21995Orientation.signs 4 0xb690b253b351b051) = box21995_9_gram216_run0 :=
  box21995_9_gram216_run0_eq

private def box21995_9_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram216_run0 0 0 0 5 (196735764336875) false).map Grid.toRows)
private def box21995_9_gram216_left : Option (Grid 12) := box21995_9_gram216_leftRows.map Grid.ofRows
private theorem box21995_9_gram216_left_eq : splitChild? row21995Orientation.signs box21995_9_gram216_run0 0 0 0 5 (196735764336875) false = box21995_9_gram216_left := by decide +kernel

private def box21995_9_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram216_run0 0 0 0 5 (196735764336875) true).map Grid.toRows)
private def box21995_9_gram216_right : Option (Grid 12) := box21995_9_gram216_rightRows.map Grid.ofRows
private theorem box21995_9_gram216_right_eq : splitChild? row21995Orientation.signs box21995_9_gram216_run0 0 0 0 5 (196735764336875) true = box21995_9_gram216_right := by decide +kernel

private def box21995_9_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram216_left.bind (run row21995Orientation.signs 32 0x2196917661a4a174a1649283764242b17491978182719741a6b0b6a0b4a0b690a64074baa197a09742967194a094a0649283978194718271b7519741a6b0b460946074baa097719460b27091409197819471b75197416190b460946074ba7194409197819471b690b460946074ba719460b2b73240919781b690b460946074ba7194b25360b2b7324091b690b460946074ba97b8b39898b3b25360b2b732b690b460b39898b3b25360b2b69060b291b0b690b72071203210a0b9b398738598b3b2537053703290b1b351b051325021505310))).map Grid.toRows)
private def box21995_9_gram217_run0 : Option (Grid 12) := box21995_9_gram217_run0Rows.map Grid.ofRows
private theorem box21995_9_gram217_run0_eq : (box21995_9_gram216_left.bind (run row21995Orientation.signs 32 0x2196917661a4a174a1649283764242b17491978182719741a6b0b6a0b4a0b690a64074baa197a09742967194a094a0649283978194718271b7519741a6b0b460946074baa097719460b27091409197819471b75197416190b460946074ba7194409197819471b690b460946074ba719460b2b73240919781b690b460946074ba7194b25360b2b7324091b690b460946074ba97b8b39898b3b25360b2b732b690b460b39898b3b25360b2b69060b291b0b690b72071203210a0b9b398738598b3b2537053703290b1b351b051325021505310)) = box21995_9_gram217_run0 := by decide +kernel

private def box21995_9_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram217_run0.bind (run row21995Orientation.signs 32 0x2196917661a4a174a1649283764242b17491978182719741a6b0b6a0b4a0b690a64074baa197a09742967194a094a0649283978194718271b7519741a6b0b460946074baa097719460b27091409197819471b75197416190b460946074ba7194409197819471b690b460946074ba719460b2b73240919781b690b460946074ba7194b25360b2b7324091b690b460946074ba))).map Grid.toRows)
private def box21995_9_gram217_run32 : Option (Grid 12) := box21995_9_gram217_run32Rows.map Grid.ofRows
private theorem box21995_9_gram217_run32_eq : (box21995_9_gram217_run0.bind (run row21995Orientation.signs 32 0x2196917661a4a174a1649283764242b17491978182719741a6b0b6a0b4a0b690a64074baa197a09742967194a094a0649283978194718271b7519741a6b0b460946074baa097719460b27091409197819471b75197416190b460946074ba7194409197819471b690b460946074ba719460b2b73240919781b690b460946074ba7194b25360b2b7324091b690b460946074ba)) = box21995_9_gram217_run32 := by decide +kernel

private def box21995_9_gram217_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram217_run32.bind (run row21995Orientation.signs 32 0x2196917661a4a174a1649283764242b17491978182719741a6b0b6a0b4a0b690a64074baa197a09742967194a094a0649283978194718271b7519741a6b0b460946074baa097719460b27091409197819471))).map Grid.toRows)
private def box21995_9_gram217_run64 : Option (Grid 12) := box21995_9_gram217_run64Rows.map Grid.ofRows
private theorem box21995_9_gram217_run64_eq : (box21995_9_gram217_run32.bind (run row21995Orientation.signs 32 0x2196917661a4a174a1649283764242b17491978182719741a6b0b6a0b4a0b690a64074baa197a09742967194a094a0649283978194718271b7519741a6b0b460946074baa097719460b27091409197819471)) = box21995_9_gram217_run64 := by decide +kernel

private def box21995_9_gram217_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram217_run64.bind (run row21995Orientation.signs 9 0x2196917661a4a174a1649283764242b17491))).map Grid.toRows)
private def box21995_9_gram217_run96 : Option (Grid 12) := box21995_9_gram217_run96Rows.map Grid.ofRows
private theorem box21995_9_gram217_run96_eq : (box21995_9_gram217_run64.bind (run row21995Orientation.signs 9 0x2196917661a4a174a1649283764242b17491)) = box21995_9_gram217_run96 := by decide +kernel

private theorem box21995_9_gram217_run : box21995_9_gram216_left.bind (run row21995Orientation.signs 105 0x2196917661a4a174a1649283764242b17491978182719741a6b0b6a0b4a0b690a64074baa197a09742967194a094a0649283978194718271b7519741a6b0b460946074baa097719460b27091409197819471b75197416190b460946074ba7194409197819471b690b460946074ba719460b2b73240919781b690b460946074ba7194b25360b2b7324091b690b460946074ba97b8b39898b3b25360b2b732b690b460b39898b3b25360b2b69060b291b0b690b72071203210a0b9b398738598b3b2537053703290b1b351b051325021505310) = box21995_9_gram217_run96 :=
  run_from_eq row21995Orientation.signs 32 73 0x2196917661a4a174a1649283764242b17491978182719741a6b0b6a0b4a0b690a64074baa197a09742967194a094a0649283978194718271b7519741a6b0b460946074baa097719460b27091409197819471b75197416190b460946074ba7194409197819471b690b460946074ba719460b2b73240919781b690b460946074ba7194b25360b2b7324091b690b460946074ba97b8b39898b3b25360b2b732b690b460b39898b3b25360b2b69060b291b0b690b72071203210a0b9b398738598b3b2537053703290b1b351b051325021505310 box21995_9_gram217_run0_eq (run_from_eq row21995Orientation.signs 32 41 0x2196917661a4a174a1649283764242b17491978182719741a6b0b6a0b4a0b690a64074baa197a09742967194a094a0649283978194718271b7519741a6b0b460946074baa097719460b27091409197819471b75197416190b460946074ba7194409197819471b690b460946074ba719460b2b73240919781b690b460946074ba7194b25360b2b7324091b690b460946074ba box21995_9_gram217_run32_eq (run_from_eq row21995Orientation.signs 32 9 0x2196917661a4a174a1649283764242b17491978182719741a6b0b6a0b4a0b690a64074baa197a09742967194a094a0649283978194718271b7519741a6b0b460946074baa097719460b27091409197819471 box21995_9_gram217_run64_eq (box21995_9_gram217_run96_eq)))

def box21995_9_gram217 : Tree 12 := .close 105 0x2196917661a4a174a1649283764242b17491978182719741a6b0b6a0b4a0b690a64074baa197a09742967194a094a0649283978194718271b7519741a6b0b460946074baa097719460b27091409197819471b75197416190b460946074ba7194409197819471b690b460946074ba719460b2b73240919781b690b460946074ba7194b25360b2b7324091b690b460946074ba97b8b39898b3b25360b2b732b690b460b39898b3b25360b2b69060b291b0b690b72071203210a0b9b398738598b3b2537053703290b1b351b051325021505310
private theorem box21995_9_gram217_checked : box21995_9_gram217.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram216_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram217_run (by decide +kernel)

private def box21995_9_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram216_right.bind (run row21995Orientation.signs 32 0x7462764242b176a0b4a0a6907690a64074ba70a9a09797a4a0947491a091409197819741b4609460712074baa0977194709460b24091b6907490b460946074ba97b898b360b2b7324091b690b4909460b7203210a1b9b39898b3b253215360b2703291b0b6903210b398738598b39083b2532153805360b2b351b051325021505310))).map Grid.toRows)
private def box21995_9_gram218_run0 : Option (Grid 12) := box21995_9_gram218_run0Rows.map Grid.ofRows
private theorem box21995_9_gram218_run0_eq : (box21995_9_gram216_right.bind (run row21995Orientation.signs 32 0x7462764242b176a0b4a0a6907690a64074ba70a9a09797a4a0947491a091409197819741b4609460712074baa0977194709460b24091b6907490b460946074ba97b898b360b2b7324091b690b4909460b7203210a1b9b39898b3b253215360b2703291b0b6903210b398738598b39083b2532153805360b2b351b051325021505310)) = box21995_9_gram218_run0 := by decide +kernel

private def box21995_9_gram218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram218_run0.bind (run row21995Orientation.signs 32 0x7462764242b176a0b4a0a6907690a64074ba70a9a09797a4a0947491a091409197819741b4609460712074baa0977194709460b24091b6907490b460946074ba97b8))).map Grid.toRows)
private def box21995_9_gram218_run32 : Option (Grid 12) := box21995_9_gram218_run32Rows.map Grid.ofRows
private theorem box21995_9_gram218_run32_eq : (box21995_9_gram218_run0.bind (run row21995Orientation.signs 32 0x7462764242b176a0b4a0a6907690a64074ba70a9a09797a4a0947491a091409197819741b4609460712074baa0977194709460b24091b6907490b460946074ba97b8)) = box21995_9_gram218_run32 := by decide +kernel

private def box21995_9_gram218_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram218_run32.bind (run row21995Orientation.signs 1 0x7462))).map Grid.toRows)
private def box21995_9_gram218_run64 : Option (Grid 12) := box21995_9_gram218_run64Rows.map Grid.ofRows
private theorem box21995_9_gram218_run64_eq : (box21995_9_gram218_run32.bind (run row21995Orientation.signs 1 0x7462)) = box21995_9_gram218_run64 := by decide +kernel

private theorem box21995_9_gram218_run : box21995_9_gram216_right.bind (run row21995Orientation.signs 65 0x7462764242b176a0b4a0a6907690a64074ba70a9a09797a4a0947491a091409197819741b4609460712074baa0977194709460b24091b6907490b460946074ba97b898b360b2b7324091b690b4909460b7203210a1b9b39898b3b253215360b2703291b0b6903210b398738598b39083b2532153805360b2b351b051325021505310) = box21995_9_gram218_run64 :=
  run_from_eq row21995Orientation.signs 32 33 0x7462764242b176a0b4a0a6907690a64074ba70a9a09797a4a0947491a091409197819741b4609460712074baa0977194709460b24091b6907490b460946074ba97b898b360b2b7324091b690b4909460b7203210a1b9b39898b3b253215360b2703291b0b6903210b398738598b39083b2532153805360b2b351b051325021505310 box21995_9_gram218_run0_eq (run_from_eq row21995Orientation.signs 32 1 0x7462764242b176a0b4a0a6907690a64074ba70a9a09797a4a0947491a091409197819741b4609460712074baa0977194709460b24091b6907490b460946074ba97b8 box21995_9_gram218_run32_eq (box21995_9_gram218_run64_eq))

def box21995_9_gram218 : Tree 12 := .close 65 0x7462764242b176a0b4a0a6907690a64074ba70a9a09797a4a0947491a091409197819741b4609460712074baa0977194709460b24091b6907490b460946074ba97b898b360b2b7324091b690b4909460b7203210a1b9b39898b3b253215360b2703291b0b6903210b398738598b39083b2532153805360b2b351b051325021505310
private theorem box21995_9_gram218_checked : box21995_9_gram218.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram216_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram218_run (by decide +kernel)

def box21995_9_gram216 : Tree 12 := .split 4 0xb690b253b351b051 0 5 (196735764336875) box21995_9_gram217 box21995_9_gram218
private theorem box21995_9_gram216_checked : box21995_9_gram216.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram215_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram216_run box21995_9_gram216_left_eq box21995_9_gram216_right_eq box21995_9_gram217_checked box21995_9_gram218_checked

private def box21995_9_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram215_right.bind (run row21995Orientation.signs 3 0xb031b39898b1))).map Grid.toRows)
private def box21995_9_gram219_run0 : Option (Grid 12) := box21995_9_gram219_run0Rows.map Grid.ofRows
private theorem box21995_9_gram219_run0_eq : (box21995_9_gram215_right.bind (run row21995Orientation.signs 3 0xb031b39898b1)) = box21995_9_gram219_run0 := by decide +kernel

private theorem box21995_9_gram219_run : box21995_9_gram215_right.bind (run row21995Orientation.signs 3 0xb031b39898b1) = box21995_9_gram219_run0 :=
  box21995_9_gram219_run0_eq

def box21995_9_gram219 : Tree 12 := .close 3 0xb031b39898b1
private theorem box21995_9_gram219_checked : box21995_9_gram219.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram215_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram219_run (by decide +kernel)

def box21995_9_gram215 : Tree 12 := .split 4 0x3210738521535310 1 11 (149205463813218) box21995_9_gram216 box21995_9_gram219
private theorem box21995_9_gram215_checked : box21995_9_gram215.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram209_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram215_run box21995_9_gram215_left_eq box21995_9_gram215_right_eq box21995_9_gram216_checked box21995_9_gram219_checked

def box21995_9_gram209 : Tree 12 := .split 2 0x98b1b251 0 5 (185989286465910) box21995_9_gram210 box21995_9_gram215
theorem box21995_9_gram209_checked : box21995_9_gram209.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram161_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram209_run box21995_9_gram209_left_eq box21995_9_gram209_right_eq box21995_9_gram210_checked box21995_9_gram215_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
