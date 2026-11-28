module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19929Box14.Bounds

/-! # Gram checks for row 19929 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19929_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram11_left.bind (run row19929Orientation.signs 3 0x9087b0838073))).map Grid.toRows)
private def box19929_14_gram12_run0 : Option (Grid 12) := box19929_14_gram12_run0Rows.map Grid.ofRows
private theorem box19929_14_gram12_run0_eq : (box19929_14_gram11_left.bind (run row19929Orientation.signs 3 0x9087b0838073)) = box19929_14_gram12_run0 := by decide +kernel

private theorem box19929_14_gram12_run : box19929_14_gram11_left.bind (run row19929Orientation.signs 3 0x9087b0838073) = box19929_14_gram12_run0 :=
  box19929_14_gram12_run0_eq

private def box19929_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram12_run0 0 0 0 10 (-95348121778087) false).map Grid.toRows)
private def box19929_14_gram12_left : Option (Grid 12) := box19929_14_gram12_leftRows.map Grid.ofRows
private theorem box19929_14_gram12_left_eq : splitChild? row19929Orientation.signs box19929_14_gram12_run0 0 0 0 10 (-95348121778087) false = box19929_14_gram12_left := by decide +kernel

private def box19929_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram12_run0 0 0 0 10 (-95348121778087) true).map Grid.toRows)
private def box19929_14_gram12_right : Option (Grid 12) := box19929_14_gram12_rightRows.map Grid.ofRows
private theorem box19929_14_gram12_right_eq : splitChild? row19929Orientation.signs box19929_14_gram12_run0 0 0 0 10 (-95348121778087) true = box19929_14_gram12_right := by decide +kernel

private def box19929_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram12_left.bind (run row19929Orientation.signs 8 0xa08780a37083a38080a7a387a8b0a870))).map Grid.toRows)
private def box19929_14_gram13_run0 : Option (Grid 12) := box19929_14_gram13_run0Rows.map Grid.ofRows
private theorem box19929_14_gram13_run0_eq : (box19929_14_gram12_left.bind (run row19929Orientation.signs 8 0xa08780a37083a38080a7a387a8b0a870)) = box19929_14_gram13_run0 := by decide +kernel

private theorem box19929_14_gram13_run : box19929_14_gram12_left.bind (run row19929Orientation.signs 8 0xa08780a37083a38080a7a387a8b0a870) = box19929_14_gram13_run0 :=
  box19929_14_gram13_run0_eq

def box19929_14_gram13 : Tree 12 := .close 8 0xa08780a37083a38080a7a387a8b0a870
private theorem box19929_14_gram13_checked : box19929_14_gram13.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box19929_14_gram13_run (by decide +kernel)

private theorem box19929_14_gram14_run : box19929_14_gram12_right.bind (run row19929Orientation.signs 0 0x0) = box19929_14_gram12_right :=
  run_from_zero row19929Orientation.signs 0 box19929_14_gram12_right

private def box19929_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram12_right 0 0 0 7 (149706944116110) false).map Grid.toRows)
private def box19929_14_gram14_left : Option (Grid 12) := box19929_14_gram14_leftRows.map Grid.ofRows
private theorem box19929_14_gram14_left_eq : splitChild? row19929Orientation.signs box19929_14_gram12_right 0 0 0 7 (149706944116110) false = box19929_14_gram14_left := by decide +kernel

private def box19929_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram12_right 0 0 0 7 (149706944116110) true).map Grid.toRows)
private def box19929_14_gram14_right : Option (Grid 12) := box19929_14_gram14_rightRows.map Grid.ofRows
private theorem box19929_14_gram14_right_eq : splitChild? row19929Orientation.signs box19929_14_gram12_right 0 0 0 7 (149706944116110) true = box19929_14_gram14_right := by decide +kernel

private def box19929_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram14_left.bind (run row19929Orientation.signs 19 0x431040a660a4403164a043a06480a387a08760b2a8b084b0b0a8b083807343714071a8707130))).map Grid.toRows)
private def box19929_14_gram15_run0 : Option (Grid 12) := box19929_14_gram15_run0Rows.map Grid.ofRows
private theorem box19929_14_gram15_run0_eq : (box19929_14_gram14_left.bind (run row19929Orientation.signs 19 0x431040a660a4403164a043a06480a387a08760b2a8b084b0b0a8b083807343714071a8707130)) = box19929_14_gram15_run0 := by decide +kernel

private theorem box19929_14_gram15_run : box19929_14_gram14_left.bind (run row19929Orientation.signs 19 0x431040a660a4403164a043a06480a387a08760b2a8b084b0b0a8b083807343714071a8707130) = box19929_14_gram15_run0 :=
  box19929_14_gram15_run0_eq

def box19929_14_gram15 : Tree 12 := .close 19 0x431040a660a4403164a043a06480a387a08760b2a8b084b0b0a8b083807343714071a8707130
private theorem box19929_14_gram15_checked : box19929_14_gram15.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box19929_14_gram15_run (by decide +kernel)

private def box19929_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram14_right.bind (run row19929Orientation.signs 23 0x64a8a387b1879081408184719271a8b0618081307210b7a891749074a5b3b08380734371a870a370817072307130))).map Grid.toRows)
private def box19929_14_gram16_run0 : Option (Grid 12) := box19929_14_gram16_run0Rows.map Grid.ofRows
private theorem box19929_14_gram16_run0_eq : (box19929_14_gram14_right.bind (run row19929Orientation.signs 23 0x64a8a387b1879081408184719271a8b0618081307210b7a891749074a5b3b08380734371a870a370817072307130)) = box19929_14_gram16_run0 := by decide +kernel

private theorem box19929_14_gram16_run : box19929_14_gram14_right.bind (run row19929Orientation.signs 23 0x64a8a387b1879081408184719271a8b0618081307210b7a891749074a5b3b08380734371a870a370817072307130) = box19929_14_gram16_run0 :=
  box19929_14_gram16_run0_eq

private def box19929_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram16_run0 0 0 0 10 (-76861999686861) false).map Grid.toRows)
private def box19929_14_gram16_left : Option (Grid 12) := box19929_14_gram16_leftRows.map Grid.ofRows
private theorem box19929_14_gram16_left_eq : splitChild? row19929Orientation.signs box19929_14_gram16_run0 0 0 0 10 (-76861999686861) false = box19929_14_gram16_left := by decide +kernel

private def box19929_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19929Orientation.signs box19929_14_gram16_run0 0 0 0 10 (-76861999686861) true).map Grid.toRows)
private def box19929_14_gram16_right : Option (Grid 12) := box19929_14_gram16_rightRows.map Grid.ofRows
private theorem box19929_14_gram16_right_eq : splitChild? row19929Orientation.signs box19929_14_gram16_run0 0 0 0 10 (-76861999686861) true = box19929_14_gram16_right := by decide +kernel

private def box19929_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram16_left.bind (run row19929Orientation.signs 32 0xa0626031632163a032a06180a2602130632086b921a661a4a25360b2608186a032a0b98064806180a26086b990a661a4a5b3b253a25360b2608164b0b980b480a1806180a13086b9b9a8b3a8b0a8a38761a4a8b0b4a0a180a870a940a130))).map Grid.toRows)
private def box19929_14_gram17_run0 : Option (Grid 12) := box19929_14_gram17_run0Rows.map Grid.ofRows
private theorem box19929_14_gram17_run0_eq : (box19929_14_gram16_left.bind (run row19929Orientation.signs 32 0xa0626031632163a032a06180a2602130632086b921a661a4a25360b2608186a032a0b98064806180a26086b990a661a4a5b3b253a25360b2608164b0b980b480a1806180a13086b9b9a8b3a8b0a8a38761a4a8b0b4a0a180a870a940a130)) = box19929_14_gram17_run0 := by decide +kernel

private def box19929_14_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram17_run0.bind (run row19929Orientation.signs 15 0xa0626031632163a032a06180a2602130632086b921a661a4a25360b26081))).map Grid.toRows)
private def box19929_14_gram17_run32 : Option (Grid 12) := box19929_14_gram17_run32Rows.map Grid.ofRows
private theorem box19929_14_gram17_run32_eq : (box19929_14_gram17_run0.bind (run row19929Orientation.signs 15 0xa0626031632163a032a06180a2602130632086b921a661a4a25360b26081)) = box19929_14_gram17_run32 := by decide +kernel

private theorem box19929_14_gram17_run : box19929_14_gram16_left.bind (run row19929Orientation.signs 47 0xa0626031632163a032a06180a2602130632086b921a661a4a25360b2608186a032a0b98064806180a26086b990a661a4a5b3b253a25360b2608164b0b980b480a1806180a13086b9b9a8b3a8b0a8a38761a4a8b0b4a0a180a870a940a130) = box19929_14_gram17_run32 :=
  run_from_eq row19929Orientation.signs 32 15 0xa0626031632163a032a06180a2602130632086b921a661a4a25360b2608186a032a0b98064806180a26086b990a661a4a5b3b253a25360b2608164b0b980b480a1806180a13086b9b9a8b3a8b0a8a38761a4a8b0b4a0a180a870a940a130 box19929_14_gram17_run0_eq (box19929_14_gram17_run32_eq)

def box19929_14_gram17 : Tree 12 := .close 47 0xa0626031632163a032a06180a2602130632086b921a661a4a25360b2608186a032a0b98064806180a26086b990a661a4a5b3b253a25360b2608164b0b980b480a1806180a13086b9b9a8b3a8b0a8a38761a4a8b0b4a0a180a870a940a130
private theorem box19929_14_gram17_checked : box19929_14_gram17.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box19929_14_gram17_run (by decide +kernel)

private def box19929_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram16_right.bind (run row19929Orientation.signs 32 0x421042a640a621a460a4a2b3b25360a24271a2617261534154314031432176a043a032a06180a2607240213086b942a621a640a661a460a4a2b3b25360b2b062608186a064a032a0b98064806180a26086b961a460b2b0629062605260816471b96176a0618086b961a450a3605254a160816471b96176a0618086b9b18761a4a5b350a360526081b961a130b7a8a38761a4a5b350a3a870a370a130))).map Grid.toRows)
private def box19929_14_gram18_run0 : Option (Grid 12) := box19929_14_gram18_run0Rows.map Grid.ofRows
private theorem box19929_14_gram18_run0_eq : (box19929_14_gram16_right.bind (run row19929Orientation.signs 32 0x421042a640a621a460a4a2b3b25360a24271a2617261534154314031432176a043a032a06180a2607240213086b942a621a640a661a460a4a2b3b25360b2b062608186a064a032a0b98064806180a26086b961a460b2b0629062605260816471b96176a0618086b961a450a3605254a160816471b96176a0618086b9b18761a4a5b350a360526081b961a130b7a8a38761a4a5b350a3a870a370a130)) = box19929_14_gram18_run0 := by decide +kernel

private def box19929_14_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram18_run0.bind (run row19929Orientation.signs 32 0x421042a640a621a460a4a2b3b25360a24271a2617261534154314031432176a043a032a06180a2607240213086b942a621a640a661a460a4a2b3b25360b2b062608186a064a032a0b98064806180a26086b961a460b2b06290626052))).map Grid.toRows)
private def box19929_14_gram18_run32 : Option (Grid 12) := box19929_14_gram18_run32Rows.map Grid.ofRows
private theorem box19929_14_gram18_run32_eq : (box19929_14_gram18_run0.bind (run row19929Orientation.signs 32 0x421042a640a621a460a4a2b3b25360a24271a2617261534154314031432176a043a032a06180a2607240213086b942a621a640a661a460a4a2b3b25360b2b062608186a064a032a0b98064806180a26086b961a460b2b06290626052)) = box19929_14_gram18_run32 := by decide +kernel

private def box19929_14_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19929_14_gram18_run32.bind (run row19929Orientation.signs 14 0x421042a640a621a460a4a2b3b25360a24271a2617261534154314031))).map Grid.toRows)
private def box19929_14_gram18_run64 : Option (Grid 12) := box19929_14_gram18_run64Rows.map Grid.ofRows
private theorem box19929_14_gram18_run64_eq : (box19929_14_gram18_run32.bind (run row19929Orientation.signs 14 0x421042a640a621a460a4a2b3b25360a24271a2617261534154314031)) = box19929_14_gram18_run64 := by decide +kernel

private theorem box19929_14_gram18_run : box19929_14_gram16_right.bind (run row19929Orientation.signs 78 0x421042a640a621a460a4a2b3b25360a24271a2617261534154314031432176a043a032a06180a2607240213086b942a621a640a661a460a4a2b3b25360b2b062608186a064a032a0b98064806180a26086b961a460b2b0629062605260816471b96176a0618086b961a450a3605254a160816471b96176a0618086b9b18761a4a5b350a360526081b961a130b7a8a38761a4a5b350a3a870a370a130) = box19929_14_gram18_run64 :=
  run_from_eq row19929Orientation.signs 32 46 0x421042a640a621a460a4a2b3b25360a24271a2617261534154314031432176a043a032a06180a2607240213086b942a621a640a661a460a4a2b3b25360b2b062608186a064a032a0b98064806180a26086b961a460b2b0629062605260816471b96176a0618086b961a450a3605254a160816471b96176a0618086b9b18761a4a5b350a360526081b961a130b7a8a38761a4a5b350a3a870a370a130 box19929_14_gram18_run0_eq (run_from_eq row19929Orientation.signs 32 14 0x421042a640a621a460a4a2b3b25360a24271a2617261534154314031432176a043a032a06180a2607240213086b942a621a640a661a460a4a2b3b25360b2b062608186a064a032a0b98064806180a26086b961a460b2b06290626052 box19929_14_gram18_run32_eq (box19929_14_gram18_run64_eq))

def box19929_14_gram18 : Tree 12 := .close 78 0x421042a640a621a460a4a2b3b25360a24271a2617261534154314031432176a043a032a06180a2607240213086b942a621a640a661a460a4a2b3b25360b2b062608186a064a032a0b98064806180a26086b961a460b2b0629062605260816471b96176a0618086b961a450a3605254a160816471b96176a0618086b9b18761a4a5b350a360526081b961a130b7a8a38761a4a5b350a3a870a370a130
private theorem box19929_14_gram18_checked : box19929_14_gram18.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box19929_14_gram18_run (by decide +kernel)

def box19929_14_gram16 : Tree 12 := .split 23 0x64a8a387b1879081408184719271a8b0618081307210b7a891749074a5b3b08380734371a870a370817072307130 0 10 (-76861999686861) box19929_14_gram17 box19929_14_gram18
private theorem box19929_14_gram16_checked : box19929_14_gram16.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box19929_14_gram16_run box19929_14_gram16_left_eq box19929_14_gram16_right_eq box19929_14_gram17_checked box19929_14_gram18_checked

def box19929_14_gram14 : Tree 12 := .split 0 0x0 0 7 (149706944116110) box19929_14_gram15 box19929_14_gram16
private theorem box19929_14_gram14_checked : box19929_14_gram14.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box19929_14_gram14_run box19929_14_gram14_left_eq box19929_14_gram14_right_eq box19929_14_gram15_checked box19929_14_gram16_checked

def box19929_14_gram12 : Tree 12 := .split 3 0x9087b0838073 0 10 (-95348121778087) box19929_14_gram13 box19929_14_gram14
theorem box19929_14_gram12_checked : box19929_14_gram12.checkToFrom row19929Orientation.signs (fun _ => false) box19929_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box19929_14_gram12_run box19929_14_gram12_left_eq box19929_14_gram12_right_eq box19929_14_gram13_checked box19929_14_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
