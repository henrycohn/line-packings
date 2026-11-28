module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.Bounds

/-! # Gram checks for row 8141 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8141_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram67_right.bind (run row8141Orientation.signs 8 0xb276b194b470b098b097749180919071))).map Grid.toRows)
private def box8141_15_gram85_run0 : Option (Grid 12) := box8141_15_gram85_run0Rows.map Grid.ofRows
private theorem box8141_15_gram85_run0_eq : (box8141_15_gram67_right.bind (run row8141Orientation.signs 8 0xb276b194b470b098b097749180919071)) = box8141_15_gram85_run0 := by decide +kernel

private theorem box8141_15_gram85_run : box8141_15_gram67_right.bind (run row8141Orientation.signs 8 0xb276b194b470b098b097749180919071) = box8141_15_gram85_run0 :=
  box8141_15_gram85_run0_eq

private def box8141_15_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram85_run0 0 0 1 7 (89245430930218) false).map Grid.toRows)
private def box8141_15_gram85_left : Option (Grid 12) := box8141_15_gram85_leftRows.map Grid.ofRows
private theorem box8141_15_gram85_left_eq : splitChild? row8141Orientation.signs box8141_15_gram85_run0 0 0 1 7 (89245430930218) false = box8141_15_gram85_left := by decide +kernel

private def box8141_15_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram85_run0 0 0 1 7 (89245430930218) true).map Grid.toRows)
private def box8141_15_gram85_right : Option (Grid 12) := box8141_15_gram85_rightRows.map Grid.ofRows
private theorem box8141_15_gram85_right_eq : splitChild? row8141Orientation.signs box8141_15_gram85_run0 0 0 1 7 (89245430930218) true = box8141_15_gram85_right := by decide +kernel

private def box8141_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram85_left.bind (run row8141Orientation.signs 13 0x8164509151906194924396b151b890b7b1974371b07190717031))).map Grid.toRows)
private def box8141_15_gram86_run0 : Option (Grid 12) := box8141_15_gram86_run0Rows.map Grid.ofRows
private theorem box8141_15_gram86_run0_eq : (box8141_15_gram85_left.bind (run row8141Orientation.signs 13 0x8164509151906194924396b151b890b7b1974371b07190717031)) = box8141_15_gram86_run0 := by decide +kernel

private theorem box8141_15_gram86_run : box8141_15_gram85_left.bind (run row8141Orientation.signs 13 0x8164509151906194924396b151b890b7b1974371b07190717031) = box8141_15_gram86_run0 :=
  box8141_15_gram86_run0_eq

private def box8141_15_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram86_run0 0 0 1 9 (120363432251267) false).map Grid.toRows)
private def box8141_15_gram86_left : Option (Grid 12) := box8141_15_gram86_leftRows.map Grid.ofRows
private theorem box8141_15_gram86_left_eq : splitChild? row8141Orientation.signs box8141_15_gram86_run0 0 0 1 9 (120363432251267) false = box8141_15_gram86_left := by decide +kernel

private def box8141_15_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram86_run0 0 0 1 9 (120363432251267) true).map Grid.toRows)
private def box8141_15_gram86_right : Option (Grid 12) := box8141_15_gram86_rightRows.map Grid.ofRows
private theorem box8141_15_gram86_right_eq : splitChild? row8141Orientation.signs box8141_15_gram86_run0 0 0 1 9 (120363432251267) true = box8141_15_gram86_right := by decide +kernel

private def box8141_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram86_left.bind (run row8141Orientation.signs 32 0x915292412170721072b942b6b2a592a5a2957295219551b292b17591a971b2615190a1702170752090b772b6b2a592a551b250b2b062a052a2b15091a971b2617261a1702170726072b6b2a5a09576b1a2b1a971a0716071b2612190a1b8519890b7a0956194a184816496b176b15091b0719251519021905198a1b5b1946194986496b1b49150919251964151902190))).map Grid.toRows)
private def box8141_15_gram87_run0 : Option (Grid 12) := box8141_15_gram87_run0Rows.map Grid.ofRows
private theorem box8141_15_gram87_run0_eq : (box8141_15_gram86_left.bind (run row8141Orientation.signs 32 0x915292412170721072b942b6b2a592a5a2957295219551b292b17591a971b2615190a1702170752090b772b6b2a592a551b250b2b062a052a2b15091a971b2617261a1702170726072b6b2a5a09576b1a2b1a971a0716071b2612190a1b8519890b7a0956194a184816496b176b15091b0719251519021905198a1b5b1946194986496b1b49150919251964151902190)) = box8141_15_gram87_run0 := by decide +kernel

private def box8141_15_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram87_run0.bind (run row8141Orientation.signs 32 0x915292412170721072b942b6b2a592a5a2957295219551b292b17591a971b2615190a1702170752090b772b6b2a592a551b250b2b062a052a2b15091a971b2617261a1702170726072b6b2a5a09576b1))).map Grid.toRows)
private def box8141_15_gram87_run32 : Option (Grid 12) := box8141_15_gram87_run32Rows.map Grid.ofRows
private theorem box8141_15_gram87_run32_eq : (box8141_15_gram87_run0.bind (run row8141Orientation.signs 32 0x915292412170721072b942b6b2a592a5a2957295219551b292b17591a971b2615190a1702170752090b772b6b2a592a551b250b2b062a052a2b15091a971b2617261a1702170726072b6b2a5a09576b1)) = box8141_15_gram87_run32 := by decide +kernel

private def box8141_15_gram87_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram87_run32.bind (run row8141Orientation.signs 8 0x915292412170721072b942b6b2a592a5))).map Grid.toRows)
private def box8141_15_gram87_run64 : Option (Grid 12) := box8141_15_gram87_run64Rows.map Grid.ofRows
private theorem box8141_15_gram87_run64_eq : (box8141_15_gram87_run32.bind (run row8141Orientation.signs 8 0x915292412170721072b942b6b2a592a5)) = box8141_15_gram87_run64 := by decide +kernel

private theorem box8141_15_gram87_run : box8141_15_gram86_left.bind (run row8141Orientation.signs 72 0x915292412170721072b942b6b2a592a5a2957295219551b292b17591a971b2615190a1702170752090b772b6b2a592a551b250b2b062a052a2b15091a971b2617261a1702170726072b6b2a5a09576b1a2b1a971a0716071b2612190a1b8519890b7a0956194a184816496b176b15091b0719251519021905198a1b5b1946194986496b1b49150919251964151902190) = box8141_15_gram87_run64 :=
  run_from_eq row8141Orientation.signs 32 40 0x915292412170721072b942b6b2a592a5a2957295219551b292b17591a971b2615190a1702170752090b772b6b2a592a551b250b2b062a052a2b15091a971b2617261a1702170726072b6b2a5a09576b1a2b1a971a0716071b2612190a1b8519890b7a0956194a184816496b176b15091b0719251519021905198a1b5b1946194986496b1b49150919251964151902190 box8141_15_gram87_run0_eq (run_from_eq row8141Orientation.signs 32 8 0x915292412170721072b942b6b2a592a5a2957295219551b292b17591a971b2615190a1702170752090b772b6b2a592a551b250b2b062a052a2b15091a971b2617261a1702170726072b6b2a5a09576b1 box8141_15_gram87_run32_eq (box8141_15_gram87_run64_eq))

def box8141_15_gram87 : Tree 12 := .close 72 0x915292412170721072b942b6b2a592a5a2957295219551b292b17591a971b2615190a1702170752090b772b6b2a592a551b250b2b062a052a2b15091a971b2617261a1702170726072b6b2a5a09576b1a2b1a971a0716071b2612190a1b8519890b7a0956194a184816496b176b15091b0719251519021905198a1b5b1946194986496b1b49150919251964151902190
private theorem box8141_15_gram87_checked : box8141_15_gram87.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram86_left = true :=
  Tree.checkToFrom_close_eq box8141_15_gram87_run (by decide +kernel)

private def box8141_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram86_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_15_gram88_run0 : Option (Grid 12) := box8141_15_gram88_run0Rows.map Grid.ofRows
private theorem box8141_15_gram88_run0_eq : (box8141_15_gram86_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_15_gram88_run0 := by decide +kernel

private theorem box8141_15_gram88_run : box8141_15_gram86_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_15_gram88_run0 :=
  box8141_15_gram88_run0_eq

def box8141_15_gram88 : Tree 12 := .close 1 0x9071
private theorem box8141_15_gram88_checked : box8141_15_gram88.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram86_right = true :=
  Tree.checkToFrom_close_eq box8141_15_gram88_run (by decide +kernel)

def box8141_15_gram86 : Tree 12 := .split 13 0x8164509151906194924396b151b890b7b1974371b07190717031 1 9 (120363432251267) box8141_15_gram87 box8141_15_gram88
private theorem box8141_15_gram86_checked : box8141_15_gram86.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram85_left = true :=
  Tree.checkToFrom_split_eq box8141_15_gram86_run box8141_15_gram86_left_eq box8141_15_gram86_right_eq box8141_15_gram87_checked box8141_15_gram88_checked

private def box8141_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram85_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_15_gram89_run0 : Option (Grid 12) := box8141_15_gram89_run0Rows.map Grid.ofRows
private theorem box8141_15_gram89_run0_eq : (box8141_15_gram85_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_15_gram89_run0 := by decide +kernel

private theorem box8141_15_gram89_run : box8141_15_gram85_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_15_gram89_run0 :=
  box8141_15_gram89_run0_eq

def box8141_15_gram89 : Tree 12 := .close 1 0x9071
private theorem box8141_15_gram89_checked : box8141_15_gram89.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram85_right = true :=
  Tree.checkToFrom_close_eq box8141_15_gram89_run (by decide +kernel)

def box8141_15_gram85 : Tree 12 := .split 8 0xb276b194b470b098b097749180919071 1 7 (89245430930218) box8141_15_gram86 box8141_15_gram89
theorem box8141_15_gram85_checked : box8141_15_gram85.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram67_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram85_run box8141_15_gram85_left_eq box8141_15_gram85_right_eq box8141_15_gram86_checked box8141_15_gram89_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
