module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.Bounds

/-! # Gram checks for row 27658 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_15_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram228_left.bind (run row27658Orientation.signs 14 0xb2909270b74097409540b083905353414031b3845471437150717310))).map Grid.toRows)
private def box27658_15_gram229_run0 : Option (Grid 12) := box27658_15_gram229_run0Rows.map Grid.ofRows
private theorem box27658_15_gram229_run0_eq : (box27658_15_gram228_left.bind (run row27658Orientation.signs 14 0xb2909270b74097409540b083905353414031b3845471437150717310)) = box27658_15_gram229_run0 := by decide +kernel

private theorem box27658_15_gram229_run : box27658_15_gram228_left.bind (run row27658Orientation.signs 14 0xb2909270b74097409540b083905353414031b3845471437150717310) = box27658_15_gram229_run0 :=
  box27658_15_gram229_run0_eq

private def box27658_15_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram229_run0 0 0 0 7 (118751127577176) false).map Grid.toRows)
private def box27658_15_gram229_left : Option (Grid 12) := box27658_15_gram229_leftRows.map Grid.ofRows
private theorem box27658_15_gram229_left_eq : splitChild? row27658Orientation.signs box27658_15_gram229_run0 0 0 0 7 (118751127577176) false = box27658_15_gram229_left := by decide +kernel

private def box27658_15_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram229_run0 0 0 0 7 (118751127577176) true).map Grid.toRows)
private def box27658_15_gram229_right : Option (Grid 12) := box27658_15_gram229_rightRows.map Grid.ofRows
private theorem box27658_15_gram229_right_eq : splitChild? row27658Orientation.signs box27658_15_gram229_run0 0 0 0 7 (118751127577176) true = box27658_15_gram229_right := by decide +kernel

private def box27658_15_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram229_left.bind (run row27658Orientation.signs 11 0x9540b1939053954090534031b3849174437197407310))).map Grid.toRows)
private def box27658_15_gram230_run0 : Option (Grid 12) := box27658_15_gram230_run0Rows.map Grid.ofRows
private theorem box27658_15_gram230_run0_eq : (box27658_15_gram229_left.bind (run row27658Orientation.signs 11 0x9540b1939053954090534031b3849174437197407310)) = box27658_15_gram230_run0 := by decide +kernel

private theorem box27658_15_gram230_run : box27658_15_gram229_left.bind (run row27658Orientation.signs 11 0x9540b1939053954090534031b3849174437197407310) = box27658_15_gram230_run0 :=
  box27658_15_gram230_run0_eq

private def box27658_15_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram230_run0 0 0 1 7 (-83255050666103) false).map Grid.toRows)
private def box27658_15_gram230_left : Option (Grid 12) := box27658_15_gram230_leftRows.map Grid.ofRows
private theorem box27658_15_gram230_left_eq : splitChild? row27658Orientation.signs box27658_15_gram230_run0 0 0 1 7 (-83255050666103) false = box27658_15_gram230_left := by decide +kernel

private def box27658_15_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram230_run0 0 0 1 7 (-83255050666103) true).map Grid.toRows)
private def box27658_15_gram230_right : Option (Grid 12) := box27658_15_gram230_rightRows.map Grid.ofRows
private theorem box27658_15_gram230_right_eq : splitChild? row27658Orientation.signs box27658_15_gram230_run0 0 0 1 7 (-83255050666103) true = box27658_15_gram230_right := by decide +kernel

private def box27658_15_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram230_left.bind (run row27658Orientation.signs 32 0xb2a5a265b284b593659395636352b4904270954065bab695b593b083657352739053b28153415041423140318270b5409540b384b084b0838073507390537632847154715371437150714071327021707310))).map Grid.toRows)
private def box27658_15_gram231_run0 : Option (Grid 12) := box27658_15_gram231_run0Rows.map Grid.ofRows
private theorem box27658_15_gram231_run0_eq : (box27658_15_gram230_left.bind (run row27658Orientation.signs 32 0xb2a5a265b284b593659395636352b4904270954065bab695b593b083657352739053b28153415041423140318270b5409540b384b084b0838073507390537632847154715371437150714071327021707310)) = box27658_15_gram231_run0 := by decide +kernel

private def box27658_15_gram231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram231_run0.bind (run row27658Orientation.signs 9 0xb2a5a265b284b593659395636352b4904270))).map Grid.toRows)
private def box27658_15_gram231_run32 : Option (Grid 12) := box27658_15_gram231_run32Rows.map Grid.ofRows
private theorem box27658_15_gram231_run32_eq : (box27658_15_gram231_run0.bind (run row27658Orientation.signs 9 0xb2a5a265b284b593659395636352b4904270)) = box27658_15_gram231_run32 := by decide +kernel

private theorem box27658_15_gram231_run : box27658_15_gram230_left.bind (run row27658Orientation.signs 41 0xb2a5a265b284b593659395636352b4904270954065bab695b593b083657352739053b28153415041423140318270b5409540b384b084b0838073507390537632847154715371437150714071327021707310) = box27658_15_gram231_run32 :=
  run_from_eq row27658Orientation.signs 32 9 0xb2a5a265b284b593659395636352b4904270954065bab695b593b083657352739053b28153415041423140318270b5409540b384b084b0838073507390537632847154715371437150714071327021707310 box27658_15_gram231_run0_eq (box27658_15_gram231_run32_eq)

def box27658_15_gram231 : Tree 12 := .close 41 0xb2a5a265b284b593659395636352b4904270954065bab695b593b083657352739053b28153415041423140318270b5409540b384b084b0838073507390537632847154715371437150714071327021707310
private theorem box27658_15_gram231_checked : box27658_15_gram231.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram230_left = true :=
  Tree.checkToFrom_close_eq box27658_15_gram231_run (by decide +kernel)

private def box27658_15_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram230_right.bind (run row27658Orientation.signs 18 0x9540b593905350319540a3959053b7815341504140319540b384b1848471547143715071))).map Grid.toRows)
private def box27658_15_gram232_run0 : Option (Grid 12) := box27658_15_gram232_run0Rows.map Grid.ofRows
private theorem box27658_15_gram232_run0_eq : (box27658_15_gram230_right.bind (run row27658Orientation.signs 18 0x9540b593905350319540a3959053b7815341504140319540b384b1848471547143715071)) = box27658_15_gram232_run0 := by decide +kernel

private theorem box27658_15_gram232_run : box27658_15_gram230_right.bind (run row27658Orientation.signs 18 0x9540b593905350319540a3959053b7815341504140319540b384b1848471547143715071) = box27658_15_gram232_run0 :=
  box27658_15_gram232_run0_eq

private def box27658_15_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram232_run0 0 0 0 7 (116359307140916) false).map Grid.toRows)
private def box27658_15_gram232_left : Option (Grid 12) := box27658_15_gram232_leftRows.map Grid.ofRows
private theorem box27658_15_gram232_left_eq : splitChild? row27658Orientation.signs box27658_15_gram232_run0 0 0 0 7 (116359307140916) false = box27658_15_gram232_left := by decide +kernel

private def box27658_15_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram232_run0 0 0 0 7 (116359307140916) true).map Grid.toRows)
private def box27658_15_gram232_right : Option (Grid 12) := box27658_15_gram232_rightRows.map Grid.ofRows
private theorem box27658_15_gram232_right_eq : splitChild? row27658Orientation.signs box27658_15_gram232_run0 0 0 0 7 (116359307140916) true = box27658_15_gram232_right := by decide +kernel

private def box27658_15_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram232_left.bind (run row27658Orientation.signs 15 0x65bab6952174b59365329870427097409540527340714231327021707310))).map Grid.toRows)
private def box27658_15_gram233_run0 : Option (Grid 12) := box27658_15_gram233_run0Rows.map Grid.ofRows
private theorem box27658_15_gram233_run0_eq : (box27658_15_gram232_left.bind (run row27658Orientation.signs 15 0x65bab6952174b59365329870427097409540527340714231327021707310)) = box27658_15_gram233_run0 := by decide +kernel

private theorem box27658_15_gram233_run : box27658_15_gram232_left.bind (run row27658Orientation.signs 15 0x65bab6952174b59365329870427097409540527340714231327021707310) = box27658_15_gram233_run0 :=
  box27658_15_gram233_run0_eq

private def box27658_15_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram233_run0 0 0 1 7 (-81401493587483) false).map Grid.toRows)
private def box27658_15_gram233_left : Option (Grid 12) := box27658_15_gram233_leftRows.map Grid.ofRows
private theorem box27658_15_gram233_left_eq : splitChild? row27658Orientation.signs box27658_15_gram233_run0 0 0 1 7 (-81401493587483) false = box27658_15_gram233_left := by decide +kernel

private def box27658_15_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram233_run0 0 0 1 7 (-81401493587483) true).map Grid.toRows)
private def box27658_15_gram233_right : Option (Grid 12) := box27658_15_gram233_rightRows.map Grid.ofRows
private theorem box27658_15_gram233_right_eq : splitChild? row27658Orientation.signs box27658_15_gram233_run0 0 0 1 7 (-81401493587483) true = box27658_15_gram233_right := by decide +kernel

private def box27658_15_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram233_left.bind (run row27658Orientation.signs 27 0x95625271927021709740954065bab5a6b6a5b6952174b59365739053534142709540b384507490537632547143715071407132707310))).map Grid.toRows)
private def box27658_15_gram234_run0 : Option (Grid 12) := box27658_15_gram234_run0Rows.map Grid.ofRows
private theorem box27658_15_gram234_run0_eq : (box27658_15_gram233_left.bind (run row27658Orientation.signs 27 0x95625271927021709740954065bab5a6b6a5b6952174b59365739053534142709540b384507490537632547143715071407132707310)) = box27658_15_gram234_run0 := by decide +kernel

private theorem box27658_15_gram234_run : box27658_15_gram233_left.bind (run row27658Orientation.signs 27 0x95625271927021709740954065bab5a6b6a5b6952174b59365739053534142709540b384507490537632547143715071407132707310) = box27658_15_gram234_run0 :=
  box27658_15_gram234_run0_eq

def box27658_15_gram234 : Tree 12 := .close 27 0x95625271927021709740954065bab5a6b6a5b6952174b59365739053534142709540b384507490537632547143715071407132707310
private theorem box27658_15_gram234_checked : box27658_15_gram234.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram233_left = true :=
  Tree.checkToFrom_close_eq box27658_15_gram234_run (by decide +kernel)

private def box27658_15_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram233_right.bind (run row27658Orientation.signs 32 0xb186b176b6a586b4b593b19364526152653286b1847164715341b6218621b3219540914065ba86b9b6a5b2a5b695a265b284b1845074b593b193987381739053914361528632763265326132b281847154715371437182715271427150714071327021707310))).map Grid.toRows)
private def box27658_15_gram235_run0 : Option (Grid 12) := box27658_15_gram235_run0Rows.map Grid.ofRows
private theorem box27658_15_gram235_run0_eq : (box27658_15_gram233_right.bind (run row27658Orientation.signs 32 0xb186b176b6a586b4b593b19364526152653286b1847164715341b6218621b3219540914065ba86b9b6a5b2a5b695a265b284b1845074b593b193987381739053914361528632763265326132b281847154715371437182715271427150714071327021707310)) = box27658_15_gram235_run0 := by decide +kernel

private def box27658_15_gram235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram235_run0.bind (run row27658Orientation.signs 19 0xb186b176b6a586b4b593b19364526152653286b1847164715341b6218621b3219540914065ba))).map Grid.toRows)
private def box27658_15_gram235_run32 : Option (Grid 12) := box27658_15_gram235_run32Rows.map Grid.ofRows
private theorem box27658_15_gram235_run32_eq : (box27658_15_gram235_run0.bind (run row27658Orientation.signs 19 0xb186b176b6a586b4b593b19364526152653286b1847164715341b6218621b3219540914065ba)) = box27658_15_gram235_run32 := by decide +kernel

private theorem box27658_15_gram235_run : box27658_15_gram233_right.bind (run row27658Orientation.signs 51 0xb186b176b6a586b4b593b19364526152653286b1847164715341b6218621b3219540914065ba86b9b6a5b2a5b695a265b284b1845074b593b193987381739053914361528632763265326132b281847154715371437182715271427150714071327021707310) = box27658_15_gram235_run32 :=
  run_from_eq row27658Orientation.signs 32 19 0xb186b176b6a586b4b593b19364526152653286b1847164715341b6218621b3219540914065ba86b9b6a5b2a5b695a265b284b1845074b593b193987381739053914361528632763265326132b281847154715371437182715271427150714071327021707310 box27658_15_gram235_run0_eq (box27658_15_gram235_run32_eq)

def box27658_15_gram235 : Tree 12 := .close 51 0xb186b176b6a586b4b593b19364526152653286b1847164715341b6218621b3219540914065ba86b9b6a5b2a5b695a265b284b1845074b593b193987381739053914361528632763265326132b281847154715371437182715271427150714071327021707310
private theorem box27658_15_gram235_checked : box27658_15_gram235.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram233_right = true :=
  Tree.checkToFrom_close_eq box27658_15_gram235_run (by decide +kernel)

def box27658_15_gram233 : Tree 12 := .split 15 0x65bab6952174b59365329870427097409540527340714231327021707310 1 7 (-81401493587483) box27658_15_gram234 box27658_15_gram235
private theorem box27658_15_gram233_checked : box27658_15_gram233.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram232_left = true :=
  Tree.checkToFrom_split_eq box27658_15_gram233_run box27658_15_gram233_left_eq box27658_15_gram233_right_eq box27658_15_gram234_checked box27658_15_gram235_checked

private def box27658_15_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram232_right.bind (run row27658Orientation.signs 32 0xa17676a5a1756175a76565a3a763a753a3b2b35263526132b28165baa3b9b5a6b296b176b6a56175a365a2659265b593b19376539253a952a35263526532a3219540914065bab5a6b6a5b695a265a1659174b5936573527392539053534150414031b59082709740954065bab695b384b084657352736173217380739053a15276324371827150714071327021707310))).map Grid.toRows)
private def box27658_15_gram236_run0 : Option (Grid 12) := box27658_15_gram236_run0Rows.map Grid.ofRows
private theorem box27658_15_gram236_run0_eq : (box27658_15_gram232_right.bind (run row27658Orientation.signs 32 0xa17676a5a1756175a76565a3a763a753a3b2b35263526132b28165baa3b9b5a6b296b176b6a56175a365a2659265b593b19376539253a952a35263526532a3219540914065bab5a6b6a5b695a265a1659174b5936573527392539053534150414031b59082709740954065bab695b384b084657352736173217380739053a15276324371827150714071327021707310)) = box27658_15_gram236_run0 := by decide +kernel

private def box27658_15_gram236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram236_run0.bind (run row27658Orientation.signs 32 0xa17676a5a1756175a76565a3a763a753a3b2b35263526132b28165baa3b9b5a6b296b176b6a56175a365a2659265b593b19376539253a952a35263526532a3219540914065bab5a6b6a5b695a265a165))).map Grid.toRows)
private def box27658_15_gram236_run32 : Option (Grid 12) := box27658_15_gram236_run32Rows.map Grid.ofRows
private theorem box27658_15_gram236_run32_eq : (box27658_15_gram236_run0.bind (run row27658Orientation.signs 32 0xa17676a5a1756175a76565a3a763a753a3b2b35263526132b28165baa3b9b5a6b296b176b6a56175a365a2659265b593b19376539253a952a35263526532a3219540914065bab5a6b6a5b695a265a165)) = box27658_15_gram236_run32 := by decide +kernel

private def box27658_15_gram236_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram236_run32.bind (run row27658Orientation.signs 8 0xa17676a5a1756175a76565a3a763a753))).map Grid.toRows)
private def box27658_15_gram236_run64 : Option (Grid 12) := box27658_15_gram236_run64Rows.map Grid.ofRows
private theorem box27658_15_gram236_run64_eq : (box27658_15_gram236_run32.bind (run row27658Orientation.signs 8 0xa17676a5a1756175a76565a3a763a753)) = box27658_15_gram236_run64 := by decide +kernel

private theorem box27658_15_gram236_run : box27658_15_gram232_right.bind (run row27658Orientation.signs 72 0xa17676a5a1756175a76565a3a763a753a3b2b35263526132b28165baa3b9b5a6b296b176b6a56175a365a2659265b593b19376539253a952a35263526532a3219540914065bab5a6b6a5b695a265a1659174b5936573527392539053534150414031b59082709740954065bab695b384b084657352736173217380739053a15276324371827150714071327021707310) = box27658_15_gram236_run64 :=
  run_from_eq row27658Orientation.signs 32 40 0xa17676a5a1756175a76565a3a763a753a3b2b35263526132b28165baa3b9b5a6b296b176b6a56175a365a2659265b593b19376539253a952a35263526532a3219540914065bab5a6b6a5b695a265a1659174b5936573527392539053534150414031b59082709740954065bab695b384b084657352736173217380739053a15276324371827150714071327021707310 box27658_15_gram236_run0_eq (run_from_eq row27658Orientation.signs 32 8 0xa17676a5a1756175a76565a3a763a753a3b2b35263526132b28165baa3b9b5a6b296b176b6a56175a365a2659265b593b19376539253a952a35263526532a3219540914065bab5a6b6a5b695a265a165 box27658_15_gram236_run32_eq (box27658_15_gram236_run64_eq))

def box27658_15_gram236 : Tree 12 := .close 72 0xa17676a5a1756175a76565a3a763a753a3b2b35263526132b28165baa3b9b5a6b296b176b6a56175a365a2659265b593b19376539253a952a35263526532a3219540914065bab5a6b6a5b695a265a1659174b5936573527392539053534150414031b59082709740954065bab695b384b084657352736173217380739053a15276324371827150714071327021707310
private theorem box27658_15_gram236_checked : box27658_15_gram236.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram232_right = true :=
  Tree.checkToFrom_close_eq box27658_15_gram236_run (by decide +kernel)

def box27658_15_gram232 : Tree 12 := .split 18 0x9540b593905350319540a3959053b7815341504140319540b384b1848471547143715071 0 7 (116359307140916) box27658_15_gram233 box27658_15_gram236
private theorem box27658_15_gram232_checked : box27658_15_gram232.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram230_right = true :=
  Tree.checkToFrom_split_eq box27658_15_gram232_run box27658_15_gram232_left_eq box27658_15_gram232_right_eq box27658_15_gram233_checked box27658_15_gram236_checked

def box27658_15_gram230 : Tree 12 := .split 11 0x9540b1939053954090534031b3849174437197407310 1 7 (-83255050666103) box27658_15_gram231 box27658_15_gram232
private theorem box27658_15_gram230_checked : box27658_15_gram230.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram229_left = true :=
  Tree.checkToFrom_split_eq box27658_15_gram230_run box27658_15_gram230_left_eq box27658_15_gram230_right_eq box27658_15_gram231_checked box27658_15_gram232_checked

private def box27658_15_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram229_right.bind (run row27658Orientation.signs 32 0xa76576a365a3a753a3b2b352a3526352b2818271b14065baa3b9b5a6b2a5b0a5a265a065b19381939873a0526052b67065baa9b6b5a6b6a5b695a2659174b59360525031b7409740b5409540914065bab695b084b593b08365735273905353415041403182709540b38421738073607390537632437150714071327021707310))).map Grid.toRows)
private def box27658_15_gram237_run0 : Option (Grid 12) := box27658_15_gram237_run0Rows.map Grid.ofRows
private theorem box27658_15_gram237_run0_eq : (box27658_15_gram229_right.bind (run row27658Orientation.signs 32 0xa76576a365a3a753a3b2b352a3526352b2818271b14065baa3b9b5a6b2a5b0a5a265a065b19381939873a0526052b67065baa9b6b5a6b6a5b695a2659174b59360525031b7409740b5409540914065bab695b084b593b08365735273905353415041403182709540b38421738073607390537632437150714071327021707310)) = box27658_15_gram237_run0 := by decide +kernel

private def box27658_15_gram237_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram237_run0.bind (run row27658Orientation.signs 32 0xa76576a365a3a753a3b2b352a3526352b2818271b14065baa3b9b5a6b2a5b0a5a265a065b19381939873a0526052b67065baa9b6b5a6b6a5b695a2659174b593))).map Grid.toRows)
private def box27658_15_gram237_run32 : Option (Grid 12) := box27658_15_gram237_run32Rows.map Grid.ofRows
private theorem box27658_15_gram237_run32_eq : (box27658_15_gram237_run0.bind (run row27658Orientation.signs 32 0xa76576a365a3a753a3b2b352a3526352b2818271b14065baa3b9b5a6b2a5b0a5a265a065b19381939873a0526052b67065baa9b6b5a6b6a5b695a2659174b593)) = box27658_15_gram237_run32 := by decide +kernel

private theorem box27658_15_gram237_run : box27658_15_gram229_right.bind (run row27658Orientation.signs 64 0xa76576a365a3a753a3b2b352a3526352b2818271b14065baa3b9b5a6b2a5b0a5a265a065b19381939873a0526052b67065baa9b6b5a6b6a5b695a2659174b59360525031b7409740b5409540914065bab695b084b593b08365735273905353415041403182709540b38421738073607390537632437150714071327021707310) = box27658_15_gram237_run32 :=
  run_from_eq row27658Orientation.signs 32 32 0xa76576a365a3a753a3b2b352a3526352b2818271b14065baa3b9b5a6b2a5b0a5a265a065b19381939873a0526052b67065baa9b6b5a6b6a5b695a2659174b59360525031b7409740b5409540914065bab695b084b593b08365735273905353415041403182709540b38421738073607390537632437150714071327021707310 box27658_15_gram237_run0_eq (box27658_15_gram237_run32_eq)

def box27658_15_gram237 : Tree 12 := .close 64 0xa76576a365a3a753a3b2b352a3526352b2818271b14065baa3b9b5a6b2a5b0a5a265a065b19381939873a0526052b67065baa9b6b5a6b6a5b695a2659174b59360525031b7409740b5409540914065bab695b084b593b08365735273905353415041403182709540b38421738073607390537632437150714071327021707310
private theorem box27658_15_gram237_checked : box27658_15_gram237.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram229_right = true :=
  Tree.checkToFrom_close_eq box27658_15_gram237_run (by decide +kernel)

def box27658_15_gram229 : Tree 12 := .split 14 0xb2909270b74097409540b083905353414031b3845471437150717310 0 7 (118751127577176) box27658_15_gram230 box27658_15_gram237
theorem box27658_15_gram229_checked : box27658_15_gram229.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram228_left = true :=
  Tree.checkToFrom_split_eq box27658_15_gram229_run box27658_15_gram229_left_eq box27658_15_gram229_right_eq box27658_15_gram230_checked box27658_15_gram237_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
