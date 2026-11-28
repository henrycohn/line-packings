module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box11.Bounds

/-! # Gram checks for row 17149 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17149_11_gram31_run : box17149_11_gram3_right.bind (run row17149Orientation.signs 0 0x0) = box17149_11_gram3_right :=
  run_from_zero row17149Orientation.signs 0 box17149_11_gram3_right

private def box17149_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_11_gram3_right 0 0 5 6 (146873004055984) false).map Grid.toRows)
private def box17149_11_gram31_left : Option (Grid 12) := box17149_11_gram31_leftRows.map Grid.ofRows
private theorem box17149_11_gram31_left_eq : splitChild? row17149Orientation.signs box17149_11_gram3_right 0 0 5 6 (146873004055984) false = box17149_11_gram31_left := by decide +kernel

private def box17149_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_11_gram3_right 0 0 5 6 (146873004055984) true).map Grid.toRows)
private def box17149_11_gram31_right : Option (Grid 12) := box17149_11_gram31_rightRows.map Grid.ofRows
private theorem box17149_11_gram31_right_eq : splitChild? row17149Orientation.signs box17149_11_gram3_right 0 0 5 6 (146873004055984) true = box17149_11_gram31_right := by decide +kernel

private def box17149_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram31_left.bind (run row17149Orientation.signs 3 0x509694659265))).map Grid.toRows)
private def box17149_11_gram32_run0 : Option (Grid 12) := box17149_11_gram32_run0Rows.map Grid.ofRows
private theorem box17149_11_gram32_run0_eq : (box17149_11_gram31_left.bind (run row17149Orientation.signs 3 0x509694659265)) = box17149_11_gram32_run0 := by decide +kernel

private theorem box17149_11_gram32_run : box17149_11_gram31_left.bind (run row17149Orientation.signs 3 0x509694659265) = box17149_11_gram32_run0 :=
  box17149_11_gram32_run0_eq

private def box17149_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_11_gram32_run0 0 0 4 5 (94017899261326) false).map Grid.toRows)
private def box17149_11_gram32_left : Option (Grid 12) := box17149_11_gram32_leftRows.map Grid.ofRows
private theorem box17149_11_gram32_left_eq : splitChild? row17149Orientation.signs box17149_11_gram32_run0 0 0 4 5 (94017899261326) false = box17149_11_gram32_left := by decide +kernel

private def box17149_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_11_gram32_run0 0 0 4 5 (94017899261326) true).map Grid.toRows)
private def box17149_11_gram32_right : Option (Grid 12) := box17149_11_gram32_rightRows.map Grid.ofRows
private theorem box17149_11_gram32_right_eq : splitChild? row17149Orientation.signs box17149_11_gram32_run0 0 0 4 5 (94017899261326) true = box17149_11_gram32_right := by decide +kernel

private def box17149_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram32_left.bind (run row17149Orientation.signs 32 0x76a4a294407240319460431074a54072a5624031431071a4a294705491435042403194604310407274a5706576a4a562504274a5a294a5624021946021409465a294a564))).map Grid.toRows)
private def box17149_11_gram33_run0 : Option (Grid 12) := box17149_11_gram33_run0Rows.map Grid.ofRows
private theorem box17149_11_gram33_run0_eq : (box17149_11_gram32_left.bind (run row17149Orientation.signs 32 0x76a4a294407240319460431074a54072a5624031431071a4a294705491435042403194604310407274a5706576a4a562504274a5a294a5624021946021409465a294a564)) = box17149_11_gram33_run0 := by decide +kernel

private def box17149_11_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram33_run0.bind (run row17149Orientation.signs 2 0x76a4a294))).map Grid.toRows)
private def box17149_11_gram33_run32 : Option (Grid 12) := box17149_11_gram33_run32Rows.map Grid.ofRows
private theorem box17149_11_gram33_run32_eq : (box17149_11_gram33_run0.bind (run row17149Orientation.signs 2 0x76a4a294)) = box17149_11_gram33_run32 := by decide +kernel

private theorem box17149_11_gram33_run : box17149_11_gram32_left.bind (run row17149Orientation.signs 34 0x76a4a294407240319460431074a54072a5624031431071a4a294705491435042403194604310407274a5706576a4a562504274a5a294a5624021946021409465a294a564) = box17149_11_gram33_run32 :=
  run_from_eq row17149Orientation.signs 32 2 0x76a4a294407240319460431074a54072a5624031431071a4a294705491435042403194604310407274a5706576a4a562504274a5a294a5624021946021409465a294a564 box17149_11_gram33_run0_eq (box17149_11_gram33_run32_eq)

private def box17149_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_11_gram33_run32 0 0 5 6 (135055348439628) false).map Grid.toRows)
private def box17149_11_gram33_left : Option (Grid 12) := box17149_11_gram33_leftRows.map Grid.ofRows
private theorem box17149_11_gram33_left_eq : splitChild? row17149Orientation.signs box17149_11_gram33_run32 0 0 5 6 (135055348439628) false = box17149_11_gram33_left := by decide +kernel

private def box17149_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_11_gram33_run32 0 0 5 6 (135055348439628) true).map Grid.toRows)
private def box17149_11_gram33_right : Option (Grid 12) := box17149_11_gram33_rightRows.map Grid.ofRows
private theorem box17149_11_gram33_right_eq : splitChild? row17149Orientation.signs box17149_11_gram33_run32 0 0 5 6 (135055348439628) true = box17149_11_gram33_right := by decide +kernel

private def box17149_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram33_left.bind (run row17149Orientation.signs 32 0x4083806384b26382867280726072407276528642764263427042843275a1a57182714031324051402140a13071307420a3104310a097a387428774a65096507671a5976576a4a0943274b254974360724072756297427642734251427042843282714031a82194602140713074204310428774a571a576a4327440727562704284328271403121407130431051a974a571a576a43274a3644072756273427042403191a0431051a982a774a5706576a4a094a0724072a5627562403191a09460431074a576a4a294a094a0724072a5625142403132909460634043104296509674a5a29594659265a562756240314310))).map Grid.toRows)
private def box17149_11_gram34_run0 : Option (Grid 12) := box17149_11_gram34_run0Rows.map Grid.ofRows
private theorem box17149_11_gram34_run0_eq : (box17149_11_gram33_left.bind (run row17149Orientation.signs 32 0x4083806384b26382867280726072407276528642764263427042843275a1a57182714031324051402140a13071307420a3104310a097a387428774a65096507671a5976576a4a0943274b254974360724072756297427642734251427042843282714031a82194602140713074204310428774a571a576a4327440727562704284328271403121407130431051a974a571a576a43274a3644072756273427042403191a0431051a982a774a5706576a4a094a0724072a5627562403191a09460431074a576a4a294a094a0724072a5625142403132909460634043104296509674a5a29594659265a562756240314310)) = box17149_11_gram34_run0 := by decide +kernel

private def box17149_11_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram34_run0.bind (run row17149Orientation.signs 32 0x4083806384b26382867280726072407276528642764263427042843275a1a57182714031324051402140a13071307420a3104310a097a387428774a65096507671a5976576a4a0943274b254974360724072756297427642734251427042843282714031a82194602140713074204310428774a571a576a4327440727562704284328271403121407130431051a974a571a576a43274a3644072756273427042403191a0431051a982a774a5706576a4))).map Grid.toRows)
private def box17149_11_gram34_run32 : Option (Grid 12) := box17149_11_gram34_run32Rows.map Grid.ofRows
private theorem box17149_11_gram34_run32_eq : (box17149_11_gram34_run0.bind (run row17149Orientation.signs 32 0x4083806384b26382867280726072407276528642764263427042843275a1a57182714031324051402140a13071307420a3104310a097a387428774a65096507671a5976576a4a0943274b254974360724072756297427642734251427042843282714031a82194602140713074204310428774a571a576a4327440727562704284328271403121407130431051a974a571a576a43274a3644072756273427042403191a0431051a982a774a5706576a4)) = box17149_11_gram34_run32 := by decide +kernel

private def box17149_11_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram34_run32.bind (run row17149Orientation.signs 32 0x4083806384b26382867280726072407276528642764263427042843275a1a57182714031324051402140a13071307420a3104310a097a387428774a65096507671a5976576a4a0943274b254974360724072756297427642734251427042843282714031a82194602140713074204310))).map Grid.toRows)
private def box17149_11_gram34_run64 : Option (Grid 12) := box17149_11_gram34_run64Rows.map Grid.ofRows
private theorem box17149_11_gram34_run64_eq : (box17149_11_gram34_run32.bind (run row17149Orientation.signs 32 0x4083806384b26382867280726072407276528642764263427042843275a1a57182714031324051402140a13071307420a3104310a097a387428774a65096507671a5976576a4a0943274b254974360724072756297427642734251427042843282714031a82194602140713074204310)) = box17149_11_gram34_run64 := by decide +kernel

private def box17149_11_gram34_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram34_run64.bind (run row17149Orientation.signs 24 0x4083806384b26382867280726072407276528642764263427042843275a1a57182714031324051402140a13071307420))).map Grid.toRows)
private def box17149_11_gram34_run96 : Option (Grid 12) := box17149_11_gram34_run96Rows.map Grid.ofRows
private theorem box17149_11_gram34_run96_eq : (box17149_11_gram34_run64.bind (run row17149Orientation.signs 24 0x4083806384b26382867280726072407276528642764263427042843275a1a57182714031324051402140a13071307420)) = box17149_11_gram34_run96 := by decide +kernel

private theorem box17149_11_gram34_run : box17149_11_gram33_left.bind (run row17149Orientation.signs 120 0x4083806384b26382867280726072407276528642764263427042843275a1a57182714031324051402140a13071307420a3104310a097a387428774a65096507671a5976576a4a0943274b254974360724072756297427642734251427042843282714031a82194602140713074204310428774a571a576a4327440727562704284328271403121407130431051a974a571a576a43274a3644072756273427042403191a0431051a982a774a5706576a4a094a0724072a5627562403191a09460431074a576a4a294a094a0724072a5625142403132909460634043104296509674a5a29594659265a562756240314310) = box17149_11_gram34_run96 :=
  run_from_eq row17149Orientation.signs 32 88 0x4083806384b26382867280726072407276528642764263427042843275a1a57182714031324051402140a13071307420a3104310a097a387428774a65096507671a5976576a4a0943274b254974360724072756297427642734251427042843282714031a82194602140713074204310428774a571a576a4327440727562704284328271403121407130431051a974a571a576a43274a3644072756273427042403191a0431051a982a774a5706576a4a094a0724072a5627562403191a09460431074a576a4a294a094a0724072a5625142403132909460634043104296509674a5a29594659265a562756240314310 box17149_11_gram34_run0_eq (run_from_eq row17149Orientation.signs 32 56 0x4083806384b26382867280726072407276528642764263427042843275a1a57182714031324051402140a13071307420a3104310a097a387428774a65096507671a5976576a4a0943274b254974360724072756297427642734251427042843282714031a82194602140713074204310428774a571a576a4327440727562704284328271403121407130431051a974a571a576a43274a3644072756273427042403191a0431051a982a774a5706576a4 box17149_11_gram34_run32_eq (run_from_eq row17149Orientation.signs 32 24 0x4083806384b26382867280726072407276528642764263427042843275a1a57182714031324051402140a13071307420a3104310a097a387428774a65096507671a5976576a4a0943274b254974360724072756297427642734251427042843282714031a82194602140713074204310 box17149_11_gram34_run64_eq (box17149_11_gram34_run96_eq)))

def box17149_11_gram34 : Tree 12 := .close 120 0x4083806384b26382867280726072407276528642764263427042843275a1a57182714031324051402140a13071307420a3104310a097a387428774a65096507671a5976576a4a0943274b254974360724072756297427642734251427042843282714031a82194602140713074204310428774a571a576a4327440727562704284328271403121407130431051a974a571a576a43274a3644072756273427042403191a0431051a982a774a5706576a4a094a0724072a5627562403191a09460431074a576a4a294a094a0724072a5625142403132909460634043104296509674a5a29594659265a562756240314310
private theorem box17149_11_gram34_checked : box17149_11_gram34.checkToFrom row17149Orientation.signs (fun _ => false) box17149_11_gram33_left = true :=
  Tree.checkToFrom_close_eq box17149_11_gram34_run (by decide +kernel)

private def box17149_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram33_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_11_gram35_run0 : Option (Grid 12) := box17149_11_gram35_run0Rows.map Grid.ofRows
private theorem box17149_11_gram35_run0_eq : (box17149_11_gram33_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_11_gram35_run0 := by decide +kernel

private theorem box17149_11_gram35_run : box17149_11_gram33_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_11_gram35_run0 :=
  box17149_11_gram35_run0_eq

def box17149_11_gram35 : Tree 12 := .close 1 0x6054
private theorem box17149_11_gram35_checked : box17149_11_gram35.checkToFrom row17149Orientation.signs (fun _ => false) box17149_11_gram33_right = true :=
  Tree.checkToFrom_close_eq box17149_11_gram35_run (by decide +kernel)

def box17149_11_gram33 : Tree 12 := .split 34 0x76a4a294407240319460431074a54072a5624031431071a4a294705491435042403194604310407274a5706576a4a562504274a5a294a5624021946021409465a294a564 5 6 (135055348439628) box17149_11_gram34 box17149_11_gram35
private theorem box17149_11_gram33_checked : box17149_11_gram33.checkToFrom row17149Orientation.signs (fun _ => false) box17149_11_gram32_left = true :=
  Tree.checkToFrom_split_eq box17149_11_gram33_run box17149_11_gram33_left_eq box17149_11_gram33_right_eq box17149_11_gram34_checked box17149_11_gram35_checked

private def box17149_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram32_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_11_gram36_run0 : Option (Grid 12) := box17149_11_gram36_run0Rows.map Grid.ofRows
private theorem box17149_11_gram36_run0_eq : (box17149_11_gram32_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_11_gram36_run0 := by decide +kernel

private theorem box17149_11_gram36_run : box17149_11_gram32_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_11_gram36_run0 :=
  box17149_11_gram36_run0_eq

def box17149_11_gram36 : Tree 12 := .close 1 0x6054
private theorem box17149_11_gram36_checked : box17149_11_gram36.checkToFrom row17149Orientation.signs (fun _ => false) box17149_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box17149_11_gram36_run (by decide +kernel)

def box17149_11_gram32 : Tree 12 := .split 3 0x509694659265 4 5 (94017899261326) box17149_11_gram33 box17149_11_gram36
private theorem box17149_11_gram32_checked : box17149_11_gram32.checkToFrom row17149Orientation.signs (fun _ => false) box17149_11_gram31_left = true :=
  Tree.checkToFrom_split_eq box17149_11_gram32_run box17149_11_gram32_left_eq box17149_11_gram32_right_eq box17149_11_gram33_checked box17149_11_gram36_checked

private def box17149_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram31_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_11_gram37_run0 : Option (Grid 12) := box17149_11_gram37_run0Rows.map Grid.ofRows
private theorem box17149_11_gram37_run0_eq : (box17149_11_gram31_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_11_gram37_run0 := by decide +kernel

private theorem box17149_11_gram37_run : box17149_11_gram31_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_11_gram37_run0 :=
  box17149_11_gram37_run0_eq

def box17149_11_gram37 : Tree 12 := .close 1 0x6054
private theorem box17149_11_gram37_checked : box17149_11_gram37.checkToFrom row17149Orientation.signs (fun _ => false) box17149_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box17149_11_gram37_run (by decide +kernel)

def box17149_11_gram31 : Tree 12 := .split 0 0x0 5 6 (146873004055984) box17149_11_gram32 box17149_11_gram37
theorem box17149_11_gram31_checked : box17149_11_gram31.checkToFrom row17149Orientation.signs (fun _ => false) box17149_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box17149_11_gram31_run box17149_11_gram31_left_eq box17149_11_gram31_right_eq box17149_11_gram32_checked box17149_11_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
