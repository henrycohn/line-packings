module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box04.Bounds

/-! # Gram checks for row 27758 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_4_gram21_run : box27758_4_gram20_left.bind (run row27758Orientation.signs 0 0x0) = box27758_4_gram20_left :=
  run_from_zero row27758Orientation.signs 0 box27758_4_gram20_left

private def box27758_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram20_left 0 0 4 6 (-68282247473650) false).map Grid.toRows)
private def box27758_4_gram21_left : Option (Grid 12) := box27758_4_gram21_leftRows.map Grid.ofRows
private theorem box27758_4_gram21_left_eq : splitChild? row27758Orientation.signs box27758_4_gram20_left 0 0 4 6 (-68282247473650) false = box27758_4_gram21_left := by decide +kernel

private def box27758_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram20_left 0 0 4 6 (-68282247473650) true).map Grid.toRows)
private def box27758_4_gram21_right : Option (Grid 12) := box27758_4_gram21_rightRows.map Grid.ofRows
private theorem box27758_4_gram21_right_eq : splitChild? row27758Orientation.signs box27758_4_gram20_left 0 0 4 6 (-68282247473650) true = box27758_4_gram21_right := by decide +kernel

private theorem box27758_4_gram22_run : box27758_4_gram21_left.bind (run row27758Orientation.signs 0 0x0) = box27758_4_gram21_left :=
  run_from_zero row27758Orientation.signs 0 box27758_4_gram21_left

private def box27758_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram21_left 0 0 1 9 (87421111765109) false).map Grid.toRows)
private def box27758_4_gram22_left : Option (Grid 12) := box27758_4_gram22_leftRows.map Grid.ofRows
private theorem box27758_4_gram22_left_eq : splitChild? row27758Orientation.signs box27758_4_gram21_left 0 0 1 9 (87421111765109) false = box27758_4_gram22_left := by decide +kernel

private def box27758_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram21_left 0 0 1 9 (87421111765109) true).map Grid.toRows)
private def box27758_4_gram22_right : Option (Grid 12) := box27758_4_gram22_rightRows.map Grid.ofRows
private theorem box27758_4_gram22_right_eq : splitChild? row27758Orientation.signs box27758_4_gram21_left 0 0 1 9 (87421111765109) true = box27758_4_gram22_right := by decide +kernel

private def box27758_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram22_left.bind (run row27758Orientation.signs 10 0x7062769460947054905375915391509140919741))).map Grid.toRows)
private def box27758_4_gram23_run0 : Option (Grid 12) := box27758_4_gram23_run0Rows.map Grid.ofRows
private theorem box27758_4_gram23_run0_eq : (box27758_4_gram22_left.bind (run row27758Orientation.signs 10 0x7062769460947054905375915391509140919741)) = box27758_4_gram23_run0 := by decide +kernel

private theorem box27758_4_gram23_run : box27758_4_gram22_left.bind (run row27758Orientation.signs 10 0x7062769460947054905375915391509140919741) = box27758_4_gram23_run0 :=
  box27758_4_gram23_run0_eq

def box27758_4_gram23 : Tree 12 := .close 10 0x7062769460947054905375915391509140919741
private theorem box27758_4_gram23_checked : box27758_4_gram23.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box27758_4_gram23_run (by decide +kernel)

private def box27758_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram22_right.bind (run row27758Orientation.signs 5 0x40319053439150919541))).map Grid.toRows)
private def box27758_4_gram24_run0 : Option (Grid 12) := box27758_4_gram24_run0Rows.map Grid.ofRows
private theorem box27758_4_gram24_run0_eq : (box27758_4_gram22_right.bind (run row27758Orientation.signs 5 0x40319053439150919541)) = box27758_4_gram24_run0 := by decide +kernel

private theorem box27758_4_gram24_run : box27758_4_gram22_right.bind (run row27758Orientation.signs 5 0x40319053439150919541) = box27758_4_gram24_run0 :=
  box27758_4_gram24_run0_eq

private def box27758_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram24_run0 0 0 4 6 (-91174383340238) false).map Grid.toRows)
private def box27758_4_gram24_left : Option (Grid 12) := box27758_4_gram24_leftRows.map Grid.ofRows
private theorem box27758_4_gram24_left_eq : splitChild? row27758Orientation.signs box27758_4_gram24_run0 0 0 4 6 (-91174383340238) false = box27758_4_gram24_left := by decide +kernel

private def box27758_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram24_run0 0 0 4 6 (-91174383340238) true).map Grid.toRows)
private def box27758_4_gram24_right : Option (Grid 12) := box27758_4_gram24_rightRows.map Grid.ofRows
private theorem box27758_4_gram24_right_eq : splitChild? row27758Orientation.signs box27758_4_gram24_run0 0 0 4 6 (-91174383340238) true = box27758_4_gram24_right := by decide +kernel

private def box27758_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram24_left.bind (run row27758Orientation.signs 19 0x9764762070547591976476207054759197647620705475919764762070547062759160949764))).map Grid.toRows)
private def box27758_4_gram25_run0 : Option (Grid 12) := box27758_4_gram25_run0Rows.map Grid.ofRows
private theorem box27758_4_gram25_run0_eq : (box27758_4_gram24_left.bind (run row27758Orientation.signs 19 0x9764762070547591976476207054759197647620705475919764762070547062759160949764)) = box27758_4_gram25_run0 := by decide +kernel

private theorem box27758_4_gram25_run : box27758_4_gram24_left.bind (run row27758Orientation.signs 19 0x9764762070547591976476207054759197647620705475919764762070547062759160949764) = box27758_4_gram25_run0 :=
  box27758_4_gram25_run0_eq

private def box27758_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram25_run0 0 0 1 9 (107123436916453) false).map Grid.toRows)
private def box27758_4_gram25_left : Option (Grid 12) := box27758_4_gram25_leftRows.map Grid.ofRows
private theorem box27758_4_gram25_left_eq : splitChild? row27758Orientation.signs box27758_4_gram25_run0 0 0 1 9 (107123436916453) false = box27758_4_gram25_left := by decide +kernel

private def box27758_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram25_run0 0 0 1 9 (107123436916453) true).map Grid.toRows)
private def box27758_4_gram25_right : Option (Grid 12) := box27758_4_gram25_rightRows.map Grid.ofRows
private theorem box27758_4_gram25_right_eq : splitChild? row27758Orientation.signs box27758_4_gram25_run0 0 0 1 9 (107123436916453) true = box27758_4_gram25_right := by decide +kernel

private def box27758_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram25_left.bind (run row27758Orientation.signs 6 0x706276946094709197419031))).map Grid.toRows)
private def box27758_4_gram26_run0 : Option (Grid 12) := box27758_4_gram26_run0Rows.map Grid.ofRows
private theorem box27758_4_gram26_run0_eq : (box27758_4_gram25_left.bind (run row27758Orientation.signs 6 0x706276946094709197419031)) = box27758_4_gram26_run0 := by decide +kernel

private theorem box27758_4_gram26_run : box27758_4_gram25_left.bind (run row27758Orientation.signs 6 0x706276946094709197419031) = box27758_4_gram26_run0 :=
  box27758_4_gram26_run0_eq

def box27758_4_gram26 : Tree 12 := .close 6 0x706276946094709197419031
private theorem box27758_4_gram26_checked : box27758_4_gram26.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram25_left = true :=
  Tree.checkToFrom_close_eq box27758_4_gram26_run (by decide +kernel)

private def box27758_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram25_right.bind (run row27758Orientation.signs 20 0x40966072769497417194976476206094705490537062534140316094759143915091409195419031))).map Grid.toRows)
private def box27758_4_gram27_run0 : Option (Grid 12) := box27758_4_gram27_run0Rows.map Grid.ofRows
private theorem box27758_4_gram27_run0_eq : (box27758_4_gram25_right.bind (run row27758Orientation.signs 20 0x40966072769497417194976476206094705490537062534140316094759143915091409195419031)) = box27758_4_gram27_run0 := by decide +kernel

private theorem box27758_4_gram27_run : box27758_4_gram25_right.bind (run row27758Orientation.signs 20 0x40966072769497417194976476206094705490537062534140316094759143915091409195419031) = box27758_4_gram27_run0 :=
  box27758_4_gram27_run0_eq

def box27758_4_gram27 : Tree 12 := .close 20 0x40966072769497417194976476206094705490537062534140316094759143915091409195419031
private theorem box27758_4_gram27_checked : box27758_4_gram27.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram25_right = true :=
  Tree.checkToFrom_close_eq box27758_4_gram27_run (by decide +kernel)

def box27758_4_gram25 : Tree 12 := .split 19 0x9764762070547591976476207054759197647620705475919764762070547062759160949764 1 9 (107123436916453) box27758_4_gram26 box27758_4_gram27
private theorem box27758_4_gram25_checked : box27758_4_gram25.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram24_left = true :=
  Tree.checkToFrom_split_eq box27758_4_gram25_run box27758_4_gram25_left_eq box27758_4_gram25_right_eq box27758_4_gram26_checked box27758_4_gram27_checked

private theorem box27758_4_gram28_run : box27758_4_gram24_right.bind (run row27758Orientation.signs 0 0x0) = box27758_4_gram24_right :=
  run_from_zero row27758Orientation.signs 0 box27758_4_gram24_right

private def box27758_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram24_right 0 0 1 9 (107123436916453) false).map Grid.toRows)
private def box27758_4_gram28_left : Option (Grid 12) := box27758_4_gram28_leftRows.map Grid.ofRows
private theorem box27758_4_gram28_left_eq : splitChild? row27758Orientation.signs box27758_4_gram24_right 0 0 1 9 (107123436916453) false = box27758_4_gram28_left := by decide +kernel

private def box27758_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram24_right 0 0 1 9 (107123436916453) true).map Grid.toRows)
private def box27758_4_gram28_right : Option (Grid 12) := box27758_4_gram28_rightRows.map Grid.ofRows
private theorem box27758_4_gram28_right_eq : splitChild? row27758Orientation.signs box27758_4_gram24_right 0 0 1 9 (107123436916453) true = box27758_4_gram28_right := by decide +kernel

private def box27758_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram28_left.bind (run row27758Orientation.signs 32 0x97107194976470627632739132507694609497645273905360729741754132509540762052a6719465749764736470547591762070946094976470549053759197815341403176205210609470548193905375914391509197419541))).map Grid.toRows)
private def box27758_4_gram29_run0 : Option (Grid 12) := box27758_4_gram29_run0Rows.map Grid.ofRows
private theorem box27758_4_gram29_run0_eq : (box27758_4_gram28_left.bind (run row27758Orientation.signs 32 0x97107194976470627632739132507694609497645273905360729741754132509540762052a6719465749764736470547591762070946094976470549053759197815341403176205210609470548193905375914391509197419541)) = box27758_4_gram29_run0 := by decide +kernel

private def box27758_4_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram29_run0.bind (run row27758Orientation.signs 14 0x97107194976470627632739132507694609497645273905360729741))).map Grid.toRows)
private def box27758_4_gram29_run32 : Option (Grid 12) := box27758_4_gram29_run32Rows.map Grid.ofRows
private theorem box27758_4_gram29_run32_eq : (box27758_4_gram29_run0.bind (run row27758Orientation.signs 14 0x97107194976470627632739132507694609497645273905360729741)) = box27758_4_gram29_run32 := by decide +kernel

private theorem box27758_4_gram29_run : box27758_4_gram28_left.bind (run row27758Orientation.signs 46 0x97107194976470627632739132507694609497645273905360729741754132509540762052a6719465749764736470547591762070946094976470549053759197815341403176205210609470548193905375914391509197419541) = box27758_4_gram29_run32 :=
  run_from_eq row27758Orientation.signs 32 14 0x97107194976470627632739132507694609497645273905360729741754132509540762052a6719465749764736470547591762070946094976470549053759197815341403176205210609470548193905375914391509197419541 box27758_4_gram29_run0_eq (box27758_4_gram29_run32_eq)

def box27758_4_gram29 : Tree 12 := .close 46 0x97107194976470627632739132507694609497645273905360729741754132509540762052a6719465749764736470547591762070946094976470549053759197815341403176205210609470548193905375914391509197419541
private theorem box27758_4_gram29_checked : box27758_4_gram29.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram28_left = true :=
  Tree.checkToFrom_close_eq box27758_4_gram29_run (by decide +kernel)

private def box27758_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram28_right.bind (run row27758Orientation.signs 19 0x7054759197647620705470626094b58475848593905353415041403184938193439150919541))).map Grid.toRows)
private def box27758_4_gram30_run0 : Option (Grid 12) := box27758_4_gram30_run0Rows.map Grid.ofRows
private theorem box27758_4_gram30_run0_eq : (box27758_4_gram28_right.bind (run row27758Orientation.signs 19 0x7054759197647620705470626094b58475848593905353415041403184938193439150919541)) = box27758_4_gram30_run0 := by decide +kernel

private theorem box27758_4_gram30_run : box27758_4_gram28_right.bind (run row27758Orientation.signs 19 0x7054759197647620705470626094b58475848593905353415041403184938193439150919541) = box27758_4_gram30_run0 :=
  box27758_4_gram30_run0_eq

private def box27758_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram30_run0 0 0 4 6 (-79728315406944) false).map Grid.toRows)
private def box27758_4_gram30_left : Option (Grid 12) := box27758_4_gram30_leftRows.map Grid.ofRows
private theorem box27758_4_gram30_left_eq : splitChild? row27758Orientation.signs box27758_4_gram30_run0 0 0 4 6 (-79728315406944) false = box27758_4_gram30_left := by decide +kernel

private def box27758_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram30_run0 0 0 4 6 (-79728315406944) true).map Grid.toRows)
private def box27758_4_gram30_right : Option (Grid 12) := box27758_4_gram30_rightRows.map Grid.ofRows
private theorem box27758_4_gram30_right_eq : splitChild? row27758Orientation.signs box27758_4_gram30_run0 0 0 4 6 (-79728315406944) true = box27758_4_gram30_right := by decide +kernel

private def box27758_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram30_left.bind (run row27758Orientation.signs 23 0x41a5a185a184a841a45085baa861a061a841a4508695a1656574a461a0617620a1656574a0627062762061946094))).map Grid.toRows)
private def box27758_4_gram31_run0 : Option (Grid 12) := box27758_4_gram31_run0Rows.map Grid.ofRows
private theorem box27758_4_gram31_run0_eq : (box27758_4_gram30_left.bind (run row27758Orientation.signs 23 0x41a5a185a184a841a45085baa861a061a841a4508695a1656574a461a0617620a1656574a0627062762061946094)) = box27758_4_gram31_run0 := by decide +kernel

private theorem box27758_4_gram31_run : box27758_4_gram30_left.bind (run row27758Orientation.signs 23 0x41a5a185a184a841a45085baa861a061a841a4508695a1656574a461a0617620a1656574a0627062762061946094) = box27758_4_gram31_run0 :=
  box27758_4_gram31_run0_eq

def box27758_4_gram31 : Tree 12 := .close 23 0x41a5a185a184a841a45085baa861a061a841a4508695a1656574a461a0617620a1656574a0627062762061946094
private theorem box27758_4_gram31_checked : box27758_4_gram31.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram30_left = true :=
  Tree.checkToFrom_close_eq box27758_4_gram31_run (by decide +kernel)

private def box27758_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram30_right.bind (run row27758Orientation.signs 32 0x85a6a89686a5869565747632a841a950a450325085baa1656574736452737632a061a841a4503250a495a1656574736452737632a95032505273a0613250a16565747364527375913250762052a671946574527497647364a06270624260762061946094))).map Grid.toRows)
private def box27758_4_gram32_run0 : Option (Grid 12) := box27758_4_gram32_run0Rows.map Grid.ofRows
private theorem box27758_4_gram32_run0_eq : (box27758_4_gram30_right.bind (run row27758Orientation.signs 32 0x85a6a89686a5869565747632a841a950a450325085baa1656574736452737632a061a841a4503250a495a1656574736452737632a95032505273a0613250a16565747364527375913250762052a671946574527497647364a06270624260762061946094)) = box27758_4_gram32_run0 := by decide +kernel

private def box27758_4_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram32_run0.bind (run row27758Orientation.signs 18 0x85a6a89686a5869565747632a841a950a450325085baa1656574736452737632a061a841))).map Grid.toRows)
private def box27758_4_gram32_run32 : Option (Grid 12) := box27758_4_gram32_run32Rows.map Grid.ofRows
private theorem box27758_4_gram32_run32_eq : (box27758_4_gram32_run0.bind (run row27758Orientation.signs 18 0x85a6a89686a5869565747632a841a950a450325085baa1656574736452737632a061a841)) = box27758_4_gram32_run32 := by decide +kernel

private theorem box27758_4_gram32_run : box27758_4_gram30_right.bind (run row27758Orientation.signs 50 0x85a6a89686a5869565747632a841a950a450325085baa1656574736452737632a061a841a4503250a495a1656574736452737632a95032505273a0613250a16565747364527375913250762052a671946574527497647364a06270624260762061946094) = box27758_4_gram32_run32 :=
  run_from_eq row27758Orientation.signs 32 18 0x85a6a89686a5869565747632a841a950a450325085baa1656574736452737632a061a841a4503250a495a1656574736452737632a95032505273a0613250a16565747364527375913250762052a671946574527497647364a06270624260762061946094 box27758_4_gram32_run0_eq (box27758_4_gram32_run32_eq)

def box27758_4_gram32 : Tree 12 := .close 50 0x85a6a89686a5869565747632a841a950a450325085baa1656574736452737632a061a841a4503250a495a1656574736452737632a95032505273a0613250a16565747364527375913250762052a671946574527497647364a06270624260762061946094
private theorem box27758_4_gram32_checked : box27758_4_gram32.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram30_right = true :=
  Tree.checkToFrom_close_eq box27758_4_gram32_run (by decide +kernel)

def box27758_4_gram30 : Tree 12 := .split 19 0x7054759197647620705470626094b58475848593905353415041403184938193439150919541 4 6 (-79728315406944) box27758_4_gram31 box27758_4_gram32
private theorem box27758_4_gram30_checked : box27758_4_gram30.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram28_right = true :=
  Tree.checkToFrom_split_eq box27758_4_gram30_run box27758_4_gram30_left_eq box27758_4_gram30_right_eq box27758_4_gram31_checked box27758_4_gram32_checked

def box27758_4_gram28 : Tree 12 := .split 0 0x0 1 9 (107123436916453) box27758_4_gram29 box27758_4_gram30
private theorem box27758_4_gram28_checked : box27758_4_gram28.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram24_right = true :=
  Tree.checkToFrom_split_eq box27758_4_gram28_run box27758_4_gram28_left_eq box27758_4_gram28_right_eq box27758_4_gram29_checked box27758_4_gram30_checked

def box27758_4_gram24 : Tree 12 := .split 5 0x40319053439150919541 4 6 (-91174383340238) box27758_4_gram25 box27758_4_gram28
private theorem box27758_4_gram24_checked : box27758_4_gram24.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram22_right = true :=
  Tree.checkToFrom_split_eq box27758_4_gram24_run box27758_4_gram24_left_eq box27758_4_gram24_right_eq box27758_4_gram25_checked box27758_4_gram28_checked

def box27758_4_gram22 : Tree 12 := .split 0 0x0 1 9 (87421111765109) box27758_4_gram23 box27758_4_gram24
private theorem box27758_4_gram22_checked : box27758_4_gram22.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram21_left = true :=
  Tree.checkToFrom_split_eq box27758_4_gram22_run box27758_4_gram22_left_eq box27758_4_gram22_right_eq box27758_4_gram23_checked box27758_4_gram24_checked

private theorem box27758_4_gram33_run : box27758_4_gram21_right.bind (run row27758Orientation.signs 0 0x0) = box27758_4_gram21_right :=
  run_from_zero row27758Orientation.signs 0 box27758_4_gram21_right

private def box27758_4_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram21_right 0 0 1 9 (87421111765109) false).map Grid.toRows)
private def box27758_4_gram33_left : Option (Grid 12) := box27758_4_gram33_leftRows.map Grid.ofRows
private theorem box27758_4_gram33_left_eq : splitChild? row27758Orientation.signs box27758_4_gram21_right 0 0 1 9 (87421111765109) false = box27758_4_gram33_left := by decide +kernel

private def box27758_4_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram21_right 0 0 1 9 (87421111765109) true).map Grid.toRows)
private def box27758_4_gram33_right : Option (Grid 12) := box27758_4_gram33_rightRows.map Grid.ofRows
private theorem box27758_4_gram33_right_eq : splitChild? row27758Orientation.signs box27758_4_gram21_right 0 0 1 9 (87421111765109) true = box27758_4_gram33_right := by decide +kernel

private def box27758_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram33_left.bind (run row27758Orientation.signs 32 0xa896a051a95032505210a154a450a0512130732052a66594a1547054a0627591849150919781a4503250954052108593659381938093609391539053a062a0515341403182302130a1544391a4503250521052a686946594a495609391539053a062a05197415341a950954060939053a0624391809150919540609391539053a0515341403143915091))).map Grid.toRows)
private def box27758_4_gram34_run0 : Option (Grid 12) := box27758_4_gram34_run0Rows.map Grid.ofRows
private theorem box27758_4_gram34_run0_eq : (box27758_4_gram33_left.bind (run row27758Orientation.signs 32 0xa896a051a95032505210a154a450a0512130732052a66594a1547054a0627591849150919781a4503250954052108593659381938093609391539053a062a0515341403182302130a1544391a4503250521052a686946594a495609391539053a062a05197415341a950954060939053a0624391809150919540609391539053a0515341403143915091)) = box27758_4_gram34_run0 := by decide +kernel

private def box27758_4_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram34_run0.bind (run row27758Orientation.signs 32 0xa896a051a95032505210a154a450a0512130732052a66594a1547054a0627591849150919781a4503250954052108593659381938093609391539053a062a0515341403182302130a154))).map Grid.toRows)
private def box27758_4_gram34_run32 : Option (Grid 12) := box27758_4_gram34_run32Rows.map Grid.ofRows
private theorem box27758_4_gram34_run32_eq : (box27758_4_gram34_run0.bind (run row27758Orientation.signs 32 0xa896a051a95032505210a154a450a0512130732052a66594a1547054a0627591849150919781a4503250954052108593659381938093609391539053a062a0515341403182302130a154)) = box27758_4_gram34_run32 := by decide +kernel

private def box27758_4_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram34_run32.bind (run row27758Orientation.signs 5 0xa896a051a95032505210))).map Grid.toRows)
private def box27758_4_gram34_run64 : Option (Grid 12) := box27758_4_gram34_run64Rows.map Grid.ofRows
private theorem box27758_4_gram34_run64_eq : (box27758_4_gram34_run32.bind (run row27758Orientation.signs 5 0xa896a051a95032505210)) = box27758_4_gram34_run64 := by decide +kernel

private theorem box27758_4_gram34_run : box27758_4_gram33_left.bind (run row27758Orientation.signs 69 0xa896a051a95032505210a154a450a0512130732052a66594a1547054a0627591849150919781a4503250954052108593659381938093609391539053a062a0515341403182302130a1544391a4503250521052a686946594a495609391539053a062a05197415341a950954060939053a0624391809150919540609391539053a0515341403143915091) = box27758_4_gram34_run64 :=
  run_from_eq row27758Orientation.signs 32 37 0xa896a051a95032505210a154a450a0512130732052a66594a1547054a0627591849150919781a4503250954052108593659381938093609391539053a062a0515341403182302130a1544391a4503250521052a686946594a495609391539053a062a05197415341a950954060939053a0624391809150919540609391539053a0515341403143915091 box27758_4_gram34_run0_eq (run_from_eq row27758Orientation.signs 32 5 0xa896a051a95032505210a154a450a0512130732052a66594a1547054a0627591849150919781a4503250954052108593659381938093609391539053a062a0515341403182302130a154 box27758_4_gram34_run32_eq (box27758_4_gram34_run64_eq))

private def box27758_4_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram34_run64 0 0 4 6 (-45390111607062) false).map Grid.toRows)
private def box27758_4_gram34_left : Option (Grid 12) := box27758_4_gram34_leftRows.map Grid.ofRows
private theorem box27758_4_gram34_left_eq : splitChild? row27758Orientation.signs box27758_4_gram34_run64 0 0 4 6 (-45390111607062) false = box27758_4_gram34_left := by decide +kernel

private def box27758_4_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram34_run64 0 0 4 6 (-45390111607062) true).map Grid.toRows)
private def box27758_4_gram34_right : Option (Grid 12) := box27758_4_gram34_rightRows.map Grid.ofRows
private theorem box27758_4_gram34_right_eq : splitChild? row27758Orientation.signs box27758_4_gram34_run64 0 0 4 6 (-45390111607062) true = box27758_4_gram34_right := by decide +kernel

private def box27758_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram34_left.bind (run row27758Orientation.signs 32 0xa864865465a3a4818451a341a45085baa398a896a184a064a154b590a950a450b9a8a896a085b072a051a950a896a084a154a950a450a062a05186946094a154a450))).map Grid.toRows)
private def box27758_4_gram35_run0 : Option (Grid 12) := box27758_4_gram35_run0Rows.map Grid.ofRows
private theorem box27758_4_gram35_run0_eq : (box27758_4_gram34_left.bind (run row27758Orientation.signs 32 0xa864865465a3a4818451a341a45085baa398a896a184a064a154b590a950a450b9a8a896a085b072a051a950a896a084a154a950a450a062a05186946094a154a450)) = box27758_4_gram35_run0 := by decide +kernel

private def box27758_4_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram35_run0.bind (run row27758Orientation.signs 1 0xa864))).map Grid.toRows)
private def box27758_4_gram35_run32 : Option (Grid 12) := box27758_4_gram35_run32Rows.map Grid.ofRows
private theorem box27758_4_gram35_run32_eq : (box27758_4_gram35_run0.bind (run row27758Orientation.signs 1 0xa864)) = box27758_4_gram35_run32 := by decide +kernel

private theorem box27758_4_gram35_run : box27758_4_gram34_left.bind (run row27758Orientation.signs 33 0xa864865465a3a4818451a341a45085baa398a896a184a064a154b590a950a450b9a8a896a085b072a051a950a896a084a154a950a450a062a05186946094a154a450) = box27758_4_gram35_run32 :=
  run_from_eq row27758Orientation.signs 32 1 0xa864865465a3a4818451a341a45085baa398a896a184a064a154b590a950a450b9a8a896a085b072a051a950a896a084a154a950a450a062a05186946094a154a450 box27758_4_gram35_run0_eq (box27758_4_gram35_run32_eq)

def box27758_4_gram35 : Tree 12 := .close 33 0xa864865465a3a4818451a341a45085baa398a896a184a064a154b590a950a450b9a8a896a085b072a051a950a896a084a154a950a450a062a05186946094a154a450
private theorem box27758_4_gram35_checked : box27758_4_gram35.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram34_left = true :=
  Tree.checkToFrom_close_eq box27758_4_gram35_run (by decide +kernel)

private def box27758_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram34_right.bind (run row27758Orientation.signs 29 0x74657564765465a3a35276323250a398a296a86452735263a451925032505210a19852a6a896a986869465947364a15476424281a950a4502130))).map Grid.toRows)
private def box27758_4_gram36_run0 : Option (Grid 12) := box27758_4_gram36_run0Rows.map Grid.ofRows
private theorem box27758_4_gram36_run0_eq : (box27758_4_gram34_right.bind (run row27758Orientation.signs 29 0x74657564765465a3a35276323250a398a296a86452735263a451925032505210a19852a6a896a986869465947364a15476424281a950a4502130)) = box27758_4_gram36_run0 := by decide +kernel

private theorem box27758_4_gram36_run : box27758_4_gram34_right.bind (run row27758Orientation.signs 29 0x74657564765465a3a35276323250a398a296a86452735263a451925032505210a19852a6a896a986869465947364a15476424281a950a4502130) = box27758_4_gram36_run0 :=
  box27758_4_gram36_run0_eq

def box27758_4_gram36 : Tree 12 := .close 29 0x74657564765465a3a35276323250a398a296a86452735263a451925032505210a19852a6a896a986869465947364a15476424281a950a4502130
private theorem box27758_4_gram36_checked : box27758_4_gram36.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram34_right = true :=
  Tree.checkToFrom_close_eq box27758_4_gram36_run (by decide +kernel)

def box27758_4_gram34 : Tree 12 := .split 69 0xa896a051a95032505210a154a450a0512130732052a66594a1547054a0627591849150919781a4503250954052108593659381938093609391539053a062a0515341403182302130a1544391a4503250521052a686946594a495609391539053a062a05197415341a950954060939053a0624391809150919540609391539053a0515341403143915091 4 6 (-45390111607062) box27758_4_gram35 box27758_4_gram36
private theorem box27758_4_gram34_checked : box27758_4_gram34.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram33_left = true :=
  Tree.checkToFrom_split_eq box27758_4_gram34_run box27758_4_gram34_left_eq box27758_4_gram34_right_eq box27758_4_gram35_checked box27758_4_gram36_checked

private def box27758_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram33_right.bind (run row27758Orientation.signs 2 0x61934391))).map Grid.toRows)
private def box27758_4_gram37_run0 : Option (Grid 12) := box27758_4_gram37_run0Rows.map Grid.ofRows
private theorem box27758_4_gram37_run0_eq : (box27758_4_gram33_right.bind (run row27758Orientation.signs 2 0x61934391)) = box27758_4_gram37_run0 := by decide +kernel

private theorem box27758_4_gram37_run : box27758_4_gram33_right.bind (run row27758Orientation.signs 2 0x61934391) = box27758_4_gram37_run0 :=
  box27758_4_gram37_run0_eq

private def box27758_4_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram37_run0 0 0 4 6 (-45390111607062) false).map Grid.toRows)
private def box27758_4_gram37_left : Option (Grid 12) := box27758_4_gram37_leftRows.map Grid.ofRows
private theorem box27758_4_gram37_left_eq : splitChild? row27758Orientation.signs box27758_4_gram37_run0 0 0 4 6 (-45390111607062) false = box27758_4_gram37_left := by decide +kernel

private def box27758_4_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram37_run0 0 0 4 6 (-45390111607062) true).map Grid.toRows)
private def box27758_4_gram37_right : Option (Grid 12) := box27758_4_gram37_rightRows.map Grid.ofRows
private theorem box27758_4_gram37_right_eq : splitChild? row27758Orientation.signs box27758_4_gram37_run0 0 0 4 6 (-45390111607062) true = box27758_4_gram37_right := by decide +kernel

private theorem box27758_4_gram38_run : box27758_4_gram37_left.bind (run row27758Orientation.signs 0 0x0) = box27758_4_gram37_left :=
  run_from_zero row27758Orientation.signs 0 box27758_4_gram37_left

private def box27758_4_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram37_left 0 0 1 9 (107123436916453) false).map Grid.toRows)
private def box27758_4_gram38_left : Option (Grid 12) := box27758_4_gram38_leftRows.map Grid.ofRows
private theorem box27758_4_gram38_left_eq : splitChild? row27758Orientation.signs box27758_4_gram37_left 0 0 1 9 (107123436916453) false = box27758_4_gram38_left := by decide +kernel

private def box27758_4_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram37_left 0 0 1 9 (107123436916453) true).map Grid.toRows)
private def box27758_4_gram38_right : Option (Grid 12) := box27758_4_gram38_rightRows.map Grid.ofRows
private theorem box27758_4_gram38_right_eq : splitChild? row27758Orientation.signs box27758_4_gram37_left 0 0 1 9 (107123436916453) true = box27758_4_gram38_right := by decide +kernel

private def box27758_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram38_left.bind (run row27758Orientation.signs 32 0x85a6a89686a565747632a841a950a450a165657473647632a0513250619852a68695a16565747364a0627632759132507364859352735263763232509540976473645273526376323250527375913250619852a6a49586949764736465407620709460947054659390537591978153414031521061948193439150919541))).map Grid.toRows)
private def box27758_4_gram39_run0 : Option (Grid 12) := box27758_4_gram39_run0Rows.map Grid.ofRows
private theorem box27758_4_gram39_run0_eq : (box27758_4_gram38_left.bind (run row27758Orientation.signs 32 0x85a6a89686a565747632a841a950a450a165657473647632a0513250619852a68695a16565747364a0627632759132507364859352735263763232509540976473645273526376323250527375913250619852a6a49586949764736465407620709460947054659390537591978153414031521061948193439150919541)) = box27758_4_gram39_run0 := by decide +kernel

private def box27758_4_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram39_run0.bind (run row27758Orientation.signs 31 0x85a6a89686a565747632a841a950a450a165657473647632a0513250619852a68695a16565747364a0627632759132507364859352735263763232509540))).map Grid.toRows)
private def box27758_4_gram39_run32 : Option (Grid 12) := box27758_4_gram39_run32Rows.map Grid.ofRows
private theorem box27758_4_gram39_run32_eq : (box27758_4_gram39_run0.bind (run row27758Orientation.signs 31 0x85a6a89686a565747632a841a950a450a165657473647632a0513250619852a68695a16565747364a0627632759132507364859352735263763232509540)) = box27758_4_gram39_run32 := by decide +kernel

private theorem box27758_4_gram39_run : box27758_4_gram38_left.bind (run row27758Orientation.signs 63 0x85a6a89686a565747632a841a950a450a165657473647632a0513250619852a68695a16565747364a0627632759132507364859352735263763232509540976473645273526376323250527375913250619852a6a49586949764736465407620709460947054659390537591978153414031521061948193439150919541) = box27758_4_gram39_run32 :=
  run_from_eq row27758Orientation.signs 32 31 0x85a6a89686a565747632a841a950a450a165657473647632a0513250619852a68695a16565747364a0627632759132507364859352735263763232509540976473645273526376323250527375913250619852a6a49586949764736465407620709460947054659390537591978153414031521061948193439150919541 box27758_4_gram39_run0_eq (box27758_4_gram39_run32_eq)

def box27758_4_gram39 : Tree 12 := .close 63 0x85a6a89686a565747632a841a950a450a165657473647632a0513250619852a68695a16565747364a0627632759132507364859352735263763232509540976473645273526376323250527375913250619852a6a49586949764736465407620709460947054659390537591978153414031521061948193439150919541
private theorem box27758_4_gram39_checked : box27758_4_gram39.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram38_left = true :=
  Tree.checkToFrom_close_eq box27758_4_gram39_run (by decide +kernel)

private def box27758_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram38_right.bind (run row27758Orientation.signs 17 0x65406053a8956094b584859365939053874153415041403184938193439150919541))).map Grid.toRows)
private def box27758_4_gram40_run0 : Option (Grid 12) := box27758_4_gram40_run0Rows.map Grid.ofRows
private theorem box27758_4_gram40_run0_eq : (box27758_4_gram38_right.bind (run row27758Orientation.signs 17 0x65406053a8956094b584859365939053874153415041403184938193439150919541)) = box27758_4_gram40_run0 := by decide +kernel

private theorem box27758_4_gram40_run : box27758_4_gram38_right.bind (run row27758Orientation.signs 17 0x65406053a8956094b584859365939053874153415041403184938193439150919541) = box27758_4_gram40_run0 :=
  box27758_4_gram40_run0_eq

private def box27758_4_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram40_run0 0 0 4 6 (-56836179540356) false).map Grid.toRows)
private def box27758_4_gram40_left : Option (Grid 12) := box27758_4_gram40_leftRows.map Grid.ofRows
private theorem box27758_4_gram40_left_eq : splitChild? row27758Orientation.signs box27758_4_gram40_run0 0 0 4 6 (-56836179540356) false = box27758_4_gram40_left := by decide +kernel

private def box27758_4_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram40_run0 0 0 4 6 (-56836179540356) true).map Grid.toRows)
private def box27758_4_gram40_right : Option (Grid 12) := box27758_4_gram40_rightRows.map Grid.ofRows
private theorem box27758_4_gram40_right_eq : splitChild? row27758Orientation.signs box27758_4_gram40_run0 0 0 4 6 (-56836179540356) true = box27758_4_gram40_right := by decide +kernel

private def box27758_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram40_left.bind (run row27758Orientation.signs 26 0x65a3a398a98686a5a864a364a841a341a950a45085baa896a495a395a061a950a1656593a062a0616540a1658694639461946094))).map Grid.toRows)
private def box27758_4_gram41_run0 : Option (Grid 12) := box27758_4_gram41_run0Rows.map Grid.ofRows
private theorem box27758_4_gram41_run0_eq : (box27758_4_gram40_left.bind (run row27758Orientation.signs 26 0x65a3a398a98686a5a864a364a841a341a950a45085baa896a495a395a061a950a1656593a062a0616540a1658694639461946094)) = box27758_4_gram41_run0 := by decide +kernel

private theorem box27758_4_gram41_run : box27758_4_gram40_left.bind (run row27758Orientation.signs 26 0x65a3a398a98686a5a864a364a841a341a950a45085baa896a495a395a061a950a1656593a062a0616540a1658694639461946094) = box27758_4_gram41_run0 :=
  box27758_4_gram41_run0_eq

def box27758_4_gram41 : Tree 12 := .close 26 0x65a3a398a98686a5a864a364a841a341a950a45085baa896a495a395a061a950a1656593a062a0616540a1658694639461946094
private theorem box27758_4_gram41_checked : box27758_4_gram41.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram40_left = true :=
  Tree.checkToFrom_close_eq box27758_4_gram41_run (by decide +kernel)

private def box27758_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram40_right.bind (run row27758Orientation.signs 17 0x549395834351539885a6869465938493a871534165404396a1656394619460946540))).map Grid.toRows)
private def box27758_4_gram42_run0 : Option (Grid 12) := box27758_4_gram42_run0Rows.map Grid.ofRows
private theorem box27758_4_gram42_run0_eq : (box27758_4_gram40_right.bind (run row27758Orientation.signs 17 0x549395834351539885a6869465938493a871534165404396a1656394619460946540)) = box27758_4_gram42_run0 := by decide +kernel

private theorem box27758_4_gram42_run : box27758_4_gram40_right.bind (run row27758Orientation.signs 17 0x549395834351539885a6869465938493a871534165404396a1656394619460946540) = box27758_4_gram42_run0 :=
  box27758_4_gram42_run0_eq

def box27758_4_gram42 : Tree 12 := .close 17 0x549395834351539885a6869465938493a871534165404396a1656394619460946540
private theorem box27758_4_gram42_checked : box27758_4_gram42.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram40_right = true :=
  Tree.checkToFrom_close_eq box27758_4_gram42_run (by decide +kernel)

def box27758_4_gram40 : Tree 12 := .split 17 0x65406053a8956094b584859365939053874153415041403184938193439150919541 4 6 (-56836179540356) box27758_4_gram41 box27758_4_gram42
private theorem box27758_4_gram40_checked : box27758_4_gram40.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram38_right = true :=
  Tree.checkToFrom_split_eq box27758_4_gram40_run box27758_4_gram40_left_eq box27758_4_gram40_right_eq box27758_4_gram41_checked box27758_4_gram42_checked

def box27758_4_gram38 : Tree 12 := .split 0 0x0 1 9 (107123436916453) box27758_4_gram39 box27758_4_gram40
private theorem box27758_4_gram38_checked : box27758_4_gram38.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram37_left = true :=
  Tree.checkToFrom_split_eq box27758_4_gram38_run box27758_4_gram38_left_eq box27758_4_gram38_right_eq box27758_4_gram39_checked box27758_4_gram40_checked

private def box27758_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram37_right.bind (run row27758Orientation.signs 5 0x60946593534140314396))).map Grid.toRows)
private def box27758_4_gram43_run0 : Option (Grid 12) := box27758_4_gram43_run0Rows.map Grid.ofRows
private theorem box27758_4_gram43_run0_eq : (box27758_4_gram37_right.bind (run row27758Orientation.signs 5 0x60946593534140314396)) = box27758_4_gram43_run0 := by decide +kernel

private theorem box27758_4_gram43_run : box27758_4_gram37_right.bind (run row27758Orientation.signs 5 0x60946593534140314396) = box27758_4_gram43_run0 :=
  box27758_4_gram43_run0_eq

private def box27758_4_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram43_run0 0 0 1 9 (107123436916453) false).map Grid.toRows)
private def box27758_4_gram43_left : Option (Grid 12) := box27758_4_gram43_leftRows.map Grid.ofRows
private theorem box27758_4_gram43_left_eq : splitChild? row27758Orientation.signs box27758_4_gram43_run0 0 0 1 9 (107123436916453) false = box27758_4_gram43_left := by decide +kernel

private def box27758_4_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_4_gram43_run0 0 0 1 9 (107123436916453) true).map Grid.toRows)
private def box27758_4_gram43_right : Option (Grid 12) := box27758_4_gram43_rightRows.map Grid.ofRows
private theorem box27758_4_gram43_right_eq : splitChild? row27758Orientation.signs box27758_4_gram43_run0 0 0 1 9 (107123436916453) true = box27758_4_gram43_right := by decide +kernel

private def box27758_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram43_left.bind (run row27758Orientation.signs 27 0x85a686a5a8648593a8418541a450a495a165a062a06195406540a1656094618465939053605353414031654061988694819343915091))).map Grid.toRows)
private def box27758_4_gram44_run0 : Option (Grid 12) := box27758_4_gram44_run0Rows.map Grid.ofRows
private theorem box27758_4_gram44_run0_eq : (box27758_4_gram43_left.bind (run row27758Orientation.signs 27 0x85a686a5a8648593a8418541a450a495a165a062a06195406540a1656094618465939053605353414031654061988694819343915091)) = box27758_4_gram44_run0 := by decide +kernel

private theorem box27758_4_gram44_run : box27758_4_gram43_left.bind (run row27758Orientation.signs 27 0x85a686a5a8648593a8418541a450a495a165a062a06195406540a1656094618465939053605353414031654061988694819343915091) = box27758_4_gram44_run0 :=
  box27758_4_gram44_run0_eq

def box27758_4_gram44 : Tree 12 := .close 27 0x85a686a5a8648593a8418541a450a495a165a062a06195406540a1656094618465939053605353414031654061988694819343915091
private theorem box27758_4_gram44_checked : box27758_4_gram44.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram43_left = true :=
  Tree.checkToFrom_close_eq box27758_4_gram44_run (by decide +kernel)

private def box27758_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_4_gram43_right.bind (run row27758Orientation.signs 14 0x845343515341539885a6a89686948593659384936543539143919541))).map Grid.toRows)
private def box27758_4_gram45_run0 : Option (Grid 12) := box27758_4_gram45_run0Rows.map Grid.ofRows
private theorem box27758_4_gram45_run0_eq : (box27758_4_gram43_right.bind (run row27758Orientation.signs 14 0x845343515341539885a6a89686948593659384936543539143919541)) = box27758_4_gram45_run0 := by decide +kernel

private theorem box27758_4_gram45_run : box27758_4_gram43_right.bind (run row27758Orientation.signs 14 0x845343515341539885a6a89686948593659384936543539143919541) = box27758_4_gram45_run0 :=
  box27758_4_gram45_run0_eq

def box27758_4_gram45 : Tree 12 := .close 14 0x845343515341539885a6a89686948593659384936543539143919541
private theorem box27758_4_gram45_checked : box27758_4_gram45.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram43_right = true :=
  Tree.checkToFrom_close_eq box27758_4_gram45_run (by decide +kernel)

def box27758_4_gram43 : Tree 12 := .split 5 0x60946593534140314396 1 9 (107123436916453) box27758_4_gram44 box27758_4_gram45
private theorem box27758_4_gram43_checked : box27758_4_gram43.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram37_right = true :=
  Tree.checkToFrom_split_eq box27758_4_gram43_run box27758_4_gram43_left_eq box27758_4_gram43_right_eq box27758_4_gram44_checked box27758_4_gram45_checked

def box27758_4_gram37 : Tree 12 := .split 2 0x61934391 4 6 (-45390111607062) box27758_4_gram38 box27758_4_gram43
private theorem box27758_4_gram37_checked : box27758_4_gram37.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram33_right = true :=
  Tree.checkToFrom_split_eq box27758_4_gram37_run box27758_4_gram37_left_eq box27758_4_gram37_right_eq box27758_4_gram38_checked box27758_4_gram43_checked

def box27758_4_gram33 : Tree 12 := .split 0 0x0 1 9 (87421111765109) box27758_4_gram34 box27758_4_gram37
private theorem box27758_4_gram33_checked : box27758_4_gram33.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram21_right = true :=
  Tree.checkToFrom_split_eq box27758_4_gram33_run box27758_4_gram33_left_eq box27758_4_gram33_right_eq box27758_4_gram34_checked box27758_4_gram37_checked

def box27758_4_gram21 : Tree 12 := .split 0 0x0 4 6 (-68282247473650) box27758_4_gram22 box27758_4_gram33
theorem box27758_4_gram21_checked : box27758_4_gram21.checkToFrom row27758Orientation.signs (fun _ => false) box27758_4_gram20_left = true :=
  Tree.checkToFrom_split_eq box27758_4_gram21_run box27758_4_gram21_left_eq box27758_4_gram21_right_eq box27758_4_gram22_checked box27758_4_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
