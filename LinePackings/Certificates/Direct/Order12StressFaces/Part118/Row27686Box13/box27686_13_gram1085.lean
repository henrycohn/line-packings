module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_13_gram1085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1053_right.bind (run row27686Orientation.signs 2 0x32717531))).map Grid.toRows)
private def box27686_13_gram1085_run0 : Option (Grid 12) := box27686_13_gram1085_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1085_run0_eq : (box27686_13_gram1053_right.bind (run row27686Orientation.signs 2 0x32717531)) = box27686_13_gram1085_run0 := by decide +kernel

private theorem box27686_13_gram1085_run : box27686_13_gram1053_right.bind (run row27686Orientation.signs 2 0x32717531) = box27686_13_gram1085_run0 :=
  box27686_13_gram1085_run0_eq

private def box27686_13_gram1085_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1085_run0 0 0 1 7 (-90268420643306) false).map Grid.toRows)
private def box27686_13_gram1085_left : Option (Grid 12) := box27686_13_gram1085_leftRows.map Grid.ofRows
private theorem box27686_13_gram1085_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1085_run0 0 0 1 7 (-90268420643306) false = box27686_13_gram1085_left := by decide +kernel

private def box27686_13_gram1085_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1085_run0 0 0 1 7 (-90268420643306) true).map Grid.toRows)
private def box27686_13_gram1085_right : Option (Grid 12) := box27686_13_gram1085_rightRows.map Grid.ofRows
private theorem box27686_13_gram1085_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1085_run0 0 0 1 7 (-90268420643306) true = box27686_13_gram1085_right := by decide +kernel

private def box27686_13_gram1086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1085_left.bind (run row27686Orientation.signs 3 0xa17575a17531))).map Grid.toRows)
private def box27686_13_gram1086_run0 : Option (Grid 12) := box27686_13_gram1086_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1086_run0_eq : (box27686_13_gram1085_left.bind (run row27686Orientation.signs 3 0xa17575a17531)) = box27686_13_gram1086_run0 := by decide +kernel

private theorem box27686_13_gram1086_run : box27686_13_gram1085_left.bind (run row27686Orientation.signs 3 0xa17575a17531) = box27686_13_gram1086_run0 :=
  box27686_13_gram1086_run0_eq

def box27686_13_gram1086 : Tree 12 := .close 3 0xa17575a17531
private theorem box27686_13_gram1086_checked : box27686_13_gram1086.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1085_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1086_run (by decide +kernel)

private def box27686_13_gram1087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1085_right.bind (run row27686Orientation.signs 3 0x543143718731))).map Grid.toRows)
private def box27686_13_gram1087_run0 : Option (Grid 12) := box27686_13_gram1087_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1087_run0_eq : (box27686_13_gram1085_right.bind (run row27686Orientation.signs 3 0x543143718731)) = box27686_13_gram1087_run0 := by decide +kernel

private theorem box27686_13_gram1087_run : box27686_13_gram1085_right.bind (run row27686Orientation.signs 3 0x543143718731) = box27686_13_gram1087_run0 :=
  box27686_13_gram1087_run0_eq

private def box27686_13_gram1087_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1087_run0 0 0 1 10 (136710626180799) false).map Grid.toRows)
private def box27686_13_gram1087_left : Option (Grid 12) := box27686_13_gram1087_leftRows.map Grid.ofRows
private theorem box27686_13_gram1087_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1087_run0 0 0 1 10 (136710626180799) false = box27686_13_gram1087_left := by decide +kernel

private def box27686_13_gram1087_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1087_run0 0 0 1 10 (136710626180799) true).map Grid.toRows)
private def box27686_13_gram1087_right : Option (Grid 12) := box27686_13_gram1087_rightRows.map Grid.ofRows
private theorem box27686_13_gram1087_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1087_run0 0 0 1 10 (136710626180799) true = box27686_13_gram1087_right := by decide +kernel

private def box27686_13_gram1088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1087_left.bind (run row27686Orientation.signs 10 0xa0514031507353714351705184a775a154a1a471))).map Grid.toRows)
private def box27686_13_gram1088_run0 : Option (Grid 12) := box27686_13_gram1088_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1088_run0_eq : (box27686_13_gram1087_left.bind (run row27686Orientation.signs 10 0xa0514031507353714351705184a775a154a1a471)) = box27686_13_gram1088_run0 := by decide +kernel

private theorem box27686_13_gram1088_run : box27686_13_gram1087_left.bind (run row27686Orientation.signs 10 0xa0514031507353714351705184a775a154a1a471) = box27686_13_gram1088_run0 :=
  box27686_13_gram1088_run0_eq

private def box27686_13_gram1088_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1088_run0 0 0 3 7 (98555108548923) false).map Grid.toRows)
private def box27686_13_gram1088_left : Option (Grid 12) := box27686_13_gram1088_leftRows.map Grid.ofRows
private theorem box27686_13_gram1088_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1088_run0 0 0 3 7 (98555108548923) false = box27686_13_gram1088_left := by decide +kernel

private def box27686_13_gram1088_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1088_run0 0 0 3 7 (98555108548923) true).map Grid.toRows)
private def box27686_13_gram1088_right : Option (Grid 12) := box27686_13_gram1088_rightRows.map Grid.ofRows
private theorem box27686_13_gram1088_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1088_run0 0 0 3 7 (98555108548923) true = box27686_13_gram1088_right := by decide +kernel

private def box27686_13_gram1089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1088_left.bind (run row27686Orientation.signs 21 0x807387a084a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031))).map Grid.toRows)
private def box27686_13_gram1089_run0 : Option (Grid 12) := box27686_13_gram1089_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1089_run0_eq : (box27686_13_gram1088_left.bind (run row27686Orientation.signs 21 0x807387a084a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031)) = box27686_13_gram1089_run0 := by decide +kernel

private theorem box27686_13_gram1089_run : box27686_13_gram1088_left.bind (run row27686Orientation.signs 21 0x807387a084a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031) = box27686_13_gram1089_run0 :=
  box27686_13_gram1089_run0_eq

private def box27686_13_gram1089_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1089_run0 0 0 1 7 (-78657869258932) false).map Grid.toRows)
private def box27686_13_gram1089_left : Option (Grid 12) := box27686_13_gram1089_leftRows.map Grid.ofRows
private theorem box27686_13_gram1089_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1089_run0 0 0 1 7 (-78657869258932) false = box27686_13_gram1089_left := by decide +kernel

private def box27686_13_gram1089_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1089_run0 0 0 1 7 (-78657869258932) true).map Grid.toRows)
private def box27686_13_gram1089_right : Option (Grid 12) := box27686_13_gram1089_rightRows.map Grid.ofRows
private theorem box27686_13_gram1089_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1089_run0 0 0 1 7 (-78657869258932) true = box27686_13_gram1089_right := by decide +kernel

private def box27686_13_gram1090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1089_left.bind (run row27686Orientation.signs 3 0x753171a57531))).map Grid.toRows)
private def box27686_13_gram1090_run0 : Option (Grid 12) := box27686_13_gram1090_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1090_run0_eq : (box27686_13_gram1089_left.bind (run row27686Orientation.signs 3 0x753171a57531)) = box27686_13_gram1090_run0 := by decide +kernel

private theorem box27686_13_gram1090_run : box27686_13_gram1089_left.bind (run row27686Orientation.signs 3 0x753171a57531) = box27686_13_gram1090_run0 :=
  box27686_13_gram1090_run0_eq

def box27686_13_gram1090 : Tree 12 := .close 3 0x753171a57531
private theorem box27686_13_gram1090_checked : box27686_13_gram1090.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1089_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1090_run (by decide +kernel)

private def box27686_13_gram1091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1089_right.bind (run row27686Orientation.signs 32 0x52b6b573b781b281874184a021a08490984090a8b398b19882a7b184a0849174b79381939783a27382739173807387a187418490a480a9409840a398a084917481939783b183807387a1874184a08490a980a480a940b398a0849174819397839173807387a187418490a4809840917481939783874184a08490984091749783807387a1874187a084a0807387a05273807387a0327080737051403187a084938193a0738073914375a1a471a37153714371703187a09840))).map Grid.toRows)
private def box27686_13_gram1091_run0 : Option (Grid 12) := box27686_13_gram1091_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1091_run0_eq : (box27686_13_gram1089_right.bind (run row27686Orientation.signs 32 0x52b6b573b781b281874184a021a08490984090a8b398b19882a7b184a0849174b79381939783a27382739173807387a187418490a480a9409840a398a084917481939783b183807387a1874184a08490a980a480a940b398a0849174819397839173807387a187418490a4809840917481939783874184a08490984091749783807387a1874187a084a0807387a05273807387a0327080737051403187a084938193a0738073914375a1a471a37153714371703187a09840)) = box27686_13_gram1091_run0 := by decide +kernel

private def box27686_13_gram1091_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1091_run0.bind (run row27686Orientation.signs 32 0x52b6b573b781b281874184a021a08490984090a8b398b19882a7b184a0849174b79381939783a27382739173807387a187418490a480a9409840a398a084917481939783b183807387a1874184a08490a980a480a940b398a0849174819397839173807387a187418490a4809840917481939783874184a0))).map Grid.toRows)
private def box27686_13_gram1091_run32 : Option (Grid 12) := box27686_13_gram1091_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1091_run32_eq : (box27686_13_gram1091_run0.bind (run row27686Orientation.signs 32 0x52b6b573b781b281874184a021a08490984090a8b398b19882a7b184a0849174b79381939783a27382739173807387a187418490a480a9409840a398a084917481939783b183807387a1874184a08490a980a480a940b398a0849174819397839173807387a187418490a4809840917481939783874184a0)) = box27686_13_gram1091_run32 := by decide +kernel

private def box27686_13_gram1091_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1091_run32.bind (run row27686Orientation.signs 28 0x52b6b573b781b281874184a021a08490984090a8b398b19882a7b184a0849174b79381939783a27382739173807387a187418490a480a940))).map Grid.toRows)
private def box27686_13_gram1091_run64 : Option (Grid 12) := box27686_13_gram1091_run64Rows.map Grid.ofRows
private theorem box27686_13_gram1091_run64_eq : (box27686_13_gram1091_run32.bind (run row27686Orientation.signs 28 0x52b6b573b781b281874184a021a08490984090a8b398b19882a7b184a0849174b79381939783a27382739173807387a187418490a480a940)) = box27686_13_gram1091_run64 := by decide +kernel

private theorem box27686_13_gram1091_run : box27686_13_gram1089_right.bind (run row27686Orientation.signs 92 0x52b6b573b781b281874184a021a08490984090a8b398b19882a7b184a0849174b79381939783a27382739173807387a187418490a480a9409840a398a084917481939783b183807387a1874184a08490a980a480a940b398a0849174819397839173807387a187418490a4809840917481939783874184a08490984091749783807387a1874187a084a0807387a05273807387a0327080737051403187a084938193a0738073914375a1a471a37153714371703187a09840) = box27686_13_gram1091_run64 :=
  run_from_eq row27686Orientation.signs 32 60 0x52b6b573b781b281874184a021a08490984090a8b398b19882a7b184a0849174b79381939783a27382739173807387a187418490a480a9409840a398a084917481939783b183807387a1874184a08490a980a480a940b398a0849174819397839173807387a187418490a4809840917481939783874184a08490984091749783807387a1874187a084a0807387a05273807387a0327080737051403187a084938193a0738073914375a1a471a37153714371703187a09840 box27686_13_gram1091_run0_eq (run_from_eq row27686Orientation.signs 32 28 0x52b6b573b781b281874184a021a08490984090a8b398b19882a7b184a0849174b79381939783a27382739173807387a187418490a480a9409840a398a084917481939783b183807387a1874184a08490a980a480a940b398a0849174819397839173807387a187418490a4809840917481939783874184a0 box27686_13_gram1091_run32_eq (box27686_13_gram1091_run64_eq))

def box27686_13_gram1091 : Tree 12 := .close 92 0x52b6b573b781b281874184a021a08490984090a8b398b19882a7b184a0849174b79381939783a27382739173807387a187418490a480a9409840a398a084917481939783b183807387a1874184a08490a980a480a940b398a0849174819397839173807387a187418490a4809840917481939783874184a08490984091749783807387a1874187a084a0807387a05273807387a0327080737051403187a084938193a0738073914375a1a471a37153714371703187a09840
private theorem box27686_13_gram1091_checked : box27686_13_gram1091.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1089_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1091_run (by decide +kernel)

def box27686_13_gram1089 : Tree 12 := .split 21 0x807387a084a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031 1 7 (-78657869258932) box27686_13_gram1090 box27686_13_gram1091
private theorem box27686_13_gram1089_checked : box27686_13_gram1089.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1088_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1089_run box27686_13_gram1089_left_eq box27686_13_gram1089_right_eq box27686_13_gram1090_checked box27686_13_gram1091_checked

private def box27686_13_gram1092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1088_right.bind (run row27686Orientation.signs 4 0xa751753171a57531))).map Grid.toRows)
private def box27686_13_gram1092_run0 : Option (Grid 12) := box27686_13_gram1092_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1092_run0_eq : (box27686_13_gram1088_right.bind (run row27686Orientation.signs 4 0xa751753171a57531)) = box27686_13_gram1092_run0 := by decide +kernel

private theorem box27686_13_gram1092_run : box27686_13_gram1088_right.bind (run row27686Orientation.signs 4 0xa751753171a57531) = box27686_13_gram1092_run0 :=
  box27686_13_gram1092_run0_eq

def box27686_13_gram1092 : Tree 12 := .close 4 0xa751753171a57531
private theorem box27686_13_gram1092_checked : box27686_13_gram1092.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1088_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1092_run (by decide +kernel)

def box27686_13_gram1088 : Tree 12 := .split 10 0xa0514031507353714351705184a775a154a1a471 3 7 (98555108548923) box27686_13_gram1089 box27686_13_gram1092
private theorem box27686_13_gram1088_checked : box27686_13_gram1088.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1087_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1088_run box27686_13_gram1088_left_eq box27686_13_gram1088_right_eq box27686_13_gram1089_checked box27686_13_gram1092_checked

private def box27686_13_gram1093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1087_right.bind (run row27686Orientation.signs 12 0x41a771a5a17575a1a4517531543143a771a5a471a451a351))).map Grid.toRows)
private def box27686_13_gram1093_run0 : Option (Grid 12) := box27686_13_gram1093_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1093_run0_eq : (box27686_13_gram1087_right.bind (run row27686Orientation.signs 12 0x41a771a5a17575a1a4517531543143a771a5a471a451a351)) = box27686_13_gram1093_run0 := by decide +kernel

private theorem box27686_13_gram1093_run : box27686_13_gram1087_right.bind (run row27686Orientation.signs 12 0x41a771a5a17575a1a4517531543143a771a5a471a451a351) = box27686_13_gram1093_run0 :=
  box27686_13_gram1093_run0_eq

def box27686_13_gram1093 : Tree 12 := .close 12 0x41a771a5a17575a1a4517531543143a771a5a471a451a351
private theorem box27686_13_gram1093_checked : box27686_13_gram1093.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1087_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1093_run (by decide +kernel)

def box27686_13_gram1087 : Tree 12 := .split 3 0x543143718731 1 10 (136710626180799) box27686_13_gram1088 box27686_13_gram1093
private theorem box27686_13_gram1087_checked : box27686_13_gram1087.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1085_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1087_run box27686_13_gram1087_left_eq box27686_13_gram1087_right_eq box27686_13_gram1088_checked box27686_13_gram1093_checked

def box27686_13_gram1085 : Tree 12 := .split 2 0x32717531 1 7 (-90268420643306) box27686_13_gram1086 box27686_13_gram1087
theorem box27686_13_gram1085_checked : box27686_13_gram1085.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1053_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1085_run box27686_13_gram1085_left_eq box27686_13_gram1085_right_eq box27686_13_gram1086_checked box27686_13_gram1087_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
