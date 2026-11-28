module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

/-! # Gram checks for row 27686 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_0_gram672_run : box27686_0_gram671_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram671_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram671_left

private def box27686_0_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram671_left 0 0 1 10 (132586579960203) false).map Grid.toRows)
private def box27686_0_gram672_left : Option (Grid 12) := box27686_0_gram672_leftRows.map Grid.ofRows
private theorem box27686_0_gram672_left_eq : splitChild? row27686Orientation.signs box27686_0_gram671_left 0 0 1 10 (132586579960203) false = box27686_0_gram672_left := by decide +kernel

private def box27686_0_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram671_left 0 0 1 10 (132586579960203) true).map Grid.toRows)
private def box27686_0_gram672_right : Option (Grid 12) := box27686_0_gram672_rightRows.map Grid.ofRows
private theorem box27686_0_gram672_right_eq : splitChild? row27686Orientation.signs box27686_0_gram671_left 0 0 1 10 (132586579960203) true = box27686_0_gram672_right := by decide +kernel

private def box27686_0_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram672_left.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
private def box27686_0_gram673_run0 : Option (Grid 12) := box27686_0_gram673_run0Rows.map Grid.ofRows
private theorem box27686_0_gram673_run0_eq : (box27686_0_gram672_left.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_0_gram673_run0 := by decide +kernel

private theorem box27686_0_gram673_run : box27686_0_gram672_left.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_0_gram673_run0 :=
  box27686_0_gram673_run0_eq

private def box27686_0_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram673_run0 0 0 3 7 (70248578464206) false).map Grid.toRows)
private def box27686_0_gram673_left : Option (Grid 12) := box27686_0_gram673_leftRows.map Grid.ofRows
private theorem box27686_0_gram673_left_eq : splitChild? row27686Orientation.signs box27686_0_gram673_run0 0 0 3 7 (70248578464206) false = box27686_0_gram673_left := by decide +kernel

private def box27686_0_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram673_run0 0 0 3 7 (70248578464206) true).map Grid.toRows)
private def box27686_0_gram673_right : Option (Grid 12) := box27686_0_gram673_rightRows.map Grid.ofRows
private theorem box27686_0_gram673_right_eq : splitChild? row27686Orientation.signs box27686_0_gram673_run0 0 0 3 7 (70248578464206) true = box27686_0_gram673_right := by decide +kernel

private def box27686_0_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram673_left.bind (run row27686Orientation.signs 11 0x984084938473807387a14031923087a3a37143717031))).map Grid.toRows)
private def box27686_0_gram674_run0 : Option (Grid 12) := box27686_0_gram674_run0Rows.map Grid.ofRows
private theorem box27686_0_gram674_run0_eq : (box27686_0_gram673_left.bind (run row27686Orientation.signs 11 0x984084938473807387a14031923087a3a37143717031)) = box27686_0_gram674_run0 := by decide +kernel

private theorem box27686_0_gram674_run : box27686_0_gram673_left.bind (run row27686Orientation.signs 11 0x984084938473807387a14031923087a3a37143717031) = box27686_0_gram674_run0 :=
  box27686_0_gram674_run0_eq

private def box27686_0_gram674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram674_run0 0 0 1 7 (-49302888639799) false).map Grid.toRows)
private def box27686_0_gram674_left : Option (Grid 12) := box27686_0_gram674_leftRows.map Grid.ofRows
private theorem box27686_0_gram674_left_eq : splitChild? row27686Orientation.signs box27686_0_gram674_run0 0 0 1 7 (-49302888639799) false = box27686_0_gram674_left := by decide +kernel

private def box27686_0_gram674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram674_run0 0 0 1 7 (-49302888639799) true).map Grid.toRows)
private def box27686_0_gram674_right : Option (Grid 12) := box27686_0_gram674_rightRows.map Grid.ofRows
private theorem box27686_0_gram674_right_eq : splitChild? row27686Orientation.signs box27686_0_gram674_run0 0 0 1 7 (-49302888639799) true = box27686_0_gram674_right := by decide +kernel

private def box27686_0_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram674_left.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b7818741849032709840b198b7947094b1849174b19381939783807387a184a1b39891748193978387419031984091408493807384715371403184a0981087a3a0738073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_0_gram675_run0 : Option (Grid 12) := box27686_0_gram675_run0Rows.map Grid.ofRows
private theorem box27686_0_gram675_run0_eq : (box27686_0_gram674_left.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b7818741849032709840b198b7947094b1849174b19381939783807387a184a1b39891748193978387419031984091408493807384715371403184a0981087a3a0738073914375a1a471a37143717031)) = box27686_0_gram675_run0 := by decide +kernel

private def box27686_0_gram675_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram675_run0.bind (run row27686Orientation.signs 12 0x52b6b573b2735273b7818741849032709840b198b7947094))).map Grid.toRows)
private def box27686_0_gram675_run32 : Option (Grid 12) := box27686_0_gram675_run32Rows.map Grid.ofRows
private theorem box27686_0_gram675_run32_eq : (box27686_0_gram675_run0.bind (run row27686Orientation.signs 12 0x52b6b573b2735273b7818741849032709840b198b7947094)) = box27686_0_gram675_run32 := by decide +kernel

private theorem box27686_0_gram675_run : box27686_0_gram674_left.bind (run row27686Orientation.signs 44 0x52b6b573b2735273b7818741849032709840b198b7947094b1849174b19381939783807387a184a1b39891748193978387419031984091408493807384715371403184a0981087a3a0738073914375a1a471a37143717031) = box27686_0_gram675_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x52b6b573b2735273b7818741849032709840b198b7947094b1849174b19381939783807387a184a1b39891748193978387419031984091408493807384715371403184a0981087a3a0738073914375a1a471a37143717031 box27686_0_gram675_run0_eq (box27686_0_gram675_run32_eq)

def box27686_0_gram675 : Tree 12 := .close 44 0x52b6b573b2735273b7818741849032709840b198b7947094b1849174b19381939783807387a184a1b39891748193978387419031984091408493807384715371403184a0981087a3a0738073914375a1a471a37143717031
private theorem box27686_0_gram675_checked : box27686_0_gram675.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram674_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram675_run (by decide +kernel)

private def box27686_0_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram674_right.bind (run row27686Orientation.signs 32 0x917676956175976595749174956296719761762196b861a52173a621862192a09840321061a58193a2738273527321738073a653765363528471874184a0a94098409140632032108493a98397835273817321738073547153719731403184a03270984084a787a38493a07380739143a072607287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_0_gram676_run0 : Option (Grid 12) := box27686_0_gram676_run0Rows.map Grid.ofRows
private theorem box27686_0_gram676_run0_eq : (box27686_0_gram674_right.bind (run row27686Orientation.signs 32 0x917676956175976595749174956296719761762196b861a52173a621862192a09840321061a58193a2738273527321738073a653765363528471874184a0a94098409140632032108493a98397835273817321738073547153719731403184a03270984084a787a38493a07380739143a072607287a175a1a471a37143717031)) = box27686_0_gram676_run0 := by decide +kernel

private def box27686_0_gram676_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram676_run0.bind (run row27686Orientation.signs 32 0x917676956175976595749174956296719761762196b861a52173a621862192a09840321061a58193a2738273527321738073a653765363528471874184a0a940))).map Grid.toRows)
private def box27686_0_gram676_run32 : Option (Grid 12) := box27686_0_gram676_run32Rows.map Grid.ofRows
private theorem box27686_0_gram676_run32_eq : (box27686_0_gram676_run0.bind (run row27686Orientation.signs 32 0x917676956175976595749174956296719761762196b861a52173a621862192a09840321061a58193a2738273527321738073a653765363528471874184a0a940)) = box27686_0_gram676_run32 := by decide +kernel

private theorem box27686_0_gram676_run : box27686_0_gram674_right.bind (run row27686Orientation.signs 64 0x917676956175976595749174956296719761762196b861a52173a621862192a09840321061a58193a2738273527321738073a653765363528471874184a0a94098409140632032108493a98397835273817321738073547153719731403184a03270984084a787a38493a07380739143a072607287a175a1a471a37143717031) = box27686_0_gram676_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x917676956175976595749174956296719761762196b861a52173a621862192a09840321061a58193a2738273527321738073a653765363528471874184a0a94098409140632032108493a98397835273817321738073547153719731403184a03270984084a787a38493a07380739143a072607287a175a1a471a37143717031 box27686_0_gram676_run0_eq (box27686_0_gram676_run32_eq)

def box27686_0_gram676 : Tree 12 := .close 64 0x917676956175976595749174956296719761762196b861a52173a621862192a09840321061a58193a2738273527321738073a653765363528471874184a0a94098409140632032108493a98397835273817321738073547153719731403184a03270984084a787a38493a07380739143a072607287a175a1a471a37143717031
private theorem box27686_0_gram676_checked : box27686_0_gram676.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram674_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram676_run (by decide +kernel)

def box27686_0_gram674 : Tree 12 := .split 11 0x984084938473807387a14031923087a3a37143717031 1 7 (-49302888639799) box27686_0_gram675 box27686_0_gram676
private theorem box27686_0_gram674_checked : box27686_0_gram674.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram673_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram674_run box27686_0_gram674_left_eq box27686_0_gram674_right_eq box27686_0_gram675_checked box27686_0_gram676_checked

private def box27686_0_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram673_right.bind (run row27686Orientation.signs 8 0x9830807387a1403187a3a37143717031))).map Grid.toRows)
private def box27686_0_gram677_run0 : Option (Grid 12) := box27686_0_gram677_run0Rows.map Grid.ofRows
private theorem box27686_0_gram677_run0_eq : (box27686_0_gram673_right.bind (run row27686Orientation.signs 8 0x9830807387a1403187a3a37143717031)) = box27686_0_gram677_run0 := by decide +kernel

private theorem box27686_0_gram677_run : box27686_0_gram673_right.bind (run row27686Orientation.signs 8 0x9830807387a1403187a3a37143717031) = box27686_0_gram677_run0 :=
  box27686_0_gram677_run0_eq

private def box27686_0_gram677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram677_run0 0 0 1 7 (-49302888639799) false).map Grid.toRows)
private def box27686_0_gram677_left : Option (Grid 12) := box27686_0_gram677_leftRows.map Grid.ofRows
private theorem box27686_0_gram677_left_eq : splitChild? row27686Orientation.signs box27686_0_gram677_run0 0 0 1 7 (-49302888639799) false = box27686_0_gram677_left := by decide +kernel

private def box27686_0_gram677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram677_run0 0 0 1 7 (-49302888639799) true).map Grid.toRows)
private def box27686_0_gram677_right : Option (Grid 12) := box27686_0_gram677_rightRows.map Grid.ofRows
private theorem box27686_0_gram677_right_eq : splitChild? row27686Orientation.signs box27686_0_gram677_run0 0 0 1 7 (-49302888639799) true = box27686_0_gram677_right := by decide +kernel

private def box27686_0_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram677_left.bind (run row27686Orientation.signs 32 0x87a187418490984084a7a48781939173807387a1809190319180984084a7a487917481939783807387a187419140849381939843403184a098108493a07380739143a07287a1a471a37143717031))).map Grid.toRows)
private def box27686_0_gram678_run0 : Option (Grid 12) := box27686_0_gram678_run0Rows.map Grid.ofRows
private theorem box27686_0_gram678_run0_eq : (box27686_0_gram677_left.bind (run row27686Orientation.signs 32 0x87a187418490984084a7a48781939173807387a1809190319180984084a7a487917481939783807387a187419140849381939843403184a098108493a07380739143a07287a1a471a37143717031)) = box27686_0_gram678_run0 := by decide +kernel

private def box27686_0_gram678_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram678_run0.bind (run row27686Orientation.signs 7 0x87a187418490984084a7a4878193))).map Grid.toRows)
private def box27686_0_gram678_run32 : Option (Grid 12) := box27686_0_gram678_run32Rows.map Grid.ofRows
private theorem box27686_0_gram678_run32_eq : (box27686_0_gram678_run0.bind (run row27686Orientation.signs 7 0x87a187418490984084a7a4878193)) = box27686_0_gram678_run32 := by decide +kernel

private theorem box27686_0_gram678_run : box27686_0_gram677_left.bind (run row27686Orientation.signs 39 0x87a187418490984084a7a48781939173807387a1809190319180984084a7a487917481939783807387a187419140849381939843403184a098108493a07380739143a07287a1a471a37143717031) = box27686_0_gram678_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x87a187418490984084a7a48781939173807387a1809190319180984084a7a487917481939783807387a187419140849381939843403184a098108493a07380739143a07287a1a471a37143717031 box27686_0_gram678_run0_eq (box27686_0_gram678_run32_eq)

def box27686_0_gram678 : Tree 12 := .close 39 0x87a187418490984084a7a48781939173807387a1809190319180984084a7a487917481939783807387a187419140849381939843403184a098108493a07380739143a07287a1a471a37143717031
private theorem box27686_0_gram678_checked : box27686_0_gram678.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram677_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram678_run (by decide +kernel)

private def box27686_0_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram677_right.bind (run row27686Orientation.signs 32 0x52b6b253b562b57152b6b2a3b573ba81b781b398b198b7938193b18391739840b398b18491749783807387a1847187419840819391738073847198409174978387a1819384a0984091408493a273527380735371403184a03270984084a787a38493a07380739143a07287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_0_gram679_run0 : Option (Grid 12) := box27686_0_gram679_run0Rows.map Grid.ofRows
private theorem box27686_0_gram679_run0_eq : (box27686_0_gram677_right.bind (run row27686Orientation.signs 32 0x52b6b253b562b57152b6b2a3b573ba81b781b398b198b7938193b18391739840b398b18491749783807387a1847187419840819391738073847198409174978387a1819384a0984091408493a273527380735371403184a03270984084a787a38493a07380739143a07287a175a1a471a37143717031)) = box27686_0_gram679_run0 := by decide +kernel

private def box27686_0_gram679_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram679_run0.bind (run row27686Orientation.signs 27 0x52b6b253b562b57152b6b2a3b573ba81b781b398b198b7938193b18391739840b398b18491749783807387a184718741984081939173))).map Grid.toRows)
private def box27686_0_gram679_run32 : Option (Grid 12) := box27686_0_gram679_run32Rows.map Grid.ofRows
private theorem box27686_0_gram679_run32_eq : (box27686_0_gram679_run0.bind (run row27686Orientation.signs 27 0x52b6b253b562b57152b6b2a3b573ba81b781b398b198b7938193b18391739840b398b18491749783807387a184718741984081939173)) = box27686_0_gram679_run32 := by decide +kernel

private theorem box27686_0_gram679_run : box27686_0_gram677_right.bind (run row27686Orientation.signs 59 0x52b6b253b562b57152b6b2a3b573ba81b781b398b198b7938193b18391739840b398b18491749783807387a1847187419840819391738073847198409174978387a1819384a0984091408493a273527380735371403184a03270984084a787a38493a07380739143a07287a175a1a471a37143717031) = box27686_0_gram679_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x52b6b253b562b57152b6b2a3b573ba81b781b398b198b7938193b18391739840b398b18491749783807387a1847187419840819391738073847198409174978387a1819384a0984091408493a273527380735371403184a03270984084a787a38493a07380739143a07287a175a1a471a37143717031 box27686_0_gram679_run0_eq (box27686_0_gram679_run32_eq)

def box27686_0_gram679 : Tree 12 := .close 59 0x52b6b253b562b57152b6b2a3b573ba81b781b398b198b7938193b18391739840b398b18491749783807387a1847187419840819391738073847198409174978387a1819384a0984091408493a273527380735371403184a03270984084a787a38493a07380739143a07287a175a1a471a37143717031
private theorem box27686_0_gram679_checked : box27686_0_gram679.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram677_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram679_run (by decide +kernel)

def box27686_0_gram677 : Tree 12 := .split 8 0x9830807387a1403187a3a37143717031 1 7 (-49302888639799) box27686_0_gram678 box27686_0_gram679
private theorem box27686_0_gram677_checked : box27686_0_gram677.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram673_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram677_run box27686_0_gram677_left_eq box27686_0_gram677_right_eq box27686_0_gram678_checked box27686_0_gram679_checked

def box27686_0_gram673 : Tree 12 := .split 3 0x43a7a471a371 3 7 (70248578464206) box27686_0_gram674 box27686_0_gram677
private theorem box27686_0_gram673_checked : box27686_0_gram673.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram672_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram673_run box27686_0_gram673_left_eq box27686_0_gram673_right_eq box27686_0_gram674_checked box27686_0_gram677_checked

private def box27686_0_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram672_right.bind (run row27686Orientation.signs 5 0x61a54375957475a154a1))).map Grid.toRows)
private def box27686_0_gram680_run0 : Option (Grid 12) := box27686_0_gram680_run0Rows.map Grid.ofRows
private theorem box27686_0_gram680_run0_eq : (box27686_0_gram672_right.bind (run row27686Orientation.signs 5 0x61a54375957475a154a1)) = box27686_0_gram680_run0 := by decide +kernel

private theorem box27686_0_gram680_run : box27686_0_gram672_right.bind (run row27686Orientation.signs 5 0x61a54375957475a154a1) = box27686_0_gram680_run0 :=
  box27686_0_gram680_run0_eq

private def box27686_0_gram680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram680_run0 0 0 3 7 (70248578464206) false).map Grid.toRows)
private def box27686_0_gram680_left : Option (Grid 12) := box27686_0_gram680_leftRows.map Grid.ofRows
private theorem box27686_0_gram680_left_eq : splitChild? row27686Orientation.signs box27686_0_gram680_run0 0 0 3 7 (70248578464206) false = box27686_0_gram680_left := by decide +kernel

private def box27686_0_gram680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram680_run0 0 0 3 7 (70248578464206) true).map Grid.toRows)
private def box27686_0_gram680_right : Option (Grid 12) := box27686_0_gram680_rightRows.map Grid.ofRows
private theorem box27686_0_gram680_right_eq : splitChild? row27686Orientation.signs box27686_0_gram680_run0 0 0 3 7 (70248578464206) true = box27686_0_gram680_right := by decide +kernel

private def box27686_0_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram680_left.bind (run row27686Orientation.signs 12 0x217321303210217321303210217332102173213032102173))).map Grid.toRows)
private def box27686_0_gram681_run0 : Option (Grid 12) := box27686_0_gram681_run0Rows.map Grid.ofRows
private theorem box27686_0_gram681_run0_eq : (box27686_0_gram680_left.bind (run row27686Orientation.signs 12 0x217321303210217321303210217332102173213032102173)) = box27686_0_gram681_run0 := by decide +kernel

private theorem box27686_0_gram681_run : box27686_0_gram680_left.bind (run row27686Orientation.signs 12 0x217321303210217321303210217332102173213032102173) = box27686_0_gram681_run0 :=
  box27686_0_gram681_run0_eq

private def box27686_0_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram681_run0 0 0 1 7 (-49302888639799) false).map Grid.toRows)
private def box27686_0_gram681_left : Option (Grid 12) := box27686_0_gram681_leftRows.map Grid.ofRows
private theorem box27686_0_gram681_left_eq : splitChild? row27686Orientation.signs box27686_0_gram681_run0 0 0 1 7 (-49302888639799) false = box27686_0_gram681_left := by decide +kernel

private def box27686_0_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram681_run0 0 0 1 7 (-49302888639799) true).map Grid.toRows)
private def box27686_0_gram681_right : Option (Grid 12) := box27686_0_gram681_rightRows.map Grid.ofRows
private theorem box27686_0_gram681_right_eq : splitChild? row27686Orientation.signs box27686_0_gram681_run0 0 0 1 7 (-49302888639799) true = box27686_0_gram681_right := by decide +kernel

private def box27686_0_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram681_left.bind (run row27686Orientation.signs 32 0x409884a798b687a380a3a38287329671867182618621762186b998b6617596718621762161a52173a62198a032a0a9409840974061a5a27382732173a65376536352a05197319031503132a091406320a273527380739143904353714031327084a743a787a3a0735073a072607275a1a471a37143717031))).map Grid.toRows)
private def box27686_0_gram682_run0 : Option (Grid 12) := box27686_0_gram682_run0Rows.map Grid.ofRows
private theorem box27686_0_gram682_run0_eq : (box27686_0_gram681_left.bind (run row27686Orientation.signs 32 0x409884a798b687a380a3a38287329671867182618621762186b998b6617596718621762161a52173a62198a032a0a9409840974061a5a27382732173a65376536352a05197319031503132a091406320a273527380739143904353714031327084a743a787a3a0735073a072607275a1a471a37143717031)) = box27686_0_gram682_run0 := by decide +kernel

private def box27686_0_gram682_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram682_run0.bind (run row27686Orientation.signs 28 0x409884a798b687a380a3a38287329671867182618621762186b998b6617596718621762161a52173a62198a032a0a9409840974061a5a273))).map Grid.toRows)
private def box27686_0_gram682_run32 : Option (Grid 12) := box27686_0_gram682_run32Rows.map Grid.ofRows
private theorem box27686_0_gram682_run32_eq : (box27686_0_gram682_run0.bind (run row27686Orientation.signs 28 0x409884a798b687a380a3a38287329671867182618621762186b998b6617596718621762161a52173a62198a032a0a9409840974061a5a273)) = box27686_0_gram682_run32 := by decide +kernel

private theorem box27686_0_gram682_run : box27686_0_gram681_left.bind (run row27686Orientation.signs 60 0x409884a798b687a380a3a38287329671867182618621762186b998b6617596718621762161a52173a62198a032a0a9409840974061a5a27382732173a65376536352a05197319031503132a091406320a273527380739143904353714031327084a743a787a3a0735073a072607275a1a471a37143717031) = box27686_0_gram682_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x409884a798b687a380a3a38287329671867182618621762186b998b6617596718621762161a52173a62198a032a0a9409840974061a5a27382732173a65376536352a05197319031503132a091406320a273527380739143904353714031327084a743a787a3a0735073a072607275a1a471a37143717031 box27686_0_gram682_run0_eq (box27686_0_gram682_run32_eq)

def box27686_0_gram682 : Tree 12 := .close 60 0x409884a798b687a380a3a38287329671867182618621762186b998b6617596718621762161a52173a62198a032a0a9409840974061a5a27382732173a65376536352a05197319031503132a091406320a273527380739143904353714031327084a743a787a3a0735073a072607275a1a471a37143717031
private theorem box27686_0_gram682_checked : box27686_0_gram682.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram681_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram682_run (by decide +kernel)

private def box27686_0_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram681_right.bind (run row27686Orientation.signs 32 0x819798b687a3a382a37287329671867182618621762132a086b99675617587a382a3a27382732173a37296719571762198a032a0a940914021a761a587a380a3a2732173a073a65376539543a37263529571547153717051974197315031403132a0632032109574a27352732173a073807350739143a072607287a175a1a4715471a3715371437170313210))).map Grid.toRows)
private def box27686_0_gram683_run0 : Option (Grid 12) := box27686_0_gram683_run0Rows.map Grid.ofRows
private theorem box27686_0_gram683_run0_eq : (box27686_0_gram681_right.bind (run row27686Orientation.signs 32 0x819798b687a3a382a37287329671867182618621762132a086b99675617587a382a3a27382732173a37296719571762198a032a0a940914021a761a587a380a3a2732173a073a65376539543a37263529571547153717051974197315031403132a0632032109574a27352732173a073807350739143a072607287a175a1a4715471a3715371437170313210)) = box27686_0_gram683_run0 := by decide +kernel

private def box27686_0_gram683_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram683_run0.bind (run row27686Orientation.signs 32 0x819798b687a3a382a37287329671867182618621762132a086b99675617587a382a3a27382732173a37296719571762198a032a0a940914021a761a587a380a3a2732173a073a65376539543))).map Grid.toRows)
private def box27686_0_gram683_run32 : Option (Grid 12) := box27686_0_gram683_run32Rows.map Grid.ofRows
private theorem box27686_0_gram683_run32_eq : (box27686_0_gram683_run0.bind (run row27686Orientation.signs 32 0x819798b687a3a382a37287329671867182618621762132a086b99675617587a382a3a27382732173a37296719571762198a032a0a940914021a761a587a380a3a2732173a073a65376539543)) = box27686_0_gram683_run32 := by decide +kernel

private def box27686_0_gram683_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram683_run32.bind (run row27686Orientation.signs 6 0x819798b687a3a382a3728732))).map Grid.toRows)
private def box27686_0_gram683_run64 : Option (Grid 12) := box27686_0_gram683_run64Rows.map Grid.ofRows
private theorem box27686_0_gram683_run64_eq : (box27686_0_gram683_run32.bind (run row27686Orientation.signs 6 0x819798b687a3a382a3728732)) = box27686_0_gram683_run64 := by decide +kernel

private theorem box27686_0_gram683_run : box27686_0_gram681_right.bind (run row27686Orientation.signs 70 0x819798b687a3a382a37287329671867182618621762132a086b99675617587a382a3a27382732173a37296719571762198a032a0a940914021a761a587a380a3a2732173a073a65376539543a37263529571547153717051974197315031403132a0632032109574a27352732173a073807350739143a072607287a175a1a4715471a3715371437170313210) = box27686_0_gram683_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x819798b687a3a382a37287329671867182618621762132a086b99675617587a382a3a27382732173a37296719571762198a032a0a940914021a761a587a380a3a2732173a073a65376539543a37263529571547153717051974197315031403132a0632032109574a27352732173a073807350739143a072607287a175a1a4715471a3715371437170313210 box27686_0_gram683_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x819798b687a3a382a37287329671867182618621762132a086b99675617587a382a3a27382732173a37296719571762198a032a0a940914021a761a587a380a3a2732173a073a65376539543 box27686_0_gram683_run32_eq (box27686_0_gram683_run64_eq))

def box27686_0_gram683 : Tree 12 := .close 70 0x819798b687a3a382a37287329671867182618621762132a086b99675617587a382a3a27382732173a37296719571762198a032a0a940914021a761a587a380a3a2732173a073a65376539543a37263529571547153717051974197315031403132a0632032109574a27352732173a073807350739143a072607287a175a1a4715471a3715371437170313210
private theorem box27686_0_gram683_checked : box27686_0_gram683.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram681_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram683_run (by decide +kernel)

def box27686_0_gram681 : Tree 12 := .split 12 0x217321303210217321303210217332102173213032102173 1 7 (-49302888639799) box27686_0_gram682 box27686_0_gram683
private theorem box27686_0_gram681_checked : box27686_0_gram681.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram680_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram681_run box27686_0_gram681_left_eq box27686_0_gram681_right_eq box27686_0_gram682_checked box27686_0_gram683_checked

private def box27686_0_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram680_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_0_gram684_run0 : Option (Grid 12) := box27686_0_gram684_run0Rows.map Grid.ofRows
private theorem box27686_0_gram684_run0_eq : (box27686_0_gram680_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_0_gram684_run0 := by decide +kernel

private theorem box27686_0_gram684_run : box27686_0_gram680_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_0_gram684_run0 :=
  box27686_0_gram684_run0_eq

private def box27686_0_gram684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram684_run0 0 0 1 7 (-49302888639799) false).map Grid.toRows)
private def box27686_0_gram684_left : Option (Grid 12) := box27686_0_gram684_leftRows.map Grid.ofRows
private theorem box27686_0_gram684_left_eq : splitChild? row27686Orientation.signs box27686_0_gram684_run0 0 0 1 7 (-49302888639799) false = box27686_0_gram684_left := by decide +kernel

private def box27686_0_gram684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram684_run0 0 0 1 7 (-49302888639799) true).map Grid.toRows)
private def box27686_0_gram684_right : Option (Grid 12) := box27686_0_gram684_rightRows.map Grid.ofRows
private theorem box27686_0_gram684_right_eq : splitChild? row27686Orientation.signs box27686_0_gram684_run0 0 0 1 7 (-49302888639799) true = box27686_0_gram684_right := by decide +kernel

private def box27686_0_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram684_left.bind (run row27686Orientation.signs 23 0x217332a021a7a27332a0a27332a0a940a05197415031a2739143537140315043a072607275a1a471a37143717031))).map Grid.toRows)
private def box27686_0_gram685_run0 : Option (Grid 12) := box27686_0_gram685_run0Rows.map Grid.ofRows
private theorem box27686_0_gram685_run0_eq : (box27686_0_gram684_left.bind (run row27686Orientation.signs 23 0x217332a021a7a27332a0a27332a0a940a05197415031a2739143537140315043a072607275a1a471a37143717031)) = box27686_0_gram685_run0 := by decide +kernel

private theorem box27686_0_gram685_run : box27686_0_gram684_left.bind (run row27686Orientation.signs 23 0x217332a021a7a27332a0a27332a0a940a05197415031a2739143537140315043a072607275a1a471a37143717031) = box27686_0_gram685_run0 :=
  box27686_0_gram685_run0_eq

private def box27686_0_gram685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram685_run0 0 0 1 10 (144484250148832) false).map Grid.toRows)
private def box27686_0_gram685_left : Option (Grid 12) := box27686_0_gram685_leftRows.map Grid.ofRows
private theorem box27686_0_gram685_left_eq : splitChild? row27686Orientation.signs box27686_0_gram685_run0 0 0 1 10 (144484250148832) false = box27686_0_gram685_left := by decide +kernel

private def box27686_0_gram685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram685_run0 0 0 1 10 (144484250148832) true).map Grid.toRows)
private def box27686_0_gram685_right : Option (Grid 12) := box27686_0_gram685_rightRows.map Grid.ofRows
private theorem box27686_0_gram685_right_eq : splitChild? row27686Orientation.signs box27686_0_gram685_run0 0 0 1 10 (144484250148832) true = box27686_0_gram685_right := by decide +kernel

private def box27686_0_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram685_left.bind (run row27686Orientation.signs 32 0x98b6867598a3857387a196718571874186217621a940974021a761a584938193a983a273217398439143904376a24031a62198a084a082a032a084a743a721a761a580a3a273a471a371a621))).map Grid.toRows)
private def box27686_0_gram686_run0 : Option (Grid 12) := box27686_0_gram686_run0Rows.map Grid.ofRows
private theorem box27686_0_gram686_run0_eq : (box27686_0_gram685_left.bind (run row27686Orientation.signs 32 0x98b6867598a3857387a196718571874186217621a940974021a761a584938193a983a273217398439143904376a24031a62198a084a082a032a084a743a721a761a580a3a273a471a371a621)) = box27686_0_gram686_run0 := by decide +kernel

private def box27686_0_gram686_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram686_run0.bind (run row27686Orientation.signs 6 0x98b6867598a3857387a19671))).map Grid.toRows)
private def box27686_0_gram686_run32 : Option (Grid 12) := box27686_0_gram686_run32Rows.map Grid.ofRows
private theorem box27686_0_gram686_run32_eq : (box27686_0_gram686_run0.bind (run row27686Orientation.signs 6 0x98b6867598a3857387a19671)) = box27686_0_gram686_run32 := by decide +kernel

private theorem box27686_0_gram686_run : box27686_0_gram685_left.bind (run row27686Orientation.signs 38 0x98b6867598a3857387a196718571874186217621a940974021a761a584938193a983a273217398439143904376a24031a62198a084a082a032a084a743a721a761a580a3a273a471a371a621) = box27686_0_gram686_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x98b6867598a3857387a196718571874186217621a940974021a761a584938193a983a273217398439143904376a24031a62198a084a082a032a084a743a721a761a580a3a273a471a371a621 box27686_0_gram686_run0_eq (box27686_0_gram686_run32_eq)

def box27686_0_gram686 : Tree 12 := .close 38 0x98b6867598a3857387a196718571874186217621a940974021a761a584938193a983a273217398439143904376a24031a62198a084a082a032a084a743a721a761a580a3a273a471a371a621
private theorem box27686_0_gram686_checked : box27686_0_gram686.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram685_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram686_run (by decide +kernel)

private def box27686_0_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram685_right.bind (run row27686Orientation.signs 32 0x826186b921a796a561a596a382a38193a983a2738273a37263529571a621632198a096a032a0a940974091402130632032a721a761a5a67587a390a380a3a273527375a1a471a371a051))).map Grid.toRows)
private def box27686_0_gram687_run0 : Option (Grid 12) := box27686_0_gram687_run0Rows.map Grid.ofRows
private theorem box27686_0_gram687_run0_eq : (box27686_0_gram685_right.bind (run row27686Orientation.signs 32 0x826186b921a796a561a596a382a38193a983a2738273a37263529571a621632198a096a032a0a940974091402130632032a721a761a5a67587a390a380a3a273527375a1a471a371a051)) = box27686_0_gram687_run0 := by decide +kernel

private def box27686_0_gram687_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram687_run0.bind (run row27686Orientation.signs 5 0x826186b921a796a561a5))).map Grid.toRows)
private def box27686_0_gram687_run32 : Option (Grid 12) := box27686_0_gram687_run32Rows.map Grid.ofRows
private theorem box27686_0_gram687_run32_eq : (box27686_0_gram687_run0.bind (run row27686Orientation.signs 5 0x826186b921a796a561a5)) = box27686_0_gram687_run32 := by decide +kernel

private theorem box27686_0_gram687_run : box27686_0_gram685_right.bind (run row27686Orientation.signs 37 0x826186b921a796a561a596a382a38193a983a2738273a37263529571a621632198a096a032a0a940974091402130632032a721a761a5a67587a390a380a3a273527375a1a471a371a051) = box27686_0_gram687_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x826186b921a796a561a596a382a38193a983a2738273a37263529571a621632198a096a032a0a940974091402130632032a721a761a5a67587a390a380a3a273527375a1a471a371a051 box27686_0_gram687_run0_eq (box27686_0_gram687_run32_eq)

def box27686_0_gram687 : Tree 12 := .close 37 0x826186b921a796a561a596a382a38193a983a2738273a37263529571a621632198a096a032a0a940974091402130632032a721a761a5a67587a390a380a3a273527375a1a471a371a051
private theorem box27686_0_gram687_checked : box27686_0_gram687.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram685_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram687_run (by decide +kernel)

def box27686_0_gram685 : Tree 12 := .split 23 0x217332a021a7a27332a0a27332a0a940a05197415031a2739143537140315043a072607275a1a471a37143717031 1 10 (144484250148832) box27686_0_gram686 box27686_0_gram687
private theorem box27686_0_gram685_checked : box27686_0_gram685.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram684_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram685_run box27686_0_gram685_left_eq box27686_0_gram685_right_eq box27686_0_gram686_checked box27686_0_gram687_checked

private def box27686_0_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram684_right.bind (run row27686Orientation.signs 32 0x98b698a3a9839843a372967186718471762198a084a02130321021a761a587a3a2738073a3729741a62132a0a940213021a787a38493a273a3729731403132a032a7a273a0739143a07287a1a471a37143717031))).map Grid.toRows)
private def box27686_0_gram688_run0 : Option (Grid 12) := box27686_0_gram688_run0Rows.map Grid.ofRows
private theorem box27686_0_gram688_run0_eq : (box27686_0_gram684_right.bind (run row27686Orientation.signs 32 0x98b698a3a9839843a372967186718471762198a084a02130321021a761a587a3a2738073a3729741a62132a0a940213021a787a38493a273a3729731403132a032a7a273a0739143a07287a1a471a37143717031)) = box27686_0_gram688_run0 := by decide +kernel

private def box27686_0_gram688_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram688_run0.bind (run row27686Orientation.signs 10 0x98b698a3a9839843a372967186718471762198a0))).map Grid.toRows)
private def box27686_0_gram688_run32 : Option (Grid 12) := box27686_0_gram688_run32Rows.map Grid.ofRows
private theorem box27686_0_gram688_run32_eq : (box27686_0_gram688_run0.bind (run row27686Orientation.signs 10 0x98b698a3a9839843a372967186718471762198a0)) = box27686_0_gram688_run32 := by decide +kernel

private theorem box27686_0_gram688_run : box27686_0_gram684_right.bind (run row27686Orientation.signs 42 0x98b698a3a9839843a372967186718471762198a084a02130321021a761a587a3a2738073a3729741a62132a0a940213021a787a38493a273a3729731403132a032a7a273a0739143a07287a1a471a37143717031) = box27686_0_gram688_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x98b698a3a9839843a372967186718471762198a084a02130321021a761a587a3a2738073a3729741a62132a0a940213021a787a38493a273a3729731403132a032a7a273a0739143a07287a1a471a37143717031 box27686_0_gram688_run0_eq (box27686_0_gram688_run32_eq)

def box27686_0_gram688 : Tree 12 := .close 42 0x98b698a3a9839843a372967186718471762198a084a02130321021a761a587a3a2738073a3729741a62132a0a940213021a787a38493a273a3729731403132a032a7a273a0739143a07287a1a471a37143717031
private theorem box27686_0_gram688_checked : box27686_0_gram688.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram684_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram688_run (by decide +kernel)

def box27686_0_gram684 : Tree 12 := .split 2 0x32707031 1 7 (-49302888639799) box27686_0_gram685 box27686_0_gram688
private theorem box27686_0_gram684_checked : box27686_0_gram684.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram680_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram684_run box27686_0_gram684_left_eq box27686_0_gram684_right_eq box27686_0_gram685_checked box27686_0_gram688_checked

def box27686_0_gram680 : Tree 12 := .split 5 0x61a54375957475a154a1 3 7 (70248578464206) box27686_0_gram681 box27686_0_gram684
private theorem box27686_0_gram680_checked : box27686_0_gram680.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram672_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram680_run box27686_0_gram680_left_eq box27686_0_gram680_right_eq box27686_0_gram681_checked box27686_0_gram684_checked

def box27686_0_gram672 : Tree 12 := .split 0 0x0 1 10 (132586579960203) box27686_0_gram673 box27686_0_gram680
theorem box27686_0_gram672_checked : box27686_0_gram672.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram671_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram672_run box27686_0_gram672_left_eq box27686_0_gram672_right_eq box27686_0_gram673_checked box27686_0_gram680_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
