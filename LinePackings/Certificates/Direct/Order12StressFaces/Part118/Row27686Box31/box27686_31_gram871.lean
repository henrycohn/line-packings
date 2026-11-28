module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram870_left.bind (run row27686Orientation.signs 12 0xa273a94075a3a471a03140313270a073a371537143717031))).map Grid.toRows)
private def box27686_31_gram871_run0 : Option (Grid 12) := box27686_31_gram871_run0Rows.map Grid.ofRows
private theorem box27686_31_gram871_run0_eq : (box27686_31_gram870_left.bind (run row27686Orientation.signs 12 0xa273a94075a3a471a03140313270a073a371537143717031)) = box27686_31_gram871_run0 := by decide +kernel

private theorem box27686_31_gram871_run : box27686_31_gram870_left.bind (run row27686Orientation.signs 12 0xa273a94075a3a471a03140313270a073a371537143717031) = box27686_31_gram871_run0 :=
  box27686_31_gram871_run0_eq

private def box27686_31_gram871_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram871_run0 0 0 1 7 (-86448839603444) false).map Grid.toRows)
private def box27686_31_gram871_left : Option (Grid 12) := box27686_31_gram871_leftRows.map Grid.ofRows
private theorem box27686_31_gram871_left_eq : splitChild? row27686Orientation.signs box27686_31_gram871_run0 0 0 1 7 (-86448839603444) false = box27686_31_gram871_left := by decide +kernel

private def box27686_31_gram871_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram871_run0 0 0 1 7 (-86448839603444) true).map Grid.toRows)
private def box27686_31_gram871_right : Option (Grid 12) := box27686_31_gram871_rightRows.map Grid.ofRows
private theorem box27686_31_gram871_right_eq : splitChild? row27686Orientation.signs box27686_31_gram871_run0 0 0 1 7 (-86448839603444) true = box27686_31_gram871_right := by decide +kernel

private def box27686_31_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram871_left.bind (run row27686Orientation.signs 32 0x527332a0a940a27332a098406320a273605284719731a03150314031327087a375a380a384935273a173a07398539543914375a15471a37153714371703132a0))).map Grid.toRows)
private def box27686_31_gram872_run0 : Option (Grid 12) := box27686_31_gram872_run0Rows.map Grid.ofRows
private theorem box27686_31_gram872_run0_eq : (box27686_31_gram871_left.bind (run row27686Orientation.signs 32 0x527332a0a940a27332a098406320a273605284719731a03150314031327087a375a380a384935273a173a07398539543914375a15471a37153714371703132a0)) = box27686_31_gram872_run0 := by decide +kernel

private theorem box27686_31_gram872_run : box27686_31_gram871_left.bind (run row27686Orientation.signs 32 0x527332a0a940a27332a098406320a273605284719731a03150314031327087a375a380a384935273a173a07398539543914375a15471a37153714371703132a0) = box27686_31_gram872_run0 :=
  box27686_31_gram872_run0_eq

private def box27686_31_gram872_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram872_run0 0 0 1 10 (150628163083244) false).map Grid.toRows)
private def box27686_31_gram872_left : Option (Grid 12) := box27686_31_gram872_leftRows.map Grid.ofRows
private theorem box27686_31_gram872_left_eq : splitChild? row27686Orientation.signs box27686_31_gram872_run0 0 0 1 10 (150628163083244) false = box27686_31_gram872_left := by decide +kernel

private def box27686_31_gram872_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram872_run0 0 0 1 10 (150628163083244) true).map Grid.toRows)
private def box27686_31_gram872_right : Option (Grid 12) := box27686_31_gram872_rightRows.map Grid.ofRows
private theorem box27686_31_gram872_right_eq : splitChild? row27686Orientation.signs box27686_31_gram872_run0 0 0 1 10 (150628163083244) true = box27686_31_gram872_right := by decide +kernel

private def box27686_31_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram872_left.bind (run row27686Orientation.signs 15 0x763296a032a0a940a67590a3a2736352605232a0a940527375a1a471a031))).map Grid.toRows)
private def box27686_31_gram873_run0 : Option (Grid 12) := box27686_31_gram873_run0Rows.map Grid.ofRows
private theorem box27686_31_gram873_run0_eq : (box27686_31_gram872_left.bind (run row27686Orientation.signs 15 0x763296a032a0a940a67590a3a2736352605232a0a940527375a1a471a031)) = box27686_31_gram873_run0 := by decide +kernel

private theorem box27686_31_gram873_run : box27686_31_gram872_left.bind (run row27686Orientation.signs 15 0x763296a032a0a940a67590a3a2736352605232a0a940527375a1a471a031) = box27686_31_gram873_run0 :=
  box27686_31_gram873_run0_eq

private def box27686_31_gram873_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram873_run0 0 0 3 7 (-18770738986534) false).map Grid.toRows)
private def box27686_31_gram873_left : Option (Grid 12) := box27686_31_gram873_leftRows.map Grid.ofRows
private theorem box27686_31_gram873_left_eq : splitChild? row27686Orientation.signs box27686_31_gram873_run0 0 0 3 7 (-18770738986534) false = box27686_31_gram873_left := by decide +kernel

private def box27686_31_gram873_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram873_run0 0 0 3 7 (-18770738986534) true).map Grid.toRows)
private def box27686_31_gram873_right : Option (Grid 12) := box27686_31_gram873_rightRows.map Grid.ofRows
private theorem box27686_31_gram873_right_eq : splitChild? row27686Orientation.signs box27686_31_gram873_run0 0 0 3 7 (-18770738986534) true = box27686_31_gram873_right := by decide +kernel

private def box27686_31_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram873_left.bind (run row27686Orientation.signs 32 0x94539562965296b898b6529696a392a39873956263526371862192a032a0a940974086b961a5a67596a390a398739573a2738273527381732173a6536352763287a1547163715371a031403132a0a9409740a67587a375a3a2735273a0737632a371537143717031))).map Grid.toRows)
private def box27686_31_gram874_run0 : Option (Grid 12) := box27686_31_gram874_run0Rows.map Grid.ofRows
private theorem box27686_31_gram874_run0_eq : (box27686_31_gram873_left.bind (run row27686Orientation.signs 32 0x94539562965296b898b6529696a392a39873956263526371862192a032a0a940974086b961a5a67596a390a398739573a2738273527381732173a6536352763287a1547163715371a031403132a0a9409740a67587a375a3a2735273a0737632a371537143717031)) = box27686_31_gram874_run0 := by decide +kernel

private def box27686_31_gram874_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram874_run0.bind (run row27686Orientation.signs 20 0x94539562965296b898b6529696a392a39873956263526371862192a032a0a940974086b961a5a675))).map Grid.toRows)
private def box27686_31_gram874_run32 : Option (Grid 12) := box27686_31_gram874_run32Rows.map Grid.ofRows
private theorem box27686_31_gram874_run32_eq : (box27686_31_gram874_run0.bind (run row27686Orientation.signs 20 0x94539562965296b898b6529696a392a39873956263526371862192a032a0a940974086b961a5a675)) = box27686_31_gram874_run32 := by decide +kernel

private theorem box27686_31_gram874_run : box27686_31_gram873_left.bind (run row27686Orientation.signs 52 0x94539562965296b898b6529696a392a39873956263526371862192a032a0a940974086b961a5a67596a390a398739573a2738273527381732173a6536352763287a1547163715371a031403132a0a9409740a67587a375a3a2735273a0737632a371537143717031) = box27686_31_gram874_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x94539562965296b898b6529696a392a39873956263526371862192a032a0a940974086b961a5a67596a390a398739573a2738273527381732173a6536352763287a1547163715371a031403132a0a9409740a67587a375a3a2735273a0737632a371537143717031 box27686_31_gram874_run0_eq (box27686_31_gram874_run32_eq)

def box27686_31_gram874 : Tree 12 := .close 52 0x94539562965296b898b6529696a392a39873956263526371862192a032a0a940974086b961a5a67596a390a398739573a2738273527381732173a6536352763287a1547163715371a031403132a0a9409740a67587a375a3a2735273a0737632a371537143717031
private theorem box27686_31_gram874_checked : box27686_31_gram874.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram873_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram874_run (by decide +kernel)

private def box27686_31_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram873_right.bind (run row27686Orientation.signs 32 0x9562965296b898b6529695629652862186b996b861a596a392a3a273827352732173a653956263526371862192a032a0a940954086b996b861a5a67596a392a390a3a2738273527381732173a6536352763287a16371862132a0a94086b961a5a67596a39873a27382735273817321735073a6536352763287a154715371a03132a0a9409740a67587a390a3a27352738173a073a37163717031))).map Grid.toRows)
private def box27686_31_gram875_run0 : Option (Grid 12) := box27686_31_gram875_run0Rows.map Grid.ofRows
private theorem box27686_31_gram875_run0_eq : (box27686_31_gram873_right.bind (run row27686Orientation.signs 32 0x9562965296b898b6529695629652862186b996b861a596a392a3a273827352732173a653956263526371862192a032a0a940954086b996b861a5a67596a392a390a3a2738273527381732173a6536352763287a16371862132a0a94086b961a5a67596a39873a27382735273817321735073a6536352763287a154715371a03132a0a9409740a67587a390a3a27352738173a073a37163717031)) = box27686_31_gram875_run0 := by decide +kernel

private def box27686_31_gram875_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram875_run0.bind (run row27686Orientation.signs 32 0x9562965296b898b6529695629652862186b996b861a596a392a3a273827352732173a653956263526371862192a032a0a940954086b996b861a5a67596a392a390a3a2738273527381732173a6536352763287a16371862132a0))).map Grid.toRows)
private def box27686_31_gram875_run32 : Option (Grid 12) := box27686_31_gram875_run32Rows.map Grid.ofRows
private theorem box27686_31_gram875_run32_eq : (box27686_31_gram875_run0.bind (run row27686Orientation.signs 32 0x9562965296b898b6529695629652862186b996b861a596a392a3a273827352732173a653956263526371862192a032a0a940954086b996b861a5a67596a392a390a3a2738273527381732173a6536352763287a16371862132a0)) = box27686_31_gram875_run32 := by decide +kernel

private def box27686_31_gram875_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram875_run32.bind (run row27686Orientation.signs 13 0x9562965296b898b6529695629652862186b996b861a596a392a3))).map Grid.toRows)
private def box27686_31_gram875_run64 : Option (Grid 12) := box27686_31_gram875_run64Rows.map Grid.ofRows
private theorem box27686_31_gram875_run64_eq : (box27686_31_gram875_run32.bind (run row27686Orientation.signs 13 0x9562965296b898b6529695629652862186b996b861a596a392a3)) = box27686_31_gram875_run64 := by decide +kernel

private theorem box27686_31_gram875_run : box27686_31_gram873_right.bind (run row27686Orientation.signs 77 0x9562965296b898b6529695629652862186b996b861a596a392a3a273827352732173a653956263526371862192a032a0a940954086b996b861a5a67596a392a390a3a2738273527381732173a6536352763287a16371862132a0a94086b961a5a67596a39873a27382735273817321735073a6536352763287a154715371a03132a0a9409740a67587a390a3a27352738173a073a37163717031) = box27686_31_gram875_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x9562965296b898b6529695629652862186b996b861a596a392a3a273827352732173a653956263526371862192a032a0a940954086b996b861a5a67596a392a390a3a2738273527381732173a6536352763287a16371862132a0a94086b961a5a67596a39873a27382735273817321735073a6536352763287a154715371a03132a0a9409740a67587a390a3a27352738173a073a37163717031 box27686_31_gram875_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x9562965296b898b6529695629652862186b996b861a596a392a3a273827352732173a653956263526371862192a032a0a940954086b996b861a5a67596a392a390a3a2738273527381732173a6536352763287a16371862132a0 box27686_31_gram875_run32_eq (box27686_31_gram875_run64_eq))

def box27686_31_gram875 : Tree 12 := .close 77 0x9562965296b898b6529695629652862186b996b861a596a392a3a273827352732173a653956263526371862192a032a0a940954086b996b861a5a67596a392a390a3a2738273527381732173a6536352763287a16371862132a0a94086b961a5a67596a39873a27382735273817321735073a6536352763287a154715371a03132a0a9409740a67587a390a3a27352738173a073a37163717031
private theorem box27686_31_gram875_checked : box27686_31_gram875.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram873_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram875_run (by decide +kernel)

def box27686_31_gram873 : Tree 12 := .split 15 0x763296a032a0a940a67590a3a2736352605232a0a940527375a1a471a031 3 7 (-18770738986534) box27686_31_gram874 box27686_31_gram875
private theorem box27686_31_gram873_checked : box27686_31_gram873.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram872_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram873_run box27686_31_gram873_left_eq box27686_31_gram873_right_eq box27686_31_gram874_checked box27686_31_gram875_checked

private def box27686_31_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram872_right.bind (run row27686Orientation.signs 32 0x926596a392a35273a653a94395439562635275a173a1a4715471a371637153714371962196a092a032a0a9409140a62061a575a371a321a390a3a2735273a1732173a073a6536352605275a173a1a471a371a431a031))).map Grid.toRows)
private def box27686_31_gram876_run0 : Option (Grid 12) := box27686_31_gram876_run0Rows.map Grid.ofRows
private theorem box27686_31_gram876_run0_eq : (box27686_31_gram872_right.bind (run row27686Orientation.signs 32 0x926596a392a35273a653a94395439562635275a173a1a4715471a371637153714371962196a092a032a0a9409140a62061a575a371a321a390a3a2735273a1732173a073a6536352605275a173a1a471a371a431a031)) = box27686_31_gram876_run0 := by decide +kernel

private def box27686_31_gram876_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram876_run0.bind (run row27686Orientation.signs 11 0x926596a392a35273a653a94395439562635275a173a1))).map Grid.toRows)
private def box27686_31_gram876_run32 : Option (Grid 12) := box27686_31_gram876_run32Rows.map Grid.ofRows
private theorem box27686_31_gram876_run32_eq : (box27686_31_gram876_run0.bind (run row27686Orientation.signs 11 0x926596a392a35273a653a94395439562635275a173a1)) = box27686_31_gram876_run32 := by decide +kernel

private theorem box27686_31_gram876_run : box27686_31_gram872_right.bind (run row27686Orientation.signs 43 0x926596a392a35273a653a94395439562635275a173a1a4715471a371637153714371962196a092a032a0a9409140a62061a575a371a321a390a3a2735273a1732173a073a6536352605275a173a1a471a371a431a031) = box27686_31_gram876_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x926596a392a35273a653a94395439562635275a173a1a4715471a371637153714371962196a092a032a0a9409140a62061a575a371a321a390a3a2735273a1732173a073a6536352605275a173a1a471a371a431a031 box27686_31_gram876_run0_eq (box27686_31_gram876_run32_eq)

def box27686_31_gram876 : Tree 12 := .close 43 0x926596a392a35273a653a94395439562635275a173a1a4715471a371637153714371962196a092a032a0a9409140a62061a575a371a321a390a3a2735273a1732173a073a6536352605275a173a1a471a371a431a031
private theorem box27686_31_gram876_checked : box27686_31_gram876.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram872_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram876_run (by decide +kernel)

def box27686_31_gram872 : Tree 12 := .split 32 0x527332a0a940a27332a098406320a273605284719731a03150314031327087a375a380a384935273a173a07398539543914375a15471a37153714371703132a0 1 10 (150628163083244) box27686_31_gram873 box27686_31_gram876
private theorem box27686_31_gram872_checked : box27686_31_gram872.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram871_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram872_run box27686_31_gram872_left_eq box27686_31_gram872_right_eq box27686_31_gram873_checked box27686_31_gram876_checked

private def box27686_31_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram871_right.bind (run row27686Orientation.signs 32 0x52969265957492a3a273a95397539562965292a032a09540961061a592a390a3a2735273a6539562635260525471503192a032a0a940632075a390a350a3a2735273a4715371a031403132a0a94075a390a3a273a173a0739143a471a37153714371703132a0))).map Grid.toRows)
private def box27686_31_gram877_run0 : Option (Grid 12) := box27686_31_gram877_run0Rows.map Grid.ofRows
private theorem box27686_31_gram877_run0_eq : (box27686_31_gram871_right.bind (run row27686Orientation.signs 32 0x52969265957492a3a273a95397539562965292a032a09540961061a592a390a3a2735273a6539562635260525471503192a032a0a940632075a390a350a3a2735273a4715371a031403132a0a94075a390a3a273a173a0739143a471a37153714371703132a0)) = box27686_31_gram877_run0 := by decide +kernel

private def box27686_31_gram877_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram877_run0.bind (run row27686Orientation.signs 19 0x52969265957492a3a273a95397539562965292a032a09540961061a592a390a3a2735273a653))).map Grid.toRows)
private def box27686_31_gram877_run32 : Option (Grid 12) := box27686_31_gram877_run32Rows.map Grid.ofRows
private theorem box27686_31_gram877_run32_eq : (box27686_31_gram877_run0.bind (run row27686Orientation.signs 19 0x52969265957492a3a273a95397539562965292a032a09540961061a592a390a3a2735273a653)) = box27686_31_gram877_run32 := by decide +kernel

private theorem box27686_31_gram877_run : box27686_31_gram871_right.bind (run row27686Orientation.signs 51 0x52969265957492a3a273a95397539562965292a032a09540961061a592a390a3a2735273a6539562635260525471503192a032a0a940632075a390a350a3a2735273a4715371a031403132a0a94075a390a3a273a173a0739143a471a37153714371703132a0) = box27686_31_gram877_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x52969265957492a3a273a95397539562965292a032a09540961061a592a390a3a2735273a6539562635260525471503192a032a0a940632075a390a350a3a2735273a4715371a031403132a0a94075a390a3a273a173a0739143a471a37153714371703132a0 box27686_31_gram877_run0_eq (box27686_31_gram877_run32_eq)

def box27686_31_gram877 : Tree 12 := .close 51 0x52969265957492a3a273a95397539562965292a032a09540961061a592a390a3a2735273a6539562635260525471503192a032a0a940632075a390a350a3a2735273a4715371a031403132a0a94075a390a3a273a173a0739143a471a37153714371703132a0
private theorem box27686_31_gram877_checked : box27686_31_gram877.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram871_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram877_run (by decide +kernel)

def box27686_31_gram871 : Tree 12 := .split 12 0xa273a94075a3a471a03140313270a073a371537143717031 1 7 (-86448839603444) box27686_31_gram872 box27686_31_gram877
theorem box27686_31_gram871_checked : box27686_31_gram871.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram870_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram871_run box27686_31_gram871_left_eq box27686_31_gram871_right_eq box27686_31_gram872_checked box27686_31_gram877_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
