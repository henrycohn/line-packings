module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram872_right.bind (run row27686Orientation.signs 1 0x6372))).map Grid.toRows)
private def box27686_26_gram886_run0 : Option (Grid 12) := box27686_26_gram886_run0Rows.map Grid.ofRows
private theorem box27686_26_gram886_run0_eq : (box27686_26_gram872_right.bind (run row27686Orientation.signs 1 0x6372)) = box27686_26_gram886_run0 := by decide +kernel

private theorem box27686_26_gram886_run : box27686_26_gram872_right.bind (run row27686Orientation.signs 1 0x6372) = box27686_26_gram886_run0 :=
  box27686_26_gram886_run0_eq

private def box27686_26_gram886_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram886_run0 0 0 1 7 (-61637225061037) false).map Grid.toRows)
private def box27686_26_gram886_left : Option (Grid 12) := box27686_26_gram886_leftRows.map Grid.ofRows
private theorem box27686_26_gram886_left_eq : splitChild? row27686Orientation.signs box27686_26_gram886_run0 0 0 1 7 (-61637225061037) false = box27686_26_gram886_left := by decide +kernel

private def box27686_26_gram886_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram886_run0 0 0 1 7 (-61637225061037) true).map Grid.toRows)
private def box27686_26_gram886_right : Option (Grid 12) := box27686_26_gram886_rightRows.map Grid.ofRows
private theorem box27686_26_gram886_right_eq : splitChild? row27686Orientation.signs box27686_26_gram886_run0 0 0 1 7 (-61637225061037) true = box27686_26_gram886_right := by decide +kernel

private def box27686_26_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram886_left.bind (run row27686Orientation.signs 24 0x2173321021733210217395403210857321735371503140313210957487a32173914375a15471a3716371537143717031))).map Grid.toRows)
private def box27686_26_gram887_run0 : Option (Grid 12) := box27686_26_gram887_run0Rows.map Grid.ofRows
private theorem box27686_26_gram887_run0_eq : (box27686_26_gram886_left.bind (run row27686Orientation.signs 24 0x2173321021733210217395403210857321735371503140313210957487a32173914375a15471a3716371537143717031)) = box27686_26_gram887_run0 := by decide +kernel

private theorem box27686_26_gram887_run : box27686_26_gram886_left.bind (run row27686Orientation.signs 24 0x2173321021733210217395403210857321735371503140313210957487a32173914375a15471a3716371537143717031) = box27686_26_gram887_run0 :=
  box27686_26_gram887_run0_eq

private def box27686_26_gram887_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram887_run0 0 0 1 10 (125427961501279) false).map Grid.toRows)
private def box27686_26_gram887_left : Option (Grid 12) := box27686_26_gram887_leftRows.map Grid.ofRows
private theorem box27686_26_gram887_left_eq : splitChild? row27686Orientation.signs box27686_26_gram887_run0 0 0 1 10 (125427961501279) false = box27686_26_gram887_left := by decide +kernel

private def box27686_26_gram887_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram887_run0 0 0 1 10 (125427961501279) true).map Grid.toRows)
private def box27686_26_gram887_right : Option (Grid 12) := box27686_26_gram887_rightRows.map Grid.ofRows
private theorem box27686_26_gram887_right_eq : splitChild? row27686Orientation.signs box27686_26_gram887_run0 0 0 1 10 (125427961501279) true = box27686_26_gram887_right := by decide +kernel

private def box27686_26_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram887_left.bind (run row27686Orientation.signs 32 0x32656394649396836492648186b996b864a561a596a3a69363528621a9409840321086b996b861a5a67596a392a382a390a3849382735273817321738073a6536352763287a196718471a051423150318621a9409840321061a587a382a390a38493a9839783a273827352738173217380735073a6537653635284715371a051a3419731a9409840321084a7a67587a380a3849352732173a073807350739853954387a175a154a1a471a3713210))).map Grid.toRows)
private def box27686_26_gram888_run0 : Option (Grid 12) := box27686_26_gram888_run0Rows.map Grid.ofRows
private theorem box27686_26_gram888_run0_eq : (box27686_26_gram887_left.bind (run row27686Orientation.signs 32 0x32656394649396836492648186b996b864a561a596a3a69363528621a9409840321086b996b861a5a67596a392a382a390a3849382735273817321738073a6536352763287a196718471a051423150318621a9409840321061a587a382a390a38493a9839783a273827352738173217380735073a6537653635284715371a051a3419731a9409840321084a7a67587a380a3849352732173a073807350739853954387a175a154a1a471a3713210)) = box27686_26_gram888_run0 := by decide +kernel

private def box27686_26_gram888_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram888_run0.bind (run row27686Orientation.signs 32 0x32656394649396836492648186b996b864a561a596a3a69363528621a9409840321086b996b861a5a67596a392a382a390a3849382735273817321738073a6536352763287a196718471a051423150318621a9409840321061a587a382a390a38493a9839783a273827352738173))).map Grid.toRows)
private def box27686_26_gram888_run32 : Option (Grid 12) := box27686_26_gram888_run32Rows.map Grid.ofRows
private theorem box27686_26_gram888_run32_eq : (box27686_26_gram888_run0.bind (run row27686Orientation.signs 32 0x32656394649396836492648186b996b864a561a596a3a69363528621a9409840321086b996b861a5a67596a392a382a390a3849382735273817321738073a6536352763287a196718471a051423150318621a9409840321061a587a382a390a38493a9839783a273827352738173)) = box27686_26_gram888_run32 := by decide +kernel

private def box27686_26_gram888_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram888_run32.bind (run row27686Orientation.signs 23 0x32656394649396836492648186b996b864a561a596a3a69363528621a9409840321086b996b861a5a67596a392a3))).map Grid.toRows)
private def box27686_26_gram888_run64 : Option (Grid 12) := box27686_26_gram888_run64Rows.map Grid.ofRows
private theorem box27686_26_gram888_run64_eq : (box27686_26_gram888_run32.bind (run row27686Orientation.signs 23 0x32656394649396836492648186b996b864a561a596a3a69363528621a9409840321086b996b861a5a67596a392a3)) = box27686_26_gram888_run64 := by decide +kernel

private theorem box27686_26_gram888_run : box27686_26_gram887_left.bind (run row27686Orientation.signs 87 0x32656394649396836492648186b996b864a561a596a3a69363528621a9409840321086b996b861a5a67596a392a382a390a3849382735273817321738073a6536352763287a196718471a051423150318621a9409840321061a587a382a390a38493a9839783a273827352738173217380735073a6537653635284715371a051a3419731a9409840321084a7a67587a380a3849352732173a073807350739853954387a175a154a1a471a3713210) = box27686_26_gram888_run64 :=
  run_from_eq row27686Orientation.signs 32 55 0x32656394649396836492648186b996b864a561a596a3a69363528621a9409840321086b996b861a5a67596a392a382a390a3849382735273817321738073a6536352763287a196718471a051423150318621a9409840321061a587a382a390a38493a9839783a273827352738173217380735073a6537653635284715371a051a3419731a9409840321084a7a67587a380a3849352732173a073807350739853954387a175a154a1a471a3713210 box27686_26_gram888_run0_eq (run_from_eq row27686Orientation.signs 32 23 0x32656394649396836492648186b996b864a561a596a3a69363528621a9409840321086b996b861a5a67596a392a382a390a3849382735273817321738073a6536352763287a196718471a051423150318621a9409840321061a587a382a390a38493a9839783a273827352738173 box27686_26_gram888_run32_eq (box27686_26_gram888_run64_eq))

def box27686_26_gram888 : Tree 12 := .close 87 0x32656394649396836492648186b996b864a561a596a3a69363528621a9409840321086b996b861a5a67596a392a382a390a3849382735273817321738073a6536352763287a196718471a051423150318621a9409840321061a587a382a390a38493a9839783a273827352738173217380735073a6537653635284715371a051a3419731a9409840321084a7a67587a380a3849352732173a073807350739853954387a175a154a1a471a3713210
private theorem box27686_26_gram888_checked : box27686_26_gram888.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram887_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram888_run (by decide +kernel)

private def box27686_26_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram887_right.bind (run row27686Orientation.signs 28 0x98409140321061a590a38493527321738073a6537653635284715371a9409840321084a787a380a352732173a07387a175a1a471a3713210))).map Grid.toRows)
private def box27686_26_gram889_run0 : Option (Grid 12) := box27686_26_gram889_run0Rows.map Grid.ofRows
private theorem box27686_26_gram889_run0_eq : (box27686_26_gram887_right.bind (run row27686Orientation.signs 28 0x98409140321061a590a38493527321738073a6537653635284715371a9409840321084a787a380a352732173a07387a175a1a471a3713210)) = box27686_26_gram889_run0 := by decide +kernel

private theorem box27686_26_gram889_run : box27686_26_gram887_right.bind (run row27686Orientation.signs 28 0x98409140321061a590a38493527321738073a6537653635284715371a9409840321084a787a380a352732173a07387a175a1a471a3713210) = box27686_26_gram889_run0 :=
  box27686_26_gram889_run0_eq

private def box27686_26_gram889_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram889_run0 0 0 3 7 (14211201545229) false).map Grid.toRows)
private def box27686_26_gram889_left : Option (Grid 12) := box27686_26_gram889_leftRows.map Grid.ofRows
private theorem box27686_26_gram889_left_eq : splitChild? row27686Orientation.signs box27686_26_gram889_run0 0 0 3 7 (14211201545229) false = box27686_26_gram889_left := by decide +kernel

private def box27686_26_gram889_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram889_run0 0 0 3 7 (14211201545229) true).map Grid.toRows)
private def box27686_26_gram889_right : Option (Grid 12) := box27686_26_gram889_rightRows.map Grid.ofRows
private theorem box27686_26_gram889_right_eq : splitChild? row27686Orientation.signs box27686_26_gram889_run0 0 0 3 7 (14211201545229) true = box27686_26_gram889_right := by decide +kernel

private def box27686_26_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram889_left.bind (run row27686Orientation.signs 32 0x86b996b898b696a363526371a6218621a9409840321086b961a5a67596a39873a273827352738173217380736352763287a184716371a05197314031a621a9409840321061a5a67587a390a38493a983a273527381732173a0735073a6539143635276329671a3715371437197317031))).map Grid.toRows)
private def box27686_26_gram890_run0 : Option (Grid 12) := box27686_26_gram890_run0Rows.map Grid.ofRows
private theorem box27686_26_gram890_run0_eq : (box27686_26_gram889_left.bind (run row27686Orientation.signs 32 0x86b996b898b696a363526371a6218621a9409840321086b961a5a67596a39873a273827352738173217380736352763287a184716371a05197314031a621a9409840321061a5a67587a390a38493a983a273527381732173a0735073a6539143635276329671a3715371437197317031)) = box27686_26_gram890_run0 := by decide +kernel

private def box27686_26_gram890_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram890_run0.bind (run row27686Orientation.signs 24 0x86b996b898b696a363526371a6218621a9409840321086b961a5a67596a39873a2738273527381732173807363527632))).map Grid.toRows)
private def box27686_26_gram890_run32 : Option (Grid 12) := box27686_26_gram890_run32Rows.map Grid.ofRows
private theorem box27686_26_gram890_run32_eq : (box27686_26_gram890_run0.bind (run row27686Orientation.signs 24 0x86b996b898b696a363526371a6218621a9409840321086b961a5a67596a39873a2738273527381732173807363527632)) = box27686_26_gram890_run32 := by decide +kernel

private theorem box27686_26_gram890_run : box27686_26_gram889_left.bind (run row27686Orientation.signs 56 0x86b996b898b696a363526371a6218621a9409840321086b961a5a67596a39873a273827352738173217380736352763287a184716371a05197314031a621a9409840321061a5a67587a390a38493a983a273527381732173a0735073a6539143635276329671a3715371437197317031) = box27686_26_gram890_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x86b996b898b696a363526371a6218621a9409840321086b961a5a67596a39873a273827352738173217380736352763287a184716371a05197314031a621a9409840321061a5a67587a390a38493a983a273527381732173a0735073a6539143635276329671a3715371437197317031 box27686_26_gram890_run0_eq (box27686_26_gram890_run32_eq)

def box27686_26_gram890 : Tree 12 := .close 56 0x86b996b898b696a363526371a6218621a9409840321086b961a5a67596a39873a273827352738173217380736352763287a184716371a05197314031a621a9409840321061a5a67587a390a38493a983a273527381732173a0735073a6539143635276329671a3715371437197317031
private theorem box27686_26_gram890_checked : box27686_26_gram890.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram889_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram890_run (by decide +kernel)

private def box27686_26_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram889_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a675635276329671a62186217621a94098409140321086b961a590a3978398738273527381732173a07380736352763287a196718471705197314031a62176219840321097a387a3a983a27381732173807350739143a3714371))).map Grid.toRows)
private def box27686_26_gram891_run0 : Option (Grid 12) := box27686_26_gram891_run0Rows.map Grid.ofRows
private theorem box27686_26_gram891_run0_eq : (box27686_26_gram889_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a675635276329671a62186217621a94098409140321086b961a590a3978398738273527381732173a07380736352763287a196718471705197314031a62176219840321097a387a3a983a27381732173807350739143a3714371)) = box27686_26_gram891_run0 := by decide +kernel

private def box27686_26_gram891_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram891_run0.bind (run row27686Orientation.signs 16 0x63a996b898b6a675635276329671a62186217621a94098409140321086b961a5))).map Grid.toRows)
private def box27686_26_gram891_run32 : Option (Grid 12) := box27686_26_gram891_run32Rows.map Grid.ofRows
private theorem box27686_26_gram891_run32_eq : (box27686_26_gram891_run0.bind (run row27686Orientation.signs 16 0x63a996b898b6a675635276329671a62186217621a94098409140321086b961a5)) = box27686_26_gram891_run32 := by decide +kernel

private theorem box27686_26_gram891_run : box27686_26_gram889_right.bind (run row27686Orientation.signs 48 0x63a996b898b6a675635276329671a62186217621a94098409140321086b961a590a3978398738273527381732173a07380736352763287a196718471705197314031a62176219840321097a387a3a983a27381732173807350739143a3714371) = box27686_26_gram891_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x63a996b898b6a675635276329671a62186217621a94098409140321086b961a590a3978398738273527381732173a07380736352763287a196718471705197314031a62176219840321097a387a3a983a27381732173807350739143a3714371 box27686_26_gram891_run0_eq (box27686_26_gram891_run32_eq)

def box27686_26_gram891 : Tree 12 := .close 48 0x63a996b898b6a675635276329671a62186217621a94098409140321086b961a590a3978398738273527381732173a07380736352763287a196718471705197314031a62176219840321097a387a3a983a27381732173807350739143a3714371
private theorem box27686_26_gram891_checked : box27686_26_gram891.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram889_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram891_run (by decide +kernel)

def box27686_26_gram889 : Tree 12 := .split 28 0x98409140321061a590a38493527321738073a6537653635284715371a9409840321084a787a380a352732173a07387a175a1a471a3713210 3 7 (14211201545229) box27686_26_gram890 box27686_26_gram891
private theorem box27686_26_gram889_checked : box27686_26_gram889.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram887_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram889_run box27686_26_gram889_left_eq box27686_26_gram889_right_eq box27686_26_gram890_checked box27686_26_gram891_checked

def box27686_26_gram887 : Tree 12 := .split 24 0x2173321021733210217395403210857321735371503140313210957487a32173914375a15471a3716371537143717031 1 10 (125427961501279) box27686_26_gram888 box27686_26_gram889
private theorem box27686_26_gram887_checked : box27686_26_gram887.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram886_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram887_run box27686_26_gram887_left_eq box27686_26_gram887_right_eq box27686_26_gram888_checked box27686_26_gram889_checked

private def box27686_26_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram886_right.bind (run row27686Orientation.signs 27 0x2130321061a52173a6212130321061a5a2732173a62121303210a273217361524031213032105273217376539143a371537143717031))).map Grid.toRows)
private def box27686_26_gram892_run0 : Option (Grid 12) := box27686_26_gram892_run0Rows.map Grid.ofRows
private theorem box27686_26_gram892_run0_eq : (box27686_26_gram886_right.bind (run row27686Orientation.signs 27 0x2130321061a52173a6212130321061a5a2732173a62121303210a273217361524031213032105273217376539143a371537143717031)) = box27686_26_gram892_run0 := by decide +kernel

private theorem box27686_26_gram892_run : box27686_26_gram886_right.bind (run row27686Orientation.signs 27 0x2130321061a52173a6212130321061a5a2732173a62121303210a273217361524031213032105273217376539143a371537143717031) = box27686_26_gram892_run0 :=
  box27686_26_gram892_run0_eq

private def box27686_26_gram892_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram892_run0 0 0 1 10 (125427961501279) false).map Grid.toRows)
private def box27686_26_gram892_left : Option (Grid 12) := box27686_26_gram892_leftRows.map Grid.ofRows
private theorem box27686_26_gram892_left_eq : splitChild? row27686Orientation.signs box27686_26_gram892_run0 0 0 1 10 (125427961501279) false = box27686_26_gram892_left := by decide +kernel

private def box27686_26_gram892_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram892_run0 0 0 1 10 (125427961501279) true).map Grid.toRows)
private def box27686_26_gram892_right : Option (Grid 12) := box27686_26_gram892_rightRows.map Grid.ofRows
private theorem box27686_26_gram892_right_eq : splitChild? row27686Orientation.signs box27686_26_gram892_run0 0 0 1 10 (125427961501279) true = box27686_26_gram892_right := by decide +kernel

private def box27686_26_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram892_left.bind (run row27686Orientation.signs 32 0x216552a3a273a38261828132826186b996b898b69671973186219840914061a582a390a38493827381738073763284715371a031a6216321a940984084a761a587a380a3a273a073807387a175a1a471a3716371a621762121303210))).map Grid.toRows)
private def box27686_26_gram893_run0 : Option (Grid 12) := box27686_26_gram893_run0Rows.map Grid.ofRows
private theorem box27686_26_gram893_run0_eq : (box27686_26_gram892_left.bind (run row27686Orientation.signs 32 0x216552a3a273a38261828132826186b996b898b69671973186219840914061a582a390a38493827381738073763284715371a031a6216321a940984084a761a587a380a3a273a073807387a175a1a471a3716371a621762121303210)) = box27686_26_gram893_run0 := by decide +kernel

private def box27686_26_gram893_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram893_run0.bind (run row27686Orientation.signs 14 0x216552a3a273a38261828132826186b996b898b69671973186219840))).map Grid.toRows)
private def box27686_26_gram893_run32 : Option (Grid 12) := box27686_26_gram893_run32Rows.map Grid.ofRows
private theorem box27686_26_gram893_run32_eq : (box27686_26_gram893_run0.bind (run row27686Orientation.signs 14 0x216552a3a273a38261828132826186b996b898b69671973186219840)) = box27686_26_gram893_run32 := by decide +kernel

private theorem box27686_26_gram893_run : box27686_26_gram892_left.bind (run row27686Orientation.signs 46 0x216552a3a273a38261828132826186b996b898b69671973186219840914061a582a390a38493827381738073763284715371a031a6216321a940984084a761a587a380a3a273a073807387a175a1a471a3716371a621762121303210) = box27686_26_gram893_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x216552a3a273a38261828132826186b996b898b69671973186219840914061a582a390a38493827381738073763284715371a031a6216321a940984084a761a587a380a3a273a073807387a175a1a471a3716371a621762121303210 box27686_26_gram893_run0_eq (box27686_26_gram893_run32_eq)

def box27686_26_gram893 : Tree 12 := .close 46 0x216552a3a273a38261828132826186b996b898b69671973186219840914061a582a390a38493827381738073763284715371a031a6216321a940984084a761a587a380a3a273a073807387a175a1a471a3716371a621762121303210
private theorem box27686_26_gram893_checked : box27686_26_gram893.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram892_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram893_run (by decide +kernel)

private def box27686_26_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram892_right.bind (run row27686Orientation.signs 6 0xa940a07387a175a154a1a471))).map Grid.toRows)
private def box27686_26_gram894_run0 : Option (Grid 12) := box27686_26_gram894_run0Rows.map Grid.ofRows
private theorem box27686_26_gram894_run0_eq : (box27686_26_gram892_right.bind (run row27686Orientation.signs 6 0xa940a07387a175a154a1a471)) = box27686_26_gram894_run0 := by decide +kernel

private theorem box27686_26_gram894_run : box27686_26_gram892_right.bind (run row27686Orientation.signs 6 0xa940a07387a175a154a1a471) = box27686_26_gram894_run0 :=
  box27686_26_gram894_run0_eq

private def box27686_26_gram894_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram894_run0 0 0 3 7 (14211201545229) false).map Grid.toRows)
private def box27686_26_gram894_left : Option (Grid 12) := box27686_26_gram894_leftRows.map Grid.ofRows
private theorem box27686_26_gram894_left_eq : splitChild? row27686Orientation.signs box27686_26_gram894_run0 0 0 3 7 (14211201545229) false = box27686_26_gram894_left := by decide +kernel

private def box27686_26_gram894_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram894_run0 0 0 3 7 (14211201545229) true).map Grid.toRows)
private def box27686_26_gram894_right : Option (Grid 12) := box27686_26_gram894_rightRows.map Grid.ofRows
private theorem box27686_26_gram894_right_eq : splitChild? row27686Orientation.signs box27686_26_gram894_run0 0 0 3 7 (14211201545229) true = box27686_26_gram894_right := by decide +kernel

private def box27686_26_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram894_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686b996b898b6965263528621984095402130321086b984a798b661a592a390a3a2738273527381732173965287a182a196715031a62186217621a94098402130321061a592a390a3a2738273527381732173a073807350739543703282a1547153714031a621a9402130321084a743a7957487a375a390a3a2732173a073a3715371437197317031))).map Grid.toRows)
private def box27686_26_gram895_run0 : Option (Grid 12) := box27686_26_gram895_run0Rows.map Grid.ofRows
private theorem box27686_26_gram895_run0_eq : (box27686_26_gram894_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686b996b898b6965263528621984095402130321086b984a798b661a592a390a3a2738273527381732173965287a182a196715031a62186217621a94098402130321061a592a390a3a2738273527381732173a073807350739543703282a1547153714031a621a9402130321084a743a7957487a375a390a3a2732173a073a3715371437197317031)) = box27686_26_gram895_run0 := by decide +kernel

private def box27686_26_gram895_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram895_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686b996b898b6965263528621984095402130321086b984a798b661a592a390a3a2738273527381732173965287a182a196715031a62186217621a94098402130321061a592a390a3))).map Grid.toRows)
private def box27686_26_gram895_run32 : Option (Grid 12) := box27686_26_gram895_run32Rows.map Grid.ofRows
private theorem box27686_26_gram895_run32_eq : (box27686_26_gram895_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686b996b898b6965263528621984095402130321086b984a798b661a592a390a3a2738273527381732173965287a182a196715031a62186217621a94098402130321061a592a390a3)) = box27686_26_gram895_run32 := by decide +kernel

private def box27686_26_gram895_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram895_run32.bind (run row27686Orientation.signs 8 0x63b996b8b39898b686b996b898b69652))).map Grid.toRows)
private def box27686_26_gram895_run64 : Option (Grid 12) := box27686_26_gram895_run64Rows.map Grid.ofRows
private theorem box27686_26_gram895_run64_eq : (box27686_26_gram895_run32.bind (run row27686Orientation.signs 8 0x63b996b8b39898b686b996b898b69652)) = box27686_26_gram895_run64 := by decide +kernel

private theorem box27686_26_gram895_run : box27686_26_gram894_left.bind (run row27686Orientation.signs 72 0x63b996b8b39898b686b996b898b6965263528621984095402130321086b984a798b661a592a390a3a2738273527381732173965287a182a196715031a62186217621a94098402130321061a592a390a3a2738273527381732173a073807350739543703282a1547153714031a621a9402130321084a743a7957487a375a390a3a2732173a073a3715371437197317031) = box27686_26_gram895_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x63b996b8b39898b686b996b898b6965263528621984095402130321086b984a798b661a592a390a3a2738273527381732173965287a182a196715031a62186217621a94098402130321061a592a390a3a2738273527381732173a073807350739543703282a1547153714031a621a9402130321084a743a7957487a375a390a3a2732173a073a3715371437197317031 box27686_26_gram895_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x63b996b8b39898b686b996b898b6965263528621984095402130321086b984a798b661a592a390a3a2738273527381732173965287a182a196715031a62186217621a94098402130321061a592a390a3 box27686_26_gram895_run32_eq (box27686_26_gram895_run64_eq))

def box27686_26_gram895 : Tree 12 := .close 72 0x63b996b8b39898b686b996b898b6965263528621984095402130321086b984a798b661a592a390a3a2738273527381732173965287a182a196715031a62186217621a94098402130321061a592a390a3a2738273527381732173a073807350739543703282a1547153714031a621a9402130321084a743a7957487a375a390a3a2732173a073a3715371437197317031
private theorem box27686_26_gram895_checked : box27686_26_gram895.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram894_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram895_run (by decide +kernel)

private def box27686_26_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram894_right.bind (run row27686Orientation.signs 32 0x86b996b898b696719731862176219840914061a582a390a38493a2738273817321738073914382a184714031a621a94098402130321084a743a787a390a380a3a2732173a073a3717031))).map Grid.toRows)
private def box27686_26_gram896_run0 : Option (Grid 12) := box27686_26_gram896_run0Rows.map Grid.ofRows
private theorem box27686_26_gram896_run0_eq : (box27686_26_gram894_right.bind (run row27686Orientation.signs 32 0x86b996b898b696719731862176219840914061a582a390a38493a2738273817321738073914382a184714031a621a94098402130321084a743a787a390a380a3a2732173a073a3717031)) = box27686_26_gram896_run0 := by decide +kernel

private def box27686_26_gram896_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram896_run0.bind (run row27686Orientation.signs 5 0x86b996b898b696719731))).map Grid.toRows)
private def box27686_26_gram896_run32 : Option (Grid 12) := box27686_26_gram896_run32Rows.map Grid.ofRows
private theorem box27686_26_gram896_run32_eq : (box27686_26_gram896_run0.bind (run row27686Orientation.signs 5 0x86b996b898b696719731)) = box27686_26_gram896_run32 := by decide +kernel

private theorem box27686_26_gram896_run : box27686_26_gram894_right.bind (run row27686Orientation.signs 37 0x86b996b898b696719731862176219840914061a582a390a38493a2738273817321738073914382a184714031a621a94098402130321084a743a787a390a380a3a2732173a073a3717031) = box27686_26_gram896_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x86b996b898b696719731862176219840914061a582a390a38493a2738273817321738073914382a184714031a621a94098402130321084a743a787a390a380a3a2732173a073a3717031 box27686_26_gram896_run0_eq (box27686_26_gram896_run32_eq)

def box27686_26_gram896 : Tree 12 := .close 37 0x86b996b898b696719731862176219840914061a582a390a38493a2738273817321738073914382a184714031a621a94098402130321084a743a787a390a380a3a2732173a073a3717031
private theorem box27686_26_gram896_checked : box27686_26_gram896.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram894_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram896_run (by decide +kernel)

def box27686_26_gram894 : Tree 12 := .split 6 0xa940a07387a175a154a1a471 3 7 (14211201545229) box27686_26_gram895 box27686_26_gram896
private theorem box27686_26_gram894_checked : box27686_26_gram894.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram892_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram894_run box27686_26_gram894_left_eq box27686_26_gram894_right_eq box27686_26_gram895_checked box27686_26_gram896_checked

def box27686_26_gram892 : Tree 12 := .split 27 0x2130321061a52173a6212130321061a5a2732173a62121303210a273217361524031213032105273217376539143a371537143717031 1 10 (125427961501279) box27686_26_gram893 box27686_26_gram894
private theorem box27686_26_gram892_checked : box27686_26_gram892.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram886_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram892_run box27686_26_gram892_left_eq box27686_26_gram892_right_eq box27686_26_gram893_checked box27686_26_gram894_checked

def box27686_26_gram886 : Tree 12 := .split 1 0x6372 1 7 (-61637225061037) box27686_26_gram887 box27686_26_gram892
theorem box27686_26_gram886_checked : box27686_26_gram886.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram872_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram886_run box27686_26_gram886_left_eq box27686_26_gram886_right_eq box27686_26_gram887_checked box27686_26_gram892_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
