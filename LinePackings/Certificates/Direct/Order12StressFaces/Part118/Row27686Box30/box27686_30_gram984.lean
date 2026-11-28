module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram972_right.bind (run row27686Orientation.signs 15 0x6372537132a0a940a2734031327084a787a375a3a073a471a37143717031))).map Grid.toRows)
private def box27686_30_gram984_run0 : Option (Grid 12) := box27686_30_gram984_run0Rows.map Grid.ofRows
private theorem box27686_30_gram984_run0_eq : (box27686_30_gram972_right.bind (run row27686Orientation.signs 15 0x6372537132a0a940a2734031327084a787a375a3a073a471a37143717031)) = box27686_30_gram984_run0 := by decide +kernel

private theorem box27686_30_gram984_run : box27686_30_gram972_right.bind (run row27686Orientation.signs 15 0x6372537132a0a940a2734031327084a787a375a3a073a471a37143717031) = box27686_30_gram984_run0 :=
  box27686_30_gram984_run0_eq

private def box27686_30_gram984_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram984_run0 0 0 1 10 (152003954526114) false).map Grid.toRows)
private def box27686_30_gram984_left : Option (Grid 12) := box27686_30_gram984_leftRows.map Grid.ofRows
private theorem box27686_30_gram984_left_eq : splitChild? row27686Orientation.signs box27686_30_gram984_run0 0 0 1 10 (152003954526114) false = box27686_30_gram984_left := by decide +kernel

private def box27686_30_gram984_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram984_run0 0 0 1 10 (152003954526114) true).map Grid.toRows)
private def box27686_30_gram984_right : Option (Grid 12) := box27686_30_gram984_rightRows.map Grid.ofRows
private theorem box27686_30_gram984_right_eq : splitChild? row27686Orientation.signs box27686_30_gram984_run0 0 0 1 10 (152003954526114) true = box27686_30_gram984_right := by decide +kernel

private def box27686_30_gram985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram984_left.bind (run row27686Orientation.signs 24 0x32a0a940984090a3a273527332a0a94075a390a380a3a27384715371a341a03132a0a94075a387a175a1a471a341a031))).map Grid.toRows)
private def box27686_30_gram985_run0 : Option (Grid 12) := box27686_30_gram985_run0Rows.map Grid.ofRows
private theorem box27686_30_gram985_run0_eq : (box27686_30_gram984_left.bind (run row27686Orientation.signs 24 0x32a0a940984090a3a273527332a0a94075a390a380a3a27384715371a341a03132a0a94075a387a175a1a471a341a031)) = box27686_30_gram985_run0 := by decide +kernel

private theorem box27686_30_gram985_run : box27686_30_gram984_left.bind (run row27686Orientation.signs 24 0x32a0a940984090a3a273527332a0a94075a390a380a3a27384715371a341a03132a0a94075a387a175a1a471a341a031) = box27686_30_gram985_run0 :=
  box27686_30_gram985_run0_eq

private def box27686_30_gram985_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram985_run0 0 0 3 7 (4211157207408) false).map Grid.toRows)
private def box27686_30_gram985_left : Option (Grid 12) := box27686_30_gram985_leftRows.map Grid.ofRows
private theorem box27686_30_gram985_left_eq : splitChild? row27686Orientation.signs box27686_30_gram985_run0 0 0 3 7 (4211157207408) false = box27686_30_gram985_left := by decide +kernel

private def box27686_30_gram985_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram985_run0 0 0 3 7 (4211157207408) true).map Grid.toRows)
private def box27686_30_gram985_right : Option (Grid 12) := box27686_30_gram985_rightRows.map Grid.ofRows
private theorem box27686_30_gram985_right_eq : splitChild? row27686Orientation.signs box27686_30_gram985_run0 0 0 3 7 (4211157207408) true = box27686_30_gram985_right := by decide +kernel

private def box27686_30_gram986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram985_left.bind (run row27686Orientation.signs 32 0x92659574975395629652547192a0954096b898b675a392a390a39873a27352739562965253715031862192a032a0a940954086b961a597a396a375a392a390a39873a27382735273817321735073a6539562635287a15471637153717051503192a032a0a940a67597a375a392a390a3a27352738173763287a196715371a031403132a0a940984061a597a387a375a390a38493a2738173a07380735073a653765391436352a371537143717031))).map Grid.toRows)
private def box27686_30_gram986_run0 : Option (Grid 12) := box27686_30_gram986_run0Rows.map Grid.ofRows
private theorem box27686_30_gram986_run0_eq : (box27686_30_gram985_left.bind (run row27686Orientation.signs 32 0x92659574975395629652547192a0954096b898b675a392a390a39873a27352739562965253715031862192a032a0a940954086b961a597a396a375a392a390a39873a27382735273817321735073a6539562635287a15471637153717051503192a032a0a940a67597a375a392a390a3a27352738173763287a196715371a031403132a0a940984061a597a387a375a390a38493a2738173a07380735073a653765391436352a371537143717031)) = box27686_30_gram986_run0 := by decide +kernel

private def box27686_30_gram986_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram986_run0.bind (run row27686Orientation.signs 32 0x92659574975395629652547192a0954096b898b675a392a390a39873a27352739562965253715031862192a032a0a940954086b961a597a396a375a392a390a39873a27382735273817321735073a6539562635287a15471637153717051503192a032a0a940a67597a375a392a3))).map Grid.toRows)
private def box27686_30_gram986_run32 : Option (Grid 12) := box27686_30_gram986_run32Rows.map Grid.ofRows
private theorem box27686_30_gram986_run32_eq : (box27686_30_gram986_run0.bind (run row27686Orientation.signs 32 0x92659574975395629652547192a0954096b898b675a392a390a39873a27352739562965253715031862192a032a0a940954086b961a597a396a375a392a390a39873a27382735273817321735073a6539562635287a15471637153717051503192a032a0a940a67597a375a392a3)) = box27686_30_gram986_run32 := by decide +kernel

private def box27686_30_gram986_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram986_run32.bind (run row27686Orientation.signs 23 0x92659574975395629652547192a0954096b898b675a392a390a39873a27352739562965253715031862192a032a0))).map Grid.toRows)
private def box27686_30_gram986_run64 : Option (Grid 12) := box27686_30_gram986_run64Rows.map Grid.ofRows
private theorem box27686_30_gram986_run64_eq : (box27686_30_gram986_run32.bind (run row27686Orientation.signs 23 0x92659574975395629652547192a0954096b898b675a392a390a39873a27352739562965253715031862192a032a0)) = box27686_30_gram986_run64 := by decide +kernel

private theorem box27686_30_gram986_run : box27686_30_gram985_left.bind (run row27686Orientation.signs 87 0x92659574975395629652547192a0954096b898b675a392a390a39873a27352739562965253715031862192a032a0a940954086b961a597a396a375a392a390a39873a27382735273817321735073a6539562635287a15471637153717051503192a032a0a940a67597a375a392a390a3a27352738173763287a196715371a031403132a0a940984061a597a387a375a390a38493a2738173a07380735073a653765391436352a371537143717031) = box27686_30_gram986_run64 :=
  run_from_eq row27686Orientation.signs 32 55 0x92659574975395629652547192a0954096b898b675a392a390a39873a27352739562965253715031862192a032a0a940954086b961a597a396a375a392a390a39873a27382735273817321735073a6539562635287a15471637153717051503192a032a0a940a67597a375a392a390a3a27352738173763287a196715371a031403132a0a940984061a597a387a375a390a38493a2738173a07380735073a653765391436352a371537143717031 box27686_30_gram986_run0_eq (run_from_eq row27686Orientation.signs 32 23 0x92659574975395629652547192a0954096b898b675a392a390a39873a27352739562965253715031862192a032a0a940954086b961a597a396a375a392a390a39873a27382735273817321735073a6539562635287a15471637153717051503192a032a0a940a67597a375a392a3 box27686_30_gram986_run32_eq (box27686_30_gram986_run64_eq))

def box27686_30_gram986 : Tree 12 := .close 87 0x92659574975395629652547192a0954096b898b675a392a390a39873a27352739562965253715031862192a032a0a940954086b961a597a396a375a392a390a39873a27382735273817321735073a6539562635287a15471637153717051503192a032a0a940a67597a375a392a390a3a27352738173763287a196715371a031403132a0a940984061a597a387a375a390a38493a2738173a07380735073a653765391436352a371537143717031
private theorem box27686_30_gram986_checked : box27686_30_gram986.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram985_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram986_run (by decide +kernel)

private def box27686_30_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram985_right.bind (run row27686Orientation.signs 32 0x61a5a62161a57632a62161a5827321736352a62132a061a5a273a62132a09740a2735273217332a0a9409840914061a590a3a273a6537653635287a1a051403132a0a94087a375a3a2738173a073807350739143a371537143717031))).map Grid.toRows)
private def box27686_30_gram987_run0 : Option (Grid 12) := box27686_30_gram987_run0Rows.map Grid.ofRows
private theorem box27686_30_gram987_run0_eq : (box27686_30_gram985_right.bind (run row27686Orientation.signs 32 0x61a5a62161a57632a62161a5827321736352a62132a061a5a273a62132a09740a2735273217332a0a9409840914061a590a3a273a6537653635287a1a051403132a0a94087a375a3a2738173a073807350739143a371537143717031)) = box27686_30_gram987_run0 := by decide +kernel

private def box27686_30_gram987_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram987_run0.bind (run row27686Orientation.signs 14 0x61a5a62161a57632a62161a5827321736352a62132a061a5a273a621))).map Grid.toRows)
private def box27686_30_gram987_run32 : Option (Grid 12) := box27686_30_gram987_run32Rows.map Grid.ofRows
private theorem box27686_30_gram987_run32_eq : (box27686_30_gram987_run0.bind (run row27686Orientation.signs 14 0x61a5a62161a57632a62161a5827321736352a62132a061a5a273a621)) = box27686_30_gram987_run32 := by decide +kernel

private theorem box27686_30_gram987_run : box27686_30_gram985_right.bind (run row27686Orientation.signs 46 0x61a5a62161a57632a62161a5827321736352a62132a061a5a273a62132a09740a2735273217332a0a9409840914061a590a3a273a6537653635287a1a051403132a0a94087a375a3a2738173a073807350739143a371537143717031) = box27686_30_gram987_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x61a5a62161a57632a62161a5827321736352a62132a061a5a273a62132a09740a2735273217332a0a9409840914061a590a3a273a6537653635287a1a051403132a0a94087a375a3a2738173a073807350739143a371537143717031 box27686_30_gram987_run0_eq (box27686_30_gram987_run32_eq)

private def box27686_30_gram987_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram987_run32 0 0 1 7 (-80399494131144) false).map Grid.toRows)
private def box27686_30_gram987_left : Option (Grid 12) := box27686_30_gram987_leftRows.map Grid.ofRows
private theorem box27686_30_gram987_left_eq : splitChild? row27686Orientation.signs box27686_30_gram987_run32 0 0 1 7 (-80399494131144) false = box27686_30_gram987_left := by decide +kernel

private def box27686_30_gram987_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram987_run32 0 0 1 7 (-80399494131144) true).map Grid.toRows)
private def box27686_30_gram987_right : Option (Grid 12) := box27686_30_gram987_rightRows.map Grid.ofRows
private theorem box27686_30_gram987_right_eq : splitChild? row27686Orientation.signs box27686_30_gram987_run32 0 0 1 7 (-80399494131144) true = box27686_30_gram987_right := by decide +kernel

private def box27686_30_gram988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram987_left.bind (run row27686Orientation.signs 32 0x9560961060a996b898b661a5a67575a390a398739562965260527632957153715031a621862192a03270a9409740914086b961a587a375a390a39873a273527381732173a0739143635275a19671a471a3715371437197417031a6217621))).map Grid.toRows)
private def box27686_30_gram988_run0 : Option (Grid 12) := box27686_30_gram988_run0Rows.map Grid.ofRows
private theorem box27686_30_gram988_run0_eq : (box27686_30_gram987_left.bind (run row27686Orientation.signs 32 0x9560961060a996b898b661a5a67575a390a398739562965260527632957153715031a621862192a03270a9409740914086b961a587a375a390a39873a273527381732173a0739143635275a19671a471a3715371437197417031a6217621)) = box27686_30_gram988_run0 := by decide +kernel

private def box27686_30_gram988_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram988_run0.bind (run row27686Orientation.signs 15 0x9560961060a996b898b661a5a67575a390a3987395629652605276329571))).map Grid.toRows)
private def box27686_30_gram988_run32 : Option (Grid 12) := box27686_30_gram988_run32Rows.map Grid.ofRows
private theorem box27686_30_gram988_run32_eq : (box27686_30_gram988_run0.bind (run row27686Orientation.signs 15 0x9560961060a996b898b661a5a67575a390a3987395629652605276329571)) = box27686_30_gram988_run32 := by decide +kernel

private theorem box27686_30_gram988_run : box27686_30_gram987_left.bind (run row27686Orientation.signs 47 0x9560961060a996b898b661a5a67575a390a398739562965260527632957153715031a621862192a03270a9409740914086b961a587a375a390a39873a273527381732173a0739143635275a19671a471a3715371437197417031a6217621) = box27686_30_gram988_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x9560961060a996b898b661a5a67575a390a398739562965260527632957153715031a621862192a03270a9409740914086b961a587a375a390a39873a273527381732173a0739143635275a19671a471a3715371437197417031a6217621 box27686_30_gram988_run0_eq (box27686_30_gram988_run32_eq)

def box27686_30_gram988 : Tree 12 := .close 47 0x9560961060a996b898b661a5a67575a390a398739562965260527632957153715031a621862192a03270a9409740914086b961a587a375a390a39873a273527381732173a0739143635275a19671a471a3715371437197417031a6217621
private theorem box27686_30_gram988_checked : box27686_30_gram988.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram987_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram988_run (by decide +kernel)

private def box27686_30_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram987_right.bind (run row27686Orientation.signs 24 0x5296527395439652967195715471537192a032a0a94097a375a390a35273a073954375a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_30_gram989_run0 : Option (Grid 12) := box27686_30_gram989_run0Rows.map Grid.ofRows
private theorem box27686_30_gram989_run0_eq : (box27686_30_gram987_right.bind (run row27686Orientation.signs 24 0x5296527395439652967195715471537192a032a0a94097a375a390a35273a073954375a1a4715471a371537143717031)) = box27686_30_gram989_run0 := by decide +kernel

private theorem box27686_30_gram989_run : box27686_30_gram987_right.bind (run row27686Orientation.signs 24 0x5296527395439652967195715471537192a032a0a94097a375a390a35273a073954375a1a4715471a371537143717031) = box27686_30_gram989_run0 :=
  box27686_30_gram989_run0_eq

def box27686_30_gram989 : Tree 12 := .close 24 0x5296527395439652967195715471537192a032a0a94097a375a390a35273a073954375a1a4715471a371537143717031
private theorem box27686_30_gram989_checked : box27686_30_gram989.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram987_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram989_run (by decide +kernel)

def box27686_30_gram987 : Tree 12 := .split 46 0x61a5a62161a57632a62161a5827321736352a62132a061a5a273a62132a09740a2735273217332a0a9409840914061a590a3a273a6537653635287a1a051403132a0a94087a375a3a2738173a073807350739143a371537143717031 1 7 (-80399494131144) box27686_30_gram988 box27686_30_gram989
private theorem box27686_30_gram987_checked : box27686_30_gram987.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram985_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram987_run box27686_30_gram987_left_eq box27686_30_gram987_right_eq box27686_30_gram988_checked box27686_30_gram989_checked

def box27686_30_gram985 : Tree 12 := .split 24 0x32a0a940984090a3a273527332a0a94075a390a380a3a27384715371a341a03132a0a94075a387a175a1a471a341a031 3 7 (4211157207408) box27686_30_gram986 box27686_30_gram987
private theorem box27686_30_gram985_checked : box27686_30_gram985.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram984_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram985_run box27686_30_gram985_left_eq box27686_30_gram985_right_eq box27686_30_gram986_checked box27686_30_gram987_checked

private def box27686_30_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram984_right.bind (run row27686Orientation.signs 32 0x5296957475a352739753956296525471537196a092a032a0a9409540a67595a375a392a390a350a3a2735273a073605275a1a4715471a3715371a031703132a0a94075a371a390a3a2735273a173a073507375a1a471a371a031))).map Grid.toRows)
private def box27686_30_gram990_run0 : Option (Grid 12) := box27686_30_gram990_run0Rows.map Grid.ofRows
private theorem box27686_30_gram990_run0_eq : (box27686_30_gram984_right.bind (run row27686Orientation.signs 32 0x5296957475a352739753956296525471537196a092a032a0a9409540a67595a375a392a390a350a3a2735273a073605275a1a4715471a3715371a031703132a0a94075a371a390a3a2735273a173a073507375a1a471a371a031)) = box27686_30_gram990_run0 := by decide +kernel

private def box27686_30_gram990_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram990_run0.bind (run row27686Orientation.signs 13 0x5296957475a352739753956296525471537196a092a032a0a940))).map Grid.toRows)
private def box27686_30_gram990_run32 : Option (Grid 12) := box27686_30_gram990_run32Rows.map Grid.ofRows
private theorem box27686_30_gram990_run32_eq : (box27686_30_gram990_run0.bind (run row27686Orientation.signs 13 0x5296957475a352739753956296525471537196a092a032a0a940)) = box27686_30_gram990_run32 := by decide +kernel

private theorem box27686_30_gram990_run : box27686_30_gram984_right.bind (run row27686Orientation.signs 45 0x5296957475a352739753956296525471537196a092a032a0a9409540a67595a375a392a390a350a3a2735273a073605275a1a4715471a3715371a031703132a0a94075a371a390a3a2735273a173a073507375a1a471a371a031) = box27686_30_gram990_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x5296957475a352739753956296525471537196a092a032a0a9409540a67595a375a392a390a350a3a2735273a073605275a1a4715471a3715371a031703132a0a94075a371a390a3a2735273a173a073507375a1a471a371a031 box27686_30_gram990_run0_eq (box27686_30_gram990_run32_eq)

def box27686_30_gram990 : Tree 12 := .close 45 0x5296957475a352739753956296525471537196a092a032a0a9409540a67595a375a392a390a350a3a2735273a073605275a1a4715471a3715371a031703132a0a94075a371a390a3a2735273a173a073507375a1a471a371a031
private theorem box27686_30_gram990_checked : box27686_30_gram990.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram984_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram990_run (by decide +kernel)

def box27686_30_gram984 : Tree 12 := .split 15 0x6372537132a0a940a2734031327084a787a375a3a073a471a37143717031 1 10 (152003954526114) box27686_30_gram985 box27686_30_gram990
theorem box27686_30_gram984_checked : box27686_30_gram984.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram972_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram984_run box27686_30_gram984_left_eq box27686_30_gram984_right_eq box27686_30_gram985_checked box27686_30_gram990_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
