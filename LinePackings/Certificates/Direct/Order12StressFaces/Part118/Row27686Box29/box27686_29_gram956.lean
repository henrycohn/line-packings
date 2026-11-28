module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram955_left.bind (run row27686Orientation.signs 13 0x98408493847197314031981084a780739143a471637143717031))).map Grid.toRows)
private def box27686_29_gram956_run0 : Option (Grid 12) := box27686_29_gram956_run0Rows.map Grid.ofRows
private theorem box27686_29_gram956_run0_eq : (box27686_29_gram955_left.bind (run row27686Orientation.signs 13 0x98408493847197314031981084a780739143a471637143717031)) = box27686_29_gram956_run0 := by decide +kernel

private theorem box27686_29_gram956_run : box27686_29_gram955_left.bind (run row27686Orientation.signs 13 0x98408493847197314031981084a780739143a471637143717031) = box27686_29_gram956_run0 :=
  box27686_29_gram956_run0_eq

private def box27686_29_gram956_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram956_run0 0 0 1 10 (152048157180319) false).map Grid.toRows)
private def box27686_29_gram956_left : Option (Grid 12) := box27686_29_gram956_leftRows.map Grid.ofRows
private theorem box27686_29_gram956_left_eq : splitChild? row27686Orientation.signs box27686_29_gram956_run0 0 0 1 10 (152048157180319) false = box27686_29_gram956_left := by decide +kernel

private def box27686_29_gram956_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram956_run0 0 0 1 10 (152048157180319) true).map Grid.toRows)
private def box27686_29_gram956_right : Option (Grid 12) := box27686_29_gram956_rightRows.map Grid.ofRows
private theorem box27686_29_gram956_right_eq : splitChild? row27686Orientation.signs box27686_29_gram956_run0 0 0 1 10 (152048157180319) true = box27686_29_gram956_right := by decide +kernel

private def box27686_29_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram956_left.bind (run row27686Orientation.signs 3 0x75a1a471a341))).map Grid.toRows)
private def box27686_29_gram957_run0 : Option (Grid 12) := box27686_29_gram957_run0Rows.map Grid.ofRows
private theorem box27686_29_gram957_run0_eq : (box27686_29_gram956_left.bind (run row27686Orientation.signs 3 0x75a1a471a341)) = box27686_29_gram957_run0 := by decide +kernel

private theorem box27686_29_gram957_run : box27686_29_gram956_left.bind (run row27686Orientation.signs 3 0x75a1a471a341) = box27686_29_gram957_run0 :=
  box27686_29_gram957_run0_eq

private def box27686_29_gram957_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram957_run0 0 0 3 7 (15508197612838) false).map Grid.toRows)
private def box27686_29_gram957_left : Option (Grid 12) := box27686_29_gram957_leftRows.map Grid.ofRows
private theorem box27686_29_gram957_left_eq : splitChild? row27686Orientation.signs box27686_29_gram957_run0 0 0 3 7 (15508197612838) false = box27686_29_gram957_left := by decide +kernel

private def box27686_29_gram957_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram957_run0 0 0 3 7 (15508197612838) true).map Grid.toRows)
private def box27686_29_gram957_right : Option (Grid 12) := box27686_29_gram957_rightRows.map Grid.ofRows
private theorem box27686_29_gram957_right_eq : splitChild? row27686Orientation.signs box27686_29_gram957_run0 0 0 3 7 (15508197612838) true = box27686_29_gram957_right := by decide +kernel

private def box27686_29_gram958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram957_left.bind (run row27686Orientation.signs 32 0x86b996b89671862186b996b861a59671a621862186b996b861a576a29671a621862186b961a576a29671a621a940974061a590a3987376a2a621a9409740914061a590a3a62161a5a621a94061a5a62161a58173a653635287a3a273827352732173a07363725371a3414031327087a375a39143537143717031))).map Grid.toRows)
private def box27686_29_gram958_run0 : Option (Grid 12) := box27686_29_gram958_run0Rows.map Grid.ofRows
private theorem box27686_29_gram958_run0_eq : (box27686_29_gram957_left.bind (run row27686Orientation.signs 32 0x86b996b89671862186b996b861a59671a621862186b996b861a576a29671a621862186b961a576a29671a621a940974061a590a3987376a2a621a9409740914061a590a3a62161a5a621a94061a5a62161a58173a653635287a3a273827352732173a07363725371a3414031327087a375a39143537143717031)) = box27686_29_gram958_run0 := by decide +kernel

private def box27686_29_gram958_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram958_run0.bind (run row27686Orientation.signs 29 0x86b996b89671862186b996b861a59671a621862186b996b861a576a29671a621862186b961a576a29671a621a940974061a590a3987376a2a621))).map Grid.toRows)
private def box27686_29_gram958_run32 : Option (Grid 12) := box27686_29_gram958_run32Rows.map Grid.ofRows
private theorem box27686_29_gram958_run32_eq : (box27686_29_gram958_run0.bind (run row27686Orientation.signs 29 0x86b996b89671862186b996b861a59671a621862186b996b861a576a29671a621862186b961a576a29671a621a940974061a590a3987376a2a621)) = box27686_29_gram958_run32 := by decide +kernel

private theorem box27686_29_gram958_run : box27686_29_gram957_left.bind (run row27686Orientation.signs 61 0x86b996b89671862186b996b861a59671a621862186b996b861a576a29671a621862186b961a576a29671a621a940974061a590a3987376a2a621a9409740914061a590a3a62161a5a621a94061a5a62161a58173a653635287a3a273827352732173a07363725371a3414031327087a375a39143537143717031) = box27686_29_gram958_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x86b996b89671862186b996b861a59671a621862186b996b861a576a29671a621862186b961a576a29671a621a940974061a590a3987376a2a621a9409740914061a590a3a62161a5a621a94061a5a62161a58173a653635287a3a273827352732173a07363725371a3414031327087a375a39143537143717031 box27686_29_gram958_run0_eq (box27686_29_gram958_run32_eq)

private def box27686_29_gram958_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram958_run32 0 0 1 7 (-91202914284632) false).map Grid.toRows)
private def box27686_29_gram958_left : Option (Grid 12) := box27686_29_gram958_leftRows.map Grid.ofRows
private theorem box27686_29_gram958_left_eq : splitChild? row27686Orientation.signs box27686_29_gram958_run32 0 0 1 7 (-91202914284632) false = box27686_29_gram958_left := by decide +kernel

private def box27686_29_gram958_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram958_run32 0 0 1 7 (-91202914284632) true).map Grid.toRows)
private def box27686_29_gram958_right : Option (Grid 12) := box27686_29_gram958_rightRows.map Grid.ofRows
private theorem box27686_29_gram958_right_eq : splitChild? row27686Orientation.signs box27686_29_gram958_run32 0 0 1 7 (-91202914284632) true = box27686_29_gram958_right := by decide +kernel

private def box27686_29_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram958_left.bind (run row27686Orientation.signs 26 0x529692a3a2735273967195715371a341762192a03270a9409740914096b861a590a32173a073914375a1a471a37143717031a621))).map Grid.toRows)
private def box27686_29_gram959_run0 : Option (Grid 12) := box27686_29_gram959_run0Rows.map Grid.ofRows
private theorem box27686_29_gram959_run0_eq : (box27686_29_gram958_left.bind (run row27686Orientation.signs 26 0x529692a3a2735273967195715371a341762192a03270a9409740914096b861a590a32173a073914375a1a471a37143717031a621)) = box27686_29_gram959_run0 := by decide +kernel

private theorem box27686_29_gram959_run : box27686_29_gram958_left.bind (run row27686Orientation.signs 26 0x529692a3a2735273967195715371a341762192a03270a9409740914096b861a590a32173a073914375a1a471a37143717031a621) = box27686_29_gram959_run0 :=
  box27686_29_gram959_run0_eq

def box27686_29_gram959 : Tree 12 := .close 26 0x529692a3a2735273967195715371a341762192a03270a9409740914096b861a590a32173a073914375a1a471a37143717031a621
private theorem box27686_29_gram959_checked : box27686_29_gram959.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram958_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram959_run (by decide +kernel)

private def box27686_29_gram960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram958_right.bind (run row27686Orientation.signs 16 0x529692a3a2735273967195715371762192a03270974096b8914375a143717031))).map Grid.toRows)
private def box27686_29_gram960_run0 : Option (Grid 12) := box27686_29_gram960_run0Rows.map Grid.ofRows
private theorem box27686_29_gram960_run0_eq : (box27686_29_gram958_right.bind (run row27686Orientation.signs 16 0x529692a3a2735273967195715371762192a03270974096b8914375a143717031)) = box27686_29_gram960_run0 := by decide +kernel

private theorem box27686_29_gram960_run : box27686_29_gram958_right.bind (run row27686Orientation.signs 16 0x529692a3a2735273967195715371762192a03270974096b8914375a143717031) = box27686_29_gram960_run0 :=
  box27686_29_gram960_run0_eq

def box27686_29_gram960 : Tree 12 := .close 16 0x529692a3a2735273967195715371762192a03270974096b8914375a143717031
private theorem box27686_29_gram960_checked : box27686_29_gram960.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram958_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram960_run (by decide +kernel)

def box27686_29_gram958 : Tree 12 := .split 61 0x86b996b89671862186b996b861a59671a621862186b996b861a576a29671a621862186b961a576a29671a621a940974061a590a3987376a2a621a9409740914061a590a3a62161a5a621a94061a5a62161a58173a653635287a3a273827352732173a07363725371a3414031327087a375a39143537143717031 1 7 (-91202914284632) box27686_29_gram959 box27686_29_gram960
private theorem box27686_29_gram958_checked : box27686_29_gram958.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram957_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram958_run box27686_29_gram958_left_eq box27686_29_gram958_right_eq box27686_29_gram959_checked box27686_29_gram960_checked

private def box27686_29_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram957_right.bind (run row27686Orientation.signs 15 0x769292a3a940974090a3a273403192a03270a940a0736372437170313270))).map Grid.toRows)
private def box27686_29_gram961_run0 : Option (Grid 12) := box27686_29_gram961_run0Rows.map Grid.ofRows
private theorem box27686_29_gram961_run0_eq : (box27686_29_gram957_right.bind (run row27686Orientation.signs 15 0x769292a3a940974090a3a273403192a03270a940a0736372437170313270)) = box27686_29_gram961_run0 := by decide +kernel

private theorem box27686_29_gram961_run : box27686_29_gram957_right.bind (run row27686Orientation.signs 15 0x769292a3a940974090a3a273403192a03270a940a0736372437170313270) = box27686_29_gram961_run0 :=
  box27686_29_gram961_run0_eq

private def box27686_29_gram961_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram961_run0 0 0 1 7 (-91202914284632) false).map Grid.toRows)
private def box27686_29_gram961_left : Option (Grid 12) := box27686_29_gram961_leftRows.map Grid.ofRows
private theorem box27686_29_gram961_left_eq : splitChild? row27686Orientation.signs box27686_29_gram961_run0 0 0 1 7 (-91202914284632) false = box27686_29_gram961_left := by decide +kernel

private def box27686_29_gram961_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram961_run0 0 0 1 7 (-91202914284632) true).map Grid.toRows)
private def box27686_29_gram961_right : Option (Grid 12) := box27686_29_gram961_rightRows.map Grid.ofRows
private theorem box27686_29_gram961_right_eq : splitChild? row27686Orientation.signs box27686_29_gram961_run0 0 0 1 7 (-91202914284632) true = box27686_29_gram961_right := by decide +kernel

private def box27686_29_gram962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram961_left.bind (run row27686Orientation.signs 32 0x926592a3a2735263a382956296719571826186b996b8639796a561a592a381939873527391739571a62186217621a9409740914061a587a390a381939873a27382732173a653635276325371a341403192a032a03270a9409740914087a390a35273a073914375a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_29_gram962_run0 : Option (Grid 12) := box27686_29_gram962_run0Rows.map Grid.ofRows
private theorem box27686_29_gram962_run0_eq : (box27686_29_gram961_left.bind (run row27686Orientation.signs 32 0x926592a3a2735263a382956296719571826186b996b8639796a561a592a381939873527391739571a62186217621a9409740914061a587a390a381939873a27382732173a653635276325371a341403192a032a03270a9409740914087a390a35273a073914375a1a471a3716371537143717031)) = box27686_29_gram962_run0 := by decide +kernel

private def box27686_29_gram962_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram962_run0.bind (run row27686Orientation.signs 26 0x926592a3a2735263a382956296719571826186b996b8639796a561a592a381939873527391739571a62186217621a94097409140))).map Grid.toRows)
private def box27686_29_gram962_run32 : Option (Grid 12) := box27686_29_gram962_run32Rows.map Grid.ofRows
private theorem box27686_29_gram962_run32_eq : (box27686_29_gram962_run0.bind (run row27686Orientation.signs 26 0x926592a3a2735263a382956296719571826186b996b8639796a561a592a381939873527391739571a62186217621a94097409140)) = box27686_29_gram962_run32 := by decide +kernel

private theorem box27686_29_gram962_run : box27686_29_gram961_left.bind (run row27686Orientation.signs 58 0x926592a3a2735263a382956296719571826186b996b8639796a561a592a381939873527391739571a62186217621a9409740914061a587a390a381939873a27382732173a653635276325371a341403192a032a03270a9409740914087a390a35273a073914375a1a471a3716371537143717031) = box27686_29_gram962_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x926592a3a2735263a382956296719571826186b996b8639796a561a592a381939873527391739571a62186217621a9409740914061a587a390a381939873a27382732173a653635276325371a341403192a032a03270a9409740914087a390a35273a073914375a1a471a3716371537143717031 box27686_29_gram962_run0_eq (box27686_29_gram962_run32_eq)

def box27686_29_gram962 : Tree 12 := .close 58 0x926592a3a2735263a382956296719571826186b996b8639796a561a592a381939873527391739571a62186217621a9409740914061a587a390a381939873a27382732173a653635276325371a341403192a032a03270a9409740914087a390a35273a073914375a1a471a3716371537143717031
private theorem box27686_29_gram962_checked : box27686_29_gram962.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram961_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram962_run (by decide +kernel)

private def box27686_29_gram963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram961_right.bind (run row27686Orientation.signs 32 0x219661a5a695967597659265a6739562763276919671974096b8639796a561a592a390a39873956296719571a6218621762192a0a9409740914061a587a3a2738273527381732173a073a6539043635276325371a3414031327087a35273914375a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_29_gram963_run0 : Option (Grid 12) := box27686_29_gram963_run0Rows.map Grid.ofRows
private theorem box27686_29_gram963_run0_eq : (box27686_29_gram961_right.bind (run row27686Orientation.signs 32 0x219661a5a695967597659265a6739562763276919671974096b8639796a561a592a390a39873956296719571a6218621762192a0a9409740914061a587a3a2738273527381732173a073a6539043635276325371a3414031327087a35273914375a1a471a3716371537143717031)) = box27686_29_gram963_run0 := by decide +kernel

private def box27686_29_gram963_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram963_run0.bind (run row27686Orientation.signs 23 0x219661a5a695967597659265a6739562763276919671974096b8639796a561a592a390a39873956296719571a621))).map Grid.toRows)
private def box27686_29_gram963_run32 : Option (Grid 12) := box27686_29_gram963_run32Rows.map Grid.ofRows
private theorem box27686_29_gram963_run32_eq : (box27686_29_gram963_run0.bind (run row27686Orientation.signs 23 0x219661a5a695967597659265a6739562763276919671974096b8639796a561a592a390a39873956296719571a621)) = box27686_29_gram963_run32 := by decide +kernel

private theorem box27686_29_gram963_run : box27686_29_gram961_right.bind (run row27686Orientation.signs 55 0x219661a5a695967597659265a6739562763276919671974096b8639796a561a592a390a39873956296719571a6218621762192a0a9409740914061a587a3a2738273527381732173a073a6539043635276325371a3414031327087a35273914375a1a471a3716371537143717031) = box27686_29_gram963_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x219661a5a695967597659265a6739562763276919671974096b8639796a561a592a390a39873956296719571a6218621762192a0a9409740914061a587a3a2738273527381732173a073a6539043635276325371a3414031327087a35273914375a1a471a3716371537143717031 box27686_29_gram963_run0_eq (box27686_29_gram963_run32_eq)

def box27686_29_gram963 : Tree 12 := .close 55 0x219661a5a695967597659265a6739562763276919671974096b8639796a561a592a390a39873956296719571a6218621762192a0a9409740914061a587a3a2738273527381732173a073a6539043635276325371a3414031327087a35273914375a1a471a3716371537143717031
private theorem box27686_29_gram963_checked : box27686_29_gram963.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram961_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram963_run (by decide +kernel)

def box27686_29_gram961 : Tree 12 := .split 15 0x769292a3a940974090a3a273403192a03270a940a0736372437170313270 1 7 (-91202914284632) box27686_29_gram962 box27686_29_gram963
private theorem box27686_29_gram961_checked : box27686_29_gram961.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram957_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram961_run box27686_29_gram961_left_eq box27686_29_gram961_right_eq box27686_29_gram962_checked box27686_29_gram963_checked

def box27686_29_gram957 : Tree 12 := .split 3 0x75a1a471a341 3 7 (15508197612838) box27686_29_gram958 box27686_29_gram961
private theorem box27686_29_gram957_checked : box27686_29_gram957.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram956_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram957_run box27686_29_gram957_left_eq box27686_29_gram957_right_eq box27686_29_gram958_checked box27686_29_gram961_checked

private def box27686_29_gram964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram956_right.bind (run row27686Orientation.signs 32 0x32a0a273637232a0a27332a0a27332a0a94090a3a27332a0a94075a390a3a273537132a0a94075a390a3a2735371a031403132a0a94043a775a3a273a073a34175a1a471))).map Grid.toRows)
private def box27686_29_gram964_run0 : Option (Grid 12) := box27686_29_gram964_run0Rows.map Grid.ofRows
private theorem box27686_29_gram964_run0_eq : (box27686_29_gram956_right.bind (run row27686Orientation.signs 32 0x32a0a273637232a0a27332a0a27332a0a94090a3a27332a0a94075a390a3a273537132a0a94075a390a3a2735371a031403132a0a94043a775a3a273a073a34175a1a471)) = box27686_29_gram964_run0 := by decide +kernel

private def box27686_29_gram964_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram964_run0.bind (run row27686Orientation.signs 2 0x32a0a273))).map Grid.toRows)
private def box27686_29_gram964_run32 : Option (Grid 12) := box27686_29_gram964_run32Rows.map Grid.ofRows
private theorem box27686_29_gram964_run32_eq : (box27686_29_gram964_run0.bind (run row27686Orientation.signs 2 0x32a0a273)) = box27686_29_gram964_run32 := by decide +kernel

private theorem box27686_29_gram964_run : box27686_29_gram956_right.bind (run row27686Orientation.signs 34 0x32a0a273637232a0a27332a0a27332a0a94090a3a27332a0a94075a390a3a273537132a0a94075a390a3a2735371a031403132a0a94043a775a3a273a073a34175a1a471) = box27686_29_gram964_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x32a0a273637232a0a27332a0a27332a0a94090a3a27332a0a94075a390a3a273537132a0a94075a390a3a2735371a031403132a0a94043a775a3a273a073a34175a1a471 box27686_29_gram964_run0_eq (box27686_29_gram964_run32_eq)

private def box27686_29_gram964_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram964_run32 0 0 3 7 (15508197612838) false).map Grid.toRows)
private def box27686_29_gram964_left : Option (Grid 12) := box27686_29_gram964_leftRows.map Grid.ofRows
private theorem box27686_29_gram964_left_eq : splitChild? row27686Orientation.signs box27686_29_gram964_run32 0 0 3 7 (15508197612838) false = box27686_29_gram964_left := by decide +kernel

private def box27686_29_gram964_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram964_run32 0 0 3 7 (15508197612838) true).map Grid.toRows)
private def box27686_29_gram964_right : Option (Grid 12) := box27686_29_gram964_rightRows.map Grid.ofRows
private theorem box27686_29_gram964_right_eq : splitChild? row27686Orientation.signs box27686_29_gram964_run32 0 0 3 7 (15508197612838) true = box27686_29_gram964_right := by decide +kernel

private def box27686_29_gram965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram964_left.bind (run row27686Orientation.signs 32 0x63b8b39898b69873967186217621632132a09740914086b996b861a590a398739673a2738273217391437692635296715371a0314031a621862192a032a0a940974043a761a5a67587a375a392a381a390a3a273827352732173a073a653769263525371a341403192a032a0a940974043a787a375a390a3a2735273a073537143717031))).map Grid.toRows)
private def box27686_29_gram965_run0 : Option (Grid 12) := box27686_29_gram965_run0Rows.map Grid.ofRows
private theorem box27686_29_gram965_run0_eq : (box27686_29_gram964_left.bind (run row27686Orientation.signs 32 0x63b8b39898b69873967186217621632132a09740914086b996b861a590a398739673a2738273217391437692635296715371a0314031a621862192a032a0a940974043a761a5a67587a375a392a381a390a3a273827352732173a073a653769263525371a341403192a032a0a940974043a787a375a390a3a2735273a073537143717031)) = box27686_29_gram965_run0 := by decide +kernel

private def box27686_29_gram965_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram965_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b69873967186217621632132a09740914086b996b861a590a398739673a2738273217391437692635296715371a0314031a621862192a032a0a940974043a7))).map Grid.toRows)
private def box27686_29_gram965_run32 : Option (Grid 12) := box27686_29_gram965_run32Rows.map Grid.ofRows
private theorem box27686_29_gram965_run32_eq : (box27686_29_gram965_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b69873967186217621632132a09740914086b996b861a590a398739673a2738273217391437692635296715371a0314031a621862192a032a0a940974043a7)) = box27686_29_gram965_run32 := by decide +kernel

private def box27686_29_gram965_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram965_run32.bind (run row27686Orientation.signs 2 0x63b8b398))).map Grid.toRows)
private def box27686_29_gram965_run64 : Option (Grid 12) := box27686_29_gram965_run64Rows.map Grid.ofRows
private theorem box27686_29_gram965_run64_eq : (box27686_29_gram965_run32.bind (run row27686Orientation.signs 2 0x63b8b398)) = box27686_29_gram965_run64 := by decide +kernel

private theorem box27686_29_gram965_run : box27686_29_gram964_left.bind (run row27686Orientation.signs 66 0x63b8b39898b69873967186217621632132a09740914086b996b861a590a398739673a2738273217391437692635296715371a0314031a621862192a032a0a940974043a761a5a67587a375a392a381a390a3a273827352732173a073a653769263525371a341403192a032a0a940974043a787a375a390a3a2735273a073537143717031) = box27686_29_gram965_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x63b8b39898b69873967186217621632132a09740914086b996b861a590a398739673a2738273217391437692635296715371a0314031a621862192a032a0a940974043a761a5a67587a375a392a381a390a3a273827352732173a073a653769263525371a341403192a032a0a940974043a787a375a390a3a2735273a073537143717031 box27686_29_gram965_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x63b8b39898b69873967186217621632132a09740914086b996b861a590a398739673a2738273217391437692635296715371a0314031a621862192a032a0a940974043a7 box27686_29_gram965_run32_eq (box27686_29_gram965_run64_eq))

def box27686_29_gram965 : Tree 12 := .close 66 0x63b8b39898b69873967186217621632132a09740914086b996b861a590a398739673a2738273217391437692635296715371a0314031a621862192a032a0a940974043a761a5a67587a375a392a381a390a3a273827352732173a073a653769263525371a341403192a032a0a940974043a787a375a390a3a2735273a073537143717031
private theorem box27686_29_gram965_checked : box27686_29_gram965.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram964_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram965_run (by decide +kernel)

private def box27686_29_gram966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram964_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69873967186217621632132a09740914086b961a587a381a390a398739673a27382732173a07391437692635296714031a62192a032a0a940974043a761a5a27352732173a6539143769263525371a341403192a032a0974043a787a375a392a3a2735273a0736372637153717031))).map Grid.toRows)
private def box27686_29_gram966_run0 : Option (Grid 12) := box27686_29_gram966_run0Rows.map Grid.ofRows
private theorem box27686_29_gram966_run0_eq : (box27686_29_gram964_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69873967186217621632132a09740914086b961a587a381a390a398739673a27382732173a07391437692635296714031a62192a032a0a940974043a761a5a27352732173a6539143769263525371a341403192a032a0974043a787a375a392a3a2735273a0736372637153717031)) = box27686_29_gram966_run0 := by decide +kernel

private def box27686_29_gram966_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram966_run0.bind (run row27686Orientation.signs 27 0x63b996b8b39898b69873967186217621632132a09740914086b961a587a381a390a398739673a27382732173a0739143769263529671))).map Grid.toRows)
private def box27686_29_gram966_run32 : Option (Grid 12) := box27686_29_gram966_run32Rows.map Grid.ofRows
private theorem box27686_29_gram966_run32_eq : (box27686_29_gram966_run0.bind (run row27686Orientation.signs 27 0x63b996b8b39898b69873967186217621632132a09740914086b961a587a381a390a398739673a27382732173a0739143769263529671)) = box27686_29_gram966_run32 := by decide +kernel

private theorem box27686_29_gram966_run : box27686_29_gram964_right.bind (run row27686Orientation.signs 59 0x63b996b8b39898b69873967186217621632132a09740914086b961a587a381a390a398739673a27382732173a07391437692635296714031a62192a032a0a940974043a761a5a27352732173a6539143769263525371a341403192a032a0974043a787a375a392a3a2735273a0736372637153717031) = box27686_29_gram966_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x63b996b8b39898b69873967186217621632132a09740914086b961a587a381a390a398739673a27382732173a07391437692635296714031a62192a032a0a940974043a761a5a27352732173a6539143769263525371a341403192a032a0974043a787a375a392a3a2735273a0736372637153717031 box27686_29_gram966_run0_eq (box27686_29_gram966_run32_eq)

def box27686_29_gram966 : Tree 12 := .close 59 0x63b996b8b39898b69873967186217621632132a09740914086b961a587a381a390a398739673a27382732173a07391437692635296714031a62192a032a0a940974043a761a5a27352732173a6539143769263525371a341403192a032a0974043a787a375a392a3a2735273a0736372637153717031
private theorem box27686_29_gram966_checked : box27686_29_gram966.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram964_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram966_run (by decide +kernel)

def box27686_29_gram964 : Tree 12 := .split 34 0x32a0a273637232a0a27332a0a27332a0a94090a3a27332a0a94075a390a3a273537132a0a94075a390a3a2735371a031403132a0a94043a775a3a273a073a34175a1a471 3 7 (15508197612838) box27686_29_gram965 box27686_29_gram966
private theorem box27686_29_gram964_checked : box27686_29_gram964.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram956_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram964_run box27686_29_gram964_left_eq box27686_29_gram964_right_eq box27686_29_gram965_checked box27686_29_gram966_checked

def box27686_29_gram956 : Tree 12 := .split 13 0x98408493847197314031981084a780739143a471637143717031 1 10 (152048157180319) box27686_29_gram957 box27686_29_gram964
theorem box27686_29_gram956_checked : box27686_29_gram956.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram955_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram956_run box27686_29_gram956_left_eq box27686_29_gram956_right_eq box27686_29_gram957_checked box27686_29_gram964_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
