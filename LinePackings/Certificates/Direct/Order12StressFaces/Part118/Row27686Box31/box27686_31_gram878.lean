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
private theorem box27686_31_gram878_run : box27686_31_gram870_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram870_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram870_right

private def box27686_31_gram878_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram870_right 0 0 1 7 (-86448839603444) false).map Grid.toRows)
private def box27686_31_gram878_left : Option (Grid 12) := box27686_31_gram878_leftRows.map Grid.ofRows
private theorem box27686_31_gram878_left_eq : splitChild? row27686Orientation.signs box27686_31_gram870_right 0 0 1 7 (-86448839603444) false = box27686_31_gram878_left := by decide +kernel

private def box27686_31_gram878_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram870_right 0 0 1 7 (-86448839603444) true).map Grid.toRows)
private def box27686_31_gram878_right : Option (Grid 12) := box27686_31_gram878_rightRows.map Grid.ofRows
private theorem box27686_31_gram878_right_eq : splitChild? row27686Orientation.signs box27686_31_gram870_right 0 0 1 7 (-86448839603444) true = box27686_31_gram878_right := by decide +kernel

private def box27686_31_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram878_left.bind (run row27686Orientation.signs 16 0x632060525273503140313270a94084a787a375a3a073a471a371537143717031))).map Grid.toRows)
private def box27686_31_gram879_run0 : Option (Grid 12) := box27686_31_gram879_run0Rows.map Grid.ofRows
private theorem box27686_31_gram879_run0_eq : (box27686_31_gram878_left.bind (run row27686Orientation.signs 16 0x632060525273503140313270a94084a787a375a3a073a471a371537143717031)) = box27686_31_gram879_run0 := by decide +kernel

private theorem box27686_31_gram879_run : box27686_31_gram878_left.bind (run row27686Orientation.signs 16 0x632060525273503140313270a94084a787a375a3a073a471a371537143717031) = box27686_31_gram879_run0 :=
  box27686_31_gram879_run0_eq

private def box27686_31_gram879_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram879_run0 0 0 1 10 (152168384766561) false).map Grid.toRows)
private def box27686_31_gram879_left : Option (Grid 12) := box27686_31_gram879_leftRows.map Grid.ofRows
private theorem box27686_31_gram879_left_eq : splitChild? row27686Orientation.signs box27686_31_gram879_run0 0 0 1 10 (152168384766561) false = box27686_31_gram879_left := by decide +kernel

private def box27686_31_gram879_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram879_run0 0 0 1 10 (152168384766561) true).map Grid.toRows)
private def box27686_31_gram879_right : Option (Grid 12) := box27686_31_gram879_rightRows.map Grid.ofRows
private theorem box27686_31_gram879_right_eq : splitChild? row27686Orientation.signs box27686_31_gram879_run0 0 0 1 10 (152168384766561) true = box27686_31_gram879_right := by decide +kernel

private def box27686_31_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram879_left.bind (run row27686Orientation.signs 23 0xa940984090a380a3807387a18471a031a94090a384938173a940984087a390a380a3807387a175a1a471a341a031))).map Grid.toRows)
private def box27686_31_gram880_run0 : Option (Grid 12) := box27686_31_gram880_run0Rows.map Grid.ofRows
private theorem box27686_31_gram880_run0_eq : (box27686_31_gram879_left.bind (run row27686Orientation.signs 23 0xa940984090a380a3807387a18471a031a94090a384938173a940984087a390a380a3807387a175a1a471a341a031)) = box27686_31_gram880_run0 := by decide +kernel

private theorem box27686_31_gram880_run : box27686_31_gram879_left.bind (run row27686Orientation.signs 23 0xa940984090a380a3807387a18471a031a94090a384938173a940984087a390a380a3807387a175a1a471a341a031) = box27686_31_gram880_run0 :=
  box27686_31_gram880_run0_eq

private def box27686_31_gram880_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram880_run0 0 0 3 7 (-7054349415458) false).map Grid.toRows)
private def box27686_31_gram880_left : Option (Grid 12) := box27686_31_gram880_leftRows.map Grid.ofRows
private theorem box27686_31_gram880_left_eq : splitChild? row27686Orientation.signs box27686_31_gram880_run0 0 0 3 7 (-7054349415458) false = box27686_31_gram880_left := by decide +kernel

private def box27686_31_gram880_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram880_run0 0 0 3 7 (-7054349415458) true).map Grid.toRows)
private def box27686_31_gram880_right : Option (Grid 12) := box27686_31_gram880_rightRows.map Grid.ofRows
private theorem box27686_31_gram880_right_eq : splitChild? row27686Orientation.signs box27686_31_gram880_run0 0 0 3 7 (-7054349415458) true = box27686_31_gram880_right := by decide +kernel

private def box27686_31_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram880_left.bind (run row27686Orientation.signs 32 0x82735273961061a5a6756052763232a0a94090a39873a273a653635287a132a0a940974090a3a2735273817387a15371a031503140313270a94097a387a375a390a38173a0739143a371537143717031))).map Grid.toRows)
private def box27686_31_gram881_run0 : Option (Grid 12) := box27686_31_gram881_run0Rows.map Grid.ofRows
private theorem box27686_31_gram881_run0_eq : (box27686_31_gram880_left.bind (run row27686Orientation.signs 32 0x82735273961061a5a6756052763232a0a94090a39873a273a653635287a132a0a940974090a3a2735273817387a15371a031503140313270a94097a387a375a390a38173a0739143a371537143717031)) = box27686_31_gram881_run0 := by decide +kernel

private def box27686_31_gram881_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram881_run0.bind (run row27686Orientation.signs 8 0x82735273961061a5a6756052763232a0))).map Grid.toRows)
private def box27686_31_gram881_run32 : Option (Grid 12) := box27686_31_gram881_run32Rows.map Grid.ofRows
private theorem box27686_31_gram881_run32_eq : (box27686_31_gram881_run0.bind (run row27686Orientation.signs 8 0x82735273961061a5a6756052763232a0)) = box27686_31_gram881_run32 := by decide +kernel

private theorem box27686_31_gram881_run : box27686_31_gram880_left.bind (run row27686Orientation.signs 40 0x82735273961061a5a6756052763232a0a94090a39873a273a653635287a132a0a940974090a3a2735273817387a15371a031503140313270a94097a387a375a390a38173a0739143a371537143717031) = box27686_31_gram881_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x82735273961061a5a6756052763232a0a94090a39873a273a653635287a132a0a940974090a3a2735273817387a15371a031503140313270a94097a387a375a390a38173a0739143a371537143717031 box27686_31_gram881_run0_eq (box27686_31_gram881_run32_eq)

private def box27686_31_gram881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram881_run32 0 0 1 7 (-92051113150989) false).map Grid.toRows)
private def box27686_31_gram881_left : Option (Grid 12) := box27686_31_gram881_leftRows.map Grid.ofRows
private theorem box27686_31_gram881_left_eq : splitChild? row27686Orientation.signs box27686_31_gram881_run32 0 0 1 7 (-92051113150989) false = box27686_31_gram881_left := by decide +kernel

private def box27686_31_gram881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram881_run32 0 0 1 7 (-92051113150989) true).map Grid.toRows)
private def box27686_31_gram881_right : Option (Grid 12) := box27686_31_gram881_rightRows.map Grid.ofRows
private theorem box27686_31_gram881_right_eq : splitChild? row27686Orientation.signs box27686_31_gram881_run32 0 0 1 7 (-92051113150989) true = box27686_31_gram881_right := by decide +kernel

private def box27686_31_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram881_left.bind (run row27686Orientation.signs 32 0x95629652957192a0a9409740914096b8529696a392a39873a2735273956263529571537140319621862192a03270a940974086b961a5a67587a396a375a390a3527381732173a073a6539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_31_gram882_run0 : Option (Grid 12) := box27686_31_gram882_run0Rows.map Grid.ofRows
private theorem box27686_31_gram882_run0_eq : (box27686_31_gram881_left.bind (run row27686Orientation.signs 32 0x95629652957192a0a9409740914096b8529696a392a39873a2735273956263529571537140319621862192a03270a940974086b961a5a67587a396a375a390a3527381732173a073a6539143635275a1a471a3716371537143717031)) = box27686_31_gram882_run0 := by decide +kernel

private def box27686_31_gram882_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram882_run0.bind (run row27686Orientation.signs 14 0x95629652957192a0a9409740914096b8529696a392a39873a2735273))).map Grid.toRows)
private def box27686_31_gram882_run32 : Option (Grid 12) := box27686_31_gram882_run32Rows.map Grid.ofRows
private theorem box27686_31_gram882_run32_eq : (box27686_31_gram882_run0.bind (run row27686Orientation.signs 14 0x95629652957192a0a9409740914096b8529696a392a39873a2735273)) = box27686_31_gram882_run32 := by decide +kernel

private theorem box27686_31_gram882_run : box27686_31_gram881_left.bind (run row27686Orientation.signs 46 0x95629652957192a0a9409740914096b8529696a392a39873a2735273956263529571537140319621862192a03270a940974086b961a5a67587a396a375a390a3527381732173a073a6539143635275a1a471a3716371537143717031) = box27686_31_gram882_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x95629652957192a0a9409740914096b8529696a392a39873a2735273956263529571537140319621862192a03270a940974086b961a5a67587a396a375a390a3527381732173a073a6539143635275a1a471a3716371537143717031 box27686_31_gram882_run0_eq (box27686_31_gram882_run32_eq)

def box27686_31_gram882 : Tree 12 := .close 46 0x95629652957192a0a9409740914096b8529696a392a39873a2735273956263529571537140319621862192a03270a940974086b961a5a67587a396a375a390a3527381732173a073a6539143635275a1a471a3716371537143717031
private theorem box27686_31_gram882_checked : box27686_31_gram882.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram881_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram882_run (by decide +kernel)

private def box27686_31_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram881_right.bind (run row27686Orientation.signs 32 0x95629652954096b8529692a390a39873a273527395439562965254715371503140319621862192a032a0a9409740954086b961a587a396a390a3a273527381732173a0735073a6539143635287a175a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_31_gram883_run0 : Option (Grid 12) := box27686_31_gram883_run0Rows.map Grid.ofRows
private theorem box27686_31_gram883_run0_eq : (box27686_31_gram881_right.bind (run row27686Orientation.signs 32 0x95629652954096b8529692a390a39873a273527395439562965254715371503140319621862192a032a0a9409740954086b961a587a396a390a3a273527381732173a0735073a6539143635287a175a1a4715471a3716371537143717031)) = box27686_31_gram883_run0 := by decide +kernel

private def box27686_31_gram883_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram883_run0.bind (run row27686Orientation.signs 15 0x95629652954096b8529692a390a39873a273527395439562965254715371))).map Grid.toRows)
private def box27686_31_gram883_run32 : Option (Grid 12) := box27686_31_gram883_run32Rows.map Grid.ofRows
private theorem box27686_31_gram883_run32_eq : (box27686_31_gram883_run0.bind (run row27686Orientation.signs 15 0x95629652954096b8529692a390a39873a273527395439562965254715371)) = box27686_31_gram883_run32 := by decide +kernel

private theorem box27686_31_gram883_run : box27686_31_gram881_right.bind (run row27686Orientation.signs 47 0x95629652954096b8529692a390a39873a273527395439562965254715371503140319621862192a032a0a9409740954086b961a587a396a390a3a273527381732173a0735073a6539143635287a175a1a4715471a3716371537143717031) = box27686_31_gram883_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x95629652954096b8529692a390a39873a273527395439562965254715371503140319621862192a032a0a9409740954086b961a587a396a390a3a273527381732173a0735073a6539143635287a175a1a4715471a3716371537143717031 box27686_31_gram883_run0_eq (box27686_31_gram883_run32_eq)

def box27686_31_gram883 : Tree 12 := .close 47 0x95629652954096b8529692a390a39873a273527395439562965254715371503140319621862192a032a0a9409740954086b961a587a396a390a3a273527381732173a0735073a6539143635287a175a1a4715471a3716371537143717031
private theorem box27686_31_gram883_checked : box27686_31_gram883.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram881_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram883_run (by decide +kernel)

def box27686_31_gram881 : Tree 12 := .split 40 0x82735273961061a5a6756052763232a0a94090a39873a273a653635287a132a0a940974090a3a2735273817387a15371a031503140313270a94097a387a375a390a38173a0739143a371537143717031 1 7 (-92051113150989) box27686_31_gram882 box27686_31_gram883
private theorem box27686_31_gram881_checked : box27686_31_gram881.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram880_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram881_run box27686_31_gram881_left_eq box27686_31_gram881_right_eq box27686_31_gram882_checked box27686_31_gram883_checked

private def box27686_31_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram880_right.bind (run row27686Orientation.signs 29 0x763261a5a6537653635287a1a940a67590a39873827352738173a94097405371a0514031327097a387a375a390a3a07350739143537143717031))).map Grid.toRows)
private def box27686_31_gram884_run0 : Option (Grid 12) := box27686_31_gram884_run0Rows.map Grid.ofRows
private theorem box27686_31_gram884_run0_eq : (box27686_31_gram880_right.bind (run row27686Orientation.signs 29 0x763261a5a6537653635287a1a940a67590a39873827352738173a94097405371a0514031327097a387a375a390a3a07350739143537143717031)) = box27686_31_gram884_run0 := by decide +kernel

private theorem box27686_31_gram884_run : box27686_31_gram880_right.bind (run row27686Orientation.signs 29 0x763261a5a6537653635287a1a940a67590a39873827352738173a94097405371a0514031327097a387a375a390a3a07350739143537143717031) = box27686_31_gram884_run0 :=
  box27686_31_gram884_run0_eq

private def box27686_31_gram884_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram884_run0 0 0 1 7 (-92051113150989) false).map Grid.toRows)
private def box27686_31_gram884_left : Option (Grid 12) := box27686_31_gram884_leftRows.map Grid.ofRows
private theorem box27686_31_gram884_left_eq : splitChild? row27686Orientation.signs box27686_31_gram884_run0 0 0 1 7 (-92051113150989) false = box27686_31_gram884_left := by decide +kernel

private def box27686_31_gram884_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram884_run0 0 0 1 7 (-92051113150989) true).map Grid.toRows)
private def box27686_31_gram884_right : Option (Grid 12) := box27686_31_gram884_rightRows.map Grid.ofRows
private theorem box27686_31_gram884_right_eq : splitChild? row27686Orientation.signs box27686_31_gram884_run0 0 0 1 7 (-92051113150989) true = box27686_31_gram884_right := by decide +kernel

private def box27686_31_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram884_left.bind (run row27686Orientation.signs 32 0x975454939753956296527532537192a0a94096b8529675a392a390a398739673a2735273765363527632957154715371a05150314031862192a03270a9409740914086b961a587a396a375a390a3a273527381732173a073a6539143635275a19671a471a3716371537143717031))).map Grid.toRows)
private def box27686_31_gram885_run0 : Option (Grid 12) := box27686_31_gram885_run0Rows.map Grid.ofRows
private theorem box27686_31_gram885_run0_eq : (box27686_31_gram884_left.bind (run row27686Orientation.signs 32 0x975454939753956296527532537192a0a94096b8529675a392a390a398739673a2735273765363527632957154715371a05150314031862192a03270a9409740914086b961a587a396a375a390a3a273527381732173a073a6539143635275a19671a471a3716371537143717031)) = box27686_31_gram885_run0 := by decide +kernel

private def box27686_31_gram885_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram885_run0.bind (run row27686Orientation.signs 23 0x975454939753956296527532537192a0a94096b8529675a392a390a398739673a273527376536352763295715471))).map Grid.toRows)
private def box27686_31_gram885_run32 : Option (Grid 12) := box27686_31_gram885_run32Rows.map Grid.ofRows
private theorem box27686_31_gram885_run32_eq : (box27686_31_gram885_run0.bind (run row27686Orientation.signs 23 0x975454939753956296527532537192a0a94096b8529675a392a390a398739673a273527376536352763295715471)) = box27686_31_gram885_run32 := by decide +kernel

private theorem box27686_31_gram885_run : box27686_31_gram884_left.bind (run row27686Orientation.signs 55 0x975454939753956296527532537192a0a94096b8529675a392a390a398739673a2735273765363527632957154715371a05150314031862192a03270a9409740914086b961a587a396a375a390a3a273527381732173a073a6539143635275a19671a471a3716371537143717031) = box27686_31_gram885_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x975454939753956296527532537192a0a94096b8529675a392a390a398739673a2735273765363527632957154715371a05150314031862192a03270a9409740914086b961a587a396a375a390a3a273527381732173a073a6539143635275a19671a471a3716371537143717031 box27686_31_gram885_run0_eq (box27686_31_gram885_run32_eq)

def box27686_31_gram885 : Tree 12 := .close 55 0x975454939753956296527532537192a0a94096b8529675a392a390a398739673a2735273765363527632957154715371a05150314031862192a03270a9409740914086b961a587a396a375a390a3a273527381732173a073a6539143635275a19671a471a3716371537143717031
private theorem box27686_31_gram885_checked : box27686_31_gram885.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram884_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram885_run (by decide +kernel)

private def box27686_31_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram884_right.bind (run row27686Orientation.signs 32 0x715475a3549395629652753254715371529696a375a392a3a2735273a65395439562635254715371962192a03270a940a67596a375a390a3a27352732173a073914375a19671a471a3716371537143717031))).map Grid.toRows)
private def box27686_31_gram886_run0 : Option (Grid 12) := box27686_31_gram886_run0Rows.map Grid.ofRows
private theorem box27686_31_gram886_run0_eq : (box27686_31_gram884_right.bind (run row27686Orientation.signs 32 0x715475a3549395629652753254715371529696a375a392a3a2735273a65395439562635254715371962192a03270a940a67596a375a390a3a27352732173a073914375a19671a471a3716371537143717031)) = box27686_31_gram886_run0 := by decide +kernel

private def box27686_31_gram886_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram886_run0.bind (run row27686Orientation.signs 9 0x715475a35493956296527532547153715296))).map Grid.toRows)
private def box27686_31_gram886_run32 : Option (Grid 12) := box27686_31_gram886_run32Rows.map Grid.ofRows
private theorem box27686_31_gram886_run32_eq : (box27686_31_gram886_run0.bind (run row27686Orientation.signs 9 0x715475a35493956296527532547153715296)) = box27686_31_gram886_run32 := by decide +kernel

private theorem box27686_31_gram886_run : box27686_31_gram884_right.bind (run row27686Orientation.signs 41 0x715475a3549395629652753254715371529696a375a392a3a2735273a65395439562635254715371962192a03270a940a67596a375a390a3a27352732173a073914375a19671a471a3716371537143717031) = box27686_31_gram886_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x715475a3549395629652753254715371529696a375a392a3a2735273a65395439562635254715371962192a03270a940a67596a375a390a3a27352732173a073914375a19671a471a3716371537143717031 box27686_31_gram886_run0_eq (box27686_31_gram886_run32_eq)

def box27686_31_gram886 : Tree 12 := .close 41 0x715475a3549395629652753254715371529696a375a392a3a2735273a65395439562635254715371962192a03270a940a67596a375a390a3a27352732173a073914375a19671a471a3716371537143717031
private theorem box27686_31_gram886_checked : box27686_31_gram886.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram884_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram886_run (by decide +kernel)

def box27686_31_gram884 : Tree 12 := .split 29 0x763261a5a6537653635287a1a940a67590a39873827352738173a94097405371a0514031327097a387a375a390a3a07350739143537143717031 1 7 (-92051113150989) box27686_31_gram885 box27686_31_gram886
private theorem box27686_31_gram884_checked : box27686_31_gram884.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram880_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram884_run box27686_31_gram884_left_eq box27686_31_gram884_right_eq box27686_31_gram885_checked box27686_31_gram886_checked

def box27686_31_gram880 : Tree 12 := .split 23 0xa940984090a380a3807387a18471a031a94090a384938173a940984087a390a380a3807387a175a1a471a341a031 3 7 (-7054349415458) box27686_31_gram881 box27686_31_gram884
private theorem box27686_31_gram880_checked : box27686_31_gram880.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram879_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram880_run box27686_31_gram880_left_eq box27686_31_gram880_right_eq box27686_31_gram881_checked box27686_31_gram884_checked

private def box27686_31_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram879_right.bind (run row27686Orientation.signs 32 0x9265957492a3a2735273a95397539562965292a032a0a940954075a392a390a350a3a2735273956275a154715371a341a03150314031962196a092a032a0a94061a5a67575a321a390a3a2735273a1732173a073a65391436352605275a1a47153714371a341a031703132a0a94071a390a3a273527375a1a471a371a031))).map Grid.toRows)
private def box27686_31_gram887_run0 : Option (Grid 12) := box27686_31_gram887_run0Rows.map Grid.ofRows
private theorem box27686_31_gram887_run0_eq : (box27686_31_gram879_right.bind (run row27686Orientation.signs 32 0x9265957492a3a2735273a95397539562965292a032a0a940954075a392a390a350a3a2735273956275a154715371a341a03150314031962196a092a032a0a94061a5a67575a321a390a3a2735273a1732173a073a65391436352605275a1a47153714371a341a031703132a0a94071a390a3a273527375a1a471a371a031)) = box27686_31_gram887_run0 := by decide +kernel

private def box27686_31_gram887_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram887_run0.bind (run row27686Orientation.signs 31 0x9265957492a3a2735273a95397539562965292a032a0a940954075a392a390a350a3a2735273956275a154715371a341a03150314031962196a092a032a0))).map Grid.toRows)
private def box27686_31_gram887_run32 : Option (Grid 12) := box27686_31_gram887_run32Rows.map Grid.ofRows
private theorem box27686_31_gram887_run32_eq : (box27686_31_gram887_run0.bind (run row27686Orientation.signs 31 0x9265957492a3a2735273a95397539562965292a032a0a940954075a392a390a350a3a2735273956275a154715371a341a03150314031962196a092a032a0)) = box27686_31_gram887_run32 := by decide +kernel

private theorem box27686_31_gram887_run : box27686_31_gram879_right.bind (run row27686Orientation.signs 63 0x9265957492a3a2735273a95397539562965292a032a0a940954075a392a390a350a3a2735273956275a154715371a341a03150314031962196a092a032a0a94061a5a67575a321a390a3a2735273a1732173a073a65391436352605275a1a47153714371a341a031703132a0a94071a390a3a273527375a1a471a371a031) = box27686_31_gram887_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x9265957492a3a2735273a95397539562965292a032a0a940954075a392a390a350a3a2735273956275a154715371a341a03150314031962196a092a032a0a94061a5a67575a321a390a3a2735273a1732173a073a65391436352605275a1a47153714371a341a031703132a0a94071a390a3a273527375a1a471a371a031 box27686_31_gram887_run0_eq (box27686_31_gram887_run32_eq)

def box27686_31_gram887 : Tree 12 := .close 63 0x9265957492a3a2735273a95397539562965292a032a0a940954075a392a390a350a3a2735273956275a154715371a341a03150314031962196a092a032a0a94061a5a67575a321a390a3a2735273a1732173a073a65391436352605275a1a47153714371a341a031703132a0a94071a390a3a273527375a1a471a371a031
private theorem box27686_31_gram887_checked : box27686_31_gram887.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram879_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram887_run (by decide +kernel)

def box27686_31_gram879 : Tree 12 := .split 16 0x632060525273503140313270a94084a787a375a3a073a471a371537143717031 1 10 (152168384766561) box27686_31_gram880 box27686_31_gram887
private theorem box27686_31_gram879_checked : box27686_31_gram879.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram878_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram879_run box27686_31_gram879_left_eq box27686_31_gram879_right_eq box27686_31_gram880_checked box27686_31_gram887_checked

private def box27686_31_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram878_right.bind (run row27686Orientation.signs 27 0x605232a0a940a2735273503132a090a3a2736372a47154715371a03140313270a94087a375a384a3a173a073a471a371537143717031))).map Grid.toRows)
private def box27686_31_gram888_run0 : Option (Grid 12) := box27686_31_gram888_run0Rows.map Grid.ofRows
private theorem box27686_31_gram888_run0_eq : (box27686_31_gram878_right.bind (run row27686Orientation.signs 27 0x605232a0a940a2735273503132a090a3a2736372a47154715371a03140313270a94087a375a384a3a173a073a471a371537143717031)) = box27686_31_gram888_run0 := by decide +kernel

private theorem box27686_31_gram888_run : box27686_31_gram878_right.bind (run row27686Orientation.signs 27 0x605232a0a940a2735273503132a090a3a2736372a47154715371a03140313270a94087a375a384a3a173a073a471a371537143717031) = box27686_31_gram888_run0 :=
  box27686_31_gram888_run0_eq

private def box27686_31_gram888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram888_run0 0 0 1 10 (149811763573642) false).map Grid.toRows)
private def box27686_31_gram888_left : Option (Grid 12) := box27686_31_gram888_leftRows.map Grid.ofRows
private theorem box27686_31_gram888_left_eq : splitChild? row27686Orientation.signs box27686_31_gram888_run0 0 0 1 10 (149811763573642) false = box27686_31_gram888_left := by decide +kernel

private def box27686_31_gram888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram888_run0 0 0 1 10 (149811763573642) true).map Grid.toRows)
private def box27686_31_gram888_right : Option (Grid 12) := box27686_31_gram888_rightRows.map Grid.ofRows
private theorem box27686_31_gram888_right_eq : splitChild? row27686Orientation.signs box27686_31_gram888_run0 0 0 1 10 (149811763573642) true = box27686_31_gram888_right := by decide +kernel

private def box27686_31_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram888_left.bind (run row27686Orientation.signs 32 0x9562965295629652635232a092a3a2735273956292a032a0a9409840954097a396a392a390a3a27380735073635287a184715471705196a032a0a940a67580a352738173507387a175a1a4716371a031))).map Grid.toRows)
private def box27686_31_gram889_run0 : Option (Grid 12) := box27686_31_gram889_run0Rows.map Grid.ofRows
private theorem box27686_31_gram889_run0_eq : (box27686_31_gram888_left.bind (run row27686Orientation.signs 32 0x9562965295629652635232a092a3a2735273956292a032a0a9409840954097a396a392a390a3a27380735073635287a184715471705196a032a0a940a67580a352738173507387a175a1a4716371a031)) = box27686_31_gram889_run0 := by decide +kernel

private def box27686_31_gram889_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram889_run0.bind (run row27686Orientation.signs 8 0x9562965295629652635232a092a3a273))).map Grid.toRows)
private def box27686_31_gram889_run32 : Option (Grid 12) := box27686_31_gram889_run32Rows.map Grid.ofRows
private theorem box27686_31_gram889_run32_eq : (box27686_31_gram889_run0.bind (run row27686Orientation.signs 8 0x9562965295629652635232a092a3a273)) = box27686_31_gram889_run32 := by decide +kernel

private theorem box27686_31_gram889_run : box27686_31_gram888_left.bind (run row27686Orientation.signs 40 0x9562965295629652635232a092a3a2735273956292a032a0a9409840954097a396a392a390a3a27380735073635287a184715471705196a032a0a940a67580a352738173507387a175a1a4716371a031) = box27686_31_gram889_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x9562965295629652635232a092a3a2735273956292a032a0a9409840954097a396a392a390a3a27380735073635287a184715471705196a032a0a940a67580a352738173507387a175a1a4716371a031 box27686_31_gram889_run0_eq (box27686_31_gram889_run32_eq)

private def box27686_31_gram889_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram889_run32 0 0 3 7 (-7054349415458) false).map Grid.toRows)
private def box27686_31_gram889_left : Option (Grid 12) := box27686_31_gram889_leftRows.map Grid.ofRows
private theorem box27686_31_gram889_left_eq : splitChild? row27686Orientation.signs box27686_31_gram889_run32 0 0 3 7 (-7054349415458) false = box27686_31_gram889_left := by decide +kernel

private def box27686_31_gram889_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram889_run32 0 0 3 7 (-7054349415458) true).map Grid.toRows)
private def box27686_31_gram889_right : Option (Grid 12) := box27686_31_gram889_rightRows.map Grid.ofRows
private theorem box27686_31_gram889_right_eq : splitChild? row27686Orientation.signs box27686_31_gram889_run32 0 0 3 7 (-7054349415458) true = box27686_31_gram889_right := by decide +kernel

private def box27686_31_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram889_left.bind (run row27686Orientation.signs 24 0xa1525296957492a3a27352732173a953975395629652537192a032a0a940954075a390a3a2735273a073a37153717031))).map Grid.toRows)
private def box27686_31_gram890_run0 : Option (Grid 12) := box27686_31_gram890_run0Rows.map Grid.ofRows
private theorem box27686_31_gram890_run0_eq : (box27686_31_gram889_left.bind (run row27686Orientation.signs 24 0xa1525296957492a3a27352732173a953975395629652537192a032a0a940954075a390a3a2735273a073a37153717031)) = box27686_31_gram890_run0 := by decide +kernel

private theorem box27686_31_gram890_run : box27686_31_gram889_left.bind (run row27686Orientation.signs 24 0xa1525296957492a3a27352732173a953975395629652537192a032a0a940954075a390a3a2735273a073a37153717031) = box27686_31_gram890_run0 :=
  box27686_31_gram890_run0_eq

def box27686_31_gram890 : Tree 12 := .close 24 0xa1525296957492a3a27352732173a953975395629652537192a032a0a940954075a390a3a2735273a073a37153717031
private theorem box27686_31_gram890_checked : box27686_31_gram890.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram889_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram890_run (by decide +kernel)

private def box27686_31_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram889_right.bind (run row27686Orientation.signs 32 0x6253638253628261862132a06190914086b963a960a996b898b661a5a67590a39873a2738273527391738173a653965263526052763287a14031862192a032a0a940954086b961a597a387a392a390a39873a2738273527381732173a07350739753a653a371537143717031))).map Grid.toRows)
private def box27686_31_gram891_run0 : Option (Grid 12) := box27686_31_gram891_run0Rows.map Grid.ofRows
private theorem box27686_31_gram891_run0_eq : (box27686_31_gram889_right.bind (run row27686Orientation.signs 32 0x6253638253628261862132a06190914086b963a960a996b898b661a5a67590a39873a2738273527391738173a653965263526052763287a14031862192a032a0a940954086b961a597a387a392a390a39873a2738273527381732173a07350739753a653a371537143717031)) = box27686_31_gram891_run0 := by decide +kernel

private def box27686_31_gram891_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram891_run0.bind (run row27686Orientation.signs 22 0x6253638253628261862132a06190914086b963a960a996b898b661a5a67590a39873a2738273527391738173))).map Grid.toRows)
private def box27686_31_gram891_run32 : Option (Grid 12) := box27686_31_gram891_run32Rows.map Grid.ofRows
private theorem box27686_31_gram891_run32_eq : (box27686_31_gram891_run0.bind (run row27686Orientation.signs 22 0x6253638253628261862132a06190914086b963a960a996b898b661a5a67590a39873a2738273527391738173)) = box27686_31_gram891_run32 := by decide +kernel

private theorem box27686_31_gram891_run : box27686_31_gram889_right.bind (run row27686Orientation.signs 54 0x6253638253628261862132a06190914086b963a960a996b898b661a5a67590a39873a2738273527391738173a653965263526052763287a14031862192a032a0a940954086b961a597a387a392a390a39873a2738273527381732173a07350739753a653a371537143717031) = box27686_31_gram891_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x6253638253628261862132a06190914086b963a960a996b898b661a5a67590a39873a2738273527391738173a653965263526052763287a14031862192a032a0a940954086b961a597a387a392a390a39873a2738273527381732173a07350739753a653a371537143717031 box27686_31_gram891_run0_eq (box27686_31_gram891_run32_eq)

def box27686_31_gram891 : Tree 12 := .close 54 0x6253638253628261862132a06190914086b963a960a996b898b661a5a67590a39873a2738273527391738173a653965263526052763287a14031862192a032a0a940954086b961a597a387a392a390a39873a2738273527381732173a07350739753a653a371537143717031
private theorem box27686_31_gram891_checked : box27686_31_gram891.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram889_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram891_run (by decide +kernel)

def box27686_31_gram889 : Tree 12 := .split 40 0x9562965295629652635232a092a3a2735273956292a032a0a9409840954097a396a392a390a3a27380735073635287a184715471705196a032a0a940a67580a352738173507387a175a1a4716371a031 3 7 (-7054349415458) box27686_31_gram890 box27686_31_gram891
private theorem box27686_31_gram889_checked : box27686_31_gram889.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram888_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram889_run box27686_31_gram889_left_eq box27686_31_gram889_right_eq box27686_31_gram890_checked box27686_31_gram891_checked

private def box27686_31_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram888_right.bind (run row27686Orientation.signs 28 0x975475a3549397539562965275a154715371437196a092a0a9409540a67575a371a390a350a3a273527375a154a173a1a471a371a431a031))).map Grid.toRows)
private def box27686_31_gram892_run0 : Option (Grid 12) := box27686_31_gram892_run0Rows.map Grid.ofRows
private theorem box27686_31_gram892_run0_eq : (box27686_31_gram888_right.bind (run row27686Orientation.signs 28 0x975475a3549397539562965275a154715371437196a092a0a9409540a67575a371a390a350a3a273527375a154a173a1a471a371a431a031)) = box27686_31_gram892_run0 := by decide +kernel

private theorem box27686_31_gram892_run : box27686_31_gram888_right.bind (run row27686Orientation.signs 28 0x975475a3549397539562965275a154715371437196a092a0a9409540a67575a371a390a350a3a273527375a154a173a1a471a371a431a031) = box27686_31_gram892_run0 :=
  box27686_31_gram892_run0_eq

def box27686_31_gram892 : Tree 12 := .close 28 0x975475a3549397539562965275a154715371437196a092a0a9409540a67575a371a390a350a3a273527375a154a173a1a471a371a431a031
private theorem box27686_31_gram892_checked : box27686_31_gram892.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram888_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram892_run (by decide +kernel)

def box27686_31_gram888 : Tree 12 := .split 27 0x605232a0a940a2735273503132a090a3a2736372a47154715371a03140313270a94087a375a384a3a173a073a471a371537143717031 1 10 (149811763573642) box27686_31_gram889 box27686_31_gram892
private theorem box27686_31_gram888_checked : box27686_31_gram888.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram878_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram888_run box27686_31_gram888_left_eq box27686_31_gram888_right_eq box27686_31_gram889_checked box27686_31_gram892_checked

def box27686_31_gram878 : Tree 12 := .split 0 0x0 1 7 (-86448839603444) box27686_31_gram879 box27686_31_gram888
theorem box27686_31_gram878_checked : box27686_31_gram878.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram870_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram878_run box27686_31_gram878_left_eq box27686_31_gram878_right_eq box27686_31_gram879_checked box27686_31_gram888_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
