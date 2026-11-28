module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_24_gram702_run : box27686_24_gram682_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram682_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram682_right

private def box27686_24_gram702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram682_right 0 0 1 7 (-83406183512807) false).map Grid.toRows)
private def box27686_24_gram702_left : Option (Grid 12) := box27686_24_gram702_leftRows.map Grid.ofRows
private theorem box27686_24_gram702_left_eq : splitChild? row27686Orientation.signs box27686_24_gram682_right 0 0 1 7 (-83406183512807) false = box27686_24_gram702_left := by decide +kernel

private def box27686_24_gram702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram682_right 0 0 1 7 (-83406183512807) true).map Grid.toRows)
private def box27686_24_gram702_right : Option (Grid 12) := box27686_24_gram702_rightRows.map Grid.ofRows
private theorem box27686_24_gram702_right_eq : splitChild? row27686Orientation.signs box27686_24_gram682_right 0 0 1 7 (-83406183512807) true = box27686_24_gram702_right := by decide +kernel

private def box27686_24_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram702_left.bind (run row27686Orientation.signs 11 0x849398319731403187a39143a471a371637143717031))).map Grid.toRows)
private def box27686_24_gram703_run0 : Option (Grid 12) := box27686_24_gram703_run0Rows.map Grid.ofRows
private theorem box27686_24_gram703_run0_eq : (box27686_24_gram702_left.bind (run row27686Orientation.signs 11 0x849398319731403187a39143a471a371637143717031)) = box27686_24_gram703_run0 := by decide +kernel

private theorem box27686_24_gram703_run : box27686_24_gram702_left.bind (run row27686Orientation.signs 11 0x849398319731403187a39143a471a371637143717031) = box27686_24_gram703_run0 :=
  box27686_24_gram703_run0_eq

private def box27686_24_gram703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram703_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram703_left : Option (Grid 12) := box27686_24_gram703_leftRows.map Grid.ofRows
private theorem box27686_24_gram703_left_eq : splitChild? row27686Orientation.signs box27686_24_gram703_run0 0 0 1 10 (128860601135484) false = box27686_24_gram703_left := by decide +kernel

private def box27686_24_gram703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram703_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram703_right : Option (Grid 12) := box27686_24_gram703_rightRows.map Grid.ofRows
private theorem box27686_24_gram703_right_eq : splitChild? row27686Orientation.signs box27686_24_gram703_run0 0 0 1 10 (128860601135484) true = box27686_24_gram703_right := by decide +kernel

private def box27686_24_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram703_left.bind (run row27686Orientation.signs 32 0xb265b273b753b562b352b732b532b7a8b39852b6b26598a387a3b2a3a983b573a2735273ba81b7818741a341a4903270a940b398b198b794917498a390a3b1938173a073a051705187415031a940b39890a38493a98397839873507398715371a341a940974087a3a07375a1a471a371a341))).map Grid.toRows)
private def box27686_24_gram704_run0 : Option (Grid 12) := box27686_24_gram704_run0Rows.map Grid.ofRows
private theorem box27686_24_gram704_run0_eq : (box27686_24_gram703_left.bind (run row27686Orientation.signs 32 0xb265b273b753b562b352b732b532b7a8b39852b6b26598a387a3b2a3a983b573a2735273ba81b7818741a341a4903270a940b398b198b794917498a390a3b1938173a073a051705187415031a940b39890a38493a98397839873507398715371a341a940974087a3a07375a1a471a371a341)) = box27686_24_gram704_run0 := by decide +kernel

private def box27686_24_gram704_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram704_run0.bind (run row27686Orientation.signs 25 0xb265b273b753b562b352b732b532b7a8b39852b6b26598a387a3b2a3a983b573a2735273ba81b7818741a341a4903270a940))).map Grid.toRows)
private def box27686_24_gram704_run32 : Option (Grid 12) := box27686_24_gram704_run32Rows.map Grid.ofRows
private theorem box27686_24_gram704_run32_eq : (box27686_24_gram704_run0.bind (run row27686Orientation.signs 25 0xb265b273b753b562b352b732b532b7a8b39852b6b26598a387a3b2a3a983b573a2735273ba81b7818741a341a4903270a940)) = box27686_24_gram704_run32 := by decide +kernel

private theorem box27686_24_gram704_run : box27686_24_gram703_left.bind (run row27686Orientation.signs 57 0xb265b273b753b562b352b732b532b7a8b39852b6b26598a387a3b2a3a983b573a2735273ba81b7818741a341a4903270a940b398b198b794917498a390a3b1938173a073a051705187415031a940b39890a38493a98397839873507398715371a341a940974087a3a07375a1a471a371a341) = box27686_24_gram704_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0xb265b273b753b562b352b732b532b7a8b39852b6b26598a387a3b2a3a983b573a2735273ba81b7818741a341a4903270a940b398b198b794917498a390a3b1938173a073a051705187415031a940b39890a38493a98397839873507398715371a341a940974087a3a07375a1a471a371a341 box27686_24_gram704_run0_eq (box27686_24_gram704_run32_eq)

def box27686_24_gram704 : Tree 12 := .close 57 0xb265b273b753b562b352b732b532b7a8b39852b6b26598a387a3b2a3a983b573a2735273ba81b7818741a341a4903270a940b398b198b794917498a390a3b1938173a073a051705187415031a940b39890a38493a98397839873507398715371a341a940974087a3a07375a1a471a371a341
private theorem box27686_24_gram704_checked : box27686_24_gram704.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram703_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram704_run (by decide +kernel)

private def box27686_24_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram703_right.bind (run row27686Orientation.signs 18 0x84938471984087a3849380738471a3419840974084a7a67587a3807387a175a1a471a341))).map Grid.toRows)
private def box27686_24_gram705_run0 : Option (Grid 12) := box27686_24_gram705_run0Rows.map Grid.ofRows
private theorem box27686_24_gram705_run0_eq : (box27686_24_gram703_right.bind (run row27686Orientation.signs 18 0x84938471984087a3849380738471a3419840974084a7a67587a3807387a175a1a471a341)) = box27686_24_gram705_run0 := by decide +kernel

private theorem box27686_24_gram705_run : box27686_24_gram703_right.bind (run row27686Orientation.signs 18 0x84938471984087a3849380738471a3419840974084a7a67587a3807387a175a1a471a341) = box27686_24_gram705_run0 :=
  box27686_24_gram705_run0_eq

private def box27686_24_gram705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram705_run0 0 0 3 7 (13352094086523) false).map Grid.toRows)
private def box27686_24_gram705_left : Option (Grid 12) := box27686_24_gram705_leftRows.map Grid.ofRows
private theorem box27686_24_gram705_left_eq : splitChild? row27686Orientation.signs box27686_24_gram705_run0 0 0 3 7 (13352094086523) false = box27686_24_gram705_left := by decide +kernel

private def box27686_24_gram705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram705_run0 0 0 3 7 (13352094086523) true).map Grid.toRows)
private def box27686_24_gram705_right : Option (Grid 12) := box27686_24_gram705_rightRows.map Grid.ofRows
private theorem box27686_24_gram705_right_eq : splitChild? row27686Orientation.signs box27686_24_gram705_run0 0 0 3 7 (13352094086523) true = box27686_24_gram705_right := by decide +kernel

private def box27686_24_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram705_left.bind (run row27686Orientation.signs 32 0xa165a693a673a953a3826182956276918261914086b963b996b8b39861a596a39873817396718741a621862192a0a940974061a590a3957382738173a653769263528741a94087a392a390a3a9839783a273527381732173a07363728741a341403192a03270a94087a3849398738173a0739143a3715371437187417031))).map Grid.toRows)
private def box27686_24_gram706_run0 : Option (Grid 12) := box27686_24_gram706_run0Rows.map Grid.ofRows
private theorem box27686_24_gram706_run0_eq : (box27686_24_gram705_left.bind (run row27686Orientation.signs 32 0xa165a693a673a953a3826182956276918261914086b963b996b8b39861a596a39873817396718741a621862192a0a940974061a590a3957382738173a653769263528741a94087a392a390a3a9839783a273527381732173a07363728741a341403192a03270a94087a3849398738173a0739143a3715371437187417031)) = box27686_24_gram706_run0 := by decide +kernel

private def box27686_24_gram706_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram706_run0.bind (run row27686Orientation.signs 31 0xa165a693a673a953a3826182956276918261914086b963b996b8b39861a596a39873817396718741a621862192a0a940974061a590a3957382738173a653))).map Grid.toRows)
private def box27686_24_gram706_run32 : Option (Grid 12) := box27686_24_gram706_run32Rows.map Grid.ofRows
private theorem box27686_24_gram706_run32_eq : (box27686_24_gram706_run0.bind (run row27686Orientation.signs 31 0xa165a693a673a953a3826182956276918261914086b963b996b8b39861a596a39873817396718741a621862192a0a940974061a590a3957382738173a653)) = box27686_24_gram706_run32 := by decide +kernel

private theorem box27686_24_gram706_run : box27686_24_gram705_left.bind (run row27686Orientation.signs 63 0xa165a693a673a953a3826182956276918261914086b963b996b8b39861a596a39873817396718741a621862192a0a940974061a590a3957382738173a653769263528741a94087a392a390a3a9839783a273527381732173a07363728741a341403192a03270a94087a3849398738173a0739143a3715371437187417031) = box27686_24_gram706_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0xa165a693a673a953a3826182956276918261914086b963b996b8b39861a596a39873817396718741a621862192a0a940974061a590a3957382738173a653769263528741a94087a392a390a3a9839783a273527381732173a07363728741a341403192a03270a94087a3849398738173a0739143a3715371437187417031 box27686_24_gram706_run0_eq (box27686_24_gram706_run32_eq)

def box27686_24_gram706 : Tree 12 := .close 63 0xa165a693a673a953a3826182956276918261914086b963b996b8b39861a596a39873817396718741a621862192a0a940974061a590a3957382738173a653769263528741a94087a392a390a3a9839783a273527381732173a07363728741a341403192a03270a94087a3849398738173a0739143a3715371437187417031
private theorem box27686_24_gram706_checked : box27686_24_gram706.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram705_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram706_run (by decide +kernel)

private def box27686_24_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram705_right.bind (run row27686Orientation.signs 32 0x735252b6b2a3b573b792ba81b398b198b265b1939873b57391738173b7929740b398b794917492a390a397839873a2735273403192a03270a940974087a3a983a073a371537143717031))).map Grid.toRows)
private def box27686_24_gram707_run0 : Option (Grid 12) := box27686_24_gram707_run0Rows.map Grid.ofRows
private theorem box27686_24_gram707_run0_eq : (box27686_24_gram705_right.bind (run row27686Orientation.signs 32 0x735252b6b2a3b573b792ba81b398b198b265b1939873b57391738173b7929740b398b794917492a390a397839873a2735273403192a03270a940974087a3a983a073a371537143717031)) = box27686_24_gram707_run0 := by decide +kernel

private def box27686_24_gram707_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram707_run0.bind (run row27686Orientation.signs 5 0x735252b6b2a3b573b792))).map Grid.toRows)
private def box27686_24_gram707_run32 : Option (Grid 12) := box27686_24_gram707_run32Rows.map Grid.ofRows
private theorem box27686_24_gram707_run32_eq : (box27686_24_gram707_run0.bind (run row27686Orientation.signs 5 0x735252b6b2a3b573b792)) = box27686_24_gram707_run32 := by decide +kernel

private theorem box27686_24_gram707_run : box27686_24_gram705_right.bind (run row27686Orientation.signs 37 0x735252b6b2a3b573b792ba81b398b198b265b1939873b57391738173b7929740b398b794917492a390a397839873a2735273403192a03270a940974087a3a983a073a371537143717031) = box27686_24_gram707_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x735252b6b2a3b573b792ba81b398b198b265b1939873b57391738173b7929740b398b794917492a390a397839873a2735273403192a03270a940974087a3a983a073a371537143717031 box27686_24_gram707_run0_eq (box27686_24_gram707_run32_eq)

def box27686_24_gram707 : Tree 12 := .close 37 0x735252b6b2a3b573b792ba81b398b198b265b1939873b57391738173b7929740b398b794917492a390a397839873a2735273403192a03270a940974087a3a983a073a371537143717031
private theorem box27686_24_gram707_checked : box27686_24_gram707.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram705_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram707_run (by decide +kernel)

def box27686_24_gram705 : Tree 12 := .split 18 0x84938471984087a3849380738471a3419840974084a7a67587a3807387a175a1a471a341 3 7 (13352094086523) box27686_24_gram706 box27686_24_gram707
private theorem box27686_24_gram705_checked : box27686_24_gram705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram703_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram705_run box27686_24_gram705_left_eq box27686_24_gram705_right_eq box27686_24_gram706_checked box27686_24_gram707_checked

def box27686_24_gram703 : Tree 12 := .split 11 0x849398319731403187a39143a471a371637143717031 1 10 (128860601135484) box27686_24_gram704 box27686_24_gram705
private theorem box27686_24_gram703_checked : box27686_24_gram703.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram702_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram703_run box27686_24_gram703_left_eq box27686_24_gram703_right_eq box27686_24_gram704_checked box27686_24_gram705_checked

private def box27686_24_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram702_right.bind (run row27686Orientation.signs 6 0x403132706371537143717031))).map Grid.toRows)
private def box27686_24_gram708_run0 : Option (Grid 12) := box27686_24_gram708_run0Rows.map Grid.ofRows
private theorem box27686_24_gram708_run0_eq : (box27686_24_gram702_right.bind (run row27686Orientation.signs 6 0x403132706371537143717031)) = box27686_24_gram708_run0 := by decide +kernel

private theorem box27686_24_gram708_run : box27686_24_gram702_right.bind (run row27686Orientation.signs 6 0x403132706371537143717031) = box27686_24_gram708_run0 :=
  box27686_24_gram708_run0_eq

private def box27686_24_gram708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram708_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram708_left : Option (Grid 12) := box27686_24_gram708_leftRows.map Grid.ofRows
private theorem box27686_24_gram708_left_eq : splitChild? row27686Orientation.signs box27686_24_gram708_run0 0 0 1 10 (128860601135484) false = box27686_24_gram708_left := by decide +kernel

private def box27686_24_gram708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram708_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram708_right : Option (Grid 12) := box27686_24_gram708_rightRows.map Grid.ofRows
private theorem box27686_24_gram708_right_eq : splitChild? row27686Orientation.signs box27686_24_gram708_run0 0 0 1 10 (128860601135484) true = box27686_24_gram708_right := by decide +kernel

private def box27686_24_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram708_left.bind (run row27686Orientation.signs 32 0x8621984061a590a3827321738073a653635284713270a94052738173a073a0517051874190a38493a983817350735031a9409840632087a360528471547153717051a34184a787a380a35273a0738073507387a175a1a471a371))).map Grid.toRows)
private def box27686_24_gram709_run0 : Option (Grid 12) := box27686_24_gram709_run0Rows.map Grid.ofRows
private theorem box27686_24_gram709_run0_eq : (box27686_24_gram708_left.bind (run row27686Orientation.signs 32 0x8621984061a590a3827321738073a653635284713270a94052738173a073a0517051874190a38493a983817350735031a9409840632087a360528471547153717051a34184a787a380a35273a0738073507387a175a1a471a371)) = box27686_24_gram709_run0 := by decide +kernel

private def box27686_24_gram709_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram709_run0.bind (run row27686Orientation.signs 13 0x8621984061a590a3827321738073a653635284713270a9405273))).map Grid.toRows)
private def box27686_24_gram709_run32 : Option (Grid 12) := box27686_24_gram709_run32Rows.map Grid.ofRows
private theorem box27686_24_gram709_run32_eq : (box27686_24_gram709_run0.bind (run row27686Orientation.signs 13 0x8621984061a590a3827321738073a653635284713270a9405273)) = box27686_24_gram709_run32 := by decide +kernel

private theorem box27686_24_gram709_run : box27686_24_gram708_left.bind (run row27686Orientation.signs 45 0x8621984061a590a3827321738073a653635284713270a94052738173a073a0517051874190a38493a983817350735031a9409840632087a360528471547153717051a34184a787a380a35273a0738073507387a175a1a471a371) = box27686_24_gram709_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x8621984061a590a3827321738073a653635284713270a94052738173a073a0517051874190a38493a983817350735031a9409840632087a360528471547153717051a34184a787a380a35273a0738073507387a175a1a471a371 box27686_24_gram709_run0_eq (box27686_24_gram709_run32_eq)

private def box27686_24_gram709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram709_run32 0 0 3 7 (13352094086523) false).map Grid.toRows)
private def box27686_24_gram709_left : Option (Grid 12) := box27686_24_gram709_leftRows.map Grid.ofRows
private theorem box27686_24_gram709_left_eq : splitChild? row27686Orientation.signs box27686_24_gram709_run32 0 0 3 7 (13352094086523) false = box27686_24_gram709_left := by decide +kernel

private def box27686_24_gram709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram709_run32 0 0 3 7 (13352094086523) true).map Grid.toRows)
private def box27686_24_gram709_right : Option (Grid 12) := box27686_24_gram709_rightRows.map Grid.ofRows
private theorem box27686_24_gram709_right_eq : splitChild? row27686Orientation.signs box27686_24_gram709_run32 0 0 3 7 (13352094086523) true = box27686_24_gram709_right := by decide +kernel

private def box27686_24_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram709_left.bind (run row27686Orientation.signs 32 0xa9659574a693975395626352967196b861a5917492a39783a2735273a653635286213270a940984061a597a387a382a390a38493a983a2738273527381732173a0738073a65376536352a3715371437170313270))).map Grid.toRows)
private def box27686_24_gram710_run0 : Option (Grid 12) := box27686_24_gram710_run0Rows.map Grid.ofRows
private theorem box27686_24_gram710_run0_eq : (box27686_24_gram709_left.bind (run row27686Orientation.signs 32 0xa9659574a693975395626352967196b861a5917492a39783a2735273a653635286213270a940984061a597a387a382a390a38493a983a2738273527381732173a0738073a65376536352a3715371437170313270)) = box27686_24_gram710_run0 := by decide +kernel

private def box27686_24_gram710_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram710_run0.bind (run row27686Orientation.signs 10 0xa9659574a693975395626352967196b861a59174))).map Grid.toRows)
private def box27686_24_gram710_run32 : Option (Grid 12) := box27686_24_gram710_run32Rows.map Grid.ofRows
private theorem box27686_24_gram710_run32_eq : (box27686_24_gram710_run0.bind (run row27686Orientation.signs 10 0xa9659574a693975395626352967196b861a59174)) = box27686_24_gram710_run32 := by decide +kernel

private theorem box27686_24_gram710_run : box27686_24_gram709_left.bind (run row27686Orientation.signs 42 0xa9659574a693975395626352967196b861a5917492a39783a2735273a653635286213270a940984061a597a387a382a390a38493a983a2738273527381732173a0738073a65376536352a3715371437170313270) = box27686_24_gram710_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xa9659574a693975395626352967196b861a5917492a39783a2735273a653635286213270a940984061a597a387a382a390a38493a983a2738273527381732173a0738073a65376536352a3715371437170313270 box27686_24_gram710_run0_eq (box27686_24_gram710_run32_eq)

def box27686_24_gram710 : Tree 12 := .close 42 0xa9659574a693975395626352967196b861a5917492a39783a2735273a653635286213270a940984061a597a387a382a390a38493a983a2738273527381732173a0738073a65376536352a3715371437170313270
private theorem box27686_24_gram710_checked : box27686_24_gram710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram709_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram710_run (by decide +kernel)

private def box27686_24_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram709_right.bind (run row27686Orientation.signs 31 0x529696a59574a6939783527395626352967192a03270a94096b861a598a397a387a392a390a3a983a2735273a073a65376539143a3716371437170313270))).map Grid.toRows)
private def box27686_24_gram711_run0 : Option (Grid 12) := box27686_24_gram711_run0Rows.map Grid.ofRows
private theorem box27686_24_gram711_run0_eq : (box27686_24_gram709_right.bind (run row27686Orientation.signs 31 0x529696a59574a6939783527395626352967192a03270a94096b861a598a397a387a392a390a3a983a2735273a073a65376539143a3716371437170313270)) = box27686_24_gram711_run0 := by decide +kernel

private theorem box27686_24_gram711_run : box27686_24_gram709_right.bind (run row27686Orientation.signs 31 0x529696a59574a6939783527395626352967192a03270a94096b861a598a397a387a392a390a3a983a2735273a073a65376539143a3716371437170313270) = box27686_24_gram711_run0 :=
  box27686_24_gram711_run0_eq

def box27686_24_gram711 : Tree 12 := .close 31 0x529696a59574a6939783527395626352967192a03270a94096b861a598a397a387a392a390a3a983a2735273a073a65376539143a3716371437170313270
private theorem box27686_24_gram711_checked : box27686_24_gram711.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram709_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram711_run (by decide +kernel)

def box27686_24_gram709 : Tree 12 := .split 45 0x8621984061a590a3827321738073a653635284713270a94052738173a073a0517051874190a38493a983817350735031a9409840632087a360528471547153717051a34184a787a380a35273a0738073507387a175a1a471a371 3 7 (13352094086523) box27686_24_gram710 box27686_24_gram711
private theorem box27686_24_gram709_checked : box27686_24_gram709.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram708_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram709_run box27686_24_gram709_left_eq box27686_24_gram709_right_eq box27686_24_gram710_checked box27686_24_gram711_checked

private def box27686_24_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram708_right.bind (run row27686Orientation.signs 20 0x8471705150319840632087a352738073605284715371a34184a787a35273507387a175a1a471a341))).map Grid.toRows)
private def box27686_24_gram712_run0 : Option (Grid 12) := box27686_24_gram712_run0Rows.map Grid.ofRows
private theorem box27686_24_gram712_run0_eq : (box27686_24_gram708_right.bind (run row27686Orientation.signs 20 0x8471705150319840632087a352738073605284715371a34184a787a35273507387a175a1a471a341)) = box27686_24_gram712_run0 := by decide +kernel

private theorem box27686_24_gram712_run : box27686_24_gram708_right.bind (run row27686Orientation.signs 20 0x8471705150319840632087a352738073605284715371a34184a787a35273507387a175a1a471a341) = box27686_24_gram712_run0 :=
  box27686_24_gram712_run0_eq

private def box27686_24_gram712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram712_run0 0 0 3 7 (13352094086523) false).map Grid.toRows)
private def box27686_24_gram712_left : Option (Grid 12) := box27686_24_gram712_leftRows.map Grid.ofRows
private theorem box27686_24_gram712_left_eq : splitChild? row27686Orientation.signs box27686_24_gram712_run0 0 0 3 7 (13352094086523) false = box27686_24_gram712_left := by decide +kernel

private def box27686_24_gram712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram712_run0 0 0 3 7 (13352094086523) true).map Grid.toRows)
private def box27686_24_gram712_right : Option (Grid 12) := box27686_24_gram712_rightRows.map Grid.ofRows
private theorem box27686_24_gram712_right_eq : splitChild? row27686Orientation.signs box27686_24_gram712_run0 0 0 3 7 (13352094086523) true = box27686_24_gram712_right := by decide +kernel

private def box27686_24_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram712_left.bind (run row27686Orientation.signs 32 0x529696a592a3a693a9839873a38295628261632192a0a9409740321086b996b898b692a390a3a9839671862186b996b898b661a5a2738261a6218621762186b996b861a582735273217396718261a62186217621321086b961a521739671a6217621321061a5a2738273217376a2a621321061a59873a27321739543a62197409140321061a590a3a983a2732173a6219840321061a590a38493a27321738073a6536352847154715371973140313270a940984087a375a35273a0739143a3715371437170313270))).map Grid.toRows)
private def box27686_24_gram713_run0 : Option (Grid 12) := box27686_24_gram713_run0Rows.map Grid.ofRows
private theorem box27686_24_gram713_run0_eq : (box27686_24_gram712_left.bind (run row27686Orientation.signs 32 0x529696a592a3a693a9839873a38295628261632192a0a9409740321086b996b898b692a390a3a9839671862186b996b898b661a5a2738261a6218621762186b996b861a582735273217396718261a62186217621321086b961a521739671a6217621321061a5a2738273217376a2a621321061a59873a27321739543a62197409140321061a590a3a983a2732173a6219840321061a590a38493a27321738073a6536352847154715371973140313270a940984087a375a35273a0739143a3715371437170313270)) = box27686_24_gram713_run0 := by decide +kernel

private def box27686_24_gram713_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram713_run0.bind (run row27686Orientation.signs 32 0x529696a592a3a693a9839873a38295628261632192a0a9409740321086b996b898b692a390a3a9839671862186b996b898b661a5a2738261a6218621762186b996b861a582735273217396718261a62186217621321086b961a521739671a6217621321061a5a2738273217376a2a621321061a59873a27321739543a62197409140321061a590a3))).map Grid.toRows)
private def box27686_24_gram713_run32 : Option (Grid 12) := box27686_24_gram713_run32Rows.map Grid.ofRows
private theorem box27686_24_gram713_run32_eq : (box27686_24_gram713_run0.bind (run row27686Orientation.signs 32 0x529696a592a3a693a9839873a38295628261632192a0a9409740321086b996b898b692a390a3a9839671862186b996b898b661a5a2738261a6218621762186b996b861a582735273217396718261a62186217621321086b961a521739671a6217621321061a5a2738273217376a2a621321061a59873a27321739543a62197409140321061a590a3)) = box27686_24_gram713_run32 := by decide +kernel

private def box27686_24_gram713_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram713_run32.bind (run row27686Orientation.signs 32 0x529696a592a3a693a9839873a38295628261632192a0a9409740321086b996b898b692a390a3a9839671862186b996b898b661a5a2738261a6218621762186b996b861a582735273))).map Grid.toRows)
private def box27686_24_gram713_run64 : Option (Grid 12) := box27686_24_gram713_run64Rows.map Grid.ofRows
private theorem box27686_24_gram713_run64_eq : (box27686_24_gram713_run32.bind (run row27686Orientation.signs 32 0x529696a592a3a693a9839873a38295628261632192a0a9409740321086b996b898b692a390a3a9839671862186b996b898b661a5a2738261a6218621762186b996b861a582735273)) = box27686_24_gram713_run64 := by decide +kernel

private def box27686_24_gram713_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram713_run64.bind (run row27686Orientation.signs 4 0x529696a592a3a693))).map Grid.toRows)
private def box27686_24_gram713_run96 : Option (Grid 12) := box27686_24_gram713_run96Rows.map Grid.ofRows
private theorem box27686_24_gram713_run96_eq : (box27686_24_gram713_run64.bind (run row27686Orientation.signs 4 0x529696a592a3a693)) = box27686_24_gram713_run96 := by decide +kernel

private theorem box27686_24_gram713_run : box27686_24_gram712_left.bind (run row27686Orientation.signs 100 0x529696a592a3a693a9839873a38295628261632192a0a9409740321086b996b898b692a390a3a9839671862186b996b898b661a5a2738261a6218621762186b996b861a582735273217396718261a62186217621321086b961a521739671a6217621321061a5a2738273217376a2a621321061a59873a27321739543a62197409140321061a590a3a983a2732173a6219840321061a590a38493a27321738073a6536352847154715371973140313270a940984087a375a35273a0739143a3715371437170313270) = box27686_24_gram713_run96 :=
  run_from_eq row27686Orientation.signs 32 68 0x529696a592a3a693a9839873a38295628261632192a0a9409740321086b996b898b692a390a3a9839671862186b996b898b661a5a2738261a6218621762186b996b861a582735273217396718261a62186217621321086b961a521739671a6217621321061a5a2738273217376a2a621321061a59873a27321739543a62197409140321061a590a3a983a2732173a6219840321061a590a38493a27321738073a6536352847154715371973140313270a940984087a375a35273a0739143a3715371437170313270 box27686_24_gram713_run0_eq (run_from_eq row27686Orientation.signs 32 36 0x529696a592a3a693a9839873a38295628261632192a0a9409740321086b996b898b692a390a3a9839671862186b996b898b661a5a2738261a6218621762186b996b861a582735273217396718261a62186217621321086b961a521739671a6217621321061a5a2738273217376a2a621321061a59873a27321739543a62197409140321061a590a3 box27686_24_gram713_run32_eq (run_from_eq row27686Orientation.signs 32 4 0x529696a592a3a693a9839873a38295628261632192a0a9409740321086b996b898b692a390a3a9839671862186b996b898b661a5a2738261a6218621762186b996b861a582735273 box27686_24_gram713_run64_eq (box27686_24_gram713_run96_eq)))

def box27686_24_gram713 : Tree 12 := .close 100 0x529696a592a3a693a9839873a38295628261632192a0a9409740321086b996b898b692a390a3a9839671862186b996b898b661a5a2738261a6218621762186b996b861a582735273217396718261a62186217621321086b961a521739671a6217621321061a5a2738273217376a2a621321061a59873a27321739543a62197409140321061a590a3a983a2732173a6219840321061a590a38493a27321738073a6536352847154715371973140313270a940984087a375a35273a0739143a3715371437170313270
private theorem box27686_24_gram713_checked : box27686_24_gram713.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram712_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram713_run (by decide +kernel)

private def box27686_24_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram712_right.bind (run row27686Orientation.signs 32 0xa96595a3a693a983a673a382956276819671957182616321a94086b996b898b661a59671a6218621762196b861a5987382738173769287a19671a621862192a098409740914061a592a390a3a983a27382735273817321737653a05197314031a6213270a940984061a587a380a38493a2732173a0735073a65391436352a3715371437170313270))).map Grid.toRows)
private def box27686_24_gram714_run0 : Option (Grid 12) := box27686_24_gram714_run0Rows.map Grid.ofRows
private theorem box27686_24_gram714_run0_eq : (box27686_24_gram712_right.bind (run row27686Orientation.signs 32 0xa96595a3a693a983a673a382956276819671957182616321a94086b996b898b661a59671a6218621762196b861a5987382738173769287a19671a621862192a098409740914061a592a390a3a983a27382735273817321737653a05197314031a6213270a940984061a587a380a38493a2732173a0735073a65391436352a3715371437170313270)) = box27686_24_gram714_run0 := by decide +kernel

private def box27686_24_gram714_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram714_run0.bind (run row27686Orientation.signs 32 0xa96595a3a693a983a673a382956276819671957182616321a94086b996b898b661a59671a6218621762196b861a5987382738173769287a19671a621862192a098409740914061a5))).map Grid.toRows)
private def box27686_24_gram714_run32 : Option (Grid 12) := box27686_24_gram714_run32Rows.map Grid.ofRows
private theorem box27686_24_gram714_run32_eq : (box27686_24_gram714_run0.bind (run row27686Orientation.signs 32 0xa96595a3a693a983a673a382956276819671957182616321a94086b996b898b661a59671a6218621762196b861a5987382738173769287a19671a621862192a098409740914061a5)) = box27686_24_gram714_run32 := by decide +kernel

private def box27686_24_gram714_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram714_run32.bind (run row27686Orientation.signs 4 0xa96595a3a693a983))).map Grid.toRows)
private def box27686_24_gram714_run64 : Option (Grid 12) := box27686_24_gram714_run64Rows.map Grid.ofRows
private theorem box27686_24_gram714_run64_eq : (box27686_24_gram714_run32.bind (run row27686Orientation.signs 4 0xa96595a3a693a983)) = box27686_24_gram714_run64 := by decide +kernel

private theorem box27686_24_gram714_run : box27686_24_gram712_right.bind (run row27686Orientation.signs 68 0xa96595a3a693a983a673a382956276819671957182616321a94086b996b898b661a59671a6218621762196b861a5987382738173769287a19671a621862192a098409740914061a592a390a3a983a27382735273817321737653a05197314031a6213270a940984061a587a380a38493a2732173a0735073a65391436352a3715371437170313270) = box27686_24_gram714_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0xa96595a3a693a983a673a382956276819671957182616321a94086b996b898b661a59671a6218621762196b861a5987382738173769287a19671a621862192a098409740914061a592a390a3a983a27382735273817321737653a05197314031a6213270a940984061a587a380a38493a2732173a0735073a65391436352a3715371437170313270 box27686_24_gram714_run0_eq (run_from_eq row27686Orientation.signs 32 4 0xa96595a3a693a983a673a382956276819671957182616321a94086b996b898b661a59671a6218621762196b861a5987382738173769287a19671a621862192a098409740914061a5 box27686_24_gram714_run32_eq (box27686_24_gram714_run64_eq))

def box27686_24_gram714 : Tree 12 := .close 68 0xa96595a3a693a983a673a382956276819671957182616321a94086b996b898b661a59671a6218621762196b861a5987382738173769287a19671a621862192a098409740914061a592a390a3a983a27382735273817321737653a05197314031a6213270a940984061a587a380a38493a2732173a0735073a65391436352a3715371437170313270
private theorem box27686_24_gram714_checked : box27686_24_gram714.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram712_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram714_run (by decide +kernel)

def box27686_24_gram712 : Tree 12 := .split 20 0x8471705150319840632087a352738073605284715371a34184a787a35273507387a175a1a471a341 3 7 (13352094086523) box27686_24_gram713 box27686_24_gram714
private theorem box27686_24_gram712_checked : box27686_24_gram712.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram708_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram712_run box27686_24_gram712_left_eq box27686_24_gram712_right_eq box27686_24_gram713_checked box27686_24_gram714_checked

def box27686_24_gram708 : Tree 12 := .split 6 0x403132706371537143717031 1 10 (128860601135484) box27686_24_gram709 box27686_24_gram712
private theorem box27686_24_gram708_checked : box27686_24_gram708.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram702_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram708_run box27686_24_gram708_left_eq box27686_24_gram708_right_eq box27686_24_gram709_checked box27686_24_gram712_checked

def box27686_24_gram702 : Tree 12 := .split 0 0x0 1 7 (-83406183512807) box27686_24_gram703 box27686_24_gram708
theorem box27686_24_gram702_checked : box27686_24_gram702.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram682_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram702_run box27686_24_gram702_left_eq box27686_24_gram702_right_eq box27686_24_gram703_checked box27686_24_gram708_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
