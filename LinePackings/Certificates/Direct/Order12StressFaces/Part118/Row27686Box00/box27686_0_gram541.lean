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
private theorem box27686_0_gram541_run : box27686_0_gram540_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram540_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram540_left

private def box27686_0_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram540_left 0 0 1 7 (-84995899205687) false).map Grid.toRows)
private def box27686_0_gram541_left : Option (Grid 12) := box27686_0_gram541_leftRows.map Grid.ofRows
private theorem box27686_0_gram541_left_eq : splitChild? row27686Orientation.signs box27686_0_gram540_left 0 0 1 7 (-84995899205687) false = box27686_0_gram541_left := by decide +kernel

private def box27686_0_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram540_left 0 0 1 7 (-84995899205687) true).map Grid.toRows)
private def box27686_0_gram541_right : Option (Grid 12) := box27686_0_gram541_rightRows.map Grid.ofRows
private theorem box27686_0_gram541_right_eq : splitChild? row27686Orientation.signs box27686_0_gram540_left 0 0 1 7 (-84995899205687) true = box27686_0_gram541_right := by decide +kernel

private def box27686_0_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram541_left.bind (run row27686Orientation.signs 13 0x98a3a940a051a341a97495745073a47154714371974170319230))).map Grid.toRows)
private def box27686_0_gram542_run0 : Option (Grid 12) := box27686_0_gram542_run0Rows.map Grid.ofRows
private theorem box27686_0_gram542_run0_eq : (box27686_0_gram541_left.bind (run row27686Orientation.signs 13 0x98a3a940a051a341a97495745073a47154714371974170319230)) = box27686_0_gram542_run0 := by decide +kernel

private theorem box27686_0_gram542_run : box27686_0_gram541_left.bind (run row27686Orientation.signs 13 0x98a3a940a051a341a97495745073a47154714371974170319230) = box27686_0_gram542_run0 :=
  box27686_0_gram542_run0_eq

private def box27686_0_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram542_run0 0 0 3 7 (21621661145016) false).map Grid.toRows)
private def box27686_0_gram542_left : Option (Grid 12) := box27686_0_gram542_leftRows.map Grid.ofRows
private theorem box27686_0_gram542_left_eq : splitChild? row27686Orientation.signs box27686_0_gram542_run0 0 0 3 7 (21621661145016) false = box27686_0_gram542_left := by decide +kernel

private def box27686_0_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram542_run0 0 0 3 7 (21621661145016) true).map Grid.toRows)
private def box27686_0_gram542_right : Option (Grid 12) := box27686_0_gram542_rightRows.map Grid.ofRows
private theorem box27686_0_gram542_right_eq : splitChild? row27686Orientation.signs box27686_0_gram542_run0 0 0 3 7 (21621661145016) true = box27686_0_gram542_right := by decide +kernel

private def box27686_0_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram542_left.bind (run row27686Orientation.signs 6 0x87a384934031327043717031))).map Grid.toRows)
private def box27686_0_gram543_run0 : Option (Grid 12) := box27686_0_gram543_run0Rows.map Grid.ofRows
private theorem box27686_0_gram543_run0_eq : (box27686_0_gram542_left.bind (run row27686Orientation.signs 6 0x87a384934031327043717031)) = box27686_0_gram543_run0 := by decide +kernel

private theorem box27686_0_gram543_run : box27686_0_gram542_left.bind (run row27686Orientation.signs 6 0x87a384934031327043717031) = box27686_0_gram543_run0 :=
  box27686_0_gram543_run0_eq

private def box27686_0_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram543_run0 0 0 1 10 (168279590526091) false).map Grid.toRows)
private def box27686_0_gram543_left : Option (Grid 12) := box27686_0_gram543_leftRows.map Grid.ofRows
private theorem box27686_0_gram543_left_eq : splitChild? row27686Orientation.signs box27686_0_gram543_run0 0 0 1 10 (168279590526091) false = box27686_0_gram543_left := by decide +kernel

private def box27686_0_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram543_run0 0 0 1 10 (168279590526091) true).map Grid.toRows)
private def box27686_0_gram543_right : Option (Grid 12) := box27686_0_gram543_rightRows.map Grid.ofRows
private theorem box27686_0_gram543_right_eq : splitChild? row27686Orientation.signs box27686_0_gram543_run0 0 0 1 10 (168279590526091) true = box27686_0_gram543_right := by decide +kernel

private def box27686_0_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram543_left.bind (run row27686Orientation.signs 25 0x5273605232a0a273527332a0a27332a0984097a387a3849384715371a051a341984084a7a2738073507387a175a1a471a341))).map Grid.toRows)
private def box27686_0_gram544_run0 : Option (Grid 12) := box27686_0_gram544_run0Rows.map Grid.ofRows
private theorem box27686_0_gram544_run0_eq : (box27686_0_gram543_left.bind (run row27686Orientation.signs 25 0x5273605232a0a273527332a0a27332a0984097a387a3849384715371a051a341984084a7a2738073507387a175a1a471a341)) = box27686_0_gram544_run0 := by decide +kernel

private theorem box27686_0_gram544_run : box27686_0_gram543_left.bind (run row27686Orientation.signs 25 0x5273605232a0a273527332a0a27332a0984097a387a3849384715371a051a341984084a7a2738073507387a175a1a471a341) = box27686_0_gram544_run0 :=
  box27686_0_gram544_run0_eq

private def box27686_0_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram544_run0 0 0 1 7 (-96893569394316) false).map Grid.toRows)
private def box27686_0_gram544_left : Option (Grid 12) := box27686_0_gram544_leftRows.map Grid.ofRows
private theorem box27686_0_gram544_left_eq : splitChild? row27686Orientation.signs box27686_0_gram544_run0 0 0 1 7 (-96893569394316) false = box27686_0_gram544_left := by decide +kernel

private def box27686_0_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram544_run0 0 0 1 7 (-96893569394316) true).map Grid.toRows)
private def box27686_0_gram544_right : Option (Grid 12) := box27686_0_gram544_rightRows.map Grid.ofRows
private theorem box27686_0_gram544_right_eq : splitChild? row27686Orientation.signs box27686_0_gram544_run0 0 0 1 7 (-96893569394316) true = box27686_0_gram544_right := by decide +kernel

private def box27686_0_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram544_left.bind (run row27686Orientation.signs 32 0xb1a8ba98b19898b696a59873957391739671a6218621a9409740914061a587a3a983a273827376a25371a0518741a34150314031a62161a58493b1932173a6539143635275a1a47184715371437170316320))).map Grid.toRows)
private def box27686_0_gram545_run0 : Option (Grid 12) := box27686_0_gram545_run0Rows.map Grid.ofRows
private theorem box27686_0_gram545_run0_eq : (box27686_0_gram544_left.bind (run row27686Orientation.signs 32 0xb1a8ba98b19898b696a59873957391739671a6218621a9409740914061a587a3a983a273827376a25371a0518741a34150314031a62161a58493b1932173a6539143635275a1a47184715371437170316320)) = box27686_0_gram545_run0 := by decide +kernel

private def box27686_0_gram545_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram545_run0.bind (run row27686Orientation.signs 9 0xb1a8ba98b19898b696a59873957391739671))).map Grid.toRows)
private def box27686_0_gram545_run32 : Option (Grid 12) := box27686_0_gram545_run32Rows.map Grid.ofRows
private theorem box27686_0_gram545_run32_eq : (box27686_0_gram545_run0.bind (run row27686Orientation.signs 9 0xb1a8ba98b19898b696a59873957391739671)) = box27686_0_gram545_run32 := by decide +kernel

private theorem box27686_0_gram545_run : box27686_0_gram544_left.bind (run row27686Orientation.signs 41 0xb1a8ba98b19898b696a59873957391739671a6218621a9409740914061a587a3a983a273827376a25371a0518741a34150314031a62161a58493b1932173a6539143635275a1a47184715371437170316320) = box27686_0_gram545_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xb1a8ba98b19898b696a59873957391739671a6218621a9409740914061a587a3a983a273827376a25371a0518741a34150314031a62161a58493b1932173a6539143635275a1a47184715371437170316320 box27686_0_gram545_run0_eq (box27686_0_gram545_run32_eq)

def box27686_0_gram545 : Tree 12 := .close 41 0xb1a8ba98b19898b696a59873957391739671a6218621a9409740914061a587a3a983a273827376a25371a0518741a34150314031a62161a58493b1932173a6539143635275a1a47184715371437170316320
private theorem box27686_0_gram545_checked : box27686_0_gram545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram544_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram545_run (by decide +kernel)

private def box27686_0_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram544_right.bind (run row27686Orientation.signs 32 0x7693967363729762769196717621914096b861a592a397839873217376a2a621862132a0974061a587a390a3a983a27382738741a341a0414031a6213270a94061a5a67587a38493a2732173914375a1a4718471a371637143717031))).map Grid.toRows)
private def box27686_0_gram546_run0 : Option (Grid 12) := box27686_0_gram546_run0Rows.map Grid.ofRows
private theorem box27686_0_gram546_run0_eq : (box27686_0_gram544_right.bind (run row27686Orientation.signs 32 0x7693967363729762769196717621914096b861a592a397839873217376a2a621862132a0974061a587a390a3a983a27382738741a341a0414031a6213270a94061a5a67587a38493a2732173914375a1a4718471a371637143717031)) = box27686_0_gram546_run0 := by decide +kernel

private def box27686_0_gram546_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram546_run0.bind (run row27686Orientation.signs 14 0x7693967363729762769196717621914096b861a592a3978398732173))).map Grid.toRows)
private def box27686_0_gram546_run32 : Option (Grid 12) := box27686_0_gram546_run32Rows.map Grid.ofRows
private theorem box27686_0_gram546_run32_eq : (box27686_0_gram546_run0.bind (run row27686Orientation.signs 14 0x7693967363729762769196717621914096b861a592a3978398732173)) = box27686_0_gram546_run32 := by decide +kernel

private theorem box27686_0_gram546_run : box27686_0_gram544_right.bind (run row27686Orientation.signs 46 0x7693967363729762769196717621914096b861a592a397839873217376a2a621862132a0974061a587a390a3a983a27382738741a341a0414031a6213270a94061a5a67587a38493a2732173914375a1a4718471a371637143717031) = box27686_0_gram546_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x7693967363729762769196717621914096b861a592a397839873217376a2a621862132a0974061a587a390a3a983a27382738741a341a0414031a6213270a94061a5a67587a38493a2732173914375a1a4718471a371637143717031 box27686_0_gram546_run0_eq (box27686_0_gram546_run32_eq)

def box27686_0_gram546 : Tree 12 := .close 46 0x7693967363729762769196717621914096b861a592a397839873217376a2a621862132a0974061a587a390a3a983a27382738741a341a0414031a6213270a94061a5a67587a38493a2732173914375a1a4718471a371637143717031
private theorem box27686_0_gram546_checked : box27686_0_gram546.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram544_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram546_run (by decide +kernel)

def box27686_0_gram544 : Tree 12 := .split 25 0x5273605232a0a273527332a0a27332a0984097a387a3849384715371a051a341984084a7a2738073507387a175a1a471a341 1 7 (-96893569394316) box27686_0_gram545 box27686_0_gram546
private theorem box27686_0_gram544_checked : box27686_0_gram544.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram543_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram544_run box27686_0_gram544_left_eq box27686_0_gram544_right_eq box27686_0_gram545_checked box27686_0_gram546_checked

private def box27686_0_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram543_right.bind (run row27686Orientation.signs 32 0x967376926372976276919261974196a092a032a0a6909160a9409610631060a996b861a590a3a98397839873a273217391436052a651a051a3415031a621862196a032a0a940974086b961a590a39873a273827352732173605282a15371a651a05150314031a62196a032a0a940974043a761a5a67587a375a390a3a983a27352732173a653635260525371a051a3415031403132a0a94043a775a390a3a983a273527363725371a341a031403132a0a940984043a797a375a38493a27384715371a341a03132a0a940984084a743a787a375a380a3a273a471a051a341a031))).map Grid.toRows)
private def box27686_0_gram547_run0 : Option (Grid 12) := box27686_0_gram547_run0Rows.map Grid.ofRows
private theorem box27686_0_gram547_run0_eq : (box27686_0_gram543_right.bind (run row27686Orientation.signs 32 0x967376926372976276919261974196a092a032a0a6909160a9409610631060a996b861a590a3a98397839873a273217391436052a651a051a3415031a621862196a032a0a940974086b961a590a39873a273827352732173605282a15371a651a05150314031a62196a032a0a940974043a761a5a67587a375a390a3a983a27352732173a653635260525371a051a3415031403132a0a94043a775a390a3a983a273527363725371a341a031403132a0a940984043a797a375a38493a27384715371a341a03132a0a940984084a743a787a375a380a3a273a471a051a341a031)) = box27686_0_gram547_run0 := by decide +kernel

private def box27686_0_gram547_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram547_run0.bind (run row27686Orientation.signs 32 0x967376926372976276919261974196a092a032a0a6909160a9409610631060a996b861a590a3a98397839873a273217391436052a651a051a3415031a621862196a032a0a940974086b961a590a39873a273827352732173605282a15371a651a05150314031a62196a032a0a940974043a761a5a67587a375a390a3a983a27352732173a653635260525371a051a3415031403132a0a94043a775a390a3a983))).map Grid.toRows)
private def box27686_0_gram547_run32 : Option (Grid 12) := box27686_0_gram547_run32Rows.map Grid.ofRows
private theorem box27686_0_gram547_run32_eq : (box27686_0_gram547_run0.bind (run row27686Orientation.signs 32 0x967376926372976276919261974196a092a032a0a6909160a9409610631060a996b861a590a3a98397839873a273217391436052a651a051a3415031a621862196a032a0a940974086b961a590a39873a273827352732173605282a15371a651a05150314031a62196a032a0a940974043a761a5a67587a375a390a3a983a27352732173a653635260525371a051a3415031403132a0a94043a775a390a3a983)) = box27686_0_gram547_run32 := by decide +kernel

private def box27686_0_gram547_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram547_run32.bind (run row27686Orientation.signs 32 0x967376926372976276919261974196a092a032a0a6909160a9409610631060a996b861a590a3a98397839873a273217391436052a651a051a3415031a621862196a032a0a940974086b961a590a39873a273827352732173605282a15371a651))).map Grid.toRows)
private def box27686_0_gram547_run64 : Option (Grid 12) := box27686_0_gram547_run64Rows.map Grid.ofRows
private theorem box27686_0_gram547_run64_eq : (box27686_0_gram547_run32.bind (run row27686Orientation.signs 32 0x967376926372976276919261974196a092a032a0a6909160a9409610631060a996b861a590a3a98397839873a273217391436052a651a051a3415031a621862196a032a0a940974086b961a590a39873a273827352732173605282a15371a651)) = box27686_0_gram547_run64 := by decide +kernel

private def box27686_0_gram547_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram547_run64.bind (run row27686Orientation.signs 16 0x967376926372976276919261974196a092a032a0a6909160a9409610631060a9))).map Grid.toRows)
private def box27686_0_gram547_run96 : Option (Grid 12) := box27686_0_gram547_run96Rows.map Grid.ofRows
private theorem box27686_0_gram547_run96_eq : (box27686_0_gram547_run64.bind (run row27686Orientation.signs 16 0x967376926372976276919261974196a092a032a0a6909160a9409610631060a9)) = box27686_0_gram547_run96 := by decide +kernel

private theorem box27686_0_gram547_run : box27686_0_gram543_right.bind (run row27686Orientation.signs 112 0x967376926372976276919261974196a092a032a0a6909160a9409610631060a996b861a590a3a98397839873a273217391436052a651a051a3415031a621862196a032a0a940974086b961a590a39873a273827352732173605282a15371a651a05150314031a62196a032a0a940974043a761a5a67587a375a390a3a983a27352732173a653635260525371a051a3415031403132a0a94043a775a390a3a983a273527363725371a341a031403132a0a940984043a797a375a38493a27384715371a341a03132a0a940984084a743a787a375a380a3a273a471a051a341a031) = box27686_0_gram547_run96 :=
  run_from_eq row27686Orientation.signs 32 80 0x967376926372976276919261974196a092a032a0a6909160a9409610631060a996b861a590a3a98397839873a273217391436052a651a051a3415031a621862196a032a0a940974086b961a590a39873a273827352732173605282a15371a651a05150314031a62196a032a0a940974043a761a5a67587a375a390a3a983a27352732173a653635260525371a051a3415031403132a0a94043a775a390a3a983a273527363725371a341a031403132a0a940984043a797a375a38493a27384715371a341a03132a0a940984084a743a787a375a380a3a273a471a051a341a031 box27686_0_gram547_run0_eq (run_from_eq row27686Orientation.signs 32 48 0x967376926372976276919261974196a092a032a0a6909160a9409610631060a996b861a590a3a98397839873a273217391436052a651a051a3415031a621862196a032a0a940974086b961a590a39873a273827352732173605282a15371a651a05150314031a62196a032a0a940974043a761a5a67587a375a390a3a983a27352732173a653635260525371a051a3415031403132a0a94043a775a390a3a983 box27686_0_gram547_run32_eq (run_from_eq row27686Orientation.signs 32 16 0x967376926372976276919261974196a092a032a0a6909160a9409610631060a996b861a590a3a98397839873a273217391436052a651a051a3415031a621862196a032a0a940974086b961a590a39873a273827352732173605282a15371a651 box27686_0_gram547_run64_eq (box27686_0_gram547_run96_eq)))

def box27686_0_gram547 : Tree 12 := .close 112 0x967376926372976276919261974196a092a032a0a6909160a9409610631060a996b861a590a3a98397839873a273217391436052a651a051a3415031a621862196a032a0a940974086b961a590a39873a273827352732173605282a15371a651a05150314031a62196a032a0a940974043a761a5a67587a375a390a3a983a27352732173a653635260525371a051a3415031403132a0a94043a775a390a3a983a273527363725371a341a031403132a0a940984043a797a375a38493a27384715371a341a03132a0a940984084a743a787a375a380a3a273a471a051a341a031
private theorem box27686_0_gram547_checked : box27686_0_gram547.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram543_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram547_run (by decide +kernel)

def box27686_0_gram543 : Tree 12 := .split 6 0x87a384934031327043717031 1 10 (168279590526091) box27686_0_gram544 box27686_0_gram547
private theorem box27686_0_gram543_checked : box27686_0_gram543.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram542_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram543_run box27686_0_gram543_left_eq box27686_0_gram543_right_eq box27686_0_gram544_checked box27686_0_gram547_checked

private def box27686_0_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram542_right.bind (run row27686Orientation.signs 11 0x97a3a94087a3a273a34140313270a073637143717031))).map Grid.toRows)
private def box27686_0_gram548_run0 : Option (Grid 12) := box27686_0_gram548_run0Rows.map Grid.ofRows
private theorem box27686_0_gram548_run0_eq : (box27686_0_gram542_right.bind (run row27686Orientation.signs 11 0x97a3a94087a3a273a34140313270a073637143717031)) = box27686_0_gram548_run0 := by decide +kernel

private theorem box27686_0_gram548_run : box27686_0_gram542_right.bind (run row27686Orientation.signs 11 0x97a3a94087a3a273a34140313270a073637143717031) = box27686_0_gram548_run0 :=
  box27686_0_gram548_run0_eq

private def box27686_0_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram548_run0 0 0 1 10 (168279590526091) false).map Grid.toRows)
private def box27686_0_gram548_left : Option (Grid 12) := box27686_0_gram548_leftRows.map Grid.ofRows
private theorem box27686_0_gram548_left_eq : splitChild? row27686Orientation.signs box27686_0_gram548_run0 0 0 1 10 (168279590526091) false = box27686_0_gram548_left := by decide +kernel

private def box27686_0_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram548_run0 0 0 1 10 (168279590526091) true).map Grid.toRows)
private def box27686_0_gram548_right : Option (Grid 12) := box27686_0_gram548_rightRows.map Grid.ofRows
private theorem box27686_0_gram548_right_eq : splitChild? row27686Orientation.signs box27686_0_gram548_run0 0 0 1 10 (168279590526091) true = box27686_0_gram548_right := by decide +kernel

private def box27686_0_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram548_left.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b696a5a693a9839873957395629671a65186217621632192a0a9409740914096b861a5978398738273914376a28261a651a0514031a621862143a761a587a375a3827352732173a3415031a62132a0974061a575a392a38793a2732173a6536352403192a032a09840974043a78493a27352738073637284715371a34132a0984084a787a375a38493a983a2738073a471a051a34132a0))).map Grid.toRows)
private def box27686_0_gram549_run0 : Option (Grid 12) := box27686_0_gram549_run0Rows.map Grid.ofRows
private theorem box27686_0_gram549_run0_eq : (box27686_0_gram548_left.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b696a5a693a9839873957395629671a65186217621632192a0a9409740914096b861a5978398738273914376a28261a651a0514031a621862143a761a587a375a3827352732173a3415031a62132a0974061a575a392a38793a2732173a6536352403192a032a09840974043a78493a27352738073637284715371a34132a0984084a787a375a38493a983a2738073a471a051a34132a0)) = box27686_0_gram549_run0 := by decide +kernel

private def box27686_0_gram549_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram549_run0.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b696a5a693a9839873957395629671a65186217621632192a0a9409740914096b861a5978398738273914376a28261a651a0514031a621862143a761a587a375a3827352732173a3415031a62132a0974061a575a392a3))).map Grid.toRows)
private def box27686_0_gram549_run32 : Option (Grid 12) := box27686_0_gram549_run32Rows.map Grid.ofRows
private theorem box27686_0_gram549_run32_eq : (box27686_0_gram549_run0.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b696a5a693a9839873957395629671a65186217621632192a0a9409740914096b861a5978398738273914376a28261a651a0514031a621862143a761a587a375a3827352732173a3415031a62132a0974061a575a392a3)) = box27686_0_gram549_run32 := by decide +kernel

private def box27686_0_gram549_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram549_run32.bind (run row27686Orientation.signs 16 0x63a996b863b8b39898b696a5a693a9839873957395629671a651862176216321))).map Grid.toRows)
private def box27686_0_gram549_run64 : Option (Grid 12) := box27686_0_gram549_run64Rows.map Grid.ofRows
private theorem box27686_0_gram549_run64_eq : (box27686_0_gram549_run32.bind (run row27686Orientation.signs 16 0x63a996b863b8b39898b696a5a693a9839873957395629671a651862176216321)) = box27686_0_gram549_run64 := by decide +kernel

private theorem box27686_0_gram549_run : box27686_0_gram548_left.bind (run row27686Orientation.signs 80 0x63a996b863b8b39898b696a5a693a9839873957395629671a65186217621632192a0a9409740914096b861a5978398738273914376a28261a651a0514031a621862143a761a587a375a3827352732173a3415031a62132a0974061a575a392a38793a2732173a6536352403192a032a09840974043a78493a27352738073637284715371a34132a0984084a787a375a38493a983a2738073a471a051a34132a0) = box27686_0_gram549_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0x63a996b863b8b39898b696a5a693a9839873957395629671a65186217621632192a0a9409740914096b861a5978398738273914376a28261a651a0514031a621862143a761a587a375a3827352732173a3415031a62132a0974061a575a392a38793a2732173a6536352403192a032a09840974043a78493a27352738073637284715371a34132a0984084a787a375a38493a983a2738073a471a051a34132a0 box27686_0_gram549_run0_eq (run_from_eq row27686Orientation.signs 32 16 0x63a996b863b8b39898b696a5a693a9839873957395629671a65186217621632192a0a9409740914096b861a5978398738273914376a28261a651a0514031a621862143a761a587a375a3827352732173a3415031a62132a0974061a575a392a3 box27686_0_gram549_run32_eq (box27686_0_gram549_run64_eq))

def box27686_0_gram549 : Tree 12 := .close 80 0x63a996b863b8b39898b696a5a693a9839873957395629671a65186217621632192a0a9409740914096b861a5978398738273914376a28261a651a0514031a621862143a761a587a375a3827352732173a3415031a62132a0974061a575a392a38793a2732173a6536352403192a032a09840974043a78493a27352738073637284715371a34132a0984084a787a375a38493a983a2738073a471a051a34132a0
private theorem box27686_0_gram549_checked : box27686_0_gram549.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram548_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram549_run (by decide +kernel)

private def box27686_0_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram548_right.bind (run row27686Orientation.signs 32 0xa165a6939683a953a382956282618621632186b996b861a59873957382735273a621862196a092a032a0a940974061a5a67587a375a392a390a3a27382732173a653635260525371a051a3415031403132a0a940984043a787a375a390a38493a983a2735273a0738073637284715371a341403132a084a743a787a375a3a27382a1a471a051a34132a0))).map Grid.toRows)
private def box27686_0_gram550_run0 : Option (Grid 12) := box27686_0_gram550_run0Rows.map Grid.ofRows
private theorem box27686_0_gram550_run0_eq : (box27686_0_gram548_right.bind (run row27686Orientation.signs 32 0xa165a6939683a953a382956282618621632186b996b861a59873957382735273a621862196a092a032a0a940974061a5a67587a375a392a390a3a27382732173a653635260525371a051a3415031403132a0a940984043a787a375a390a38493a983a2735273a0738073637284715371a341403132a084a743a787a375a3a27382a1a471a051a34132a0)) = box27686_0_gram550_run0 := by decide +kernel

private def box27686_0_gram550_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram550_run0.bind (run row27686Orientation.signs 32 0xa165a6939683a953a382956282618621632186b996b861a59873957382735273a621862196a092a032a0a940974061a5a67587a375a392a390a3a27382732173a653635260525371a051))).map Grid.toRows)
private def box27686_0_gram550_run32 : Option (Grid 12) := box27686_0_gram550_run32Rows.map Grid.ofRows
private theorem box27686_0_gram550_run32_eq : (box27686_0_gram550_run0.bind (run row27686Orientation.signs 32 0xa165a6939683a953a382956282618621632186b996b861a59873957382735273a621862196a092a032a0a940974061a5a67587a375a392a390a3a27382732173a653635260525371a051)) = box27686_0_gram550_run32 := by decide +kernel

private def box27686_0_gram550_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram550_run32.bind (run row27686Orientation.signs 5 0xa165a6939683a953a382))).map Grid.toRows)
private def box27686_0_gram550_run64 : Option (Grid 12) := box27686_0_gram550_run64Rows.map Grid.ofRows
private theorem box27686_0_gram550_run64_eq : (box27686_0_gram550_run32.bind (run row27686Orientation.signs 5 0xa165a6939683a953a382)) = box27686_0_gram550_run64 := by decide +kernel

private theorem box27686_0_gram550_run : box27686_0_gram548_right.bind (run row27686Orientation.signs 69 0xa165a6939683a953a382956282618621632186b996b861a59873957382735273a621862196a092a032a0a940974061a5a67587a375a392a390a3a27382732173a653635260525371a051a3415031403132a0a940984043a787a375a390a38493a983a2735273a0738073637284715371a341403132a084a743a787a375a3a27382a1a471a051a34132a0) = box27686_0_gram550_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0xa165a6939683a953a382956282618621632186b996b861a59873957382735273a621862196a092a032a0a940974061a5a67587a375a392a390a3a27382732173a653635260525371a051a3415031403132a0a940984043a787a375a390a38493a983a2735273a0738073637284715371a341403132a084a743a787a375a3a27382a1a471a051a34132a0 box27686_0_gram550_run0_eq (run_from_eq row27686Orientation.signs 32 5 0xa165a6939683a953a382956282618621632186b996b861a59873957382735273a621862196a092a032a0a940974061a5a67587a375a392a390a3a27382732173a653635260525371a051 box27686_0_gram550_run32_eq (box27686_0_gram550_run64_eq))

def box27686_0_gram550 : Tree 12 := .close 69 0xa165a6939683a953a382956282618621632186b996b861a59873957382735273a621862196a092a032a0a940974061a5a67587a375a392a390a3a27382732173a653635260525371a051a3415031403132a0a940984043a787a375a390a38493a983a2735273a0738073637284715371a341403132a084a743a787a375a3a27382a1a471a051a34132a0
private theorem box27686_0_gram550_checked : box27686_0_gram550.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram548_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram550_run (by decide +kernel)

def box27686_0_gram548 : Tree 12 := .split 11 0x97a3a94087a3a273a34140313270a073637143717031 1 10 (168279590526091) box27686_0_gram549 box27686_0_gram550
private theorem box27686_0_gram548_checked : box27686_0_gram548.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram542_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram548_run box27686_0_gram548_left_eq box27686_0_gram548_right_eq box27686_0_gram549_checked box27686_0_gram550_checked

def box27686_0_gram542 : Tree 12 := .split 13 0x98a3a940a051a341a97495745073a47154714371974170319230 3 7 (21621661145016) box27686_0_gram543 box27686_0_gram548
private theorem box27686_0_gram542_checked : box27686_0_gram542.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram541_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram542_run box27686_0_gram542_left_eq box27686_0_gram542_right_eq box27686_0_gram543_checked box27686_0_gram548_checked

private def box27686_0_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram541_right.bind (run row27686Orientation.signs 14 0x923075a3a2739541a341a931a0313270a07287a1a471a37143717031))).map Grid.toRows)
private def box27686_0_gram551_run0 : Option (Grid 12) := box27686_0_gram551_run0Rows.map Grid.ofRows
private theorem box27686_0_gram551_run0_eq : (box27686_0_gram541_right.bind (run row27686Orientation.signs 14 0x923075a3a2739541a341a931a0313270a07287a1a471a37143717031)) = box27686_0_gram551_run0 := by decide +kernel

private theorem box27686_0_gram551_run : box27686_0_gram541_right.bind (run row27686Orientation.signs 14 0x923075a3a2739541a341a931a0313270a07287a1a471a37143717031) = box27686_0_gram551_run0 :=
  box27686_0_gram551_run0_eq

private def box27686_0_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram551_run0 0 0 3 7 (21621661145016) false).map Grid.toRows)
private def box27686_0_gram551_left : Option (Grid 12) := box27686_0_gram551_leftRows.map Grid.ofRows
private theorem box27686_0_gram551_left_eq : splitChild? row27686Orientation.signs box27686_0_gram551_run0 0 0 3 7 (21621661145016) false = box27686_0_gram551_left := by decide +kernel

private def box27686_0_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram551_run0 0 0 3 7 (21621661145016) true).map Grid.toRows)
private def box27686_0_gram551_right : Option (Grid 12) := box27686_0_gram551_rightRows.map Grid.ofRows
private theorem box27686_0_gram551_right_eq : splitChild? row27686Orientation.signs box27686_0_gram551_run0 0 0 3 7 (21621661145016) true = box27686_0_gram551_right := by decide +kernel

private def box27686_0_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram551_left.bind (run row27686Orientation.signs 32 0x61a5a273217376a2a651a621321061a5a6212130321061a52173a621321061a5a62161a5a62121303210a2732173321061a585732173a341403191402130321043a7a67587a375a32173a34140312130321043a7217321306320321021735371437132a02130))).map Grid.toRows)
private def box27686_0_gram552_run0 : Option (Grid 12) := box27686_0_gram552_run0Rows.map Grid.ofRows
private theorem box27686_0_gram552_run0_eq : (box27686_0_gram551_left.bind (run row27686Orientation.signs 32 0x61a5a273217376a2a651a621321061a5a6212130321061a52173a621321061a5a62161a5a62121303210a2732173321061a585732173a341403191402130321043a7a67587a375a32173a34140312130321043a7217321306320321021735371437132a02130)) = box27686_0_gram552_run0 := by decide +kernel

private def box27686_0_gram552_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram552_run0.bind (run row27686Orientation.signs 19 0x61a5a273217376a2a651a621321061a5a6212130321061a52173a621321061a5a62161a5a621))).map Grid.toRows)
private def box27686_0_gram552_run32 : Option (Grid 12) := box27686_0_gram552_run32Rows.map Grid.ofRows
private theorem box27686_0_gram552_run32_eq : (box27686_0_gram552_run0.bind (run row27686Orientation.signs 19 0x61a5a273217376a2a651a621321061a5a6212130321061a52173a621321061a5a62161a5a621)) = box27686_0_gram552_run32 := by decide +kernel

private theorem box27686_0_gram552_run : box27686_0_gram551_left.bind (run row27686Orientation.signs 51 0x61a5a273217376a2a651a621321061a5a6212130321061a52173a621321061a5a62161a5a62121303210a2732173321061a585732173a341403191402130321043a7a67587a375a32173a34140312130321043a7217321306320321021735371437132a02130) = box27686_0_gram552_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x61a5a273217376a2a651a621321061a5a6212130321061a52173a621321061a5a62161a5a62121303210a2732173321061a585732173a341403191402130321043a7a67587a375a32173a34140312130321043a7217321306320321021735371437132a02130 box27686_0_gram552_run0_eq (box27686_0_gram552_run32_eq)

private def box27686_0_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram552_run32 0 0 1 7 (-73098229017058) false).map Grid.toRows)
private def box27686_0_gram552_left : Option (Grid 12) := box27686_0_gram552_leftRows.map Grid.ofRows
private theorem box27686_0_gram552_left_eq : splitChild? row27686Orientation.signs box27686_0_gram552_run32 0 0 1 7 (-73098229017058) false = box27686_0_gram552_left := by decide +kernel

private def box27686_0_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram552_run32 0 0 1 7 (-73098229017058) true).map Grid.toRows)
private def box27686_0_gram552_right : Option (Grid 12) := box27686_0_gram552_rightRows.map Grid.ofRows
private theorem box27686_0_gram552_right_eq : splitChild? row27686Orientation.signs box27686_0_gram552_run32 0 0 1 7 (-73098229017058) true = box27686_0_gram552_right := by decide +kernel

private def box27686_0_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram552_left.bind (run row27686Orientation.signs 32 0x9265957492a352a3a27352739753a38295629671547153718261762192a0a94097409140321086b996b898b661a575a392a390a3a273827352732173914396715371a651a0519741a34150314031a62186217621a9409840321084a743a761a587a375a38493a27382732173a0738073507398539543914382a1a4715471a37153714371a6517031a62121303210))).map Grid.toRows)
private def box27686_0_gram553_run0 : Option (Grid 12) := box27686_0_gram553_run0Rows.map Grid.ofRows
private theorem box27686_0_gram553_run0_eq : (box27686_0_gram552_left.bind (run row27686Orientation.signs 32 0x9265957492a352a3a27352739753a38295629671547153718261762192a0a94097409140321086b996b898b661a575a392a390a3a273827352732173914396715371a651a0519741a34150314031a62186217621a9409840321084a743a761a587a375a38493a27382732173a0738073507398539543914382a1a4715471a37153714371a6517031a62121303210)) = box27686_0_gram553_run0 := by decide +kernel

private def box27686_0_gram553_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram553_run0.bind (run row27686Orientation.signs 32 0x9265957492a352a3a27352739753a38295629671547153718261762192a0a94097409140321086b996b898b661a575a392a390a3a273827352732173914396715371a651a0519741a34150314031))).map Grid.toRows)
private def box27686_0_gram553_run32 : Option (Grid 12) := box27686_0_gram553_run32Rows.map Grid.ofRows
private theorem box27686_0_gram553_run32_eq : (box27686_0_gram553_run0.bind (run row27686Orientation.signs 32 0x9265957492a352a3a27352739753a38295629671547153718261762192a0a94097409140321086b996b898b661a575a392a390a3a273827352732173914396715371a651a0519741a34150314031)) = box27686_0_gram553_run32 := by decide +kernel

private def box27686_0_gram553_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram553_run32.bind (run row27686Orientation.signs 7 0x9265957492a352a3a27352739753))).map Grid.toRows)
private def box27686_0_gram553_run64 : Option (Grid 12) := box27686_0_gram553_run64Rows.map Grid.ofRows
private theorem box27686_0_gram553_run64_eq : (box27686_0_gram553_run32.bind (run row27686Orientation.signs 7 0x9265957492a352a3a27352739753)) = box27686_0_gram553_run64 := by decide +kernel

private theorem box27686_0_gram553_run : box27686_0_gram552_left.bind (run row27686Orientation.signs 71 0x9265957492a352a3a27352739753a38295629671547153718261762192a0a94097409140321086b996b898b661a575a392a390a3a273827352732173914396715371a651a0519741a34150314031a62186217621a9409840321084a743a761a587a375a38493a27382732173a0738073507398539543914382a1a4715471a37153714371a6517031a62121303210) = box27686_0_gram553_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x9265957492a352a3a27352739753a38295629671547153718261762192a0a94097409140321086b996b898b661a575a392a390a3a273827352732173914396715371a651a0519741a34150314031a62186217621a9409840321084a743a761a587a375a38493a27382732173a0738073507398539543914382a1a4715471a37153714371a6517031a62121303210 box27686_0_gram553_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x9265957492a352a3a27352739753a38295629671547153718261762192a0a94097409140321086b996b898b661a575a392a390a3a273827352732173914396715371a651a0519741a34150314031 box27686_0_gram553_run32_eq (box27686_0_gram553_run64_eq))

def box27686_0_gram553 : Tree 12 := .close 71 0x9265957492a352a3a27352739753a38295629671547153718261762192a0a94097409140321086b996b898b661a575a392a390a3a273827352732173914396715371a651a0519741a34150314031a62186217621a9409840321084a743a761a587a375a38493a27382732173a0738073507398539543914382a1a4715471a37153714371a6517031a62121303210
private theorem box27686_0_gram553_checked : box27686_0_gram553.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram552_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram553_run (by decide +kernel)

private def box27686_0_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram552_right.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b686a56375a69385739671a65197317621a94098402130321084a76375617587a375a32173a0738073914387a1a471a37163715371437170317621))).map Grid.toRows)
private def box27686_0_gram554_run0 : Option (Grid 12) := box27686_0_gram554_run0Rows.map Grid.ofRows
private theorem box27686_0_gram554_run0_eq : (box27686_0_gram552_right.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b686a56375a69385739671a65197317621a94098402130321084a76375617587a375a32173a0738073914387a1a471a37163715371437170317621)) = box27686_0_gram554_run0 := by decide +kernel

private def box27686_0_gram554_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram554_run0.bind (run row27686Orientation.signs 2 0x63a996b8))).map Grid.toRows)
private def box27686_0_gram554_run32 : Option (Grid 12) := box27686_0_gram554_run32Rows.map Grid.ofRows
private theorem box27686_0_gram554_run32_eq : (box27686_0_gram554_run0.bind (run row27686Orientation.signs 2 0x63a996b8)) = box27686_0_gram554_run32 := by decide +kernel

private theorem box27686_0_gram554_run : box27686_0_gram552_right.bind (run row27686Orientation.signs 34 0x63a996b863b8b39898b686a56375a69385739671a65197317621a94098402130321084a76375617587a375a32173a0738073914387a1a471a37163715371437170317621) = box27686_0_gram554_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x63a996b863b8b39898b686a56375a69385739671a65197317621a94098402130321084a76375617587a375a32173a0738073914387a1a471a37163715371437170317621 box27686_0_gram554_run0_eq (box27686_0_gram554_run32_eq)

def box27686_0_gram554 : Tree 12 := .close 34 0x63a996b863b8b39898b686a56375a69385739671a65197317621a94098402130321084a76375617587a375a32173a0738073914387a1a471a37163715371437170317621
private theorem box27686_0_gram554_checked : box27686_0_gram554.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram552_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram554_run (by decide +kernel)

def box27686_0_gram552 : Tree 12 := .split 51 0x61a5a273217376a2a651a621321061a5a6212130321061a52173a621321061a5a62161a5a62121303210a2732173321061a585732173a341403191402130321043a7a67587a375a32173a34140312130321043a7217321306320321021735371437132a02130 1 7 (-73098229017058) box27686_0_gram553 box27686_0_gram554
private theorem box27686_0_gram552_checked : box27686_0_gram552.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram551_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram552_run box27686_0_gram552_left_eq box27686_0_gram552_right_eq box27686_0_gram553_checked box27686_0_gram554_checked

private def box27686_0_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram551_right.bind (run row27686Orientation.signs 32 0x61a5a621213061a576a2a62132a0213061a5a273a62132a0213061a5a2732173a62132a0213061a5a273217332a0a940a65363525371a051a3415041403132a0914043a7a67587a375a38573a2735273637254715371a051a341403132a043a787a375a3a27350739143a0725371703132a0))).map Grid.toRows)
private def box27686_0_gram555_run0 : Option (Grid 12) := box27686_0_gram555_run0Rows.map Grid.ofRows
private theorem box27686_0_gram555_run0_eq : (box27686_0_gram551_right.bind (run row27686Orientation.signs 32 0x61a5a621213061a576a2a62132a0213061a5a273a62132a0213061a5a2732173a62132a0213061a5a273217332a0a940a65363525371a051a3415041403132a0914043a7a67587a375a38573a2735273637254715371a051a341403132a043a787a375a3a27350739143a0725371703132a0)) = box27686_0_gram555_run0 := by decide +kernel

private def box27686_0_gram555_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram555_run0.bind (run row27686Orientation.signs 25 0x61a5a621213061a576a2a62132a0213061a5a273a62132a0213061a5a2732173a62132a0213061a5a273217332a0a940a653))).map Grid.toRows)
private def box27686_0_gram555_run32 : Option (Grid 12) := box27686_0_gram555_run32Rows.map Grid.ofRows
private theorem box27686_0_gram555_run32_eq : (box27686_0_gram555_run0.bind (run row27686Orientation.signs 25 0x61a5a621213061a576a2a62132a0213061a5a273a62132a0213061a5a2732173a62132a0213061a5a273217332a0a940a653)) = box27686_0_gram555_run32 := by decide +kernel

private theorem box27686_0_gram555_run : box27686_0_gram551_right.bind (run row27686Orientation.signs 57 0x61a5a621213061a576a2a62132a0213061a5a273a62132a0213061a5a2732173a62132a0213061a5a273217332a0a940a65363525371a051a3415041403132a0914043a7a67587a375a38573a2735273637254715371a051a341403132a043a787a375a3a27350739143a0725371703132a0) = box27686_0_gram555_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x61a5a621213061a576a2a62132a0213061a5a273a62132a0213061a5a2732173a62132a0213061a5a273217332a0a940a65363525371a051a3415041403132a0914043a7a67587a375a38573a2735273637254715371a051a341403132a043a787a375a3a27350739143a0725371703132a0 box27686_0_gram555_run0_eq (box27686_0_gram555_run32_eq)

private def box27686_0_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram555_run32 0 0 1 7 (-73098229017058) false).map Grid.toRows)
private def box27686_0_gram555_left : Option (Grid 12) := box27686_0_gram555_leftRows.map Grid.ofRows
private theorem box27686_0_gram555_left_eq : splitChild? row27686Orientation.signs box27686_0_gram555_run32 0 0 1 7 (-73098229017058) false = box27686_0_gram555_left := by decide +kernel

private def box27686_0_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram555_run32 0 0 1 7 (-73098229017058) true).map Grid.toRows)
private def box27686_0_gram555_right : Option (Grid 12) := box27686_0_gram555_rightRows.map Grid.ofRows
private theorem box27686_0_gram555_right_eq : splitChild? row27686Orientation.signs box27686_0_gram555_run32 0 0 1 7 (-73098229017058) true = box27686_0_gram555_right := by decide +kernel

private def box27686_0_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram555_left.bind (run row27686Orientation.signs 32 0x63b8b39898b66375987396718621762198409740914086b961a587a375a382a390a38273217391439671a651a3414031a62132a0a9409840974084a743a761a584932173a0738073985395439143a072a471547153714371a651974197317031))).map Grid.toRows)
private def box27686_0_gram556_run0 : Option (Grid 12) := box27686_0_gram556_run0Rows.map Grid.ofRows
private theorem box27686_0_gram556_run0_eq : (box27686_0_gram555_left.bind (run row27686Orientation.signs 32 0x63b8b39898b66375987396718621762198409740914086b961a587a375a382a390a38273217391439671a651a3414031a62132a0a9409840974084a743a761a584932173a0738073985395439143a072a471547153714371a651974197317031)) = box27686_0_gram556_run0 := by decide +kernel

private def box27686_0_gram556_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram556_run0.bind (run row27686Orientation.signs 16 0x63b8b39898b66375987396718621762198409740914086b961a587a375a382a3))).map Grid.toRows)
private def box27686_0_gram556_run32 : Option (Grid 12) := box27686_0_gram556_run32Rows.map Grid.ofRows
private theorem box27686_0_gram556_run32_eq : (box27686_0_gram556_run0.bind (run row27686Orientation.signs 16 0x63b8b39898b66375987396718621762198409740914086b961a587a375a382a3)) = box27686_0_gram556_run32 := by decide +kernel

private theorem box27686_0_gram556_run : box27686_0_gram555_left.bind (run row27686Orientation.signs 48 0x63b8b39898b66375987396718621762198409740914086b961a587a375a382a390a38273217391439671a651a3414031a62132a0a9409840974084a743a761a584932173a0738073985395439143a072a471547153714371a651974197317031) = box27686_0_gram556_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x63b8b39898b66375987396718621762198409740914086b961a587a375a382a390a38273217391439671a651a3414031a62132a0a9409840974084a743a761a584932173a0738073985395439143a072a471547153714371a651974197317031 box27686_0_gram556_run0_eq (box27686_0_gram556_run32_eq)

def box27686_0_gram556 : Tree 12 := .close 48 0x63b8b39898b66375987396718621762198409740914086b961a587a375a382a390a38273217391439671a651a3414031a62132a0a9409840974084a743a761a584932173a0738073985395439143a072a471547153714371a651974197317031
private theorem box27686_0_gram556_checked : box27686_0_gram556.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram555_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram556_run (by decide +kernel)

private def box27686_0_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram555_right.bind (run row27686Orientation.signs 32 0x6094605490a36493a9536492a38295626352605296719571647154718261974197314231762192a032a0a940914086b943a798b6617575a392a390a3a2738273527321739143967153716451a0519741a341503140318621762132a0a94098402130321084a743a742a761a5a67575a390a3a2738273217380739143a07287a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_0_gram557_run0 : Option (Grid 12) := box27686_0_gram557_run0Rows.map Grid.ofRows
private theorem box27686_0_gram557_run0_eq : (box27686_0_gram555_right.bind (run row27686Orientation.signs 32 0x6094605490a36493a9536492a38295626352605296719571647154718261974197314231762192a032a0a940914086b943a798b6617575a392a390a3a2738273527321739143967153716451a0519741a341503140318621762132a0a94098402130321084a743a742a761a5a67575a390a3a2738273217380739143a07287a1a471a3716371537143717031)) = box27686_0_gram557_run0 := by decide +kernel

private def box27686_0_gram557_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram557_run0.bind (run row27686Orientation.signs 32 0x6094605490a36493a9536492a38295626352605296719571647154718261974197314231762192a032a0a940914086b943a798b6617575a392a390a3a2738273527321739143967153716451))).map Grid.toRows)
private def box27686_0_gram557_run32 : Option (Grid 12) := box27686_0_gram557_run32Rows.map Grid.ofRows
private theorem box27686_0_gram557_run32_eq : (box27686_0_gram557_run0.bind (run row27686Orientation.signs 32 0x6094605490a36493a9536492a38295626352605296719571647154718261974197314231762192a032a0a940914086b943a798b6617575a392a390a3a2738273527321739143967153716451)) = box27686_0_gram557_run32 := by decide +kernel

private def box27686_0_gram557_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram557_run32.bind (run row27686Orientation.signs 6 0x6094605490a36493a9536492))).map Grid.toRows)
private def box27686_0_gram557_run64 : Option (Grid 12) := box27686_0_gram557_run64Rows.map Grid.ofRows
private theorem box27686_0_gram557_run64_eq : (box27686_0_gram557_run32.bind (run row27686Orientation.signs 6 0x6094605490a36493a9536492)) = box27686_0_gram557_run64 := by decide +kernel

private theorem box27686_0_gram557_run : box27686_0_gram555_right.bind (run row27686Orientation.signs 70 0x6094605490a36493a9536492a38295626352605296719571647154718261974197314231762192a032a0a940914086b943a798b6617575a392a390a3a2738273527321739143967153716451a0519741a341503140318621762132a0a94098402130321084a743a742a761a5a67575a390a3a2738273217380739143a07287a1a471a3716371537143717031) = box27686_0_gram557_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x6094605490a36493a9536492a38295626352605296719571647154718261974197314231762192a032a0a940914086b943a798b6617575a392a390a3a2738273527321739143967153716451a0519741a341503140318621762132a0a94098402130321084a743a742a761a5a67575a390a3a2738273217380739143a07287a1a471a3716371537143717031 box27686_0_gram557_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x6094605490a36493a9536492a38295626352605296719571647154718261974197314231762192a032a0a940914086b943a798b6617575a392a390a3a2738273527321739143967153716451 box27686_0_gram557_run32_eq (box27686_0_gram557_run64_eq))

def box27686_0_gram557 : Tree 12 := .close 70 0x6094605490a36493a9536492a38295626352605296719571647154718261974197314231762192a032a0a940914086b943a798b6617575a392a390a3a2738273527321739143967153716451a0519741a341503140318621762132a0a94098402130321084a743a742a761a5a67575a390a3a2738273217380739143a07287a1a471a3716371537143717031
private theorem box27686_0_gram557_checked : box27686_0_gram557.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram555_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram557_run (by decide +kernel)

def box27686_0_gram555 : Tree 12 := .split 57 0x61a5a621213061a576a2a62132a0213061a5a273a62132a0213061a5a2732173a62132a0213061a5a273217332a0a940a65363525371a051a3415041403132a0914043a7a67587a375a38573a2735273637254715371a051a341403132a043a787a375a3a27350739143a0725371703132a0 1 7 (-73098229017058) box27686_0_gram556 box27686_0_gram557
private theorem box27686_0_gram555_checked : box27686_0_gram555.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram551_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram555_run box27686_0_gram555_left_eq box27686_0_gram555_right_eq box27686_0_gram556_checked box27686_0_gram557_checked

def box27686_0_gram551 : Tree 12 := .split 14 0x923075a3a2739541a341a931a0313270a07287a1a471a37143717031 3 7 (21621661145016) box27686_0_gram552 box27686_0_gram555
private theorem box27686_0_gram551_checked : box27686_0_gram551.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram541_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram551_run box27686_0_gram551_left_eq box27686_0_gram551_right_eq box27686_0_gram552_checked box27686_0_gram555_checked

def box27686_0_gram541 : Tree 12 := .split 0 0x0 1 7 (-84995899205687) box27686_0_gram542 box27686_0_gram551
theorem box27686_0_gram541_checked : box27686_0_gram541.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram540_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram541_run box27686_0_gram541_left_eq box27686_0_gram541_right_eq box27686_0_gram542_checked box27686_0_gram551_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
