module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box00.Bounds

/-! # Gram checks for row 30498 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30498_0_gram13_run : box30498_0_gram12_left.bind (run row30498Orientation.signs 0 0x0) = box30498_0_gram12_left :=
  run_from_zero row30498Orientation.signs 0 box30498_0_gram12_left

private def box30498_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram12_left 0 0 2 10 (-61246738316794) false).map Grid.toRows)
private def box30498_0_gram13_left : Option (Grid 12) := box30498_0_gram13_leftRows.map Grid.ofRows
private theorem box30498_0_gram13_left_eq : splitChild? row30498Orientation.signs box30498_0_gram12_left 0 0 2 10 (-61246738316794) false = box30498_0_gram13_left := by decide +kernel

private def box30498_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram12_left 0 0 2 10 (-61246738316794) true).map Grid.toRows)
private def box30498_0_gram13_right : Option (Grid 12) := box30498_0_gram13_rightRows.map Grid.ofRows
private theorem box30498_0_gram13_right_eq : splitChild? row30498Orientation.signs box30498_0_gram12_left 0 0 2 10 (-61246738316794) true = box30498_0_gram13_right := by decide +kernel

private def box30498_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram13_left.bind (run row30498Orientation.signs 2 0x76a2a082))).map Grid.toRows)
private def box30498_0_gram14_run0 : Option (Grid 12) := box30498_0_gram14_run0Rows.map Grid.ofRows
private theorem box30498_0_gram14_run0_eq : (box30498_0_gram13_left.bind (run row30498Orientation.signs 2 0x76a2a082)) = box30498_0_gram14_run0 := by decide +kernel

private theorem box30498_0_gram14_run : box30498_0_gram13_left.bind (run row30498Orientation.signs 2 0x76a2a082) = box30498_0_gram14_run0 :=
  box30498_0_gram14_run0_eq

private def box30498_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram14_run0 0 0 5 10 (57815798851501) false).map Grid.toRows)
private def box30498_0_gram14_left : Option (Grid 12) := box30498_0_gram14_leftRows.map Grid.ofRows
private theorem box30498_0_gram14_left_eq : splitChild? row30498Orientation.signs box30498_0_gram14_run0 0 0 5 10 (57815798851501) false = box30498_0_gram14_left := by decide +kernel

private def box30498_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram14_run0 0 0 5 10 (57815798851501) true).map Grid.toRows)
private def box30498_0_gram14_right : Option (Grid 12) := box30498_0_gram14_rightRows.map Grid.ofRows
private theorem box30498_0_gram14_right_eq : splitChild? row30498Orientation.signs box30498_0_gram14_run0 0 0 5 10 (57815798851501) true = box30498_0_gram14_right := by decide +kernel

private def box30498_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram14_left.bind (run row30498Orientation.signs 1 0x65a7))).map Grid.toRows)
private def box30498_0_gram15_run0 : Option (Grid 12) := box30498_0_gram15_run0Rows.map Grid.ofRows
private theorem box30498_0_gram15_run0_eq : (box30498_0_gram14_left.bind (run row30498Orientation.signs 1 0x65a7)) = box30498_0_gram15_run0 := by decide +kernel

private theorem box30498_0_gram15_run : box30498_0_gram14_left.bind (run row30498Orientation.signs 1 0x65a7) = box30498_0_gram15_run0 :=
  box30498_0_gram15_run0_eq

private def box30498_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram15_run0 0 0 2 10 (-85065168438236) false).map Grid.toRows)
private def box30498_0_gram15_left : Option (Grid 12) := box30498_0_gram15_leftRows.map Grid.ofRows
private theorem box30498_0_gram15_left_eq : splitChild? row30498Orientation.signs box30498_0_gram15_run0 0 0 2 10 (-85065168438236) false = box30498_0_gram15_left := by decide +kernel

private def box30498_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram15_run0 0 0 2 10 (-85065168438236) true).map Grid.toRows)
private def box30498_0_gram15_right : Option (Grid 12) := box30498_0_gram15_rightRows.map Grid.ofRows
private theorem box30498_0_gram15_right_eq : splitChild? row30498Orientation.signs box30498_0_gram15_run0 0 0 2 10 (-85065168438236) true = box30498_0_gram15_right := by decide +kernel

private def box30498_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram15_left.bind (run row30498Orientation.signs 8 0x70a2a072756270a676a265a2a082a072))).map Grid.toRows)
private def box30498_0_gram16_run0 : Option (Grid 12) := box30498_0_gram16_run0Rows.map Grid.ofRows
private theorem box30498_0_gram16_run0_eq : (box30498_0_gram15_left.bind (run row30498Orientation.signs 8 0x70a2a072756270a676a265a2a082a072)) = box30498_0_gram16_run0 := by decide +kernel

private theorem box30498_0_gram16_run : box30498_0_gram15_left.bind (run row30498Orientation.signs 8 0x70a2a072756270a676a265a2a082a072) = box30498_0_gram16_run0 :=
  box30498_0_gram16_run0_eq

private def box30498_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram16_run0 0 0 5 10 (35712838462705) false).map Grid.toRows)
private def box30498_0_gram16_left : Option (Grid 12) := box30498_0_gram16_leftRows.map Grid.ofRows
private theorem box30498_0_gram16_left_eq : splitChild? row30498Orientation.signs box30498_0_gram16_run0 0 0 5 10 (35712838462705) false = box30498_0_gram16_left := by decide +kernel

private def box30498_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram16_run0 0 0 5 10 (35712838462705) true).map Grid.toRows)
private def box30498_0_gram16_right : Option (Grid 12) := box30498_0_gram16_rightRows.map Grid.ofRows
private theorem box30498_0_gram16_right_eq : splitChild? row30498Orientation.signs box30498_0_gram16_run0 0 0 5 10 (35712838462705) true = box30498_0_gram16_right := by decide +kernel

private def box30498_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram16_left.bind (run row30498Orientation.signs 24 0x65b995b6957496b19671547196b574a571a595749174a1546152547174a55471712021a5a154a152215054a850a865a2))).map Grid.toRows)
private def box30498_0_gram17_run0 : Option (Grid 12) := box30498_0_gram17_run0Rows.map Grid.ofRows
private theorem box30498_0_gram17_run0_eq : (box30498_0_gram16_left.bind (run row30498Orientation.signs 24 0x65b995b6957496b19671547196b574a571a595749174a1546152547174a55471712021a5a154a152215054a850a865a2)) = box30498_0_gram17_run0 := by decide +kernel

private theorem box30498_0_gram17_run : box30498_0_gram16_left.bind (run row30498Orientation.signs 24 0x65b995b6957496b19671547196b574a571a595749174a1546152547174a55471712021a5a154a152215054a850a865a2) = box30498_0_gram17_run0 :=
  box30498_0_gram17_run0_eq

def box30498_0_gram17 : Tree 12 := .close 24 0x65b995b6957496b19671547196b574a571a595749174a1546152547174a55471712021a5a154a152215054a850a865a2
private theorem box30498_0_gram17_checked : box30498_0_gram17.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram16_left = true :=
  Tree.checkToFrom_close_eq box30498_0_gram17_run (by decide +kernel)

private def box30498_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram16_right.bind (run row30498Orientation.signs 5 0xb7627562b7a5b2a565a2))).map Grid.toRows)
private def box30498_0_gram18_run0 : Option (Grid 12) := box30498_0_gram18_run0Rows.map Grid.ofRows
private theorem box30498_0_gram18_run0_eq : (box30498_0_gram16_right.bind (run row30498Orientation.signs 5 0xb7627562b7a5b2a565a2)) = box30498_0_gram18_run0 := by decide +kernel

private theorem box30498_0_gram18_run : box30498_0_gram16_right.bind (run row30498Orientation.signs 5 0xb7627562b7a5b2a565a2) = box30498_0_gram18_run0 :=
  box30498_0_gram18_run0_eq

private def box30498_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram18_run0 0 0 2 10 (-96974383498957) false).map Grid.toRows)
private def box30498_0_gram18_left : Option (Grid 12) := box30498_0_gram18_leftRows.map Grid.ofRows
private theorem box30498_0_gram18_left_eq : splitChild? row30498Orientation.signs box30498_0_gram18_run0 0 0 2 10 (-96974383498957) false = box30498_0_gram18_left := by decide +kernel

private def box30498_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram18_run0 0 0 2 10 (-96974383498957) true).map Grid.toRows)
private def box30498_0_gram18_right : Option (Grid 12) := box30498_0_gram18_rightRows.map Grid.ofRows
private theorem box30498_0_gram18_right_eq : splitChild? row30498Orientation.signs box30498_0_gram18_run0 0 0 2 10 (-96974383498957) true = box30498_0_gram18_right := by decide +kernel

private def box30498_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram18_left.bind (run row30498Orientation.signs 14 0x754171205497217571b47562712095b7b497b76576a265a270a2a082))).map Grid.toRows)
private def box30498_0_gram19_run0 : Option (Grid 12) := box30498_0_gram19_run0Rows.map Grid.ofRows
private theorem box30498_0_gram19_run0_eq : (box30498_0_gram18_left.bind (run row30498Orientation.signs 14 0x754171205497217571b47562712095b7b497b76576a265a270a2a082)) = box30498_0_gram19_run0 := by decide +kernel

private theorem box30498_0_gram19_run : box30498_0_gram18_left.bind (run row30498Orientation.signs 14 0x754171205497217571b47562712095b7b497b76576a265a270a2a082) = box30498_0_gram19_run0 :=
  box30498_0_gram19_run0_eq

def box30498_0_gram19 : Tree 12 := .close 14 0x754171205497217571b47562712095b7b497b76576a265a270a2a082
private theorem box30498_0_gram19_checked : box30498_0_gram19.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram18_left = true :=
  Tree.checkToFrom_close_eq box30498_0_gram19_run (by decide +kernel)

private def box30498_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram18_right.bind (run row30498Orientation.signs 20 0xa754547174517120549721a5a15470a27562a152215095b754b7b497b475b76576a265a250a2a072))).map Grid.toRows)
private def box30498_0_gram20_run0 : Option (Grid 12) := box30498_0_gram20_run0Rows.map Grid.ofRows
private theorem box30498_0_gram20_run0_eq : (box30498_0_gram18_right.bind (run row30498Orientation.signs 20 0xa754547174517120549721a5a15470a27562a152215095b754b7b497b475b76576a265a250a2a072)) = box30498_0_gram20_run0 := by decide +kernel

private theorem box30498_0_gram20_run : box30498_0_gram18_right.bind (run row30498Orientation.signs 20 0xa754547174517120549721a5a15470a27562a152215095b754b7b497b475b76576a265a250a2a072) = box30498_0_gram20_run0 :=
  box30498_0_gram20_run0_eq

def box30498_0_gram20 : Tree 12 := .close 20 0xa754547174517120549721a5a15470a27562a152215095b754b7b497b475b76576a265a250a2a072
private theorem box30498_0_gram20_checked : box30498_0_gram20.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram18_right = true :=
  Tree.checkToFrom_close_eq box30498_0_gram20_run (by decide +kernel)

def box30498_0_gram18 : Tree 12 := .split 5 0xb7627562b7a5b2a565a2 2 10 (-96974383498957) box30498_0_gram19 box30498_0_gram20
private theorem box30498_0_gram18_checked : box30498_0_gram18.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram16_right = true :=
  Tree.checkToFrom_split_eq box30498_0_gram18_run box30498_0_gram18_left_eq box30498_0_gram18_right_eq box30498_0_gram19_checked box30498_0_gram20_checked

def box30498_0_gram16 : Tree 12 := .split 8 0x70a2a072756270a676a265a2a082a072 5 10 (35712838462705) box30498_0_gram17 box30498_0_gram18
private theorem box30498_0_gram16_checked : box30498_0_gram16.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram15_left = true :=
  Tree.checkToFrom_split_eq box30498_0_gram16_run box30498_0_gram16_left_eq box30498_0_gram16_right_eq box30498_0_gram17_checked box30498_0_gram18_checked

private def box30498_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram15_right.bind (run row30498Orientation.signs 6 0x8762a152215076a250a2a062))).map Grid.toRows)
private def box30498_0_gram21_run0 : Option (Grid 12) := box30498_0_gram21_run0Rows.map Grid.ofRows
private theorem box30498_0_gram21_run0_eq : (box30498_0_gram15_right.bind (run row30498Orientation.signs 6 0x8762a152215076a250a2a062)) = box30498_0_gram21_run0 := by decide +kernel

private theorem box30498_0_gram21_run : box30498_0_gram15_right.bind (run row30498Orientation.signs 6 0x8762a152215076a250a2a062) = box30498_0_gram21_run0 :=
  box30498_0_gram21_run0_eq

private def box30498_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram21_run0 0 0 5 10 (35712838462705) false).map Grid.toRows)
private def box30498_0_gram21_left : Option (Grid 12) := box30498_0_gram21_leftRows.map Grid.ofRows
private theorem box30498_0_gram21_left_eq : splitChild? row30498Orientation.signs box30498_0_gram21_run0 0 0 5 10 (35712838462705) false = box30498_0_gram21_left := by decide +kernel

private def box30498_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram21_run0 0 0 5 10 (35712838462705) true).map Grid.toRows)
private def box30498_0_gram21_right : Option (Grid 12) := box30498_0_gram21_rightRows.map Grid.ofRows
private theorem box30498_0_gram21_right_eq : splitChild? row30498Orientation.signs box30498_0_gram21_run0 0 0 5 10 (35712838462705) true = box30498_0_gram21_right := by decide +kernel

private def box30498_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram21_left.bind (run row30498Orientation.signs 32 0x98768793987376929672976296b1986092a6908698a5a97592749174a982615296b19671986092304210321095b795b692a6908674a521a540a5a975a97498743274917496b196715471b76196b584a574a542a571a595749174a15461525471421074a571a521a540a5a15454713180712074a581a571a5a154807387a270a250a2a082a072b762a15254a1712087a5b2a582a521a570a5b265a15465a250a2a15254a1))).map Grid.toRows)
private def box30498_0_gram22_run0 : Option (Grid 12) := box30498_0_gram22_run0Rows.map Grid.ofRows
private theorem box30498_0_gram22_run0_eq : (box30498_0_gram21_left.bind (run row30498Orientation.signs 32 0x98768793987376929672976296b1986092a6908698a5a97592749174a982615296b19671986092304210321095b795b692a6908674a521a540a5a975a97498743274917496b196715471b76196b584a574a542a571a595749174a15461525471421074a571a521a540a5a15454713180712074a581a571a5a154807387a270a250a2a082a072b762a15254a1712087a5b2a582a521a570a5b265a15465a250a2a15254a1)) = box30498_0_gram22_run0 := by decide +kernel

private def box30498_0_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram22_run0.bind (run row30498Orientation.signs 32 0x98768793987376929672976296b1986092a6908698a5a97592749174a982615296b19671986092304210321095b795b692a6908674a521a540a5a975a97498743274917496b196715471b76196b584a574a542a571a595749174a15461525471421074a5))).map Grid.toRows)
private def box30498_0_gram22_run32 : Option (Grid 12) := box30498_0_gram22_run32Rows.map Grid.ofRows
private theorem box30498_0_gram22_run32_eq : (box30498_0_gram22_run0.bind (run row30498Orientation.signs 32 0x98768793987376929672976296b1986092a6908698a5a97592749174a982615296b19671986092304210321095b795b692a6908674a521a540a5a975a97498743274917496b196715471b76196b584a574a542a571a595749174a15461525471421074a5)) = box30498_0_gram22_run32 := by decide +kernel

private def box30498_0_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram22_run32.bind (run row30498Orientation.signs 18 0x98768793987376929672976296b1986092a6908698a5a97592749174a982615296b19671))).map Grid.toRows)
private def box30498_0_gram22_run64 : Option (Grid 12) := box30498_0_gram22_run64Rows.map Grid.ofRows
private theorem box30498_0_gram22_run64_eq : (box30498_0_gram22_run32.bind (run row30498Orientation.signs 18 0x98768793987376929672976296b1986092a6908698a5a97592749174a982615296b19671)) = box30498_0_gram22_run64 := by decide +kernel

private theorem box30498_0_gram22_run : box30498_0_gram21_left.bind (run row30498Orientation.signs 82 0x98768793987376929672976296b1986092a6908698a5a97592749174a982615296b19671986092304210321095b795b692a6908674a521a540a5a975a97498743274917496b196715471b76196b584a574a542a571a595749174a15461525471421074a571a521a540a5a15454713180712074a581a571a5a154807387a270a250a2a082a072b762a15254a1712087a5b2a582a521a570a5b265a15465a250a2a15254a1) = box30498_0_gram22_run64 :=
  run_from_eq row30498Orientation.signs 32 50 0x98768793987376929672976296b1986092a6908698a5a97592749174a982615296b19671986092304210321095b795b692a6908674a521a540a5a975a97498743274917496b196715471b76196b584a574a542a571a595749174a15461525471421074a571a521a540a5a15454713180712074a581a571a5a154807387a270a250a2a082a072b762a15254a1712087a5b2a582a521a570a5b265a15465a250a2a15254a1 box30498_0_gram22_run0_eq (run_from_eq row30498Orientation.signs 32 18 0x98768793987376929672976296b1986092a6908698a5a97592749174a982615296b19671986092304210321095b795b692a6908674a521a540a5a975a97498743274917496b196715471b76196b584a574a542a571a595749174a15461525471421074a5 box30498_0_gram22_run32_eq (box30498_0_gram22_run64_eq))

def box30498_0_gram22 : Tree 12 := .close 82 0x98768793987376929672976296b1986092a6908698a5a97592749174a982615296b19671986092304210321095b795b692a6908674a521a540a5a975a97498743274917496b196715471b76196b584a574a542a571a595749174a15461525471421074a571a521a540a5a15454713180712074a581a571a5a154807387a270a250a2a082a072b762a15254a1712087a5b2a582a521a570a5b265a15465a250a2a15254a1
private theorem box30498_0_gram22_checked : box30498_0_gram22.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram21_left = true :=
  Tree.checkToFrom_close_eq box30498_0_gram22_run (by decide +kernel)

private def box30498_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram21_right.bind (run row30498Orientation.signs 5 0x70a5a072756270a565a2))).map Grid.toRows)
private def box30498_0_gram23_run0 : Option (Grid 12) := box30498_0_gram23_run0Rows.map Grid.ofRows
private theorem box30498_0_gram23_run0_eq : (box30498_0_gram21_right.bind (run row30498Orientation.signs 5 0x70a5a072756270a565a2)) = box30498_0_gram23_run0 := by decide +kernel

private theorem box30498_0_gram23_run : box30498_0_gram21_right.bind (run row30498Orientation.signs 5 0x70a5a072756270a565a2) = box30498_0_gram23_run0 :=
  box30498_0_gram23_run0_eq

private def box30498_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram23_run0 0 0 2 10 (-73155953377515) false).map Grid.toRows)
private def box30498_0_gram23_left : Option (Grid 12) := box30498_0_gram23_leftRows.map Grid.ofRows
private theorem box30498_0_gram23_left_eq : splitChild? row30498Orientation.signs box30498_0_gram23_run0 0 0 2 10 (-73155953377515) false = box30498_0_gram23_left := by decide +kernel

private def box30498_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram23_run0 0 0 2 10 (-73155953377515) true).map Grid.toRows)
private def box30498_0_gram23_right : Option (Grid 12) := box30498_0_gram23_rightRows.map Grid.ofRows
private theorem box30498_0_gram23_right_eq : splitChild? row30498Orientation.signs box30498_0_gram23_run0 0 0 2 10 (-73155953377515) true = box30498_0_gram23_right := by decide +kernel

private def box30498_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram23_left.bind (run row30498Orientation.signs 29 0xba5454a2ba42b471b7614251712054b7b49774a542a5b765b7627562ba52615254712150712042a7b2a5b26576a275a265a270a250a2a08254a1))).map Grid.toRows)
private def box30498_0_gram24_run0 : Option (Grid 12) := box30498_0_gram24_run0Rows.map Grid.ofRows
private theorem box30498_0_gram24_run0_eq : (box30498_0_gram23_left.bind (run row30498Orientation.signs 29 0xba5454a2ba42b471b7614251712054b7b49774a542a5b765b7627562ba52615254712150712042a7b2a5b26576a275a265a270a250a2a08254a1)) = box30498_0_gram24_run0 := by decide +kernel

private theorem box30498_0_gram24_run : box30498_0_gram23_left.bind (run row30498Orientation.signs 29 0xba5454a2ba42b471b7614251712054b7b49774a542a5b765b7627562ba52615254712150712042a7b2a5b26576a275a265a270a250a2a08254a1) = box30498_0_gram24_run0 :=
  box30498_0_gram24_run0_eq

def box30498_0_gram24 : Tree 12 := .close 29 0xba5454a2ba42b471b7614251712054b7b49774a542a5b765b7627562ba52615254712150712042a7b2a5b26576a275a265a270a250a2a08254a1
private theorem box30498_0_gram24_checked : box30498_0_gram24.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram23_left = true :=
  Tree.checkToFrom_close_eq box30498_0_gram24_run (by decide +kernel)

private def box30498_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram23_right.bind (run row30498Orientation.signs 29 0x754171b954b7b49774a5b7949174b4715471b761712074a521a5b765a154b76275626152547121507120b26576a275a265a270a250a2a07254a1))).map Grid.toRows)
private def box30498_0_gram25_run0 : Option (Grid 12) := box30498_0_gram25_run0Rows.map Grid.ofRows
private theorem box30498_0_gram25_run0_eq : (box30498_0_gram23_right.bind (run row30498Orientation.signs 29 0x754171b954b7b49774a5b7949174b4715471b761712074a521a5b765a154b76275626152547121507120b26576a275a265a270a250a2a07254a1)) = box30498_0_gram25_run0 := by decide +kernel

private theorem box30498_0_gram25_run : box30498_0_gram23_right.bind (run row30498Orientation.signs 29 0x754171b954b7b49774a5b7949174b4715471b761712074a521a5b765a154b76275626152547121507120b26576a275a265a270a250a2a07254a1) = box30498_0_gram25_run0 :=
  box30498_0_gram25_run0_eq

def box30498_0_gram25 : Tree 12 := .close 29 0x754171b954b7b49774a5b7949174b4715471b761712074a521a5b765a154b76275626152547121507120b26576a275a265a270a250a2a07254a1
private theorem box30498_0_gram25_checked : box30498_0_gram25.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box30498_0_gram25_run (by decide +kernel)

def box30498_0_gram23 : Tree 12 := .split 5 0x70a5a072756270a565a2 2 10 (-73155953377515) box30498_0_gram24 box30498_0_gram25
private theorem box30498_0_gram23_checked : box30498_0_gram23.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram21_right = true :=
  Tree.checkToFrom_split_eq box30498_0_gram23_run box30498_0_gram23_left_eq box30498_0_gram23_right_eq box30498_0_gram24_checked box30498_0_gram25_checked

def box30498_0_gram21 : Tree 12 := .split 6 0x8762a152215076a250a2a062 5 10 (35712838462705) box30498_0_gram22 box30498_0_gram23
private theorem box30498_0_gram21_checked : box30498_0_gram21.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram15_right = true :=
  Tree.checkToFrom_split_eq box30498_0_gram21_run box30498_0_gram21_left_eq box30498_0_gram21_right_eq box30498_0_gram22_checked box30498_0_gram23_checked

def box30498_0_gram15 : Tree 12 := .split 1 0x65a7 2 10 (-85065168438236) box30498_0_gram16 box30498_0_gram21
private theorem box30498_0_gram15_checked : box30498_0_gram15.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram14_left = true :=
  Tree.checkToFrom_split_eq box30498_0_gram15_run box30498_0_gram15_left_eq box30498_0_gram15_right_eq box30498_0_gram16_checked box30498_0_gram21_checked

private theorem box30498_0_gram26_run : box30498_0_gram14_right.bind (run row30498Orientation.signs 0 0x0) = box30498_0_gram14_right :=
  run_from_zero row30498Orientation.signs 0 box30498_0_gram14_right

private def box30498_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram14_right 0 0 2 10 (-85065168438236) false).map Grid.toRows)
private def box30498_0_gram26_left : Option (Grid 12) := box30498_0_gram26_leftRows.map Grid.ofRows
private theorem box30498_0_gram26_left_eq : splitChild? row30498Orientation.signs box30498_0_gram14_right 0 0 2 10 (-85065168438236) false = box30498_0_gram26_left := by decide +kernel

private def box30498_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram14_right 0 0 2 10 (-85065168438236) true).map Grid.toRows)
private def box30498_0_gram26_right : Option (Grid 12) := box30498_0_gram26_rightRows.map Grid.ofRows
private theorem box30498_0_gram26_right_eq : splitChild? row30498Orientation.signs box30498_0_gram14_right 0 0 2 10 (-85065168438236) true = box30498_0_gram26_right := by decide +kernel

private def box30498_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram26_left.bind (run row30498Orientation.signs 6 0xa072607270a676a2a082a072))).map Grid.toRows)
private def box30498_0_gram27_run0 : Option (Grid 12) := box30498_0_gram27_run0Rows.map Grid.ofRows
private theorem box30498_0_gram27_run0_eq : (box30498_0_gram26_left.bind (run row30498Orientation.signs 6 0xa072607270a676a2a082a072)) = box30498_0_gram27_run0 := by decide +kernel

private theorem box30498_0_gram27_run : box30498_0_gram26_left.bind (run row30498Orientation.signs 6 0xa072607270a676a2a082a072) = box30498_0_gram27_run0 :=
  box30498_0_gram27_run0_eq

private def box30498_0_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram27_run0 0 0 5 10 (79918759240296) false).map Grid.toRows)
private def box30498_0_gram27_left : Option (Grid 12) := box30498_0_gram27_leftRows.map Grid.ofRows
private theorem box30498_0_gram27_left_eq : splitChild? row30498Orientation.signs box30498_0_gram27_run0 0 0 5 10 (79918759240296) false = box30498_0_gram27_left := by decide +kernel

private def box30498_0_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram27_run0 0 0 5 10 (79918759240296) true).map Grid.toRows)
private def box30498_0_gram27_right : Option (Grid 12) := box30498_0_gram27_rightRows.map Grid.ofRows
private theorem box30498_0_gram27_right_eq : splitChild? row30498Orientation.signs box30498_0_gram27_run0 0 0 5 10 (79918759240296) true = box30498_0_gram27_right := by decide +kernel

private def box30498_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram27_left.bind (run row30498Orientation.signs 5 0xb76265a7b7a5b2a575a2))).map Grid.toRows)
private def box30498_0_gram28_run0 : Option (Grid 12) := box30498_0_gram28_run0Rows.map Grid.ofRows
private theorem box30498_0_gram28_run0_eq : (box30498_0_gram27_left.bind (run row30498Orientation.signs 5 0xb76265a7b7a5b2a575a2)) = box30498_0_gram28_run0 := by decide +kernel

private theorem box30498_0_gram28_run : box30498_0_gram27_left.bind (run row30498Orientation.signs 5 0xb76265a7b7a5b2a575a2) = box30498_0_gram28_run0 :=
  box30498_0_gram28_run0_eq

private def box30498_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram28_run0 0 0 2 10 (-96974383498957) false).map Grid.toRows)
private def box30498_0_gram28_left : Option (Grid 12) := box30498_0_gram28_leftRows.map Grid.ofRows
private theorem box30498_0_gram28_left_eq : splitChild? row30498Orientation.signs box30498_0_gram28_run0 0 0 2 10 (-96974383498957) false = box30498_0_gram28_left := by decide +kernel

private def box30498_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram28_run0 0 0 2 10 (-96974383498957) true).map Grid.toRows)
private def box30498_0_gram28_right : Option (Grid 12) := box30498_0_gram28_rightRows.map Grid.ofRows
private theorem box30498_0_gram28_right_eq : splitChild? row30498Orientation.signs box30498_0_gram28_run0 0 0 2 10 (-96974383498957) true = box30498_0_gram28_right := by decide +kernel

private def box30498_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram28_left.bind (run row30498Orientation.signs 26 0xa05440515041541040bab4975497ba62b7627562b052405195b754b7b497b2a5b0a5b765b26576a275a265a250a2a082a072ba62))).map Grid.toRows)
private def box30498_0_gram29_run0 : Option (Grid 12) := box30498_0_gram29_run0Rows.map Grid.ofRows
private theorem box30498_0_gram29_run0_eq : (box30498_0_gram28_left.bind (run row30498Orientation.signs 26 0xa05440515041541040bab4975497ba62b7627562b052405195b754b7b497b2a5b0a5b765b26576a275a265a250a2a082a072ba62)) = box30498_0_gram29_run0 := by decide +kernel

private theorem box30498_0_gram29_run : box30498_0_gram28_left.bind (run row30498Orientation.signs 26 0xa05440515041541040bab4975497ba62b7627562b052405195b754b7b497b2a5b0a5b765b26576a275a265a250a2a082a072ba62) = box30498_0_gram29_run0 :=
  box30498_0_gram29_run0_eq

def box30498_0_gram29 : Tree 12 := .close 26 0xa05440515041541040bab4975497ba62b7627562b052405195b754b7b497b2a5b0a5b765b26576a275a265a250a2a082a072ba62
private theorem box30498_0_gram29_checked : box30498_0_gram29.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram28_left = true :=
  Tree.checkToFrom_close_eq box30498_0_gram29_run (by decide +kernel)

private def box30498_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram28_right.bind (run row30498Orientation.signs 29 0x541040ba5497b0a550a4a054b0524051504195b7b497549740a5ba754075b76550a2a082756295b754b7b49782a5b76576a275a265a270a2a072))).map Grid.toRows)
private def box30498_0_gram30_run0 : Option (Grid 12) := box30498_0_gram30_run0Rows.map Grid.ofRows
private theorem box30498_0_gram30_run0_eq : (box30498_0_gram28_right.bind (run row30498Orientation.signs 29 0x541040ba5497b0a550a4a054b0524051504195b7b497549740a5ba754075b76550a2a082756295b754b7b49782a5b76576a275a265a270a2a072)) = box30498_0_gram30_run0 := by decide +kernel

private theorem box30498_0_gram30_run : box30498_0_gram28_right.bind (run row30498Orientation.signs 29 0x541040ba5497b0a550a4a054b0524051504195b7b497549740a5ba754075b76550a2a082756295b754b7b49782a5b76576a275a265a270a2a072) = box30498_0_gram30_run0 :=
  box30498_0_gram30_run0_eq

def box30498_0_gram30 : Tree 12 := .close 29 0x541040ba5497b0a550a4a054b0524051504195b7b497549740a5ba754075b76550a2a082756295b754b7b49782a5b76576a275a265a270a2a072
private theorem box30498_0_gram30_checked : box30498_0_gram30.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram28_right = true :=
  Tree.checkToFrom_close_eq box30498_0_gram30_run (by decide +kernel)

def box30498_0_gram28 : Tree 12 := .split 5 0xb76265a7b7a5b2a575a2 2 10 (-96974383498957) box30498_0_gram29 box30498_0_gram30
private theorem box30498_0_gram28_checked : box30498_0_gram28.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram27_left = true :=
  Tree.checkToFrom_split_eq box30498_0_gram28_run box30498_0_gram28_left_eq box30498_0_gram28_right_eq box30498_0_gram29_checked box30498_0_gram30_checked

private def box30498_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram27_right.bind (run row30498Orientation.signs 25 0xa64040a660a4a06464a0648040a684a56480541084a5a0b44051504140ba5497b05295b7b497ba62b76250a8b7a5b2a550a2))).map Grid.toRows)
private def box30498_0_gram31_run0 : Option (Grid 12) := box30498_0_gram31_run0Rows.map Grid.ofRows
private theorem box30498_0_gram31_run0_eq : (box30498_0_gram27_right.bind (run row30498Orientation.signs 25 0xa64040a660a4a06464a0648040a684a56480541084a5a0b44051504140ba5497b05295b7b497ba62b76250a8b7a5b2a550a2)) = box30498_0_gram31_run0 := by decide +kernel

private theorem box30498_0_gram31_run : box30498_0_gram27_right.bind (run row30498Orientation.signs 25 0xa64040a660a4a06464a0648040a684a56480541084a5a0b44051504140ba5497b05295b7b497ba62b76250a8b7a5b2a550a2) = box30498_0_gram31_run0 :=
  box30498_0_gram31_run0_eq

def box30498_0_gram31 : Tree 12 := .close 25 0xa64040a660a4a06464a0648040a684a56480541084a5a0b44051504140ba5497b05295b7b497ba62b76250a8b7a5b2a550a2
private theorem box30498_0_gram31_checked : box30498_0_gram31.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram27_right = true :=
  Tree.checkToFrom_close_eq box30498_0_gram31_run (by decide +kernel)

def box30498_0_gram27 : Tree 12 := .split 6 0xa072607270a676a2a082a072 5 10 (79918759240296) box30498_0_gram28 box30498_0_gram31
private theorem box30498_0_gram27_checked : box30498_0_gram27.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram26_left = true :=
  Tree.checkToFrom_split_eq box30498_0_gram27_run box30498_0_gram27_left_eq box30498_0_gram27_right_eq box30498_0_gram28_checked box30498_0_gram31_checked

private def box30498_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram26_right.bind (run row30498Orientation.signs 1 0x76a2))).map Grid.toRows)
private def box30498_0_gram32_run0 : Option (Grid 12) := box30498_0_gram32_run0Rows.map Grid.ofRows
private theorem box30498_0_gram32_run0_eq : (box30498_0_gram26_right.bind (run row30498Orientation.signs 1 0x76a2)) = box30498_0_gram32_run0 := by decide +kernel

private theorem box30498_0_gram32_run : box30498_0_gram26_right.bind (run row30498Orientation.signs 1 0x76a2) = box30498_0_gram32_run0 :=
  box30498_0_gram32_run0_eq

private def box30498_0_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram32_run0 0 0 5 10 (79918759240296) false).map Grid.toRows)
private def box30498_0_gram32_left : Option (Grid 12) := box30498_0_gram32_leftRows.map Grid.ofRows
private theorem box30498_0_gram32_left_eq : splitChild? row30498Orientation.signs box30498_0_gram32_run0 0 0 5 10 (79918759240296) false = box30498_0_gram32_left := by decide +kernel

private def box30498_0_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram32_run0 0 0 5 10 (79918759240296) true).map Grid.toRows)
private def box30498_0_gram32_right : Option (Grid 12) := box30498_0_gram32_rightRows.map Grid.ofRows
private theorem box30498_0_gram32_right_eq : splitChild? row30498Orientation.signs box30498_0_gram32_run0 0 0 5 10 (79918759240296) true = box30498_0_gram32_right := by decide +kernel

private def box30498_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram32_left.bind (run row30498Orientation.signs 3 0xa08265a782a5))).map Grid.toRows)
private def box30498_0_gram33_run0 : Option (Grid 12) := box30498_0_gram33_run0Rows.map Grid.ofRows
private theorem box30498_0_gram33_run0_eq : (box30498_0_gram32_left.bind (run row30498Orientation.signs 3 0xa08265a782a5)) = box30498_0_gram33_run0 := by decide +kernel

private theorem box30498_0_gram33_run : box30498_0_gram32_left.bind (run row30498Orientation.signs 3 0xa08265a782a5) = box30498_0_gram33_run0 :=
  box30498_0_gram33_run0_eq

private def box30498_0_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram33_run0 0 0 2 10 (-73155953377515) false).map Grid.toRows)
private def box30498_0_gram33_left : Option (Grid 12) := box30498_0_gram33_leftRows.map Grid.ofRows
private theorem box30498_0_gram33_left_eq : splitChild? row30498Orientation.signs box30498_0_gram33_run0 0 0 2 10 (-73155953377515) false = box30498_0_gram33_left := by decide +kernel

private def box30498_0_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram33_run0 0 0 2 10 (-73155953377515) true).map Grid.toRows)
private def box30498_0_gram33_right : Option (Grid 12) := box30498_0_gram33_rightRows.map Grid.ofRows
private theorem box30498_0_gram33_right_eq : splitChild? row30498Orientation.signs box30498_0_gram33_run0 0 0 2 10 (-73155953377515) true = box30498_0_gram33_right := by decide +kernel

private def box30498_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram33_left.bind (run row30498Orientation.signs 32 0x754154a0712021a881a5a1b4a194b4714051a12071205497a97591752150712095b7b497ba75b475b76570a250a2a082a072b7627562215070a6b2a582a576a265a250a2a082a072))).map Grid.toRows)
private def box30498_0_gram34_run0 : Option (Grid 12) := box30498_0_gram34_run0Rows.map Grid.ofRows
private theorem box30498_0_gram34_run0_eq : (box30498_0_gram33_left.bind (run row30498Orientation.signs 32 0x754154a0712021a881a5a1b4a194b4714051a12071205497a97591752150712095b7b497ba75b475b76570a250a2a082a072b7627562215070a6b2a582a576a265a250a2a082a072)) = box30498_0_gram34_run0 := by decide +kernel

private def box30498_0_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram34_run0.bind (run row30498Orientation.signs 4 0x754154a0712021a8))).map Grid.toRows)
private def box30498_0_gram34_run32 : Option (Grid 12) := box30498_0_gram34_run32Rows.map Grid.ofRows
private theorem box30498_0_gram34_run32_eq : (box30498_0_gram34_run0.bind (run row30498Orientation.signs 4 0x754154a0712021a8)) = box30498_0_gram34_run32 := by decide +kernel

private theorem box30498_0_gram34_run : box30498_0_gram33_left.bind (run row30498Orientation.signs 36 0x754154a0712021a881a5a1b4a194b4714051a12071205497a97591752150712095b7b497ba75b475b76570a250a2a082a072b7627562215070a6b2a582a576a265a250a2a082a072) = box30498_0_gram34_run32 :=
  run_from_eq row30498Orientation.signs 32 4 0x754154a0712021a881a5a1b4a194b4714051a12071205497a97591752150712095b7b497ba75b475b76570a250a2a082a072b7627562215070a6b2a582a576a265a250a2a082a072 box30498_0_gram34_run0_eq (box30498_0_gram34_run32_eq)

def box30498_0_gram34 : Tree 12 := .close 36 0x754154a0712021a881a5a1b4a194b4714051a12071205497a97591752150712095b7b497ba75b475b76570a250a2a082a072b7627562215070a6b2a582a576a265a250a2a082a072
private theorem box30498_0_gram34_checked : box30498_0_gram34.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram33_left = true :=
  Tree.checkToFrom_close_eq box30498_0_gram34_run (by decide +kernel)

private def box30498_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram33_right.bind (run row30498Orientation.signs 27 0x71a5719591a4a154a15254a1a54171205497a975a1522150a12095b7b76570a250a2a072b7627562215070a6b26576a265a250a2a062))).map Grid.toRows)
private def box30498_0_gram35_run0 : Option (Grid 12) := box30498_0_gram35_run0Rows.map Grid.ofRows
private theorem box30498_0_gram35_run0_eq : (box30498_0_gram33_right.bind (run row30498Orientation.signs 27 0x71a5719591a4a154a15254a1a54171205497a975a1522150a12095b7b76570a250a2a072b7627562215070a6b26576a265a250a2a062)) = box30498_0_gram35_run0 := by decide +kernel

private theorem box30498_0_gram35_run : box30498_0_gram33_right.bind (run row30498Orientation.signs 27 0x71a5719591a4a154a15254a1a54171205497a975a1522150a12095b7b76570a250a2a072b7627562215070a6b26576a265a250a2a062) = box30498_0_gram35_run0 :=
  box30498_0_gram35_run0_eq

def box30498_0_gram35 : Tree 12 := .close 27 0x71a5719591a4a154a15254a1a54171205497a975a1522150a12095b7b76570a250a2a072b7627562215070a6b26576a265a250a2a062
private theorem box30498_0_gram35_checked : box30498_0_gram35.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram33_right = true :=
  Tree.checkToFrom_close_eq box30498_0_gram35_run (by decide +kernel)

def box30498_0_gram33 : Tree 12 := .split 3 0xa08265a782a5 2 10 (-73155953377515) box30498_0_gram34 box30498_0_gram35
private theorem box30498_0_gram33_checked : box30498_0_gram33.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram32_left = true :=
  Tree.checkToFrom_split_eq box30498_0_gram33_run box30498_0_gram33_left_eq box30498_0_gram33_right_eq box30498_0_gram34_checked box30498_0_gram35_checked

private def box30498_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram32_right.bind (run row30498Orientation.signs 1 0xb7a5))).map Grid.toRows)
private def box30498_0_gram36_run0 : Option (Grid 12) := box30498_0_gram36_run0Rows.map Grid.ofRows
private theorem box30498_0_gram36_run0_eq : (box30498_0_gram32_right.bind (run row30498Orientation.signs 1 0xb7a5)) = box30498_0_gram36_run0 := by decide +kernel

private theorem box30498_0_gram36_run : box30498_0_gram32_right.bind (run row30498Orientation.signs 1 0xb7a5) = box30498_0_gram36_run0 :=
  box30498_0_gram36_run0_eq

private def box30498_0_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram36_run0 0 0 2 10 (-73155953377515) false).map Grid.toRows)
private def box30498_0_gram36_left : Option (Grid 12) := box30498_0_gram36_leftRows.map Grid.ofRows
private theorem box30498_0_gram36_left_eq : splitChild? row30498Orientation.signs box30498_0_gram36_run0 0 0 2 10 (-73155953377515) false = box30498_0_gram36_left := by decide +kernel

private def box30498_0_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram36_run0 0 0 2 10 (-73155953377515) true).map Grid.toRows)
private def box30498_0_gram36_right : Option (Grid 12) := box30498_0_gram36_rightRows.map Grid.ofRows
private theorem box30498_0_gram36_right_eq : splitChild? row30498Orientation.signs box30498_0_gram36_run0 0 0 2 10 (-73155953377515) true = box30498_0_gram36_right := by decide +kernel

private def box30498_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram36_left.bind (run row30498Orientation.signs 32 0x54a0541040a6a054405150416480549784a550a4405140ba95b7b4975497b7627562b05295b7b26565a250a2a0726072ba62b76265a770a6b2a576a275a2a082a072))).map Grid.toRows)
private def box30498_0_gram37_run0 : Option (Grid 12) := box30498_0_gram37_run0Rows.map Grid.ofRows
private theorem box30498_0_gram37_run0_eq : (box30498_0_gram36_left.bind (run row30498Orientation.signs 32 0x54a0541040a6a054405150416480549784a550a4405140ba95b7b4975497b7627562b05295b7b26565a250a2a0726072ba62b76265a770a6b2a576a275a2a082a072)) = box30498_0_gram37_run0 := by decide +kernel

private def box30498_0_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram37_run0.bind (run row30498Orientation.signs 1 0x54a0))).map Grid.toRows)
private def box30498_0_gram37_run32 : Option (Grid 12) := box30498_0_gram37_run32Rows.map Grid.ofRows
private theorem box30498_0_gram37_run32_eq : (box30498_0_gram37_run0.bind (run row30498Orientation.signs 1 0x54a0)) = box30498_0_gram37_run32 := by decide +kernel

private theorem box30498_0_gram37_run : box30498_0_gram36_left.bind (run row30498Orientation.signs 33 0x54a0541040a6a054405150416480549784a550a4405140ba95b7b4975497b7627562b05295b7b26565a250a2a0726072ba62b76265a770a6b2a576a275a2a082a072) = box30498_0_gram37_run32 :=
  run_from_eq row30498Orientation.signs 32 1 0x54a0541040a6a054405150416480549784a550a4405140ba95b7b4975497b7627562b05295b7b26565a250a2a0726072ba62b76265a770a6b2a576a275a2a082a072 box30498_0_gram37_run0_eq (box30498_0_gram37_run32_eq)

def box30498_0_gram37 : Tree 12 := .close 33 0x54a0541040a6a054405150416480549784a550a4405140ba95b7b4975497b7627562b05295b7b26565a250a2a0726072ba62b76265a770a6b2a576a275a2a082a072
private theorem box30498_0_gram37_checked : box30498_0_gram37.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram36_left = true :=
  Tree.checkToFrom_close_eq box30498_0_gram37_run (by decide +kernel)

private def box30498_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram36_right.bind (run row30498Orientation.signs 8 0xa072b762b26565a770a676a265a2a072))).map Grid.toRows)
private def box30498_0_gram38_run0 : Option (Grid 12) := box30498_0_gram38_run0Rows.map Grid.ofRows
private theorem box30498_0_gram38_run0_eq : (box30498_0_gram36_right.bind (run row30498Orientation.signs 8 0xa072b762b26565a770a676a265a2a072)) = box30498_0_gram38_run0 := by decide +kernel

private theorem box30498_0_gram38_run : box30498_0_gram36_right.bind (run row30498Orientation.signs 8 0xa072b762b26565a770a676a265a2a072) = box30498_0_gram38_run0 :=
  box30498_0_gram38_run0_eq

private def box30498_0_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram38_run0 0 0 5 10 (90970239434694) false).map Grid.toRows)
private def box30498_0_gram38_left : Option (Grid 12) := box30498_0_gram38_leftRows.map Grid.ofRows
private theorem box30498_0_gram38_left_eq : splitChild? row30498Orientation.signs box30498_0_gram38_run0 0 0 5 10 (90970239434694) false = box30498_0_gram38_left := by decide +kernel

private def box30498_0_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram38_run0 0 0 5 10 (90970239434694) true).map Grid.toRows)
private def box30498_0_gram38_right : Option (Grid 12) := box30498_0_gram38_rightRows.map Grid.ofRows
private theorem box30498_0_gram38_right_eq : splitChild? row30498Orientation.signs box30498_0_gram38_run0 0 0 5 10 (90970239434694) true = box30498_0_gram38_right := by decide +kernel

private def box30498_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram38_left.bind (run row30498Orientation.signs 16 0x50a440515041549740a550a2a08295b754b7b49782a54075b76575a265a250a2))).map Grid.toRows)
private def box30498_0_gram39_run0 : Option (Grid 12) := box30498_0_gram39_run0Rows.map Grid.ofRows
private theorem box30498_0_gram39_run0_eq : (box30498_0_gram38_left.bind (run row30498Orientation.signs 16 0x50a440515041549740a550a2a08295b754b7b49782a54075b76575a265a250a2)) = box30498_0_gram39_run0 := by decide +kernel

private theorem box30498_0_gram39_run : box30498_0_gram38_left.bind (run row30498Orientation.signs 16 0x50a440515041549740a550a2a08295b754b7b49782a54075b76575a265a250a2) = box30498_0_gram39_run0 :=
  box30498_0_gram39_run0_eq

def box30498_0_gram39 : Tree 12 := .close 16 0x50a440515041549740a550a2a08295b754b7b49782a54075b76575a265a250a2
private theorem box30498_0_gram39_checked : box30498_0_gram39.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram38_left = true :=
  Tree.checkToFrom_close_eq box30498_0_gram39_run (by decide +kernel)

private def box30498_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram38_right.bind (run row30498Orientation.signs 27 0x507440515041541040bab4975497ba75a0b4b0a270a250a2a082b762b052405195b754b7b497b7a582a5ba75b765b26575a265a250a2))).map Grid.toRows)
private def box30498_0_gram40_run0 : Option (Grid 12) := box30498_0_gram40_run0Rows.map Grid.ofRows
private theorem box30498_0_gram40_run0_eq : (box30498_0_gram38_right.bind (run row30498Orientation.signs 27 0x507440515041541040bab4975497ba75a0b4b0a270a250a2a082b762b052405195b754b7b497b7a582a5ba75b765b26575a265a250a2)) = box30498_0_gram40_run0 := by decide +kernel

private theorem box30498_0_gram40_run : box30498_0_gram38_right.bind (run row30498Orientation.signs 27 0x507440515041541040bab4975497ba75a0b4b0a270a250a2a082b762b052405195b754b7b497b7a582a5ba75b765b26575a265a250a2) = box30498_0_gram40_run0 :=
  box30498_0_gram40_run0_eq

def box30498_0_gram40 : Tree 12 := .close 27 0x507440515041541040bab4975497ba75a0b4b0a270a250a2a082b762b052405195b754b7b497b7a582a5ba75b765b26575a265a250a2
private theorem box30498_0_gram40_checked : box30498_0_gram40.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram38_right = true :=
  Tree.checkToFrom_close_eq box30498_0_gram40_run (by decide +kernel)

def box30498_0_gram38 : Tree 12 := .split 8 0xa072b762b26565a770a676a265a2a072 5 10 (90970239434694) box30498_0_gram39 box30498_0_gram40
private theorem box30498_0_gram38_checked : box30498_0_gram38.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram36_right = true :=
  Tree.checkToFrom_split_eq box30498_0_gram38_run box30498_0_gram38_left_eq box30498_0_gram38_right_eq box30498_0_gram39_checked box30498_0_gram40_checked

def box30498_0_gram36 : Tree 12 := .split 1 0xb7a5 2 10 (-73155953377515) box30498_0_gram37 box30498_0_gram38
private theorem box30498_0_gram36_checked : box30498_0_gram36.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram32_right = true :=
  Tree.checkToFrom_split_eq box30498_0_gram36_run box30498_0_gram36_left_eq box30498_0_gram36_right_eq box30498_0_gram37_checked box30498_0_gram38_checked

def box30498_0_gram32 : Tree 12 := .split 1 0x76a2 5 10 (79918759240296) box30498_0_gram33 box30498_0_gram36
private theorem box30498_0_gram32_checked : box30498_0_gram32.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram26_right = true :=
  Tree.checkToFrom_split_eq box30498_0_gram32_run box30498_0_gram32_left_eq box30498_0_gram32_right_eq box30498_0_gram33_checked box30498_0_gram36_checked

def box30498_0_gram26 : Tree 12 := .split 0 0x0 2 10 (-85065168438236) box30498_0_gram27 box30498_0_gram32
private theorem box30498_0_gram26_checked : box30498_0_gram26.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram14_right = true :=
  Tree.checkToFrom_split_eq box30498_0_gram26_run box30498_0_gram26_left_eq box30498_0_gram26_right_eq box30498_0_gram27_checked box30498_0_gram32_checked

def box30498_0_gram14 : Tree 12 := .split 2 0x76a2a082 5 10 (57815798851501) box30498_0_gram15 box30498_0_gram26
private theorem box30498_0_gram14_checked : box30498_0_gram14.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram13_left = true :=
  Tree.checkToFrom_split_eq box30498_0_gram14_run box30498_0_gram14_left_eq box30498_0_gram14_right_eq box30498_0_gram15_checked box30498_0_gram26_checked

private def box30498_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram13_right.bind (run row30498Orientation.signs 16 0x65a7a27676a250a2a27676a270a6a27676a2a082a27676a28762a27676a2a062))).map Grid.toRows)
private def box30498_0_gram41_run0 : Option (Grid 12) := box30498_0_gram41_run0Rows.map Grid.ofRows
private theorem box30498_0_gram41_run0_eq : (box30498_0_gram13_right.bind (run row30498Orientation.signs 16 0x65a7a27676a250a2a27676a270a6a27676a2a082a27676a28762a27676a2a062)) = box30498_0_gram41_run0 := by decide +kernel

private theorem box30498_0_gram41_run : box30498_0_gram13_right.bind (run row30498Orientation.signs 16 0x65a7a27676a250a2a27676a270a6a27676a2a082a27676a28762a27676a2a062) = box30498_0_gram41_run0 :=
  box30498_0_gram41_run0_eq

private def box30498_0_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram41_run0 0 0 5 10 (57815798851501) false).map Grid.toRows)
private def box30498_0_gram41_left : Option (Grid 12) := box30498_0_gram41_leftRows.map Grid.ofRows
private theorem box30498_0_gram41_left_eq : splitChild? row30498Orientation.signs box30498_0_gram41_run0 0 0 5 10 (57815798851501) false = box30498_0_gram41_left := by decide +kernel

private def box30498_0_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram41_run0 0 0 5 10 (57815798851501) true).map Grid.toRows)
private def box30498_0_gram41_right : Option (Grid 12) := box30498_0_gram41_rightRows.map Grid.ofRows
private theorem box30498_0_gram41_right_eq : splitChild? row30498Orientation.signs box30498_0_gram41_run0 0 0 5 10 (57815798851501) true = box30498_0_gram41_right := by decide +kernel

private def box30498_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram41_left.bind (run row30498Orientation.signs 32 0xb75454a2b79154714251a541421054b791b7b49774a540a5b76591747562a1525471b761712076a265a270a27562615254a12150b7a6a27676a265a250a2a082a15265a02150))).map Grid.toRows)
private def box30498_0_gram42_run0 : Option (Grid 12) := box30498_0_gram42_run0Rows.map Grid.ofRows
private theorem box30498_0_gram42_run0_eq : (box30498_0_gram41_left.bind (run row30498Orientation.signs 32 0xb75454a2b79154714251a541421054b791b7b49774a540a5b76591747562a1525471b761712076a265a270a27562615254a12150b7a6a27676a265a250a2a082a15265a02150)) = box30498_0_gram42_run0 := by decide +kernel

private def box30498_0_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram42_run0.bind (run row30498Orientation.signs 3 0xb75454a2b791))).map Grid.toRows)
private def box30498_0_gram42_run32 : Option (Grid 12) := box30498_0_gram42_run32Rows.map Grid.ofRows
private theorem box30498_0_gram42_run32_eq : (box30498_0_gram42_run0.bind (run row30498Orientation.signs 3 0xb75454a2b791)) = box30498_0_gram42_run32 := by decide +kernel

private theorem box30498_0_gram42_run : box30498_0_gram41_left.bind (run row30498Orientation.signs 35 0xb75454a2b79154714251a541421054b791b7b49774a540a5b76591747562a1525471b761712076a265a270a27562615254a12150b7a6a27676a265a250a2a082a15265a02150) = box30498_0_gram42_run32 :=
  run_from_eq row30498Orientation.signs 32 3 0xb75454a2b79154714251a541421054b791b7b49774a540a5b76591747562a1525471b761712076a265a270a27562615254a12150b7a6a27676a265a250a2a082a15265a02150 box30498_0_gram42_run0_eq (box30498_0_gram42_run32_eq)

def box30498_0_gram42 : Tree 12 := .close 35 0xb75454a2b79154714251a541421054b791b7b49774a540a5b76591747562a1525471b761712076a265a270a27562615254a12150b7a6a27676a265a250a2a082a15265a02150
private theorem box30498_0_gram42_checked : box30498_0_gram42.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram41_left = true :=
  Tree.checkToFrom_close_eq box30498_0_gram42_run (by decide +kernel)

private def box30498_0_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram41_right.bind (run row30498Orientation.signs 15 0xa1207120b7627562b0522150a276b265807387a276a265a270a250a2a082))).map Grid.toRows)
private def box30498_0_gram43_run0 : Option (Grid 12) := box30498_0_gram43_run0Rows.map Grid.ofRows
private theorem box30498_0_gram43_run0_eq : (box30498_0_gram41_right.bind (run row30498Orientation.signs 15 0xa1207120b7627562b0522150a276b265807387a276a265a270a250a2a082)) = box30498_0_gram43_run0 := by decide +kernel

private theorem box30498_0_gram43_run : box30498_0_gram41_right.bind (run row30498Orientation.signs 15 0xa1207120b7627562b0522150a276b265807387a276a265a270a250a2a082) = box30498_0_gram43_run0 :=
  box30498_0_gram43_run0_eq

private def box30498_0_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram43_run0 0 0 5 10 (79918759240296) false).map Grid.toRows)
private def box30498_0_gram43_left : Option (Grid 12) := box30498_0_gram43_leftRows.map Grid.ofRows
private theorem box30498_0_gram43_left_eq : splitChild? row30498Orientation.signs box30498_0_gram43_run0 0 0 5 10 (79918759240296) false = box30498_0_gram43_left := by decide +kernel

private def box30498_0_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram43_run0 0 0 5 10 (79918759240296) true).map Grid.toRows)
private def box30498_0_gram43_right : Option (Grid 12) := box30498_0_gram43_rightRows.map Grid.ofRows
private theorem box30498_0_gram43_right_eq : splitChild? row30498Orientation.signs box30498_0_gram43_run0 0 0 5 10 (79918759240296) true = box30498_0_gram43_right := by decide +kernel

private def box30498_0_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram43_left.bind (run row30498Orientation.signs 6 0xa54154b7b497b76565a2a152))).map Grid.toRows)
private def box30498_0_gram44_run0 : Option (Grid 12) := box30498_0_gram44_run0Rows.map Grid.ofRows
private theorem box30498_0_gram44_run0_eq : (box30498_0_gram43_left.bind (run row30498Orientation.signs 6 0xa54154b7b497b76565a2a152)) = box30498_0_gram44_run0 := by decide +kernel

private theorem box30498_0_gram44_run : box30498_0_gram43_left.bind (run row30498Orientation.signs 6 0xa54154b7b497b76565a2a152) = box30498_0_gram44_run0 :=
  box30498_0_gram44_run0_eq

def box30498_0_gram44 : Tree 12 := .close 6 0xa54154b7b497b76565a2a152
private theorem box30498_0_gram44_checked : box30498_0_gram44.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram43_left = true :=
  Tree.checkToFrom_close_eq box30498_0_gram44_run (by decide +kernel)

private def box30498_0_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_gram43_right.bind (run row30498Orientation.signs 20 0xb0a5a0b4b0a450a4b0a2a082ba62b471405140ba54b7b49782a5ba75b765b265b06575a265a250a2))).map Grid.toRows)
private def box30498_0_gram45_run0 : Option (Grid 12) := box30498_0_gram45_run0Rows.map Grid.ofRows
private theorem box30498_0_gram45_run0_eq : (box30498_0_gram43_right.bind (run row30498Orientation.signs 20 0xb0a5a0b4b0a450a4b0a2a082ba62b471405140ba54b7b49782a5ba75b765b265b06575a265a250a2)) = box30498_0_gram45_run0 := by decide +kernel

private theorem box30498_0_gram45_run : box30498_0_gram43_right.bind (run row30498Orientation.signs 20 0xb0a5a0b4b0a450a4b0a2a082ba62b471405140ba54b7b49782a5ba75b765b265b06575a265a250a2) = box30498_0_gram45_run0 :=
  box30498_0_gram45_run0_eq

def box30498_0_gram45 : Tree 12 := .close 20 0xb0a5a0b4b0a450a4b0a2a082ba62b471405140ba54b7b49782a5ba75b765b265b06575a265a250a2
private theorem box30498_0_gram45_checked : box30498_0_gram45.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram43_right = true :=
  Tree.checkToFrom_close_eq box30498_0_gram45_run (by decide +kernel)

def box30498_0_gram43 : Tree 12 := .split 15 0xa1207120b7627562b0522150a276b265807387a276a265a270a250a2a082 5 10 (79918759240296) box30498_0_gram44 box30498_0_gram45
private theorem box30498_0_gram43_checked : box30498_0_gram43.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram41_right = true :=
  Tree.checkToFrom_split_eq box30498_0_gram43_run box30498_0_gram43_left_eq box30498_0_gram43_right_eq box30498_0_gram44_checked box30498_0_gram45_checked

def box30498_0_gram41 : Tree 12 := .split 16 0x65a7a27676a250a2a27676a270a6a27676a2a082a27676a28762a27676a2a062 5 10 (57815798851501) box30498_0_gram42 box30498_0_gram43
private theorem box30498_0_gram41_checked : box30498_0_gram41.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram13_right = true :=
  Tree.checkToFrom_split_eq box30498_0_gram41_run box30498_0_gram41_left_eq box30498_0_gram41_right_eq box30498_0_gram42_checked box30498_0_gram43_checked

def box30498_0_gram13 : Tree 12 := .split 0 0x0 2 10 (-61246738316794) box30498_0_gram14 box30498_0_gram41
theorem box30498_0_gram13_checked : box30498_0_gram13.checkToFrom row30498Orientation.signs (fun _ => false) box30498_0_gram12_left = true :=
  Tree.checkToFrom_split_eq box30498_0_gram13_run box30498_0_gram13_left_eq box30498_0_gram13_right_eq box30498_0_gram14_checked box30498_0_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
