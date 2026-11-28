module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box04.Bounds

/-! # Gram checks for row 30498 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram5_left.bind (run row30498Orientation.signs 1 0xa082))).map Grid.toRows)
private def box30498_4_gram6_run0 : Option (Grid 12) := box30498_4_gram6_run0Rows.map Grid.ofRows
private theorem box30498_4_gram6_run0_eq : (box30498_4_gram5_left.bind (run row30498Orientation.signs 1 0xa082)) = box30498_4_gram6_run0 := by decide +kernel

private theorem box30498_4_gram6_run : box30498_4_gram5_left.bind (run row30498Orientation.signs 1 0xa082) = box30498_4_gram6_run0 :=
  box30498_4_gram6_run0_eq

private def box30498_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram6_run0 0 0 5 10 (59454850430669) false).map Grid.toRows)
private def box30498_4_gram6_left : Option (Grid 12) := box30498_4_gram6_leftRows.map Grid.ofRows
private theorem box30498_4_gram6_left_eq : splitChild? row30498Orientation.signs box30498_4_gram6_run0 0 0 5 10 (59454850430669) false = box30498_4_gram6_left := by decide +kernel

private def box30498_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram6_run0 0 0 5 10 (59454850430669) true).map Grid.toRows)
private def box30498_4_gram6_right : Option (Grid 12) := box30498_4_gram6_rightRows.map Grid.ofRows
private theorem box30498_4_gram6_right_eq : splitChild? row30498Orientation.signs box30498_4_gram6_run0 0 0 5 10 (59454850430669) true = box30498_4_gram6_right := by decide +kernel

private theorem box30498_4_gram7_run : box30498_4_gram6_left.bind (run row30498Orientation.signs 0 0x0) = box30498_4_gram6_left :=
  run_from_zero row30498Orientation.signs 0 box30498_4_gram6_left

private def box30498_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram6_left 0 0 2 10 (-88303735957386) false).map Grid.toRows)
private def box30498_4_gram7_left : Option (Grid 12) := box30498_4_gram7_leftRows.map Grid.ofRows
private theorem box30498_4_gram7_left_eq : splitChild? row30498Orientation.signs box30498_4_gram6_left 0 0 2 10 (-88303735957386) false = box30498_4_gram7_left := by decide +kernel

private def box30498_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram6_left 0 0 2 10 (-88303735957386) true).map Grid.toRows)
private def box30498_4_gram7_right : Option (Grid 12) := box30498_4_gram7_rightRows.map Grid.ofRows
private theorem box30498_4_gram7_right_eq : splitChild? row30498Orientation.signs box30498_4_gram6_left 0 0 2 10 (-88303735957386) true = box30498_4_gram7_right := by decide +kernel

private def box30498_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram7_left.bind (run row30498Orientation.signs 9 0x756265a270a2a07265a770a676a2a082a072))).map Grid.toRows)
private def box30498_4_gram8_run0 : Option (Grid 12) := box30498_4_gram8_run0Rows.map Grid.ofRows
private theorem box30498_4_gram8_run0_eq : (box30498_4_gram7_left.bind (run row30498Orientation.signs 9 0x756265a270a2a07265a770a676a2a082a072)) = box30498_4_gram8_run0 := by decide +kernel

private theorem box30498_4_gram8_run : box30498_4_gram7_left.bind (run row30498Orientation.signs 9 0x756265a270a2a07265a770a676a2a082a072) = box30498_4_gram8_run0 :=
  box30498_4_gram8_run0_eq

private def box30498_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram8_run0 0 0 5 10 (38679895179289) false).map Grid.toRows)
private def box30498_4_gram8_left : Option (Grid 12) := box30498_4_gram8_leftRows.map Grid.ofRows
private theorem box30498_4_gram8_left_eq : splitChild? row30498Orientation.signs box30498_4_gram8_run0 0 0 5 10 (38679895179289) false = box30498_4_gram8_left := by decide +kernel

private def box30498_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram8_run0 0 0 5 10 (38679895179289) true).map Grid.toRows)
private def box30498_4_gram8_right : Option (Grid 12) := box30498_4_gram8_rightRows.map Grid.ofRows
private theorem box30498_4_gram8_right_eq : splitChild? row30498Orientation.signs box30498_4_gram8_run0 0 0 5 10 (38679895179289) true = box30498_4_gram8_right := by decide +kernel

private def box30498_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram8_left.bind (run row30498Orientation.signs 32 0x957697b596b59675b7659574756265b995b674a5967296b192a6a975a974957492749174615296b196715471421096b574a592a542a571a521a540a595749174a1546152547174a5547142a774a571a521a5a15454717120b762a152215054a850a8b7a5b2a5b26565a250a2))).map Grid.toRows)
private def box30498_4_gram9_run0 : Option (Grid 12) := box30498_4_gram9_run0Rows.map Grid.ofRows
private theorem box30498_4_gram9_run0_eq : (box30498_4_gram8_left.bind (run row30498Orientation.signs 32 0x957697b596b59675b7659574756265b995b674a5967296b192a6a975a974957492749174615296b196715471421096b574a592a542a571a521a540a595749174a1546152547174a5547142a774a571a521a5a15454717120b762a152215054a850a8b7a5b2a5b26565a250a2)) = box30498_4_gram9_run0 := by decide +kernel

private def box30498_4_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram9_run0.bind (run row30498Orientation.signs 22 0x957697b596b59675b7659574756265b995b674a5967296b192a6a975a974957492749174615296b196715471))).map Grid.toRows)
private def box30498_4_gram9_run32 : Option (Grid 12) := box30498_4_gram9_run32Rows.map Grid.ofRows
private theorem box30498_4_gram9_run32_eq : (box30498_4_gram9_run0.bind (run row30498Orientation.signs 22 0x957697b596b59675b7659574756265b995b674a5967296b192a6a975a974957492749174615296b196715471)) = box30498_4_gram9_run32 := by decide +kernel

private theorem box30498_4_gram9_run : box30498_4_gram8_left.bind (run row30498Orientation.signs 54 0x957697b596b59675b7659574756265b995b674a5967296b192a6a975a974957492749174615296b196715471421096b574a592a542a571a521a540a595749174a1546152547174a5547142a774a571a521a5a15454717120b762a152215054a850a8b7a5b2a5b26565a250a2) = box30498_4_gram9_run32 :=
  run_from_eq row30498Orientation.signs 32 22 0x957697b596b59675b7659574756265b995b674a5967296b192a6a975a974957492749174615296b196715471421096b574a592a542a571a521a540a595749174a1546152547174a5547142a774a571a521a5a15454717120b762a152215054a850a8b7a5b2a5b26565a250a2 box30498_4_gram9_run0_eq (box30498_4_gram9_run32_eq)

def box30498_4_gram9 : Tree 12 := .close 54 0x957697b596b59675b7659574756265b995b674a5967296b192a6a975a974957492749174615296b196715471421096b574a592a542a571a521a540a595749174a1546152547174a5547142a774a571a521a5a15454717120b762a152215054a850a8b7a5b2a5b26565a250a2
private theorem box30498_4_gram9_checked : box30498_4_gram9.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box30498_4_gram9_run (by decide +kernel)

private def box30498_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram8_right.bind (run row30498Orientation.signs 5 0xb7627562b7a5b2a565a2))).map Grid.toRows)
private def box30498_4_gram10_run0 : Option (Grid 12) := box30498_4_gram10_run0Rows.map Grid.ofRows
private theorem box30498_4_gram10_run0_eq : (box30498_4_gram8_right.bind (run row30498Orientation.signs 5 0xb7627562b7a5b2a565a2)) = box30498_4_gram10_run0 := by decide +kernel

private theorem box30498_4_gram10_run : box30498_4_gram8_right.bind (run row30498Orientation.signs 5 0xb7627562b7a5b2a565a2) = box30498_4_gram10_run0 :=
  box30498_4_gram10_run0_eq

private def box30498_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram10_run0 0 0 2 10 (-100036868628965) false).map Grid.toRows)
private def box30498_4_gram10_left : Option (Grid 12) := box30498_4_gram10_leftRows.map Grid.ofRows
private theorem box30498_4_gram10_left_eq : splitChild? row30498Orientation.signs box30498_4_gram10_run0 0 0 2 10 (-100036868628965) false = box30498_4_gram10_left := by decide +kernel

private def box30498_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram10_run0 0 0 2 10 (-100036868628965) true).map Grid.toRows)
private def box30498_4_gram10_right : Option (Grid 12) := box30498_4_gram10_rightRows.map Grid.ofRows
private theorem box30498_4_gram10_right_eq : splitChild? row30498Orientation.signs box30498_4_gram10_run0 0 0 2 10 (-100036868628965) true = box30498_4_gram10_right := by decide +kernel

private def box30498_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram10_left.bind (run row30498Orientation.signs 25 0xa05454714051712040a8549784a5217571b470a250a2a0827562712095b754b7b49782a5b475b76576a265a270a2a082a072))).map Grid.toRows)
private def box30498_4_gram11_run0 : Option (Grid 12) := box30498_4_gram11_run0Rows.map Grid.ofRows
private theorem box30498_4_gram11_run0_eq : (box30498_4_gram10_left.bind (run row30498Orientation.signs 25 0xa05454714051712040a8549784a5217571b470a250a2a0827562712095b754b7b49782a5b475b76576a265a270a2a082a072)) = box30498_4_gram11_run0 := by decide +kernel

private theorem box30498_4_gram11_run : box30498_4_gram10_left.bind (run row30498Orientation.signs 25 0xa05454714051712040a8549784a5217571b470a250a2a0827562712095b754b7b49782a5b475b76576a265a270a2a082a072) = box30498_4_gram11_run0 :=
  box30498_4_gram11_run0_eq

def box30498_4_gram11 : Tree 12 := .close 25 0xa05454714051712040a8549784a5217571b470a250a2a0827562712095b754b7b49782a5b475b76576a265a270a2a082a072
private theorem box30498_4_gram11_checked : box30498_4_gram11.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box30498_4_gram11_run (by decide +kernel)

private def box30498_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram10_right.bind (run row30498Orientation.signs 18 0x917571b491a4712095b7b497a975b7657562a152215095b7b475b76576a265a270a250a2))).map Grid.toRows)
private def box30498_4_gram12_run0 : Option (Grid 12) := box30498_4_gram12_run0Rows.map Grid.ofRows
private theorem box30498_4_gram12_run0_eq : (box30498_4_gram10_right.bind (run row30498Orientation.signs 18 0x917571b491a4712095b7b497a975b7657562a152215095b7b475b76576a265a270a250a2)) = box30498_4_gram12_run0 := by decide +kernel

private theorem box30498_4_gram12_run : box30498_4_gram10_right.bind (run row30498Orientation.signs 18 0x917571b491a4712095b7b497a975b7657562a152215095b7b475b76576a265a270a250a2) = box30498_4_gram12_run0 :=
  box30498_4_gram12_run0_eq

def box30498_4_gram12 : Tree 12 := .close 18 0x917571b491a4712095b7b497a975b7657562a152215095b7b475b76576a265a270a250a2
private theorem box30498_4_gram12_checked : box30498_4_gram12.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box30498_4_gram12_run (by decide +kernel)

def box30498_4_gram10 : Tree 12 := .split 5 0xb7627562b7a5b2a565a2 2 10 (-100036868628965) box30498_4_gram11 box30498_4_gram12
private theorem box30498_4_gram10_checked : box30498_4_gram10.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box30498_4_gram10_run box30498_4_gram10_left_eq box30498_4_gram10_right_eq box30498_4_gram11_checked box30498_4_gram12_checked

def box30498_4_gram8 : Tree 12 := .split 9 0x756265a270a2a07265a770a676a2a082a072 5 10 (38679895179289) box30498_4_gram9 box30498_4_gram10
private theorem box30498_4_gram8_checked : box30498_4_gram8.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram7_left = true :=
  Tree.checkToFrom_split_eq box30498_4_gram8_run box30498_4_gram8_left_eq box30498_4_gram8_right_eq box30498_4_gram9_checked box30498_4_gram10_checked

private def box30498_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram7_right.bind (run row30498Orientation.signs 6 0xa152215065a776a250a2a062))).map Grid.toRows)
private def box30498_4_gram13_run0 : Option (Grid 12) := box30498_4_gram13_run0Rows.map Grid.ofRows
private theorem box30498_4_gram13_run0_eq : (box30498_4_gram7_right.bind (run row30498Orientation.signs 6 0xa152215065a776a250a2a062)) = box30498_4_gram13_run0 := by decide +kernel

private theorem box30498_4_gram13_run : box30498_4_gram7_right.bind (run row30498Orientation.signs 6 0xa152215065a776a250a2a062) = box30498_4_gram13_run0 :=
  box30498_4_gram13_run0_eq

private def box30498_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram13_run0 0 0 5 10 (38679895179289) false).map Grid.toRows)
private def box30498_4_gram13_left : Option (Grid 12) := box30498_4_gram13_leftRows.map Grid.ofRows
private theorem box30498_4_gram13_left_eq : splitChild? row30498Orientation.signs box30498_4_gram13_run0 0 0 5 10 (38679895179289) false = box30498_4_gram13_left := by decide +kernel

private def box30498_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram13_run0 0 0 5 10 (38679895179289) true).map Grid.toRows)
private def box30498_4_gram13_right : Option (Grid 12) := box30498_4_gram13_rightRows.map Grid.ofRows
private theorem box30498_4_gram13_right_eq : splitChild? row30498Orientation.signs box30498_4_gram13_run0 0 0 5 10 (38679895179289) true = box30498_4_gram13_right := by decide +kernel

private def box30498_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram13_left.bind (run row30498Orientation.signs 29 0x615274a571a521a540a5a154547174a571a5a1545471712074a521a5a15470a2a082a072b76254717120b2a582a521a570a5a15465a250a254a1))).map Grid.toRows)
private def box30498_4_gram14_run0 : Option (Grid 12) := box30498_4_gram14_run0Rows.map Grid.ofRows
private theorem box30498_4_gram14_run0_eq : (box30498_4_gram13_left.bind (run row30498Orientation.signs 29 0x615274a571a521a540a5a154547174a571a5a1545471712074a521a5a15470a2a082a072b76254717120b2a582a521a570a5a15465a250a254a1)) = box30498_4_gram14_run0 := by decide +kernel

private theorem box30498_4_gram14_run : box30498_4_gram13_left.bind (run row30498Orientation.signs 29 0x615274a571a521a540a5a154547174a571a5a1545471712074a521a5a15470a2a082a072b76254717120b2a582a521a570a5a15465a250a254a1) = box30498_4_gram14_run0 :=
  box30498_4_gram14_run0_eq

private def box30498_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram14_run0 0 0 2 10 (-76570603285807) false).map Grid.toRows)
private def box30498_4_gram14_left : Option (Grid 12) := box30498_4_gram14_leftRows.map Grid.ofRows
private theorem box30498_4_gram14_left_eq : splitChild? row30498Orientation.signs box30498_4_gram14_run0 0 0 2 10 (-76570603285807) false = box30498_4_gram14_left := by decide +kernel

private def box30498_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram14_run0 0 0 2 10 (-76570603285807) true).map Grid.toRows)
private def box30498_4_gram14_right : Option (Grid 12) := box30498_4_gram14_rightRows.map Grid.ofRows
private theorem box30498_4_gram14_right_eq : splitChild? row30498Orientation.signs box30498_4_gram14_run0 0 0 2 10 (-76570603285807) true = box30498_4_gram14_right := by decide +kernel

private def box30498_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram14_left.bind (run row30498Orientation.signs 26 0x754154b971b995b791b7b49797b574a5b475b175b765b794957491747562b4715471b761712074a576a275a265a270a2a0825471))).map Grid.toRows)
private def box30498_4_gram15_run0 : Option (Grid 12) := box30498_4_gram15_run0Rows.map Grid.ofRows
private theorem box30498_4_gram15_run0_eq : (box30498_4_gram14_left.bind (run row30498Orientation.signs 26 0x754154b971b995b791b7b49797b574a5b475b175b765b794957491747562b4715471b761712074a576a275a265a270a2a0825471)) = box30498_4_gram15_run0 := by decide +kernel

private theorem box30498_4_gram15_run : box30498_4_gram14_left.bind (run row30498Orientation.signs 26 0x754154b971b995b791b7b49797b574a5b475b175b765b794957491747562b4715471b761712074a576a275a265a270a2a0825471) = box30498_4_gram15_run0 :=
  box30498_4_gram15_run0_eq

def box30498_4_gram15 : Tree 12 := .close 26 0x754154b971b995b791b7b49797b574a5b475b175b765b794957491747562b4715471b761712074a576a275a265a270a2a0825471
private theorem box30498_4_gram15_checked : box30498_4_gram15.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box30498_4_gram15_run (by decide +kernel)

private def box30498_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram14_right.bind (run row30498Orientation.signs 32 0x54b995b7b497b7a674a5ba75b475b79495745471b761712074a5b47554a270a2a0827562ba526152b7617120421074a582a542a521a540a5b26576a275a265a270a250a2a0724210))).map Grid.toRows)
private def box30498_4_gram16_run0 : Option (Grid 12) := box30498_4_gram16_run0Rows.map Grid.ofRows
private theorem box30498_4_gram16_run0_eq : (box30498_4_gram14_right.bind (run row30498Orientation.signs 32 0x54b995b7b497b7a674a5ba75b475b79495745471b761712074a5b47554a270a2a0827562ba526152b7617120421074a582a542a521a540a5b26576a275a265a270a250a2a0724210)) = box30498_4_gram16_run0 := by decide +kernel

private def box30498_4_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram16_run0.bind (run row30498Orientation.signs 4 0x54b995b7b497b7a6))).map Grid.toRows)
private def box30498_4_gram16_run32 : Option (Grid 12) := box30498_4_gram16_run32Rows.map Grid.ofRows
private theorem box30498_4_gram16_run32_eq : (box30498_4_gram16_run0.bind (run row30498Orientation.signs 4 0x54b995b7b497b7a6)) = box30498_4_gram16_run32 := by decide +kernel

private theorem box30498_4_gram16_run : box30498_4_gram14_right.bind (run row30498Orientation.signs 36 0x54b995b7b497b7a674a5ba75b475b79495745471b761712074a5b47554a270a2a0827562ba526152b7617120421074a582a542a521a540a5b26576a275a265a270a250a2a0724210) = box30498_4_gram16_run32 :=
  run_from_eq row30498Orientation.signs 32 4 0x54b995b7b497b7a674a5ba75b475b79495745471b761712074a5b47554a270a2a0827562ba526152b7617120421074a582a542a521a540a5b26576a275a265a270a250a2a0724210 box30498_4_gram16_run0_eq (box30498_4_gram16_run32_eq)

def box30498_4_gram16 : Tree 12 := .close 36 0x54b995b7b497b7a674a5ba75b475b79495745471b761712074a5b47554a270a2a0827562ba526152b7617120421074a582a542a521a540a5b26576a275a265a270a250a2a0724210
private theorem box30498_4_gram16_checked : box30498_4_gram16.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box30498_4_gram16_run (by decide +kernel)

def box30498_4_gram14 : Tree 12 := .split 29 0x615274a571a521a540a5a154547174a571a5a1545471712074a521a5a15470a2a082a072b76254717120b2a582a521a570a5a15465a250a254a1 2 10 (-76570603285807) box30498_4_gram15 box30498_4_gram16
private theorem box30498_4_gram14_checked : box30498_4_gram14.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram13_left = true :=
  Tree.checkToFrom_split_eq box30498_4_gram14_run box30498_4_gram14_left_eq box30498_4_gram14_right_eq box30498_4_gram15_checked box30498_4_gram16_checked

private def box30498_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram13_right.bind (run row30498Orientation.signs 9 0x70a5a154a072615254a170a575a265a2a152))).map Grid.toRows)
private def box30498_4_gram17_run0 : Option (Grid 12) := box30498_4_gram17_run0Rows.map Grid.ofRows
private theorem box30498_4_gram17_run0_eq : (box30498_4_gram13_right.bind (run row30498Orientation.signs 9 0x70a5a154a072615254a170a575a265a2a152)) = box30498_4_gram17_run0 := by decide +kernel

private theorem box30498_4_gram17_run : box30498_4_gram13_right.bind (run row30498Orientation.signs 9 0x70a5a154a072615254a170a575a265a2a152) = box30498_4_gram17_run0 :=
  box30498_4_gram17_run0_eq

private def box30498_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram17_run0 0 0 2 10 (-76570603285807) false).map Grid.toRows)
private def box30498_4_gram17_left : Option (Grid 12) := box30498_4_gram17_leftRows.map Grid.ofRows
private theorem box30498_4_gram17_left_eq : splitChild? row30498Orientation.signs box30498_4_gram17_run0 0 0 2 10 (-76570603285807) false = box30498_4_gram17_left := by decide +kernel

private def box30498_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram17_run0 0 0 2 10 (-76570603285807) true).map Grid.toRows)
private def box30498_4_gram17_right : Option (Grid 12) := box30498_4_gram17_rightRows.map Grid.ofRows
private theorem box30498_4_gram17_right_eq : splitChild? row30498Orientation.signs box30498_4_gram17_run0 0 0 2 10 (-76570603285807) true = box30498_4_gram17_right := by decide +kernel

private def box30498_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram17_left.bind (run row30498Orientation.signs 28 0xb975b7949574b754b4715471b761712095b7b49774a521a5b475b765a154b76275626152547121507120b26576a275a265a270a250a2a082))).map Grid.toRows)
private def box30498_4_gram18_run0 : Option (Grid 12) := box30498_4_gram18_run0Rows.map Grid.ofRows
private theorem box30498_4_gram18_run0_eq : (box30498_4_gram17_left.bind (run row30498Orientation.signs 28 0xb975b7949574b754b4715471b761712095b7b49774a521a5b475b765a154b76275626152547121507120b26576a275a265a270a250a2a082)) = box30498_4_gram18_run0 := by decide +kernel

private theorem box30498_4_gram18_run : box30498_4_gram17_left.bind (run row30498Orientation.signs 28 0xb975b7949574b754b4715471b761712095b7b49774a521a5b475b765a154b76275626152547121507120b26576a275a265a270a250a2a082) = box30498_4_gram18_run0 :=
  box30498_4_gram18_run0_eq

def box30498_4_gram18 : Tree 12 := .close 28 0xb975b7949574b754b4715471b761712095b7b49774a521a5b475b765a154b76275626152547121507120b26576a275a265a270a250a2a082
private theorem box30498_4_gram18_checked : box30498_4_gram18.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box30498_4_gram18_run (by decide +kernel)

private def box30498_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram17_right.bind (run row30498Orientation.signs 32 0xb75454a254714251a541421054b7b49774a540a5b795b7949574547195b774a5b475b765b76275625471b7616150712021a5b26576a275a265a270a250a2a072a152))).map Grid.toRows)
private def box30498_4_gram19_run0 : Option (Grid 12) := box30498_4_gram19_run0Rows.map Grid.ofRows
private theorem box30498_4_gram19_run0_eq : (box30498_4_gram17_right.bind (run row30498Orientation.signs 32 0xb75454a254714251a541421054b7b49774a540a5b795b7949574547195b774a5b475b765b76275625471b7616150712021a5b26576a275a265a270a250a2a072a152)) = box30498_4_gram19_run0 := by decide +kernel

private def box30498_4_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram19_run0.bind (run row30498Orientation.signs 1 0xb754))).map Grid.toRows)
private def box30498_4_gram19_run32 : Option (Grid 12) := box30498_4_gram19_run32Rows.map Grid.ofRows
private theorem box30498_4_gram19_run32_eq : (box30498_4_gram19_run0.bind (run row30498Orientation.signs 1 0xb754)) = box30498_4_gram19_run32 := by decide +kernel

private theorem box30498_4_gram19_run : box30498_4_gram17_right.bind (run row30498Orientation.signs 33 0xb75454a254714251a541421054b7b49774a540a5b795b7949574547195b774a5b475b765b76275625471b7616150712021a5b26576a275a265a270a250a2a072a152) = box30498_4_gram19_run32 :=
  run_from_eq row30498Orientation.signs 32 1 0xb75454a254714251a541421054b7b49774a540a5b795b7949574547195b774a5b475b765b76275625471b7616150712021a5b26576a275a265a270a250a2a072a152 box30498_4_gram19_run0_eq (box30498_4_gram19_run32_eq)

def box30498_4_gram19 : Tree 12 := .close 33 0xb75454a254714251a541421054b7b49774a540a5b795b7949574547195b774a5b475b765b76275625471b7616150712021a5b26576a275a265a270a250a2a072a152
private theorem box30498_4_gram19_checked : box30498_4_gram19.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box30498_4_gram19_run (by decide +kernel)

def box30498_4_gram17 : Tree 12 := .split 9 0x70a5a154a072615254a170a575a265a2a152 2 10 (-76570603285807) box30498_4_gram18 box30498_4_gram19
private theorem box30498_4_gram17_checked : box30498_4_gram17.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram13_right = true :=
  Tree.checkToFrom_split_eq box30498_4_gram17_run box30498_4_gram17_left_eq box30498_4_gram17_right_eq box30498_4_gram18_checked box30498_4_gram19_checked

def box30498_4_gram13 : Tree 12 := .split 6 0xa152215065a776a250a2a062 5 10 (38679895179289) box30498_4_gram14 box30498_4_gram17
private theorem box30498_4_gram13_checked : box30498_4_gram13.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box30498_4_gram13_run box30498_4_gram13_left_eq box30498_4_gram13_right_eq box30498_4_gram14_checked box30498_4_gram17_checked

def box30498_4_gram7 : Tree 12 := .split 0 0x0 2 10 (-88303735957386) box30498_4_gram8 box30498_4_gram13
private theorem box30498_4_gram7_checked : box30498_4_gram7.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box30498_4_gram7_run box30498_4_gram7_left_eq box30498_4_gram7_right_eq box30498_4_gram8_checked box30498_4_gram13_checked

private theorem box30498_4_gram20_run : box30498_4_gram6_right.bind (run row30498Orientation.signs 0 0x0) = box30498_4_gram6_right :=
  run_from_zero row30498Orientation.signs 0 box30498_4_gram6_right

private def box30498_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram6_right 0 0 2 10 (-88303735957386) false).map Grid.toRows)
private def box30498_4_gram20_left : Option (Grid 12) := box30498_4_gram20_leftRows.map Grid.ofRows
private theorem box30498_4_gram20_left_eq : splitChild? row30498Orientation.signs box30498_4_gram6_right 0 0 2 10 (-88303735957386) false = box30498_4_gram20_left := by decide +kernel

private def box30498_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram6_right 0 0 2 10 (-88303735957386) true).map Grid.toRows)
private def box30498_4_gram20_right : Option (Grid 12) := box30498_4_gram20_rightRows.map Grid.ofRows
private theorem box30498_4_gram20_right_eq : splitChild? row30498Orientation.signs box30498_4_gram6_right 0 0 2 10 (-88303735957386) true = box30498_4_gram20_right := by decide +kernel

private def box30498_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram20_left.bind (run row30498Orientation.signs 7 0x50a2a072607270a676a2a082a072))).map Grid.toRows)
private def box30498_4_gram21_run0 : Option (Grid 12) := box30498_4_gram21_run0Rows.map Grid.ofRows
private theorem box30498_4_gram21_run0_eq : (box30498_4_gram20_left.bind (run row30498Orientation.signs 7 0x50a2a072607270a676a2a082a072)) = box30498_4_gram21_run0 := by decide +kernel

private theorem box30498_4_gram21_run : box30498_4_gram20_left.bind (run row30498Orientation.signs 7 0x50a2a072607270a676a2a082a072) = box30498_4_gram21_run0 :=
  box30498_4_gram21_run0_eq

private def box30498_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram21_run0 0 0 5 10 (80229805682048) false).map Grid.toRows)
private def box30498_4_gram21_left : Option (Grid 12) := box30498_4_gram21_leftRows.map Grid.ofRows
private theorem box30498_4_gram21_left_eq : splitChild? row30498Orientation.signs box30498_4_gram21_run0 0 0 5 10 (80229805682048) false = box30498_4_gram21_left := by decide +kernel

private def box30498_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram21_run0 0 0 5 10 (80229805682048) true).map Grid.toRows)
private def box30498_4_gram21_right : Option (Grid 12) := box30498_4_gram21_rightRows.map Grid.ofRows
private theorem box30498_4_gram21_right_eq : splitChild? row30498Orientation.signs box30498_4_gram21_run0 0 0 5 10 (80229805682048) true = box30498_4_gram21_right := by decide +kernel

private def box30498_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram21_left.bind (run row30498Orientation.signs 5 0xb76265a050a8b7a5b2a5))).map Grid.toRows)
private def box30498_4_gram22_run0 : Option (Grid 12) := box30498_4_gram22_run0Rows.map Grid.ofRows
private theorem box30498_4_gram22_run0_eq : (box30498_4_gram21_left.bind (run row30498Orientation.signs 5 0xb76265a050a8b7a5b2a5)) = box30498_4_gram22_run0 := by decide +kernel

private theorem box30498_4_gram22_run : box30498_4_gram21_left.bind (run row30498Orientation.signs 5 0xb76265a050a8b7a5b2a5) = box30498_4_gram22_run0 :=
  box30498_4_gram22_run0_eq

private def box30498_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram22_run0 0 0 2 10 (-100036868628965) false).map Grid.toRows)
private def box30498_4_gram22_left : Option (Grid 12) := box30498_4_gram22_leftRows.map Grid.ofRows
private theorem box30498_4_gram22_left_eq : splitChild? row30498Orientation.signs box30498_4_gram22_run0 0 0 2 10 (-100036868628965) false = box30498_4_gram22_left := by decide +kernel

private def box30498_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram22_run0 0 0 2 10 (-100036868628965) true).map Grid.toRows)
private def box30498_4_gram22_right : Option (Grid 12) := box30498_4_gram22_rightRows.map Grid.ofRows
private theorem box30498_4_gram22_right_eq : splitChild? row30498Orientation.signs box30498_4_gram22_run0 0 0 2 10 (-100036868628965) true = box30498_4_gram22_right := by decide +kernel

private def box30498_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram22_left.bind (run row30498Orientation.signs 22 0xa540541040ba5497b0a5a0b44051504140ba95b754b7b497ba62b7627562b052b2a6b2a576a265a250a2a072))).map Grid.toRows)
private def box30498_4_gram23_run0 : Option (Grid 12) := box30498_4_gram23_run0Rows.map Grid.ofRows
private theorem box30498_4_gram23_run0_eq : (box30498_4_gram22_left.bind (run row30498Orientation.signs 22 0xa540541040ba5497b0a5a0b44051504140ba95b754b7b497ba62b7627562b052b2a6b2a576a265a250a2a072)) = box30498_4_gram23_run0 := by decide +kernel

private theorem box30498_4_gram23_run : box30498_4_gram22_left.bind (run row30498Orientation.signs 22 0xa540541040ba5497b0a5a0b44051504140ba95b754b7b497ba62b7627562b052b2a6b2a576a265a250a2a072) = box30498_4_gram23_run0 :=
  box30498_4_gram23_run0_eq

def box30498_4_gram23 : Tree 12 := .close 22 0xa540541040ba5497b0a5a0b44051504140ba95b754b7b497ba62b7627562b052b2a6b2a576a265a250a2a072
private theorem box30498_4_gram23_checked : box30498_4_gram23.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box30498_4_gram23_run (by decide +kernel)

private def box30498_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram22_right.bind (run row30498Orientation.signs 27 0x751071a550a4a194719440515041549740a5a9759175712095b75497b76570a2a0827562215095b782a5b76576a275a265a250a2a072))).map Grid.toRows)
private def box30498_4_gram24_run0 : Option (Grid 12) := box30498_4_gram24_run0Rows.map Grid.ofRows
private theorem box30498_4_gram24_run0_eq : (box30498_4_gram22_right.bind (run row30498Orientation.signs 27 0x751071a550a4a194719440515041549740a5a9759175712095b75497b76570a2a0827562215095b782a5b76576a275a265a250a2a072)) = box30498_4_gram24_run0 := by decide +kernel

private theorem box30498_4_gram24_run : box30498_4_gram22_right.bind (run row30498Orientation.signs 27 0x751071a550a4a194719440515041549740a5a9759175712095b75497b76570a2a0827562215095b782a5b76576a275a265a250a2a072) = box30498_4_gram24_run0 :=
  box30498_4_gram24_run0_eq

def box30498_4_gram24 : Tree 12 := .close 27 0x751071a550a4a194719440515041549740a5a9759175712095b75497b76570a2a0827562215095b782a5b76576a275a265a250a2a072
private theorem box30498_4_gram24_checked : box30498_4_gram24.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box30498_4_gram24_run (by decide +kernel)

def box30498_4_gram22 : Tree 12 := .split 5 0xb76265a050a8b7a5b2a5 2 10 (-100036868628965) box30498_4_gram23 box30498_4_gram24
private theorem box30498_4_gram22_checked : box30498_4_gram22.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram21_left = true :=
  Tree.checkToFrom_split_eq box30498_4_gram22_run box30498_4_gram22_left_eq box30498_4_gram22_right_eq box30498_4_gram23_checked box30498_4_gram24_checked

private def box30498_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram21_right.bind (run row30498Orientation.signs 8 0x4051549795b7b497b762b052b7a5b2a5))).map Grid.toRows)
private def box30498_4_gram25_run0 : Option (Grid 12) := box30498_4_gram25_run0Rows.map Grid.ofRows
private theorem box30498_4_gram25_run0_eq : (box30498_4_gram21_right.bind (run row30498Orientation.signs 8 0x4051549795b7b497b762b052b7a5b2a5)) = box30498_4_gram25_run0 := by decide +kernel

private theorem box30498_4_gram25_run : box30498_4_gram21_right.bind (run row30498Orientation.signs 8 0x4051549795b7b497b762b052b7a5b2a5) = box30498_4_gram25_run0 :=
  box30498_4_gram25_run0_eq

private def box30498_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram25_run0 0 0 2 10 (-100036868628965) false).map Grid.toRows)
private def box30498_4_gram25_left : Option (Grid 12) := box30498_4_gram25_leftRows.map Grid.ofRows
private theorem box30498_4_gram25_left_eq : splitChild? row30498Orientation.signs box30498_4_gram25_run0 0 0 2 10 (-100036868628965) false = box30498_4_gram25_left := by decide +kernel

private def box30498_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram25_run0 0 0 2 10 (-100036868628965) true).map Grid.toRows)
private def box30498_4_gram25_right : Option (Grid 12) := box30498_4_gram25_rightRows.map Grid.ofRows
private theorem box30498_4_gram25_right_eq : splitChild? row30498Orientation.signs box30498_4_gram25_run0 0 0 2 10 (-100036868628965) true = box30498_4_gram25_right := by decide +kernel

private def box30498_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram25_left.bind (run row30498Orientation.signs 22 0x504154b7b49740a664756072b762541040ba50a8b2a6b2a5b0a576a265a2b0a250a2a0826082a072ba6282a0))).map Grid.toRows)
private def box30498_4_gram26_run0 : Option (Grid 12) := box30498_4_gram26_run0Rows.map Grid.ofRows
private theorem box30498_4_gram26_run0_eq : (box30498_4_gram25_left.bind (run row30498Orientation.signs 22 0x504154b7b49740a664756072b762541040ba50a8b2a6b2a5b0a576a265a2b0a250a2a0826082a072ba6282a0)) = box30498_4_gram26_run0 := by decide +kernel

private theorem box30498_4_gram26_run : box30498_4_gram25_left.bind (run row30498Orientation.signs 22 0x504154b7b49740a664756072b762541040ba50a8b2a6b2a5b0a576a265a2b0a250a2a0826082a072ba6282a0) = box30498_4_gram26_run0 :=
  box30498_4_gram26_run0_eq

def box30498_4_gram26 : Tree 12 := .close 22 0x504154b7b49740a664756072b762541040ba50a8b2a6b2a5b0a576a265a2b0a250a2a0826082a072ba6282a0
private theorem box30498_4_gram26_checked : box30498_4_gram26.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram25_left = true :=
  Tree.checkToFrom_close_eq box30498_4_gram26_run (by decide +kernel)

private def box30498_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram25_right.bind (run row30498Orientation.signs 29 0x40a660a4a0544051504154a064805410549784a540515041541040ba95b7b49754976072b762b052405150a895b7549776a275a250a2a072ba62))).map Grid.toRows)
private def box30498_4_gram27_run0 : Option (Grid 12) := box30498_4_gram27_run0Rows.map Grid.ofRows
private theorem box30498_4_gram27_run0_eq : (box30498_4_gram25_right.bind (run row30498Orientation.signs 29 0x40a660a4a0544051504154a064805410549784a540515041541040ba95b7b49754976072b762b052405150a895b7549776a275a250a2a072ba62)) = box30498_4_gram27_run0 := by decide +kernel

private theorem box30498_4_gram27_run : box30498_4_gram25_right.bind (run row30498Orientation.signs 29 0x40a660a4a0544051504154a064805410549784a540515041541040ba95b7b49754976072b762b052405150a895b7549776a275a250a2a072ba62) = box30498_4_gram27_run0 :=
  box30498_4_gram27_run0_eq

def box30498_4_gram27 : Tree 12 := .close 29 0x40a660a4a0544051504154a064805410549784a540515041541040ba95b7b49754976072b762b052405150a895b7549776a275a250a2a072ba62
private theorem box30498_4_gram27_checked : box30498_4_gram27.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram25_right = true :=
  Tree.checkToFrom_close_eq box30498_4_gram27_run (by decide +kernel)

def box30498_4_gram25 : Tree 12 := .split 8 0x4051549795b7b497b762b052b7a5b2a5 2 10 (-100036868628965) box30498_4_gram26 box30498_4_gram27
private theorem box30498_4_gram25_checked : box30498_4_gram25.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram21_right = true :=
  Tree.checkToFrom_split_eq box30498_4_gram25_run box30498_4_gram25_left_eq box30498_4_gram25_right_eq box30498_4_gram26_checked box30498_4_gram27_checked

def box30498_4_gram21 : Tree 12 := .split 7 0x50a2a072607270a676a2a082a072 5 10 (80229805682048) box30498_4_gram22 box30498_4_gram25
private theorem box30498_4_gram21_checked : box30498_4_gram21.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram20_left = true :=
  Tree.checkToFrom_split_eq box30498_4_gram21_run box30498_4_gram21_left_eq box30498_4_gram21_right_eq box30498_4_gram22_checked box30498_4_gram25_checked

private def box30498_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram20_right.bind (run row30498Orientation.signs 4 0xa072876242a776a2))).map Grid.toRows)
private def box30498_4_gram28_run0 : Option (Grid 12) := box30498_4_gram28_run0Rows.map Grid.ofRows
private theorem box30498_4_gram28_run0_eq : (box30498_4_gram20_right.bind (run row30498Orientation.signs 4 0xa072876242a776a2)) = box30498_4_gram28_run0 := by decide +kernel

private theorem box30498_4_gram28_run : box30498_4_gram20_right.bind (run row30498Orientation.signs 4 0xa072876242a776a2) = box30498_4_gram28_run0 :=
  box30498_4_gram28_run0_eq

private def box30498_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram28_run0 0 0 5 10 (80229805682048) false).map Grid.toRows)
private def box30498_4_gram28_left : Option (Grid 12) := box30498_4_gram28_leftRows.map Grid.ofRows
private theorem box30498_4_gram28_left_eq : splitChild? row30498Orientation.signs box30498_4_gram28_run0 0 0 5 10 (80229805682048) false = box30498_4_gram28_left := by decide +kernel

private def box30498_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram28_run0 0 0 5 10 (80229805682048) true).map Grid.toRows)
private def box30498_4_gram28_right : Option (Grid 12) := box30498_4_gram28_rightRows.map Grid.ofRows
private theorem box30498_4_gram28_right_eq : splitChild? row30498Orientation.signs box30498_4_gram28_run0 0 0 5 10 (80229805682048) true = box30498_4_gram28_right := by decide +kernel

private def box30498_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram28_left.bind (run row30498Orientation.signs 8 0x70a6a0826082b76265a7b7a5b2a582a5))).map Grid.toRows)
private def box30498_4_gram29_run0 : Option (Grid 12) := box30498_4_gram29_run0Rows.map Grid.ofRows
private theorem box30498_4_gram29_run0_eq : (box30498_4_gram28_left.bind (run row30498Orientation.signs 8 0x70a6a0826082b76265a7b7a5b2a582a5)) = box30498_4_gram29_run0 := by decide +kernel

private theorem box30498_4_gram29_run : box30498_4_gram28_left.bind (run row30498Orientation.signs 8 0x70a6a0826082b76265a7b7a5b2a582a5) = box30498_4_gram29_run0 :=
  box30498_4_gram29_run0_eq

private def box30498_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram29_run0 0 0 2 10 (-76570603285807) false).map Grid.toRows)
private def box30498_4_gram29_left : Option (Grid 12) := box30498_4_gram29_leftRows.map Grid.ofRows
private theorem box30498_4_gram29_left_eq : splitChild? row30498Orientation.signs box30498_4_gram29_run0 0 0 2 10 (-76570603285807) false = box30498_4_gram29_left := by decide +kernel

private def box30498_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram29_run0 0 0 2 10 (-76570603285807) true).map Grid.toRows)
private def box30498_4_gram29_right : Option (Grid 12) := box30498_4_gram29_rightRows.map Grid.ofRows
private theorem box30498_4_gram29_right_eq : splitChild? row30498Orientation.signs box30498_4_gram29_run0 0 0 2 10 (-76570603285807) true = box30498_4_gram29_right := by decide +kernel

private def box30498_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram29_left.bind (run row30498Orientation.signs 32 0xa05440a2a042504254714251a051405171205497429797a692a696b574a592a542a571a596752175407595a4a954a1547154547171a5a194719471205497a975917591a42150a120712095b7a975b76570a250a2a082a0727562215095b782a5b76576a275a265a270a250a2a082a072))).map Grid.toRows)
private def box30498_4_gram30_run0 : Option (Grid 12) := box30498_4_gram30_run0Rows.map Grid.ofRows
private theorem box30498_4_gram30_run0_eq : (box30498_4_gram29_left.bind (run row30498Orientation.signs 32 0xa05440a2a042504254714251a051405171205497429797a692a696b574a592a542a571a596752175407595a4a954a1547154547171a5a194719471205497a975917591a42150a120712095b7a975b76570a250a2a082a0727562215095b782a5b76576a275a265a270a250a2a082a072)) = box30498_4_gram30_run0 := by decide +kernel

private def box30498_4_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram30_run0.bind (run row30498Orientation.signs 24 0xa05440a2a042504254714251a051405171205497429797a692a696b574a592a542a571a596752175407595a4a954a154))).map Grid.toRows)
private def box30498_4_gram30_run32 : Option (Grid 12) := box30498_4_gram30_run32Rows.map Grid.ofRows
private theorem box30498_4_gram30_run32_eq : (box30498_4_gram30_run0.bind (run row30498Orientation.signs 24 0xa05440a2a042504254714251a051405171205497429797a692a696b574a592a542a571a596752175407595a4a954a154)) = box30498_4_gram30_run32 := by decide +kernel

private theorem box30498_4_gram30_run : box30498_4_gram29_left.bind (run row30498Orientation.signs 56 0xa05440a2a042504254714251a051405171205497429797a692a696b574a592a542a571a596752175407595a4a954a1547154547171a5a194719471205497a975917591a42150a120712095b7a975b76570a250a2a082a0727562215095b782a5b76576a275a265a270a250a2a082a072) = box30498_4_gram30_run32 :=
  run_from_eq row30498Orientation.signs 32 24 0xa05440a2a042504254714251a051405171205497429797a692a696b574a592a542a571a596752175407595a4a954a1547154547171a5a194719471205497a975917591a42150a120712095b7a975b76570a250a2a082a0727562215095b782a5b76576a275a265a270a250a2a082a072 box30498_4_gram30_run0_eq (box30498_4_gram30_run32_eq)

def box30498_4_gram30 : Tree 12 := .close 56 0xa05440a2a042504254714251a051405171205497429797a692a696b574a592a542a571a596752175407595a4a954a1547154547171a5a194719471205497a975917591a42150a120712095b7a975b76570a250a2a082a0727562215095b782a5b76576a275a265a270a250a2a082a072
private theorem box30498_4_gram30_checked : box30498_4_gram30.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram29_left = true :=
  Tree.checkToFrom_close_eq box30498_4_gram30_run (by decide +kernel)

private def box30498_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram29_right.bind (run row30498Orientation.signs 32 0xa69797a6a97696b596759574a9425471425195b792a7549792a696b574a592a542a571a5b7949574a954a154a942547142517120549792b574a592a542a521a5a9759675b4759574a15454717120549754a1215095b7b76550a2a082b7627562a152215082a5b26576a265a270a250a2a072))).map Grid.toRows)
private def box30498_4_gram31_run0 : Option (Grid 12) := box30498_4_gram31_run0Rows.map Grid.ofRows
private theorem box30498_4_gram31_run0_eq : (box30498_4_gram29_right.bind (run row30498Orientation.signs 32 0xa69797a6a97696b596759574a9425471425195b792a7549792a696b574a592a542a571a5b7949574a954a154a942547142517120549792b574a592a542a521a5a9759675b4759574a15454717120549754a1215095b7b76550a2a082b7627562a152215082a5b26576a265a270a250a2a072)) = box30498_4_gram31_run0 := by decide +kernel

private def box30498_4_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram31_run0.bind (run row30498Orientation.signs 25 0xa69797a6a97696b596759574a9425471425195b792a7549792a696b574a592a542a571a5b7949574a954a154a94254714251))).map Grid.toRows)
private def box30498_4_gram31_run32 : Option (Grid 12) := box30498_4_gram31_run32Rows.map Grid.ofRows
private theorem box30498_4_gram31_run32_eq : (box30498_4_gram31_run0.bind (run row30498Orientation.signs 25 0xa69797a6a97696b596759574a9425471425195b792a7549792a696b574a592a542a571a5b7949574a954a154a94254714251)) = box30498_4_gram31_run32 := by decide +kernel

private theorem box30498_4_gram31_run : box30498_4_gram29_right.bind (run row30498Orientation.signs 57 0xa69797a6a97696b596759574a9425471425195b792a7549792a696b574a592a542a571a5b7949574a954a154a942547142517120549792b574a592a542a521a5a9759675b4759574a15454717120549754a1215095b7b76550a2a082b7627562a152215082a5b26576a265a270a250a2a072) = box30498_4_gram31_run32 :=
  run_from_eq row30498Orientation.signs 32 25 0xa69797a6a97696b596759574a9425471425195b792a7549792a696b574a592a542a571a5b7949574a954a154a942547142517120549792b574a592a542a521a5a9759675b4759574a15454717120549754a1215095b7b76550a2a082b7627562a152215082a5b26576a265a270a250a2a072 box30498_4_gram31_run0_eq (box30498_4_gram31_run32_eq)

def box30498_4_gram31 : Tree 12 := .close 57 0xa69797a6a97696b596759574a9425471425195b792a7549792a696b574a592a542a571a5b7949574a954a154a942547142517120549792b574a592a542a521a5a9759675b4759574a15454717120549754a1215095b7b76550a2a082b7627562a152215082a5b26576a265a270a250a2a072
private theorem box30498_4_gram31_checked : box30498_4_gram31.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram29_right = true :=
  Tree.checkToFrom_close_eq box30498_4_gram31_run (by decide +kernel)

def box30498_4_gram29 : Tree 12 := .split 8 0x70a6a0826082b76265a7b7a5b2a582a5 2 10 (-76570603285807) box30498_4_gram30 box30498_4_gram31
private theorem box30498_4_gram29_checked : box30498_4_gram29.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram28_left = true :=
  Tree.checkToFrom_split_eq box30498_4_gram29_run box30498_4_gram29_left_eq box30498_4_gram29_right_eq box30498_4_gram30_checked box30498_4_gram31_checked

private def box30498_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram28_right.bind (run row30498Orientation.signs 4 0x70a6a082608282a5))).map Grid.toRows)
private def box30498_4_gram32_run0 : Option (Grid 12) := box30498_4_gram32_run0Rows.map Grid.ofRows
private theorem box30498_4_gram32_run0_eq : (box30498_4_gram28_right.bind (run row30498Orientation.signs 4 0x70a6a082608282a5)) = box30498_4_gram32_run0 := by decide +kernel

private theorem box30498_4_gram32_run : box30498_4_gram28_right.bind (run row30498Orientation.signs 4 0x70a6a082608282a5) = box30498_4_gram32_run0 :=
  box30498_4_gram32_run0_eq

private def box30498_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram32_run0 0 0 2 10 (-76570603285807) false).map Grid.toRows)
private def box30498_4_gram32_left : Option (Grid 12) := box30498_4_gram32_leftRows.map Grid.ofRows
private theorem box30498_4_gram32_left_eq : splitChild? row30498Orientation.signs box30498_4_gram32_run0 0 0 2 10 (-76570603285807) false = box30498_4_gram32_left := by decide +kernel

private def box30498_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram32_run0 0 0 2 10 (-76570603285807) true).map Grid.toRows)
private def box30498_4_gram32_right : Option (Grid 12) := box30498_4_gram32_rightRows.map Grid.ofRows
private theorem box30498_4_gram32_right_eq : splitChild? row30498Orientation.signs box30498_4_gram32_run0 0 0 2 10 (-76570603285807) true = box30498_4_gram32_right := by decide +kernel

private def box30498_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram32_left.bind (run row30498Orientation.signs 8 0xa072b76265a7b2a576a275a270a2a072))).map Grid.toRows)
private def box30498_4_gram33_run0 : Option (Grid 12) := box30498_4_gram33_run0Rows.map Grid.ofRows
private theorem box30498_4_gram33_run0_eq : (box30498_4_gram32_left.bind (run row30498Orientation.signs 8 0xa072b76265a7b2a576a275a270a2a072)) = box30498_4_gram33_run0 := by decide +kernel

private theorem box30498_4_gram33_run : box30498_4_gram32_left.bind (run row30498Orientation.signs 8 0xa072b76265a7b2a576a275a270a2a072) = box30498_4_gram33_run0 :=
  box30498_4_gram33_run0_eq

private def box30498_4_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram33_run0 0 0 5 10 (90617283307738) false).map Grid.toRows)
private def box30498_4_gram33_left : Option (Grid 12) := box30498_4_gram33_leftRows.map Grid.ofRows
private theorem box30498_4_gram33_left_eq : splitChild? row30498Orientation.signs box30498_4_gram33_run0 0 0 5 10 (90617283307738) false = box30498_4_gram33_left := by decide +kernel

private def box30498_4_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram33_run0 0 0 5 10 (90617283307738) true).map Grid.toRows)
private def box30498_4_gram33_right : Option (Grid 12) := box30498_4_gram33_rightRows.map Grid.ofRows
private theorem box30498_4_gram33_right_eq : splitChild? row30498Orientation.signs box30498_4_gram33_run0 0 0 5 10 (90617283307738) true = box30498_4_gram33_right := by decide +kernel

private def box30498_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram33_left.bind (run row30498Orientation.signs 21 0x54a05410a0b450a4b0524051504140bab4975497ba75b7627562b05295b7b7a5b765b26575a265a250a2))).map Grid.toRows)
private def box30498_4_gram34_run0 : Option (Grid 12) := box30498_4_gram34_run0Rows.map Grid.ofRows
private theorem box30498_4_gram34_run0_eq : (box30498_4_gram33_left.bind (run row30498Orientation.signs 21 0x54a05410a0b450a4b0524051504140bab4975497ba75b7627562b05295b7b7a5b765b26575a265a250a2)) = box30498_4_gram34_run0 := by decide +kernel

private theorem box30498_4_gram34_run : box30498_4_gram33_left.bind (run row30498Orientation.signs 21 0x54a05410a0b450a4b0524051504140bab4975497ba75b7627562b05295b7b7a5b765b26575a265a250a2) = box30498_4_gram34_run0 :=
  box30498_4_gram34_run0_eq

def box30498_4_gram34 : Tree 12 := .close 21 0x54a05410a0b450a4b0524051504140bab4975497ba75b7627562b05295b7b7a5b765b26575a265a250a2
private theorem box30498_4_gram34_checked : box30498_4_gram34.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram33_left = true :=
  Tree.checkToFrom_close_eq box30498_4_gram34_run (by decide +kernel)

private def box30498_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram33_right.bind (run row30498Orientation.signs 32 0x7042405142a0428042a640a684a5a0b450a4b052405150416480541040ba549784a5a0b4b0524051504140ba95b7b4975497807386a2b0a2a082ba62b762b05295b7b7a587a5b2a582a5b765b26575a265a250a2))).map Grid.toRows)
private def box30498_4_gram35_run0 : Option (Grid 12) := box30498_4_gram35_run0Rows.map Grid.ofRows
private theorem box30498_4_gram35_run0_eq : (box30498_4_gram33_right.bind (run row30498Orientation.signs 32 0x7042405142a0428042a640a684a5a0b450a4b052405150416480541040ba549784a5a0b4b0524051504140ba95b7b4975497807386a2b0a2a082ba62b762b05295b7b7a587a5b2a582a5b765b26575a265a250a2)) = box30498_4_gram35_run0 := by decide +kernel

private def box30498_4_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram35_run0.bind (run row30498Orientation.signs 10 0x7042405142a0428042a640a684a5a0b450a4b052))).map Grid.toRows)
private def box30498_4_gram35_run32 : Option (Grid 12) := box30498_4_gram35_run32Rows.map Grid.ofRows
private theorem box30498_4_gram35_run32_eq : (box30498_4_gram35_run0.bind (run row30498Orientation.signs 10 0x7042405142a0428042a640a684a5a0b450a4b052)) = box30498_4_gram35_run32 := by decide +kernel

private theorem box30498_4_gram35_run : box30498_4_gram33_right.bind (run row30498Orientation.signs 42 0x7042405142a0428042a640a684a5a0b450a4b052405150416480541040ba549784a5a0b4b0524051504140ba95b7b4975497807386a2b0a2a082ba62b762b05295b7b7a587a5b2a582a5b765b26575a265a250a2) = box30498_4_gram35_run32 :=
  run_from_eq row30498Orientation.signs 32 10 0x7042405142a0428042a640a684a5a0b450a4b052405150416480541040ba549784a5a0b4b0524051504140ba95b7b4975497807386a2b0a2a082ba62b762b05295b7b7a587a5b2a582a5b765b26575a265a250a2 box30498_4_gram35_run0_eq (box30498_4_gram35_run32_eq)

def box30498_4_gram35 : Tree 12 := .close 42 0x7042405142a0428042a640a684a5a0b450a4b052405150416480541040ba549784a5a0b4b0524051504140ba95b7b4975497807386a2b0a2a082ba62b762b05295b7b7a587a5b2a582a5b765b26575a265a250a2
private theorem box30498_4_gram35_checked : box30498_4_gram35.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram33_right = true :=
  Tree.checkToFrom_close_eq box30498_4_gram35_run (by decide +kernel)

def box30498_4_gram33 : Tree 12 := .split 8 0xa072b76265a7b2a576a275a270a2a072 5 10 (90617283307738) box30498_4_gram34 box30498_4_gram35
private theorem box30498_4_gram33_checked : box30498_4_gram33.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram32_left = true :=
  Tree.checkToFrom_split_eq box30498_4_gram33_run box30498_4_gram33_left_eq box30498_4_gram33_right_eq box30498_4_gram34_checked box30498_4_gram35_checked

private def box30498_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram32_right.bind (run row30498Orientation.signs 10 0xb762b26565a742a7807387a276a275a270a2a072))).map Grid.toRows)
private def box30498_4_gram36_run0 : Option (Grid 12) := box30498_4_gram36_run0Rows.map Grid.ofRows
private theorem box30498_4_gram36_run0_eq : (box30498_4_gram32_right.bind (run row30498Orientation.signs 10 0xb762b26565a742a7807387a276a275a270a2a072)) = box30498_4_gram36_run0 := by decide +kernel

private theorem box30498_4_gram36_run : box30498_4_gram32_right.bind (run row30498Orientation.signs 10 0xb762b26565a742a7807387a276a275a270a2a072) = box30498_4_gram36_run0 :=
  box30498_4_gram36_run0_eq

private def box30498_4_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram36_run0 0 0 5 10 (90617283307738) false).map Grid.toRows)
private def box30498_4_gram36_left : Option (Grid 12) := box30498_4_gram36_leftRows.map Grid.ofRows
private theorem box30498_4_gram36_left_eq : splitChild? row30498Orientation.signs box30498_4_gram36_run0 0 0 5 10 (90617283307738) false = box30498_4_gram36_left := by decide +kernel

private def box30498_4_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram36_run0 0 0 5 10 (90617283307738) true).map Grid.toRows)
private def box30498_4_gram36_right : Option (Grid 12) := box30498_4_gram36_rightRows.map Grid.ofRows
private theorem box30498_4_gram36_right_eq : splitChild? row30498Orientation.signs box30498_4_gram36_run0 0 0 5 10 (90617283307738) true = box30498_4_gram36_right := by decide +kernel

private def box30498_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram36_left.bind (run row30498Orientation.signs 32 0x21808120821081a521a5a154547171a5a19471949174a152a12071205497917591a4a0822150a120712095b7a975807370a250a2a082b7627562215095b787a582a5b765b26575a265a250a2))).map Grid.toRows)
private def box30498_4_gram37_run0 : Option (Grid 12) := box30498_4_gram37_run0Rows.map Grid.ofRows
private theorem box30498_4_gram37_run0_eq : (box30498_4_gram36_left.bind (run row30498Orientation.signs 32 0x21808120821081a521a5a154547171a5a19471949174a152a12071205497917591a4a0822150a120712095b7a975807370a250a2a082b7627562215095b787a582a5b765b26575a265a250a2)) = box30498_4_gram37_run0 := by decide +kernel

private def box30498_4_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram37_run0.bind (run row30498Orientation.signs 6 0x21808120821081a521a5a154))).map Grid.toRows)
private def box30498_4_gram37_run32 : Option (Grid 12) := box30498_4_gram37_run32Rows.map Grid.ofRows
private theorem box30498_4_gram37_run32_eq : (box30498_4_gram37_run0.bind (run row30498Orientation.signs 6 0x21808120821081a521a5a154)) = box30498_4_gram37_run32 := by decide +kernel

private theorem box30498_4_gram37_run : box30498_4_gram36_left.bind (run row30498Orientation.signs 38 0x21808120821081a521a5a154547171a5a19471949174a152a12071205497917591a4a0822150a120712095b7a975807370a250a2a082b7627562215095b787a582a5b765b26575a265a250a2) = box30498_4_gram37_run32 :=
  run_from_eq row30498Orientation.signs 32 6 0x21808120821081a521a5a154547171a5a19471949174a152a12071205497917591a4a0822150a120712095b7a975807370a250a2a082b7627562215095b787a582a5b765b26575a265a250a2 box30498_4_gram37_run0_eq (box30498_4_gram37_run32_eq)

def box30498_4_gram37 : Tree 12 := .close 38 0x21808120821081a521a5a154547171a5a19471949174a152a12071205497917591a4a0822150a120712095b7a975807370a250a2a082b7627562215095b787a582a5b765b26575a265a250a2
private theorem box30498_4_gram37_checked : box30498_4_gram37.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram36_left = true :=
  Tree.checkToFrom_close_eq box30498_4_gram37_run (by decide +kernel)

private def box30498_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram36_right.bind (run row30498Orientation.signs 32 0x821081a521a521a4a15454a2428054a842a684a26480428084a2428084a24051421040ba549784a550a2a082b0524051215095b7b4975497ba75807387a250a2a082b76295b7b7a582a5b765b26575a265a2))).map Grid.toRows)
private def box30498_4_gram38_run0 : Option (Grid 12) := box30498_4_gram38_run0Rows.map Grid.ofRows
private theorem box30498_4_gram38_run0_eq : (box30498_4_gram36_right.bind (run row30498Orientation.signs 32 0x821081a521a521a4a15454a2428054a842a684a26480428084a2428084a24051421040ba549784a550a2a082b0524051215095b7b4975497ba75807387a250a2a082b76295b7b7a582a5b765b26575a265a2)) = box30498_4_gram38_run0 := by decide +kernel

private def box30498_4_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram38_run0.bind (run row30498Orientation.signs 9 0x821081a521a521a4a15454a2428054a842a6))).map Grid.toRows)
private def box30498_4_gram38_run32 : Option (Grid 12) := box30498_4_gram38_run32Rows.map Grid.ofRows
private theorem box30498_4_gram38_run32_eq : (box30498_4_gram38_run0.bind (run row30498Orientation.signs 9 0x821081a521a521a4a15454a2428054a842a6)) = box30498_4_gram38_run32 := by decide +kernel

private theorem box30498_4_gram38_run : box30498_4_gram36_right.bind (run row30498Orientation.signs 41 0x821081a521a521a4a15454a2428054a842a684a26480428084a2428084a24051421040ba549784a550a2a082b0524051215095b7b4975497ba75807387a250a2a082b76295b7b7a582a5b765b26575a265a2) = box30498_4_gram38_run32 :=
  run_from_eq row30498Orientation.signs 32 9 0x821081a521a521a4a15454a2428054a842a684a26480428084a2428084a24051421040ba549784a550a2a082b0524051215095b7b4975497ba75807387a250a2a082b76295b7b7a582a5b765b26575a265a2 box30498_4_gram38_run0_eq (box30498_4_gram38_run32_eq)

def box30498_4_gram38 : Tree 12 := .close 41 0x821081a521a521a4a15454a2428054a842a684a26480428084a2428084a24051421040ba549784a550a2a082b0524051215095b7b4975497ba75807387a250a2a082b76295b7b7a582a5b765b26575a265a2
private theorem box30498_4_gram38_checked : box30498_4_gram38.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram36_right = true :=
  Tree.checkToFrom_close_eq box30498_4_gram38_run (by decide +kernel)

def box30498_4_gram36 : Tree 12 := .split 10 0xb762b26565a742a7807387a276a275a270a2a072 5 10 (90617283307738) box30498_4_gram37 box30498_4_gram38
private theorem box30498_4_gram36_checked : box30498_4_gram36.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram32_right = true :=
  Tree.checkToFrom_split_eq box30498_4_gram36_run box30498_4_gram36_left_eq box30498_4_gram36_right_eq box30498_4_gram37_checked box30498_4_gram38_checked

def box30498_4_gram32 : Tree 12 := .split 4 0x70a6a082608282a5 2 10 (-76570603285807) box30498_4_gram33 box30498_4_gram36
private theorem box30498_4_gram32_checked : box30498_4_gram32.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram28_right = true :=
  Tree.checkToFrom_split_eq box30498_4_gram32_run box30498_4_gram32_left_eq box30498_4_gram32_right_eq box30498_4_gram33_checked box30498_4_gram36_checked

def box30498_4_gram28 : Tree 12 := .split 4 0xa072876242a776a2 5 10 (80229805682048) box30498_4_gram29 box30498_4_gram32
private theorem box30498_4_gram28_checked : box30498_4_gram28.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram20_right = true :=
  Tree.checkToFrom_split_eq box30498_4_gram28_run box30498_4_gram28_left_eq box30498_4_gram28_right_eq box30498_4_gram29_checked box30498_4_gram32_checked

def box30498_4_gram20 : Tree 12 := .split 0 0x0 2 10 (-88303735957386) box30498_4_gram21 box30498_4_gram28
private theorem box30498_4_gram20_checked : box30498_4_gram20.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box30498_4_gram20_run box30498_4_gram20_left_eq box30498_4_gram20_right_eq box30498_4_gram21_checked box30498_4_gram28_checked

def box30498_4_gram6 : Tree 12 := .split 1 0xa082 5 10 (59454850430669) box30498_4_gram7 box30498_4_gram20
theorem box30498_4_gram6_checked : box30498_4_gram6.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box30498_4_gram6_run box30498_4_gram6_left_eq box30498_4_gram6_right_eq box30498_4_gram7_checked box30498_4_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
