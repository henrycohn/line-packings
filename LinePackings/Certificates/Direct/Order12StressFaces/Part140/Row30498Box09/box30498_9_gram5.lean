module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box09.Bounds

/-! # Gram checks for row 30498 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30498_9_gram5_run : box30498_9_gram4_left.bind (run row30498Orientation.signs 0 0x0) = box30498_9_gram4_left :=
  run_from_zero row30498Orientation.signs 0 box30498_9_gram4_left

private def box30498_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram4_left 0 0 2 10 (-91983619744444) false).map Grid.toRows)
private def box30498_9_gram5_left : Option (Grid 12) := box30498_9_gram5_leftRows.map Grid.ofRows
private theorem box30498_9_gram5_left_eq : splitChild? row30498Orientation.signs box30498_9_gram4_left 0 0 2 10 (-91983619744444) false = box30498_9_gram5_left := by decide +kernel

private def box30498_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram4_left 0 0 2 10 (-91983619744444) true).map Grid.toRows)
private def box30498_9_gram5_right : Option (Grid 12) := box30498_9_gram5_rightRows.map Grid.ofRows
private theorem box30498_9_gram5_right_eq : splitChild? row30498Orientation.signs box30498_9_gram4_left 0 0 2 10 (-91983619744444) true = box30498_9_gram5_right := by decide +kernel

private def box30498_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram5_left.bind (run row30498Orientation.signs 7 0xa07265a076a270a250a2a082a072))).map Grid.toRows)
private def box30498_9_gram6_run0 : Option (Grid 12) := box30498_9_gram6_run0Rows.map Grid.ofRows
private theorem box30498_9_gram6_run0_eq : (box30498_9_gram5_left.bind (run row30498Orientation.signs 7 0xa07265a076a270a250a2a082a072)) = box30498_9_gram6_run0 := by decide +kernel

private theorem box30498_9_gram6_run : box30498_9_gram5_left.bind (run row30498Orientation.signs 7 0xa07265a076a270a250a2a082a072) = box30498_9_gram6_run0 :=
  box30498_9_gram6_run0_eq

private def box30498_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram6_run0 0 0 5 10 (42264331386572) false).map Grid.toRows)
private def box30498_9_gram6_left : Option (Grid 12) := box30498_9_gram6_leftRows.map Grid.ofRows
private theorem box30498_9_gram6_left_eq : splitChild? row30498Orientation.signs box30498_9_gram6_run0 0 0 5 10 (42264331386572) false = box30498_9_gram6_left := by decide +kernel

private def box30498_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram6_run0 0 0 5 10 (42264331386572) true).map Grid.toRows)
private def box30498_9_gram6_right : Option (Grid 12) := box30498_9_gram6_rightRows.map Grid.ofRows
private theorem box30498_9_gram6_right_eq : splitChild? row30498Orientation.signs box30498_9_gram6_run0 0 0 5 10 (42264331386572) true = box30498_9_gram6_right := by decide +kernel

private def box30498_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram6_left.bind (run row30498Orientation.signs 11 0x547174a554717120b7627562215050a8b7a5b2a565a2))).map Grid.toRows)
private def box30498_9_gram7_run0 : Option (Grid 12) := box30498_9_gram7_run0Rows.map Grid.ofRows
private theorem box30498_9_gram7_run0_eq : (box30498_9_gram6_left.bind (run row30498Orientation.signs 11 0x547174a554717120b7627562215050a8b7a5b2a565a2)) = box30498_9_gram7_run0 := by decide +kernel

private theorem box30498_9_gram7_run : box30498_9_gram6_left.bind (run row30498Orientation.signs 11 0x547174a554717120b7627562215050a8b7a5b2a565a2) = box30498_9_gram7_run0 :=
  box30498_9_gram7_run0_eq

private def box30498_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram7_run0 0 0 2 10 (-103427988558199) false).map Grid.toRows)
private def box30498_9_gram7_left : Option (Grid 12) := box30498_9_gram7_leftRows.map Grid.ofRows
private theorem box30498_9_gram7_left_eq : splitChild? row30498Orientation.signs box30498_9_gram7_run0 0 0 2 10 (-103427988558199) false = box30498_9_gram7_left := by decide +kernel

private def box30498_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram7_run0 0 0 2 10 (-103427988558199) true).map Grid.toRows)
private def box30498_9_gram7_right : Option (Grid 12) := box30498_9_gram7_rightRows.map Grid.ofRows
private theorem box30498_9_gram7_right_eq : splitChild? row30498Orientation.signs box30498_9_gram7_run0 0 0 2 10 (-103427988558199) true = box30498_9_gram7_right := by decide +kernel

private def box30498_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram7_left.bind (run row30498Orientation.signs 19 0xb975b7949574b754975475625471712095b7b49774a5b475b76576a275a265a270a2a08282a0))).map Grid.toRows)
private def box30498_9_gram8_run0 : Option (Grid 12) := box30498_9_gram8_run0Rows.map Grid.ofRows
private theorem box30498_9_gram8_run0_eq : (box30498_9_gram7_left.bind (run row30498Orientation.signs 19 0xb975b7949574b754975475625471712095b7b49774a5b475b76576a275a265a270a2a08282a0)) = box30498_9_gram8_run0 := by decide +kernel

private theorem box30498_9_gram8_run : box30498_9_gram7_left.bind (run row30498Orientation.signs 19 0xb975b7949574b754975475625471712095b7b49774a5b475b76576a275a265a270a2a08282a0) = box30498_9_gram8_run0 :=
  box30498_9_gram8_run0_eq

def box30498_9_gram8 : Tree 12 := .close 19 0xb975b7949574b754975475625471712095b7b49774a5b475b76576a275a265a270a2a08282a0
private theorem box30498_9_gram8_checked : box30498_9_gram8.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box30498_9_gram8_run (by decide +kernel)

private def box30498_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram7_right.bind (run row30498Orientation.signs 20 0xb7a5ba95b795a9759574a954b75475625471712095b7b49774a5a975b475b76576a275a265a270a2))).map Grid.toRows)
private def box30498_9_gram9_run0 : Option (Grid 12) := box30498_9_gram9_run0Rows.map Grid.ofRows
private theorem box30498_9_gram9_run0_eq : (box30498_9_gram7_right.bind (run row30498Orientation.signs 20 0xb7a5ba95b795a9759574a954b75475625471712095b7b49774a5a975b475b76576a275a265a270a2)) = box30498_9_gram9_run0 := by decide +kernel

private theorem box30498_9_gram9_run : box30498_9_gram7_right.bind (run row30498Orientation.signs 20 0xb7a5ba95b795a9759574a954b75475625471712095b7b49774a5a975b475b76576a275a265a270a2) = box30498_9_gram9_run0 :=
  box30498_9_gram9_run0_eq

def box30498_9_gram9 : Tree 12 := .close 20 0xb7a5ba95b795a9759574a954b75475625471712095b7b49774a5a975b475b76576a275a265a270a2
private theorem box30498_9_gram9_checked : box30498_9_gram9.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box30498_9_gram9_run (by decide +kernel)

def box30498_9_gram7 : Tree 12 := .split 11 0x547174a554717120b7627562215050a8b7a5b2a565a2 2 10 (-103427988558199) box30498_9_gram8 box30498_9_gram9
private theorem box30498_9_gram7_checked : box30498_9_gram7.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box30498_9_gram7_run box30498_9_gram7_left_eq box30498_9_gram7_right_eq box30498_9_gram8_checked box30498_9_gram9_checked

private def box30498_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram6_right.bind (run row30498Orientation.signs 17 0x74a5547174a5547174a5547174a554717120b7627562215050a8b7a5b2a565a250a2))).map Grid.toRows)
private def box30498_9_gram10_run0 : Option (Grid 12) := box30498_9_gram10_run0Rows.map Grid.ofRows
private theorem box30498_9_gram10_run0_eq : (box30498_9_gram6_right.bind (run row30498Orientation.signs 17 0x74a5547174a5547174a5547174a554717120b7627562215050a8b7a5b2a565a250a2)) = box30498_9_gram10_run0 := by decide +kernel

private theorem box30498_9_gram10_run : box30498_9_gram6_right.bind (run row30498Orientation.signs 17 0x74a5547174a5547174a5547174a554717120b7627562215050a8b7a5b2a565a250a2) = box30498_9_gram10_run0 :=
  box30498_9_gram10_run0_eq

private def box30498_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram10_run0 0 0 2 10 (-103427988558199) false).map Grid.toRows)
private def box30498_9_gram10_left : Option (Grid 12) := box30498_9_gram10_leftRows.map Grid.ofRows
private theorem box30498_9_gram10_left_eq : splitChild? row30498Orientation.signs box30498_9_gram10_run0 0 0 2 10 (-103427988558199) false = box30498_9_gram10_left := by decide +kernel

private def box30498_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram10_run0 0 0 2 10 (-103427988558199) true).map Grid.toRows)
private def box30498_9_gram10_right : Option (Grid 12) := box30498_9_gram10_rightRows.map Grid.ofRows
private theorem box30498_9_gram10_right_eq : splitChild? row30498Orientation.signs box30498_9_gram10_run0 0 0 2 10 (-103427988558199) true = box30498_9_gram10_right := by decide +kernel

private def box30498_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram10_left.bind (run row30498Orientation.signs 32 0x8096987697b596b598a5b7a587a5ba95a97596759574a9546072b76287627562547186a082a0a930712095b7b2a5b765b26576a265a280a270a2a382a082a07282a0))).map Grid.toRows)
private def box30498_9_gram11_run0 : Option (Grid 12) := box30498_9_gram11_run0Rows.map Grid.ofRows
private theorem box30498_9_gram11_run0_eq : (box30498_9_gram10_left.bind (run row30498Orientation.signs 32 0x8096987697b596b598a5b7a587a5ba95a97596759574a9546072b76287627562547186a082a0a930712095b7b2a5b765b26576a265a280a270a2a382a082a07282a0)) = box30498_9_gram11_run0 := by decide +kernel

private def box30498_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram11_run0.bind (run row30498Orientation.signs 1 0x8096))).map Grid.toRows)
private def box30498_9_gram11_run32 : Option (Grid 12) := box30498_9_gram11_run32Rows.map Grid.ofRows
private theorem box30498_9_gram11_run32_eq : (box30498_9_gram11_run0.bind (run row30498Orientation.signs 1 0x8096)) = box30498_9_gram11_run32 := by decide +kernel

private theorem box30498_9_gram11_run : box30498_9_gram10_left.bind (run row30498Orientation.signs 33 0x8096987697b596b598a5b7a587a5ba95a97596759574a9546072b76287627562547186a082a0a930712095b7b2a5b765b26576a265a280a270a2a382a082a07282a0) = box30498_9_gram11_run32 :=
  run_from_eq row30498Orientation.signs 32 1 0x8096987697b596b598a5b7a587a5ba95a97596759574a9546072b76287627562547186a082a0a930712095b7b2a5b765b26576a265a280a270a2a382a082a07282a0 box30498_9_gram11_run0_eq (box30498_9_gram11_run32_eq)

def box30498_9_gram11 : Tree 12 := .close 33 0x8096987697b596b598a5b7a587a5ba95a97596759574a9546072b76287627562547186a082a0a930712095b7b2a5b765b26576a265a280a270a2a382a082a07282a0
private theorem box30498_9_gram11_checked : box30498_9_gram11.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box30498_9_gram11_run (by decide +kernel)

private def box30498_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram10_right.bind (run row30498Orientation.signs 20 0xb975b7949574b75497545471712095b7b49774a5b475b765756254712150712076a265a270a250a2))).map Grid.toRows)
private def box30498_9_gram12_run0 : Option (Grid 12) := box30498_9_gram12_run0Rows.map Grid.ofRows
private theorem box30498_9_gram12_run0_eq : (box30498_9_gram10_right.bind (run row30498Orientation.signs 20 0xb975b7949574b75497545471712095b7b49774a5b475b765756254712150712076a265a270a250a2)) = box30498_9_gram12_run0 := by decide +kernel

private theorem box30498_9_gram12_run : box30498_9_gram10_right.bind (run row30498Orientation.signs 20 0xb975b7949574b75497545471712095b7b49774a5b475b765756254712150712076a265a270a250a2) = box30498_9_gram12_run0 :=
  box30498_9_gram12_run0_eq

def box30498_9_gram12 : Tree 12 := .close 20 0xb975b7949574b75497545471712095b7b49774a5b475b765756254712150712076a265a270a250a2
private theorem box30498_9_gram12_checked : box30498_9_gram12.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box30498_9_gram12_run (by decide +kernel)

def box30498_9_gram10 : Tree 12 := .split 17 0x74a5547174a5547174a5547174a554717120b7627562215050a8b7a5b2a565a250a2 2 10 (-103427988558199) box30498_9_gram11 box30498_9_gram12
private theorem box30498_9_gram10_checked : box30498_9_gram10.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box30498_9_gram10_run box30498_9_gram10_left_eq box30498_9_gram10_right_eq box30498_9_gram11_checked box30498_9_gram12_checked

def box30498_9_gram6 : Tree 12 := .split 7 0xa07265a076a270a250a2a082a072 5 10 (42264331386572) box30498_9_gram7 box30498_9_gram10
private theorem box30498_9_gram6_checked : box30498_9_gram6.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box30498_9_gram6_run box30498_9_gram6_left_eq box30498_9_gram6_right_eq box30498_9_gram7_checked box30498_9_gram10_checked

private def box30498_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram5_right.bind (run row30498Orientation.signs 11 0x756265a270a28762a152215065a770a676a250a2a072))).map Grid.toRows)
private def box30498_9_gram13_run0 : Option (Grid 12) := box30498_9_gram13_run0Rows.map Grid.ofRows
private theorem box30498_9_gram13_run0_eq : (box30498_9_gram5_right.bind (run row30498Orientation.signs 11 0x756265a270a28762a152215065a770a676a250a2a072)) = box30498_9_gram13_run0 := by decide +kernel

private theorem box30498_9_gram13_run : box30498_9_gram5_right.bind (run row30498Orientation.signs 11 0x756265a270a28762a152215065a770a676a250a2a072) = box30498_9_gram13_run0 :=
  box30498_9_gram13_run0_eq

private def box30498_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram13_run0 0 0 5 10 (42264331386572) false).map Grid.toRows)
private def box30498_9_gram13_left : Option (Grid 12) := box30498_9_gram13_leftRows.map Grid.ofRows
private theorem box30498_9_gram13_left_eq : splitChild? row30498Orientation.signs box30498_9_gram13_run0 0 0 5 10 (42264331386572) false = box30498_9_gram13_left := by decide +kernel

private def box30498_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram13_run0 0 0 5 10 (42264331386572) true).map Grid.toRows)
private def box30498_9_gram13_right : Option (Grid 12) := box30498_9_gram13_rightRows.map Grid.ofRows
private theorem box30498_9_gram13_right_eq : splitChild? row30498Orientation.signs box30498_9_gram13_run0 0 0 5 10 (42264331386572) true = box30498_9_gram13_right := by decide +kernel

private def box30498_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram13_left.bind (run row30498Orientation.signs 21 0x712074a521a5a15461525471712074a521a5a154547174a554713180712087a581a521a5a154a15254a1))).map Grid.toRows)
private def box30498_9_gram14_run0 : Option (Grid 12) := box30498_9_gram14_run0Rows.map Grid.ofRows
private theorem box30498_9_gram14_run0_eq : (box30498_9_gram13_left.bind (run row30498Orientation.signs 21 0x712074a521a5a15461525471712074a521a5a154547174a554713180712087a581a521a5a154a15254a1)) = box30498_9_gram14_run0 := by decide +kernel

private theorem box30498_9_gram14_run : box30498_9_gram13_left.bind (run row30498Orientation.signs 21 0x712074a521a5a15461525471712074a521a5a154547174a554713180712087a581a521a5a154a15254a1) = box30498_9_gram14_run0 :=
  box30498_9_gram14_run0_eq

private def box30498_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram14_run0 0 0 2 10 (-80539250930689) false).map Grid.toRows)
private def box30498_9_gram14_left : Option (Grid 12) := box30498_9_gram14_leftRows.map Grid.ofRows
private theorem box30498_9_gram14_left_eq : splitChild? row30498Orientation.signs box30498_9_gram14_run0 0 0 2 10 (-80539250930689) false = box30498_9_gram14_left := by decide +kernel

private def box30498_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram14_run0 0 0 2 10 (-80539250930689) true).map Grid.toRows)
private def box30498_9_gram14_right : Option (Grid 12) := box30498_9_gram14_rightRows.map Grid.ofRows
private theorem box30498_9_gram14_right_eq : splitChild? row30498Orientation.signs box30498_9_gram14_run0 0 0 2 10 (-80539250930689) true = box30498_9_gram14_right := by decide +kernel

private def box30498_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram14_left.bind (run row30498Orientation.signs 32 0x754171b954b7b497b7a6ba9696b574a5b795ba75b475b175b79495749174a95496725471b7619280712095b792a6908696b598a574a592a5a9759675b475b175b7949574807387a270a2a082547186a082a0712095b787a574a5b475b765807387a270a2a0826072b762756261525471b76182a02150712050a887a574a582a521a5a185b2658173807387a276a275a265a270a250a2a082a0725471))).map Grid.toRows)
private def box30498_9_gram15_run0 : Option (Grid 12) := box30498_9_gram15_run0Rows.map Grid.ofRows
private theorem box30498_9_gram15_run0_eq : (box30498_9_gram14_left.bind (run row30498Orientation.signs 32 0x754171b954b7b497b7a6ba9696b574a5b795ba75b475b175b79495749174a95496725471b7619280712095b792a6908696b598a574a592a5a9759675b475b175b7949574807387a270a2a082547186a082a0712095b787a574a5b475b765807387a270a2a0826072b762756261525471b76182a02150712050a887a574a582a521a5a185b2658173807387a276a275a265a270a250a2a082a0725471)) = box30498_9_gram15_run0 := by decide +kernel

private def box30498_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram15_run0.bind (run row30498Orientation.signs 32 0x754171b954b7b497b7a6ba9696b574a5b795ba75b475b175b79495749174a95496725471b7619280712095b792a6908696b598a574a592a5a9759675b475b175b7949574807387a270a2a082547186a082a0712095b787a574a5b475))).map Grid.toRows)
private def box30498_9_gram15_run32 : Option (Grid 12) := box30498_9_gram15_run32Rows.map Grid.ofRows
private theorem box30498_9_gram15_run32_eq : (box30498_9_gram15_run0.bind (run row30498Orientation.signs 32 0x754171b954b7b497b7a6ba9696b574a5b795ba75b475b175b79495749174a95496725471b7619280712095b792a6908696b598a574a592a5a9759675b475b175b7949574807387a270a2a082547186a082a0712095b787a574a5b475)) = box30498_9_gram15_run32 := by decide +kernel

private def box30498_9_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram15_run32.bind (run row30498Orientation.signs 14 0x754171b954b7b497b7a6ba9696b574a5b795ba75b475b175b7949574))).map Grid.toRows)
private def box30498_9_gram15_run64 : Option (Grid 12) := box30498_9_gram15_run64Rows.map Grid.ofRows
private theorem box30498_9_gram15_run64_eq : (box30498_9_gram15_run32.bind (run row30498Orientation.signs 14 0x754171b954b7b497b7a6ba9696b574a5b795ba75b475b175b7949574)) = box30498_9_gram15_run64 := by decide +kernel

private theorem box30498_9_gram15_run : box30498_9_gram14_left.bind (run row30498Orientation.signs 78 0x754171b954b7b497b7a6ba9696b574a5b795ba75b475b175b79495749174a95496725471b7619280712095b792a6908696b598a574a592a5a9759675b475b175b7949574807387a270a2a082547186a082a0712095b787a574a5b475b765807387a270a2a0826072b762756261525471b76182a02150712050a887a574a582a521a5a185b2658173807387a276a275a265a270a250a2a082a0725471) = box30498_9_gram15_run64 :=
  run_from_eq row30498Orientation.signs 32 46 0x754171b954b7b497b7a6ba9696b574a5b795ba75b475b175b79495749174a95496725471b7619280712095b792a6908696b598a574a592a5a9759675b475b175b7949574807387a270a2a082547186a082a0712095b787a574a5b475b765807387a270a2a0826072b762756261525471b76182a02150712050a887a574a582a521a5a185b2658173807387a276a275a265a270a250a2a082a0725471 box30498_9_gram15_run0_eq (run_from_eq row30498Orientation.signs 32 14 0x754171b954b7b497b7a6ba9696b574a5b795ba75b475b175b79495749174a95496725471b7619280712095b792a6908696b598a574a592a5a9759675b475b175b7949574807387a270a2a082547186a082a0712095b787a574a5b475 box30498_9_gram15_run32_eq (box30498_9_gram15_run64_eq))

def box30498_9_gram15 : Tree 12 := .close 78 0x754171b954b7b497b7a6ba9696b574a5b795ba75b475b175b79495749174a95496725471b7619280712095b792a6908696b598a574a592a5a9759675b475b175b7949574807387a270a2a082547186a082a0712095b787a574a5b475b765807387a270a2a0826072b762756261525471b76182a02150712050a887a574a582a521a5a185b2658173807387a276a275a265a270a250a2a082a0725471
private theorem box30498_9_gram15_checked : box30498_9_gram15.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box30498_9_gram15_run (by decide +kernel)

private def box30498_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram14_right.bind (run row30498Orientation.signs 32 0x21b5b295b1a49574b2749274925454a2a152ba424251a54195b754b7b497b7a692a696b574a542a5ba75a975b475b175b794547195b754b7b497b7a674a5ba75b475b794b761b475b175b79495745471b761421074a5b475b175b7945471b761712074a5b475b17561525471b7612150712074a570a250a2a082b7627562ba5261525471712074a582a521a540a5a185b265817387a276a275a265a270a2a072a152))).map Grid.toRows)
private def box30498_9_gram16_run0 : Option (Grid 12) := box30498_9_gram16_run0Rows.map Grid.ofRows
private theorem box30498_9_gram16_run0_eq : (box30498_9_gram14_right.bind (run row30498Orientation.signs 32 0x21b5b295b1a49574b2749274925454a2a152ba424251a54195b754b7b497b7a692a696b574a542a5ba75a975b475b175b794547195b754b7b497b7a674a5ba75b475b794b761b475b175b79495745471b761421074a5b475b175b7945471b761712074a5b475b17561525471b7612150712074a570a250a2a082b7627562ba5261525471712074a582a521a540a5a185b265817387a276a275a265a270a2a072a152)) = box30498_9_gram16_run0 := by decide +kernel

private def box30498_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram16_run0.bind (run row30498Orientation.signs 32 0x21b5b295b1a49574b2749274925454a2a152ba424251a54195b754b7b497b7a692a696b574a542a5ba75a975b475b175b794547195b754b7b497b7a674a5ba75b475b794b761b475b175b79495745471b761421074a5b475b175b7945471b7617120))).map Grid.toRows)
private def box30498_9_gram16_run32 : Option (Grid 12) := box30498_9_gram16_run32Rows.map Grid.ofRows
private theorem box30498_9_gram16_run32_eq : (box30498_9_gram16_run0.bind (run row30498Orientation.signs 32 0x21b5b295b1a49574b2749274925454a2a152ba424251a54195b754b7b497b7a692a696b574a542a5ba75a975b475b175b794547195b754b7b497b7a674a5ba75b475b794b761b475b175b79495745471b761421074a5b475b175b7945471b7617120)) = box30498_9_gram16_run32 := by decide +kernel

private def box30498_9_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram16_run32.bind (run row30498Orientation.signs 17 0x21b5b295b1a49574b2749274925454a2a152ba424251a54195b754b7b497b7a692a6))).map Grid.toRows)
private def box30498_9_gram16_run64 : Option (Grid 12) := box30498_9_gram16_run64Rows.map Grid.ofRows
private theorem box30498_9_gram16_run64_eq : (box30498_9_gram16_run32.bind (run row30498Orientation.signs 17 0x21b5b295b1a49574b2749274925454a2a152ba424251a54195b754b7b497b7a692a6)) = box30498_9_gram16_run64 := by decide +kernel

private theorem box30498_9_gram16_run : box30498_9_gram14_right.bind (run row30498Orientation.signs 81 0x21b5b295b1a49574b2749274925454a2a152ba424251a54195b754b7b497b7a692a696b574a542a5ba75a975b475b175b794547195b754b7b497b7a674a5ba75b475b794b761b475b175b79495745471b761421074a5b475b175b7945471b761712074a5b475b17561525471b7612150712074a570a250a2a082b7627562ba5261525471712074a582a521a540a5a185b265817387a276a275a265a270a2a072a152) = box30498_9_gram16_run64 :=
  run_from_eq row30498Orientation.signs 32 49 0x21b5b295b1a49574b2749274925454a2a152ba424251a54195b754b7b497b7a692a696b574a542a5ba75a975b475b175b794547195b754b7b497b7a674a5ba75b475b794b761b475b175b79495745471b761421074a5b475b175b7945471b761712074a5b475b17561525471b7612150712074a570a250a2a082b7627562ba5261525471712074a582a521a540a5a185b265817387a276a275a265a270a2a072a152 box30498_9_gram16_run0_eq (run_from_eq row30498Orientation.signs 32 17 0x21b5b295b1a49574b2749274925454a2a152ba424251a54195b754b7b497b7a692a696b574a542a5ba75a975b475b175b794547195b754b7b497b7a674a5ba75b475b794b761b475b175b79495745471b761421074a5b475b175b7945471b7617120 box30498_9_gram16_run32_eq (box30498_9_gram16_run64_eq))

def box30498_9_gram16 : Tree 12 := .close 81 0x21b5b295b1a49574b2749274925454a2a152ba424251a54195b754b7b497b7a692a696b574a542a5ba75a975b475b175b794547195b754b7b497b7a674a5ba75b475b794b761b475b175b79495745471b761421074a5b475b175b7945471b761712074a5b475b17561525471b7612150712074a570a250a2a082b7627562ba5261525471712074a582a521a540a5a185b265817387a276a275a265a270a2a072a152
private theorem box30498_9_gram16_checked : box30498_9_gram16.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box30498_9_gram16_run (by decide +kernel)

def box30498_9_gram14 : Tree 12 := .split 21 0x712074a521a5a15461525471712074a521a5a154547174a554713180712087a581a521a5a154a15254a1 2 10 (-80539250930689) box30498_9_gram15 box30498_9_gram16
private theorem box30498_9_gram14_checked : box30498_9_gram14.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box30498_9_gram14_run box30498_9_gram14_left_eq box30498_9_gram14_right_eq box30498_9_gram15_checked box30498_9_gram16_checked

private def box30498_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram13_right.bind (run row30498Orientation.signs 8 0x42a7756254a1215082a565a250a2a152))).map Grid.toRows)
private def box30498_9_gram17_run0 : Option (Grid 12) := box30498_9_gram17_run0Rows.map Grid.ofRows
private theorem box30498_9_gram17_run0_eq : (box30498_9_gram13_right.bind (run row30498Orientation.signs 8 0x42a7756254a1215082a565a250a2a152)) = box30498_9_gram17_run0 := by decide +kernel

private theorem box30498_9_gram17_run : box30498_9_gram13_right.bind (run row30498Orientation.signs 8 0x42a7756254a1215082a565a250a2a152) = box30498_9_gram17_run0 :=
  box30498_9_gram17_run0_eq

private def box30498_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram17_run0 0 0 2 10 (-80539250930689) false).map Grid.toRows)
private def box30498_9_gram17_left : Option (Grid 12) := box30498_9_gram17_leftRows.map Grid.ofRows
private theorem box30498_9_gram17_left_eq : splitChild? row30498Orientation.signs box30498_9_gram17_run0 0 0 2 10 (-80539250930689) false = box30498_9_gram17_left := by decide +kernel

private def box30498_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram17_run0 0 0 2 10 (-80539250930689) true).map Grid.toRows)
private def box30498_9_gram17_right : Option (Grid 12) := box30498_9_gram17_rightRows.map Grid.ofRows
private theorem box30498_9_gram17_right_eq : splitChild? row30498Orientation.signs box30498_9_gram17_run0 0 0 2 10 (-80539250930689) true = box30498_9_gram17_right := by decide +kernel

private def box30498_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram17_left.bind (run row30498Orientation.signs 32 0x425154b7b4974297b7a697a692a6ba9696b576b574a5b795ba75a9759675b475b79495749274a95454714251712095b754b7b49774a542a521a5b795b475b794a19495745471712095b7549774a592a521a5a975b4759175a1545471b761712095b774a521a5b765a15470a2a082b7627562615254712150712074a5b2a582a5b26576a275a265a270a250a2a082a07254717120))).map Grid.toRows)
private def box30498_9_gram18_run0 : Option (Grid 12) := box30498_9_gram18_run0Rows.map Grid.ofRows
private theorem box30498_9_gram18_run0_eq : (box30498_9_gram17_left.bind (run row30498Orientation.signs 32 0x425154b7b4974297b7a697a692a6ba9696b576b574a5b795ba75a9759675b475b79495749274a95454714251712095b754b7b49774a542a521a5b795b475b794a19495745471712095b7549774a592a521a5a975b4759175a1545471b761712095b774a521a5b765a15470a2a082b7627562615254712150712074a5b2a582a5b26576a275a265a270a250a2a082a07254717120)) = box30498_9_gram18_run0 := by decide +kernel

private def box30498_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram18_run0.bind (run row30498Orientation.signs 32 0x425154b7b4974297b7a697a692a6ba9696b576b574a5b795ba75a9759675b475b79495749274a95454714251712095b754b7b49774a542a521a5b795b475b794a19495745471712095b7549774a592a521a5a975))).map Grid.toRows)
private def box30498_9_gram18_run32 : Option (Grid 12) := box30498_9_gram18_run32Rows.map Grid.ofRows
private theorem box30498_9_gram18_run32_eq : (box30498_9_gram18_run0.bind (run row30498Orientation.signs 32 0x425154b7b4974297b7a697a692a6ba9696b576b574a5b795ba75a9759675b475b79495749274a95454714251712095b754b7b49774a542a521a5b795b475b794a19495745471712095b7549774a592a521a5a975)) = box30498_9_gram18_run32 := by decide +kernel

private def box30498_9_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram18_run32.bind (run row30498Orientation.signs 10 0x425154b7b4974297b7a697a692a6ba9696b576b5))).map Grid.toRows)
private def box30498_9_gram18_run64 : Option (Grid 12) := box30498_9_gram18_run64Rows.map Grid.ofRows
private theorem box30498_9_gram18_run64_eq : (box30498_9_gram18_run32.bind (run row30498Orientation.signs 10 0x425154b7b4974297b7a697a692a6ba9696b576b5)) = box30498_9_gram18_run64 := by decide +kernel

private theorem box30498_9_gram18_run : box30498_9_gram17_left.bind (run row30498Orientation.signs 74 0x425154b7b4974297b7a697a692a6ba9696b576b574a5b795ba75a9759675b475b79495749274a95454714251712095b754b7b49774a542a521a5b795b475b794a19495745471712095b7549774a592a521a5a975b4759175a1545471b761712095b774a521a5b765a15470a2a082b7627562615254712150712074a5b2a582a5b26576a275a265a270a250a2a082a07254717120) = box30498_9_gram18_run64 :=
  run_from_eq row30498Orientation.signs 32 42 0x425154b7b4974297b7a697a692a6ba9696b576b574a5b795ba75a9759675b475b79495749274a95454714251712095b754b7b49774a542a521a5b795b475b794a19495745471712095b7549774a592a521a5a975b4759175a1545471b761712095b774a521a5b765a15470a2a082b7627562615254712150712074a5b2a582a5b26576a275a265a270a250a2a082a07254717120 box30498_9_gram18_run0_eq (run_from_eq row30498Orientation.signs 32 10 0x425154b7b4974297b7a697a692a6ba9696b576b574a5b795ba75a9759675b475b79495749274a95454714251712095b754b7b49774a542a521a5b795b475b794a19495745471712095b7549774a592a521a5a975 box30498_9_gram18_run32_eq (box30498_9_gram18_run64_eq))

def box30498_9_gram18 : Tree 12 := .close 74 0x425154b7b4974297b7a697a692a6ba9696b576b574a5b795ba75a9759675b475b79495749274a95454714251712095b754b7b49774a542a521a5b795b475b794a19495745471712095b7549774a592a521a5a975b4759175a1545471b761712095b774a521a5b765a15470a2a082b7627562615254712150712074a5b2a582a5b26576a275a265a270a250a2a082a07254717120
private theorem box30498_9_gram18_checked : box30498_9_gram18.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box30498_9_gram18_run (by decide +kernel)

private def box30498_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram17_right.bind (run row30498Orientation.signs 30 0x95b7b475b7945471712074a521a5b475a1545471b76174a561525471712074a521a5b765a15470a2a082b76275625471712082a5b26576a265a270a2))).map Grid.toRows)
private def box30498_9_gram19_run0 : Option (Grid 12) := box30498_9_gram19_run0Rows.map Grid.ofRows
private theorem box30498_9_gram19_run0_eq : (box30498_9_gram17_right.bind (run row30498Orientation.signs 30 0x95b7b475b7945471712074a521a5b475a1545471b76174a561525471712074a521a5b765a15470a2a082b76275625471712082a5b26576a265a270a2)) = box30498_9_gram19_run0 := by decide +kernel

private theorem box30498_9_gram19_run : box30498_9_gram17_right.bind (run row30498Orientation.signs 30 0x95b7b475b7945471712074a521a5b475a1545471b76174a561525471712074a521a5b765a15470a2a082b76275625471712082a5b26576a265a270a2) = box30498_9_gram19_run0 :=
  box30498_9_gram19_run0_eq

private def box30498_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram19_run0 0 0 5 10 (51737793648901) false).map Grid.toRows)
private def box30498_9_gram19_left : Option (Grid 12) := box30498_9_gram19_leftRows.map Grid.ofRows
private theorem box30498_9_gram19_left_eq : splitChild? row30498Orientation.signs box30498_9_gram19_run0 0 0 5 10 (51737793648901) false = box30498_9_gram19_left := by decide +kernel

private def box30498_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_9_gram19_run0 0 0 5 10 (51737793648901) true).map Grid.toRows)
private def box30498_9_gram19_right : Option (Grid 12) := box30498_9_gram19_rightRows.map Grid.ofRows
private theorem box30498_9_gram19_right_eq : splitChild? row30498Orientation.signs box30498_9_gram19_run0 0 0 5 10 (51737793648901) true = box30498_9_gram19_right := by decide +kernel

private def box30498_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram19_left.bind (run row30498Orientation.signs 32 0xb75454a2b742b791425171b954b7b49774a5b795b475b1759175b76571b491a4b794957475625471712095b754b7b49774a521a5a975b475b175b765b265b794a15465a2a152))).map Grid.toRows)
private def box30498_9_gram20_run0 : Option (Grid 12) := box30498_9_gram20_run0Rows.map Grid.ofRows
private theorem box30498_9_gram20_run0_eq : (box30498_9_gram19_left.bind (run row30498Orientation.signs 32 0xb75454a2b742b791425171b954b7b49774a5b795b475b1759175b76571b491a4b794957475625471712095b754b7b49774a521a5a975b475b175b765b265b794a15465a2a152)) = box30498_9_gram20_run0 := by decide +kernel

private def box30498_9_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram20_run0.bind (run row30498Orientation.signs 3 0xb75454a2b742))).map Grid.toRows)
private def box30498_9_gram20_run32 : Option (Grid 12) := box30498_9_gram20_run32Rows.map Grid.ofRows
private theorem box30498_9_gram20_run32_eq : (box30498_9_gram20_run0.bind (run row30498Orientation.signs 3 0xb75454a2b742)) = box30498_9_gram20_run32 := by decide +kernel

private theorem box30498_9_gram20_run : box30498_9_gram19_left.bind (run row30498Orientation.signs 35 0xb75454a2b742b791425171b954b7b49774a5b795b475b1759175b76571b491a4b794957475625471712095b754b7b49774a521a5a975b475b175b765b265b794a15465a2a152) = box30498_9_gram20_run32 :=
  run_from_eq row30498Orientation.signs 32 3 0xb75454a2b742b791425171b954b7b49774a5b795b475b1759175b76571b491a4b794957475625471712095b754b7b49774a521a5a975b475b175b765b265b794a15465a2a152 box30498_9_gram20_run0_eq (box30498_9_gram20_run32_eq)

def box30498_9_gram20 : Tree 12 := .close 35 0xb75454a2b742b791425171b954b7b49774a5b795b475b1759175b76571b491a4b794957475625471712095b754b7b49774a521a5a975b475b175b765b265b794a15465a2a152
private theorem box30498_9_gram20_checked : box30498_9_gram20.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box30498_9_gram20_run (by decide +kernel)

private def box30498_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_9_gram19_right.bind (run row30498Orientation.signs 32 0x754171b954b7b49774a5b795b17591a495745471712095b754b7b49774a5a975b765b79470a2a08275625471712095b774a582a521a5b475b765b79465a2a152))).map Grid.toRows)
private def box30498_9_gram21_run0 : Option (Grid 12) := box30498_9_gram21_run0Rows.map Grid.ofRows
private theorem box30498_9_gram21_run0_eq : (box30498_9_gram19_right.bind (run row30498Orientation.signs 32 0x754171b954b7b49774a5b795b17591a495745471712095b754b7b49774a5a975b765b79470a2a08275625471712095b774a582a521a5b475b765b79465a2a152)) = box30498_9_gram21_run0 := by decide +kernel

private theorem box30498_9_gram21_run : box30498_9_gram19_right.bind (run row30498Orientation.signs 32 0x754171b954b7b49774a5b795b17591a495745471712095b754b7b49774a5a975b765b79470a2a08275625471712095b774a582a521a5b475b765b79465a2a152) = box30498_9_gram21_run0 :=
  box30498_9_gram21_run0_eq

def box30498_9_gram21 : Tree 12 := .close 32 0x754171b954b7b49774a5b795b17591a495745471712095b754b7b49774a5a975b765b79470a2a08275625471712095b774a582a521a5b475b765b79465a2a152
private theorem box30498_9_gram21_checked : box30498_9_gram21.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box30498_9_gram21_run (by decide +kernel)

def box30498_9_gram19 : Tree 12 := .split 30 0x95b7b475b7945471712074a521a5b475a1545471b76174a561525471712074a521a5b765a15470a2a082b76275625471712082a5b26576a265a270a2 5 10 (51737793648901) box30498_9_gram20 box30498_9_gram21
private theorem box30498_9_gram19_checked : box30498_9_gram19.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box30498_9_gram19_run box30498_9_gram19_left_eq box30498_9_gram19_right_eq box30498_9_gram20_checked box30498_9_gram21_checked

def box30498_9_gram17 : Tree 12 := .split 8 0x42a7756254a1215082a565a250a2a152 2 10 (-80539250930689) box30498_9_gram18 box30498_9_gram19
private theorem box30498_9_gram17_checked : box30498_9_gram17.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box30498_9_gram17_run box30498_9_gram17_left_eq box30498_9_gram17_right_eq box30498_9_gram18_checked box30498_9_gram19_checked

def box30498_9_gram13 : Tree 12 := .split 11 0x756265a270a28762a152215065a770a676a250a2a072 5 10 (42264331386572) box30498_9_gram14 box30498_9_gram17
private theorem box30498_9_gram13_checked : box30498_9_gram13.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box30498_9_gram13_run box30498_9_gram13_left_eq box30498_9_gram13_right_eq box30498_9_gram14_checked box30498_9_gram17_checked

def box30498_9_gram5 : Tree 12 := .split 0 0x0 2 10 (-91983619744444) box30498_9_gram6 box30498_9_gram13
theorem box30498_9_gram5_checked : box30498_9_gram5.checkToFrom row30498Orientation.signs (fun _ => false) box30498_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box30498_9_gram5_run box30498_9_gram5_left_eq box30498_9_gram5_right_eq box30498_9_gram6_checked box30498_9_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
