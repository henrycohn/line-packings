module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box03.Bounds

/-! # Gram checks for row 30498 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram11_left.bind (run row30498Orientation.signs 1 0xa082))).map Grid.toRows)
private def box30498_3_gram12_run0 : Option (Grid 12) := box30498_3_gram12_run0Rows.map Grid.ofRows
private theorem box30498_3_gram12_run0_eq : (box30498_3_gram11_left.bind (run row30498Orientation.signs 1 0xa082)) = box30498_3_gram12_run0 := by decide +kernel

private theorem box30498_3_gram12_run : box30498_3_gram11_left.bind (run row30498Orientation.signs 1 0xa082) = box30498_3_gram12_run0 :=
  box30498_3_gram12_run0_eq

private def box30498_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram12_run0 0 0 5 10 (59063745565420) false).map Grid.toRows)
private def box30498_3_gram12_left : Option (Grid 12) := box30498_3_gram12_leftRows.map Grid.ofRows
private theorem box30498_3_gram12_left_eq : splitChild? row30498Orientation.signs box30498_3_gram12_run0 0 0 5 10 (59063745565420) false = box30498_3_gram12_left := by decide +kernel

private def box30498_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram12_run0 0 0 5 10 (59063745565420) true).map Grid.toRows)
private def box30498_3_gram12_right : Option (Grid 12) := box30498_3_gram12_rightRows.map Grid.ofRows
private theorem box30498_3_gram12_right_eq : splitChild? row30498Orientation.signs box30498_3_gram12_run0 0 0 5 10 (59063745565420) true = box30498_3_gram12_right := by decide +kernel

private theorem box30498_3_gram13_run : box30498_3_gram12_left.bind (run row30498Orientation.signs 0 0x0) = box30498_3_gram12_left :=
  run_from_zero row30498Orientation.signs 0 box30498_3_gram12_left

private def box30498_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram12_left 0 0 2 10 (-87492275760244) false).map Grid.toRows)
private def box30498_3_gram13_left : Option (Grid 12) := box30498_3_gram13_leftRows.map Grid.ofRows
private theorem box30498_3_gram13_left_eq : splitChild? row30498Orientation.signs box30498_3_gram12_left 0 0 2 10 (-87492275760244) false = box30498_3_gram13_left := by decide +kernel

private def box30498_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram12_left 0 0 2 10 (-87492275760244) true).map Grid.toRows)
private def box30498_3_gram13_right : Option (Grid 12) := box30498_3_gram13_rightRows.map Grid.ofRows
private theorem box30498_3_gram13_right_eq : splitChild? row30498Orientation.signs box30498_3_gram12_left 0 0 2 10 (-87492275760244) true = box30498_3_gram13_right := by decide +kernel

private def box30498_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram13_left.bind (run row30498Orientation.signs 9 0x756265a270a2a07265a770a676a2a082a072))).map Grid.toRows)
private def box30498_3_gram14_run0 : Option (Grid 12) := box30498_3_gram14_run0Rows.map Grid.ofRows
private theorem box30498_3_gram14_run0_eq : (box30498_3_gram13_left.bind (run row30498Orientation.signs 9 0x756265a270a2a07265a770a676a2a082a072)) = box30498_3_gram14_run0 := by decide +kernel

private theorem box30498_3_gram14_run : box30498_3_gram13_left.bind (run row30498Orientation.signs 9 0x756265a270a2a07265a770a676a2a082a072) = box30498_3_gram14_run0 :=
  box30498_3_gram14_run0_eq

private def box30498_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram14_run0 0 0 5 10 (37946005361031) false).map Grid.toRows)
private def box30498_3_gram14_left : Option (Grid 12) := box30498_3_gram14_leftRows.map Grid.ofRows
private theorem box30498_3_gram14_left_eq : splitChild? row30498Orientation.signs box30498_3_gram14_run0 0 0 5 10 (37946005361031) false = box30498_3_gram14_left := by decide +kernel

private def box30498_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram14_run0 0 0 5 10 (37946005361031) true).map Grid.toRows)
private def box30498_3_gram14_right : Option (Grid 12) := box30498_3_gram14_rightRows.map Grid.ofRows
private theorem box30498_3_gram14_right_eq : splitChild? row30498Orientation.signs box30498_3_gram14_run0 0 0 5 10 (37946005361031) true = box30498_3_gram14_right := by decide +kernel

private def box30498_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram14_left.bind (run row30498Orientation.signs 32 0x65b995b696b5967295b692a6a975a9749574927496b196715471421096b574a592a542a571a540a5a97595749174a1546152547142a774a571a521a5a15454717120a152215054a850a865a2))).map Grid.toRows)
private def box30498_3_gram15_run0 : Option (Grid 12) := box30498_3_gram15_run0Rows.map Grid.ofRows
private theorem box30498_3_gram15_run0_eq : (box30498_3_gram14_left.bind (run row30498Orientation.signs 32 0x65b995b696b5967295b692a6a975a9749574927496b196715471421096b574a592a542a571a540a5a97595749174a1546152547142a774a571a521a5a15454717120a152215054a850a865a2)) = box30498_3_gram15_run0 := by decide +kernel

private def box30498_3_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram15_run0.bind (run row30498Orientation.signs 6 0x65b995b696b5967295b692a6))).map Grid.toRows)
private def box30498_3_gram15_run32 : Option (Grid 12) := box30498_3_gram15_run32Rows.map Grid.ofRows
private theorem box30498_3_gram15_run32_eq : (box30498_3_gram15_run0.bind (run row30498Orientation.signs 6 0x65b995b696b5967295b692a6)) = box30498_3_gram15_run32 := by decide +kernel

private theorem box30498_3_gram15_run : box30498_3_gram14_left.bind (run row30498Orientation.signs 38 0x65b995b696b5967295b692a6a975a9749574927496b196715471421096b574a592a542a571a540a5a97595749174a1546152547142a774a571a521a5a15454717120a152215054a850a865a2) = box30498_3_gram15_run32 :=
  run_from_eq row30498Orientation.signs 32 6 0x65b995b696b5967295b692a6a975a9749574927496b196715471421096b574a592a542a571a540a5a97595749174a1546152547142a774a571a521a5a15454717120a152215054a850a865a2 box30498_3_gram15_run0_eq (box30498_3_gram15_run32_eq)

def box30498_3_gram15 : Tree 12 := .close 38 0x65b995b696b5967295b692a6a975a9749574927496b196715471421096b574a592a542a571a540a5a97595749174a1546152547142a774a571a521a5a15454717120a152215054a850a865a2
private theorem box30498_3_gram15_checked : box30498_3_gram15.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box30498_3_gram15_run (by decide +kernel)

private def box30498_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram14_right.bind (run row30498Orientation.signs 5 0xb7627562b7a5b2a565a2))).map Grid.toRows)
private def box30498_3_gram16_run0 : Option (Grid 12) := box30498_3_gram16_run0Rows.map Grid.ofRows
private theorem box30498_3_gram16_run0_eq : (box30498_3_gram14_right.bind (run row30498Orientation.signs 5 0xb7627562b7a5b2a565a2)) = box30498_3_gram16_run0 := by decide +kernel

private theorem box30498_3_gram16_run : box30498_3_gram14_right.bind (run row30498Orientation.signs 5 0xb7627562b7a5b2a565a2) = box30498_3_gram16_run0 :=
  box30498_3_gram16_run0_eq

private def box30498_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram16_run0 0 0 2 10 (-99269610860844) false).map Grid.toRows)
private def box30498_3_gram16_left : Option (Grid 12) := box30498_3_gram16_leftRows.map Grid.ofRows
private theorem box30498_3_gram16_left_eq : splitChild? row30498Orientation.signs box30498_3_gram16_run0 0 0 2 10 (-99269610860844) false = box30498_3_gram16_left := by decide +kernel

private def box30498_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram16_run0 0 0 2 10 (-99269610860844) true).map Grid.toRows)
private def box30498_3_gram16_right : Option (Grid 12) := box30498_3_gram16_rightRows.map Grid.ofRows
private theorem box30498_3_gram16_right_eq : splitChild? row30498Orientation.signs box30498_3_gram16_run0 0 0 2 10 (-99269610860844) true = box30498_3_gram16_right := by decide +kernel

private def box30498_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram16_left.bind (run row30498Orientation.signs 15 0xa05454714051712054977562215095b7b76576a265a270a250a2a082a072))).map Grid.toRows)
private def box30498_3_gram17_run0 : Option (Grid 12) := box30498_3_gram17_run0Rows.map Grid.ofRows
private theorem box30498_3_gram17_run0_eq : (box30498_3_gram16_left.bind (run row30498Orientation.signs 15 0xa05454714051712054977562215095b7b76576a265a270a250a2a082a072)) = box30498_3_gram17_run0 := by decide +kernel

private theorem box30498_3_gram17_run : box30498_3_gram16_left.bind (run row30498Orientation.signs 15 0xa05454714051712054977562215095b7b76576a265a270a250a2a082a072) = box30498_3_gram17_run0 :=
  box30498_3_gram17_run0_eq

def box30498_3_gram17 : Tree 12 := .close 15 0xa05454714051712054977562215095b7b76576a265a270a250a2a082a072
private theorem box30498_3_gram17_checked : box30498_3_gram17.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram16_left = true :=
  Tree.checkToFrom_close_eq box30498_3_gram17_run (by decide +kernel)

private def box30498_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram16_right.bind (run row30498Orientation.signs 16 0x75a4a59454717451712095b75497a97570a27562215095b7b76576a265a250a2))).map Grid.toRows)
private def box30498_3_gram18_run0 : Option (Grid 12) := box30498_3_gram18_run0Rows.map Grid.ofRows
private theorem box30498_3_gram18_run0_eq : (box30498_3_gram16_right.bind (run row30498Orientation.signs 16 0x75a4a59454717451712095b75497a97570a27562215095b7b76576a265a250a2)) = box30498_3_gram18_run0 := by decide +kernel

private theorem box30498_3_gram18_run : box30498_3_gram16_right.bind (run row30498Orientation.signs 16 0x75a4a59454717451712095b75497a97570a27562215095b7b76576a265a250a2) = box30498_3_gram18_run0 :=
  box30498_3_gram18_run0_eq

def box30498_3_gram18 : Tree 12 := .close 16 0x75a4a59454717451712095b75497a97570a27562215095b7b76576a265a250a2
private theorem box30498_3_gram18_checked : box30498_3_gram18.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box30498_3_gram18_run (by decide +kernel)

def box30498_3_gram16 : Tree 12 := .split 5 0xb7627562b7a5b2a565a2 2 10 (-99269610860844) box30498_3_gram17 box30498_3_gram18
private theorem box30498_3_gram16_checked : box30498_3_gram16.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram14_right = true :=
  Tree.checkToFrom_split_eq box30498_3_gram16_run box30498_3_gram16_left_eq box30498_3_gram16_right_eq box30498_3_gram17_checked box30498_3_gram18_checked

def box30498_3_gram14 : Tree 12 := .split 9 0x756265a270a2a07265a770a676a2a082a072 5 10 (37946005361031) box30498_3_gram15 box30498_3_gram16
private theorem box30498_3_gram14_checked : box30498_3_gram14.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram13_left = true :=
  Tree.checkToFrom_split_eq box30498_3_gram14_run box30498_3_gram14_left_eq box30498_3_gram14_right_eq box30498_3_gram15_checked box30498_3_gram16_checked

private def box30498_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram13_right.bind (run row30498Orientation.signs 7 0x756265a2215065a776a250a2a062))).map Grid.toRows)
private def box30498_3_gram19_run0 : Option (Grid 12) := box30498_3_gram19_run0Rows.map Grid.ofRows
private theorem box30498_3_gram19_run0_eq : (box30498_3_gram13_right.bind (run row30498Orientation.signs 7 0x756265a2215065a776a250a2a062)) = box30498_3_gram19_run0 := by decide +kernel

private theorem box30498_3_gram19_run : box30498_3_gram13_right.bind (run row30498Orientation.signs 7 0x756265a2215065a776a250a2a062) = box30498_3_gram19_run0 :=
  box30498_3_gram19_run0_eq

private def box30498_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram19_run0 0 0 5 10 (37946005361031) false).map Grid.toRows)
private def box30498_3_gram19_left : Option (Grid 12) := box30498_3_gram19_leftRows.map Grid.ofRows
private theorem box30498_3_gram19_left_eq : splitChild? row30498Orientation.signs box30498_3_gram19_run0 0 0 5 10 (37946005361031) false = box30498_3_gram19_left := by decide +kernel

private def box30498_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram19_run0 0 0 5 10 (37946005361031) true).map Grid.toRows)
private def box30498_3_gram19_right : Option (Grid 12) := box30498_3_gram19_rightRows.map Grid.ofRows
private theorem box30498_3_gram19_right_eq : splitChild? row30498Orientation.signs box30498_3_gram19_run0 0 0 5 10 (37946005361031) true = box30498_3_gram19_right := by decide +kernel

private def box30498_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram19_left.bind (run row30498Orientation.signs 32 0x421040a56152547174a542a521a5a1545471421074a571a5a1545471712074a521a540a5a15470a250a2a082a072b76254a182a570a5b265a15465a250a2a15254a1))).map Grid.toRows)
private def box30498_3_gram20_run0 : Option (Grid 12) := box30498_3_gram20_run0Rows.map Grid.ofRows
private theorem box30498_3_gram20_run0_eq : (box30498_3_gram19_left.bind (run row30498Orientation.signs 32 0x421040a56152547174a542a521a5a1545471421074a571a5a1545471712074a521a540a5a15470a250a2a082a072b76254a182a570a5b265a15465a250a2a15254a1)) = box30498_3_gram20_run0 := by decide +kernel

private def box30498_3_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram20_run0.bind (run row30498Orientation.signs 1 0x4210))).map Grid.toRows)
private def box30498_3_gram20_run32 : Option (Grid 12) := box30498_3_gram20_run32Rows.map Grid.ofRows
private theorem box30498_3_gram20_run32_eq : (box30498_3_gram20_run0.bind (run row30498Orientation.signs 1 0x4210)) = box30498_3_gram20_run32 := by decide +kernel

private theorem box30498_3_gram20_run : box30498_3_gram19_left.bind (run row30498Orientation.signs 33 0x421040a56152547174a542a521a5a1545471421074a571a5a1545471712074a521a540a5a15470a250a2a082a072b76254a182a570a5b265a15465a250a2a15254a1) = box30498_3_gram20_run32 :=
  run_from_eq row30498Orientation.signs 32 1 0x421040a56152547174a542a521a5a1545471421074a571a5a1545471712074a521a540a5a15470a250a2a082a072b76254a182a570a5b265a15465a250a2a15254a1 box30498_3_gram20_run0_eq (box30498_3_gram20_run32_eq)

private def box30498_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram20_run32 0 0 2 10 (-75714940659644) false).map Grid.toRows)
private def box30498_3_gram20_left : Option (Grid 12) := box30498_3_gram20_leftRows.map Grid.ofRows
private theorem box30498_3_gram20_left_eq : splitChild? row30498Orientation.signs box30498_3_gram20_run32 0 0 2 10 (-75714940659644) false = box30498_3_gram20_left := by decide +kernel

private def box30498_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram20_run32 0 0 2 10 (-75714940659644) true).map Grid.toRows)
private def box30498_3_gram20_right : Option (Grid 12) := box30498_3_gram20_rightRows.map Grid.ofRows
private theorem box30498_3_gram20_right_eq : splitChild? row30498Orientation.signs box30498_3_gram20_run32 0 0 2 10 (-75714940659644) true = box30498_3_gram20_right := by decide +kernel

private def box30498_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram20_left.bind (run row30498Orientation.signs 23 0x54b995b7b497b7a674a5ba75b475b765b79495747562ba52b4715471b761712074a5b26576a275a265a270a2a082))).map Grid.toRows)
private def box30498_3_gram21_run0 : Option (Grid 12) := box30498_3_gram21_run0Rows.map Grid.ofRows
private theorem box30498_3_gram21_run0_eq : (box30498_3_gram20_left.bind (run row30498Orientation.signs 23 0x54b995b7b497b7a674a5ba75b475b765b79495747562ba52b4715471b761712074a5b26576a275a265a270a2a082)) = box30498_3_gram21_run0 := by decide +kernel

private theorem box30498_3_gram21_run : box30498_3_gram20_left.bind (run row30498Orientation.signs 23 0x54b995b7b497b7a674a5ba75b475b765b79495747562ba52b4715471b761712074a5b26576a275a265a270a2a082) = box30498_3_gram21_run0 :=
  box30498_3_gram21_run0_eq

def box30498_3_gram21 : Tree 12 := .close 23 0x54b995b7b497b7a674a5ba75b475b765b79495747562ba52b4715471b761712074a5b26576a275a265a270a2a082
private theorem box30498_3_gram21_checked : box30498_3_gram21.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram20_left = true :=
  Tree.checkToFrom_close_eq box30498_3_gram21_run (by decide +kernel)

private def box30498_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram20_right.bind (run row30498Orientation.signs 32 0x927697b596b59574927454a2b7919671b7617120421095b795b692b696b574a542a540a5b7949574917454a270a250a2a082756261529671b471b7617120421074a592a582a521a540a5b26595749174a15476a275a265a254a270a250a2a072))).map Grid.toRows)
private def box30498_3_gram22_run0 : Option (Grid 12) := box30498_3_gram22_run0Rows.map Grid.ofRows
private theorem box30498_3_gram22_run0_eq : (box30498_3_gram20_right.bind (run row30498Orientation.signs 32 0x927697b596b59574927454a2b7919671b7617120421095b795b692b696b574a542a540a5b7949574917454a270a250a2a082756261529671b471b7617120421074a592a582a521a540a5b26595749174a15476a275a265a254a270a250a2a072)) = box30498_3_gram22_run0 := by decide +kernel

private def box30498_3_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram22_run0.bind (run row30498Orientation.signs 16 0x927697b596b59574927454a2b7919671b7617120421095b795b692b696b574a5))).map Grid.toRows)
private def box30498_3_gram22_run32 : Option (Grid 12) := box30498_3_gram22_run32Rows.map Grid.ofRows
private theorem box30498_3_gram22_run32_eq : (box30498_3_gram22_run0.bind (run row30498Orientation.signs 16 0x927697b596b59574927454a2b7919671b7617120421095b795b692b696b574a5)) = box30498_3_gram22_run32 := by decide +kernel

private theorem box30498_3_gram22_run : box30498_3_gram20_right.bind (run row30498Orientation.signs 48 0x927697b596b59574927454a2b7919671b7617120421095b795b692b696b574a542a540a5b7949574917454a270a250a2a082756261529671b471b7617120421074a592a582a521a540a5b26595749174a15476a275a265a254a270a250a2a072) = box30498_3_gram22_run32 :=
  run_from_eq row30498Orientation.signs 32 16 0x927697b596b59574927454a2b7919671b7617120421095b795b692b696b574a542a540a5b7949574917454a270a250a2a082756261529671b471b7617120421074a592a582a521a540a5b26595749174a15476a275a265a254a270a250a2a072 box30498_3_gram22_run0_eq (box30498_3_gram22_run32_eq)

def box30498_3_gram22 : Tree 12 := .close 48 0x927697b596b59574927454a2b7919671b7617120421095b795b692b696b574a542a540a5b7949574917454a270a250a2a082756261529671b471b7617120421074a592a582a521a540a5b26595749174a15476a275a265a254a270a250a2a072
private theorem box30498_3_gram22_checked : box30498_3_gram22.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram20_right = true :=
  Tree.checkToFrom_close_eq box30498_3_gram22_run (by decide +kernel)

def box30498_3_gram20 : Tree 12 := .split 33 0x421040a56152547174a542a521a5a1545471421074a571a5a1545471712074a521a540a5a15470a250a2a082a072b76254a182a570a5b265a15465a250a2a15254a1 2 10 (-75714940659644) box30498_3_gram21 box30498_3_gram22
private theorem box30498_3_gram20_checked : box30498_3_gram20.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram19_left = true :=
  Tree.checkToFrom_split_eq box30498_3_gram20_run box30498_3_gram20_left_eq box30498_3_gram20_right_eq box30498_3_gram21_checked box30498_3_gram22_checked

private def box30498_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram19_right.bind (run row30498Orientation.signs 13 0xa15454a12150a15450a2a07254a170a5a072756270a565a2a152))).map Grid.toRows)
private def box30498_3_gram23_run0 : Option (Grid 12) := box30498_3_gram23_run0Rows.map Grid.ofRows
private theorem box30498_3_gram23_run0_eq : (box30498_3_gram19_right.bind (run row30498Orientation.signs 13 0xa15454a12150a15450a2a07254a170a5a072756270a565a2a152)) = box30498_3_gram23_run0 := by decide +kernel

private theorem box30498_3_gram23_run : box30498_3_gram19_right.bind (run row30498Orientation.signs 13 0xa15454a12150a15450a2a07254a170a5a072756270a565a2a152) = box30498_3_gram23_run0 :=
  box30498_3_gram23_run0_eq

private def box30498_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram23_run0 0 0 2 10 (-75714940659644) false).map Grid.toRows)
private def box30498_3_gram23_left : Option (Grid 12) := box30498_3_gram23_leftRows.map Grid.ofRows
private theorem box30498_3_gram23_left_eq : splitChild? row30498Orientation.signs box30498_3_gram23_run0 0 0 2 10 (-75714940659644) false = box30498_3_gram23_left := by decide +kernel

private def box30498_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram23_run0 0 0 2 10 (-75714940659644) true).map Grid.toRows)
private def box30498_3_gram23_right : Option (Grid 12) := box30498_3_gram23_rightRows.map Grid.ofRows
private theorem box30498_3_gram23_right_eq : splitChild? row30498Orientation.signs box30498_3_gram23_run0 0 0 2 10 (-75714940659644) true = box30498_3_gram23_right := by decide +kernel

private def box30498_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram23_left.bind (run row30498Orientation.signs 28 0xb975b7949574b754b4715471b761712095b7b49774a521a5b475b765a15470a2a082b76275626152547121507120b26576a265a270a250a2))).map Grid.toRows)
private def box30498_3_gram24_run0 : Option (Grid 12) := box30498_3_gram24_run0Rows.map Grid.ofRows
private theorem box30498_3_gram24_run0_eq : (box30498_3_gram23_left.bind (run row30498Orientation.signs 28 0xb975b7949574b754b4715471b761712095b7b49774a521a5b475b765a15470a2a082b76275626152547121507120b26576a265a270a250a2)) = box30498_3_gram24_run0 := by decide +kernel

private theorem box30498_3_gram24_run : box30498_3_gram23_left.bind (run row30498Orientation.signs 28 0xb975b7949574b754b4715471b761712095b7b49774a521a5b475b765a15470a2a082b76275626152547121507120b26576a265a270a250a2) = box30498_3_gram24_run0 :=
  box30498_3_gram24_run0_eq

def box30498_3_gram24 : Tree 12 := .close 28 0xb975b7949574b754b4715471b761712095b7b49774a521a5b475b765a15470a2a082b76275626152547121507120b26576a265a270a250a2
private theorem box30498_3_gram24_checked : box30498_3_gram24.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram23_left = true :=
  Tree.checkToFrom_close_eq box30498_3_gram24_run (by decide +kernel)

private def box30498_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram23_right.bind (run row30498Orientation.signs 22 0xa54154b7b497b795b7949574547195b774a5b475b765b7627562a1525471712021a5b26576a265a270a2a152))).map Grid.toRows)
private def box30498_3_gram25_run0 : Option (Grid 12) := box30498_3_gram25_run0Rows.map Grid.ofRows
private theorem box30498_3_gram25_run0_eq : (box30498_3_gram23_right.bind (run row30498Orientation.signs 22 0xa54154b7b497b795b7949574547195b774a5b475b765b7627562a1525471712021a5b26576a265a270a2a152)) = box30498_3_gram25_run0 := by decide +kernel

private theorem box30498_3_gram25_run : box30498_3_gram23_right.bind (run row30498Orientation.signs 22 0xa54154b7b497b795b7949574547195b774a5b475b765b7627562a1525471712021a5b26576a265a270a2a152) = box30498_3_gram25_run0 :=
  box30498_3_gram25_run0_eq

def box30498_3_gram25 : Tree 12 := .close 22 0xa54154b7b497b795b7949574547195b774a5b475b765b7627562a1525471712021a5b26576a265a270a2a152
private theorem box30498_3_gram25_checked : box30498_3_gram25.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram23_right = true :=
  Tree.checkToFrom_close_eq box30498_3_gram25_run (by decide +kernel)

def box30498_3_gram23 : Tree 12 := .split 13 0xa15454a12150a15450a2a07254a170a5a072756270a565a2a152 2 10 (-75714940659644) box30498_3_gram24 box30498_3_gram25
private theorem box30498_3_gram23_checked : box30498_3_gram23.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram19_right = true :=
  Tree.checkToFrom_split_eq box30498_3_gram23_run box30498_3_gram23_left_eq box30498_3_gram23_right_eq box30498_3_gram24_checked box30498_3_gram25_checked

def box30498_3_gram19 : Tree 12 := .split 7 0x756265a2215065a776a250a2a062 5 10 (37946005361031) box30498_3_gram20 box30498_3_gram23
private theorem box30498_3_gram19_checked : box30498_3_gram19.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram13_right = true :=
  Tree.checkToFrom_split_eq box30498_3_gram19_run box30498_3_gram19_left_eq box30498_3_gram19_right_eq box30498_3_gram20_checked box30498_3_gram23_checked

def box30498_3_gram13 : Tree 12 := .split 0 0x0 2 10 (-87492275760244) box30498_3_gram14 box30498_3_gram19
private theorem box30498_3_gram13_checked : box30498_3_gram13.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box30498_3_gram13_run box30498_3_gram13_left_eq box30498_3_gram13_right_eq box30498_3_gram14_checked box30498_3_gram19_checked

private theorem box30498_3_gram26_run : box30498_3_gram12_right.bind (run row30498Orientation.signs 0 0x0) = box30498_3_gram12_right :=
  run_from_zero row30498Orientation.signs 0 box30498_3_gram12_right

private def box30498_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram12_right 0 0 2 10 (-87492275760244) false).map Grid.toRows)
private def box30498_3_gram26_left : Option (Grid 12) := box30498_3_gram26_leftRows.map Grid.ofRows
private theorem box30498_3_gram26_left_eq : splitChild? row30498Orientation.signs box30498_3_gram12_right 0 0 2 10 (-87492275760244) false = box30498_3_gram26_left := by decide +kernel

private def box30498_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram12_right 0 0 2 10 (-87492275760244) true).map Grid.toRows)
private def box30498_3_gram26_right : Option (Grid 12) := box30498_3_gram26_rightRows.map Grid.ofRows
private theorem box30498_3_gram26_right_eq : splitChild? row30498Orientation.signs box30498_3_gram12_right 0 0 2 10 (-87492275760244) true = box30498_3_gram26_right := by decide +kernel

private def box30498_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram26_left.bind (run row30498Orientation.signs 6 0xa072607270a676a2a082a072))).map Grid.toRows)
private def box30498_3_gram27_run0 : Option (Grid 12) := box30498_3_gram27_run0Rows.map Grid.ofRows
private theorem box30498_3_gram27_run0_eq : (box30498_3_gram26_left.bind (run row30498Orientation.signs 6 0xa072607270a676a2a082a072)) = box30498_3_gram27_run0 := by decide +kernel

private theorem box30498_3_gram27_run : box30498_3_gram26_left.bind (run row30498Orientation.signs 6 0xa072607270a676a2a082a072) = box30498_3_gram27_run0 :=
  box30498_3_gram27_run0_eq

private def box30498_3_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram27_run0 0 0 5 10 (80181485769809) false).map Grid.toRows)
private def box30498_3_gram27_left : Option (Grid 12) := box30498_3_gram27_leftRows.map Grid.ofRows
private theorem box30498_3_gram27_left_eq : splitChild? row30498Orientation.signs box30498_3_gram27_run0 0 0 5 10 (80181485769809) false = box30498_3_gram27_left := by decide +kernel

private def box30498_3_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram27_run0 0 0 5 10 (80181485769809) true).map Grid.toRows)
private def box30498_3_gram27_right : Option (Grid 12) := box30498_3_gram27_rightRows.map Grid.ofRows
private theorem box30498_3_gram27_right_eq : splitChild? row30498Orientation.signs box30498_3_gram27_run0 0 0 5 10 (80181485769809) true = box30498_3_gram27_right := by decide +kernel

private def box30498_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram27_left.bind (run row30498Orientation.signs 6 0xb76265a050a8b7a5b2a550a2))).map Grid.toRows)
private def box30498_3_gram28_run0 : Option (Grid 12) := box30498_3_gram28_run0Rows.map Grid.ofRows
private theorem box30498_3_gram28_run0_eq : (box30498_3_gram27_left.bind (run row30498Orientation.signs 6 0xb76265a050a8b7a5b2a550a2)) = box30498_3_gram28_run0 := by decide +kernel

private theorem box30498_3_gram28_run : box30498_3_gram27_left.bind (run row30498Orientation.signs 6 0xb76265a050a8b7a5b2a550a2) = box30498_3_gram28_run0 :=
  box30498_3_gram28_run0_eq

private def box30498_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram28_run0 0 0 2 10 (-99269610860844) false).map Grid.toRows)
private def box30498_3_gram28_left : Option (Grid 12) := box30498_3_gram28_leftRows.map Grid.ofRows
private theorem box30498_3_gram28_left_eq : splitChild? row30498Orientation.signs box30498_3_gram28_run0 0 0 2 10 (-99269610860844) false = box30498_3_gram28_left := by decide +kernel

private def box30498_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram28_run0 0 0 2 10 (-99269610860844) true).map Grid.toRows)
private def box30498_3_gram28_right : Option (Grid 12) := box30498_3_gram28_rightRows.map Grid.ofRows
private theorem box30498_3_gram28_right_eq : splitChild? row30498Orientation.signs box30498_3_gram28_run0 0 0 2 10 (-99269610860844) true = box30498_3_gram28_right := by decide +kernel

private def box30498_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram28_left.bind (run row30498Orientation.signs 30 0xb0a5a0b4b0a450a44051ba60541040bab4975497b0a56072ba62b7627562b052405150a895b754b7b497b2a5b765b26576a275a265a250a2a082a072))).map Grid.toRows)
private def box30498_3_gram29_run0 : Option (Grid 12) := box30498_3_gram29_run0Rows.map Grid.ofRows
private theorem box30498_3_gram29_run0_eq : (box30498_3_gram28_left.bind (run row30498Orientation.signs 30 0xb0a5a0b4b0a450a44051ba60541040bab4975497b0a56072ba62b7627562b052405150a895b754b7b497b2a5b765b26576a275a265a250a2a082a072)) = box30498_3_gram29_run0 := by decide +kernel

private theorem box30498_3_gram29_run : box30498_3_gram28_left.bind (run row30498Orientation.signs 30 0xb0a5a0b4b0a450a44051ba60541040bab4975497b0a56072ba62b7627562b052405150a895b754b7b497b2a5b765b26576a275a265a250a2a082a072) = box30498_3_gram29_run0 :=
  box30498_3_gram29_run0_eq

def box30498_3_gram29 : Tree 12 := .close 30 0xb0a5a0b4b0a450a44051ba60541040bab4975497b0a56072ba62b7627562b052405150a895b754b7b497b2a5b765b26576a275a265a250a2a082a072
private theorem box30498_3_gram29_checked : box30498_3_gram29.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram28_left = true :=
  Tree.checkToFrom_close_eq box30498_3_gram29_run (by decide +kernel)

private def box30498_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram28_right.bind (run row30498Orientation.signs 22 0x504154a0549740a550a4405140ba95b7b4975497b7627562b05295b7b765b26576a275a265a250a2a072ba62))).map Grid.toRows)
private def box30498_3_gram30_run0 : Option (Grid 12) := box30498_3_gram30_run0Rows.map Grid.ofRows
private theorem box30498_3_gram30_run0_eq : (box30498_3_gram28_right.bind (run row30498Orientation.signs 22 0x504154a0549740a550a4405140ba95b7b4975497b7627562b05295b7b765b26576a275a265a250a2a072ba62)) = box30498_3_gram30_run0 := by decide +kernel

private theorem box30498_3_gram30_run : box30498_3_gram28_right.bind (run row30498Orientation.signs 22 0x504154a0549740a550a4405140ba95b7b4975497b7627562b05295b7b765b26576a275a265a250a2a072ba62) = box30498_3_gram30_run0 :=
  box30498_3_gram30_run0_eq

def box30498_3_gram30 : Tree 12 := .close 22 0x504154a0549740a550a4405140ba95b7b4975497b7627562b05295b7b765b26576a275a265a250a2a072ba62
private theorem box30498_3_gram30_checked : box30498_3_gram30.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram28_right = true :=
  Tree.checkToFrom_close_eq box30498_3_gram30_run (by decide +kernel)

def box30498_3_gram28 : Tree 12 := .split 6 0xb76265a050a8b7a5b2a550a2 2 10 (-99269610860844) box30498_3_gram29 box30498_3_gram30
private theorem box30498_3_gram28_checked : box30498_3_gram28.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram27_left = true :=
  Tree.checkToFrom_split_eq box30498_3_gram28_run box30498_3_gram28_left_eq box30498_3_gram28_right_eq box30498_3_gram29_checked box30498_3_gram30_checked

private def box30498_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram27_right.bind (run row30498Orientation.signs 9 0x4051549795b7b497b762b052b7a5b2a550a2))).map Grid.toRows)
private def box30498_3_gram31_run0 : Option (Grid 12) := box30498_3_gram31_run0Rows.map Grid.ofRows
private theorem box30498_3_gram31_run0_eq : (box30498_3_gram27_right.bind (run row30498Orientation.signs 9 0x4051549795b7b497b762b052b7a5b2a550a2)) = box30498_3_gram31_run0 := by decide +kernel

private theorem box30498_3_gram31_run : box30498_3_gram27_right.bind (run row30498Orientation.signs 9 0x4051549795b7b497b762b052b7a5b2a550a2) = box30498_3_gram31_run0 :=
  box30498_3_gram31_run0_eq

private def box30498_3_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram31_run0 0 0 2 10 (-99269610860844) false).map Grid.toRows)
private def box30498_3_gram31_left : Option (Grid 12) := box30498_3_gram31_leftRows.map Grid.ofRows
private theorem box30498_3_gram31_left_eq : splitChild? row30498Orientation.signs box30498_3_gram31_run0 0 0 2 10 (-99269610860844) false = box30498_3_gram31_left := by decide +kernel

private def box30498_3_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram31_run0 0 0 2 10 (-99269610860844) true).map Grid.toRows)
private def box30498_3_gram31_right : Option (Grid 12) := box30498_3_gram31_rightRows.map Grid.ofRows
private theorem box30498_3_gram31_right_eq : splitChild? row30498Orientation.signs box30498_3_gram31_run0 0 0 2 10 (-99269610860844) true = box30498_3_gram31_right := by decide +kernel

private def box30498_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram31_left.bind (run row30498Orientation.signs 27 0x541054b750b7b49770a640a66475a0b4b0a46072b762b05240515041541040ba50a8b2a6b2a5b0a576a265a2b0a250a2a082a072ba62))).map Grid.toRows)
private def box30498_3_gram32_run0 : Option (Grid 12) := box30498_3_gram32_run0Rows.map Grid.ofRows
private theorem box30498_3_gram32_run0_eq : (box30498_3_gram31_left.bind (run row30498Orientation.signs 27 0x541054b750b7b49770a640a66475a0b4b0a46072b762b05240515041541040ba50a8b2a6b2a5b0a576a265a2b0a250a2a082a072ba62)) = box30498_3_gram32_run0 := by decide +kernel

private theorem box30498_3_gram32_run : box30498_3_gram31_left.bind (run row30498Orientation.signs 27 0x541054b750b7b49770a640a66475a0b4b0a46072b762b05240515041541040ba50a8b2a6b2a5b0a576a265a2b0a250a2a082a072ba62) = box30498_3_gram32_run0 :=
  box30498_3_gram32_run0_eq

def box30498_3_gram32 : Tree 12 := .close 27 0x541054b750b7b49770a640a66475a0b4b0a46072b762b05240515041541040ba50a8b2a6b2a5b0a576a265a2b0a250a2a082a072ba62
private theorem box30498_3_gram32_checked : box30498_3_gram32.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram31_left = true :=
  Tree.checkToFrom_close_eq box30498_3_gram32_run (by decide +kernel)

private def box30498_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram31_right.bind (run row30498Orientation.signs 27 0x40a6647560a4a054647242514051504154a02150541040ba549742a6b0524051504140ba95b765a7549776a275a2b0a250a2a072ba62))).map Grid.toRows)
private def box30498_3_gram33_run0 : Option (Grid 12) := box30498_3_gram33_run0Rows.map Grid.ofRows
private theorem box30498_3_gram33_run0_eq : (box30498_3_gram31_right.bind (run row30498Orientation.signs 27 0x40a6647560a4a054647242514051504154a02150541040ba549742a6b0524051504140ba95b765a7549776a275a2b0a250a2a072ba62)) = box30498_3_gram33_run0 := by decide +kernel

private theorem box30498_3_gram33_run : box30498_3_gram31_right.bind (run row30498Orientation.signs 27 0x40a6647560a4a054647242514051504154a02150541040ba549742a6b0524051504140ba95b765a7549776a275a2b0a250a2a072ba62) = box30498_3_gram33_run0 :=
  box30498_3_gram33_run0_eq

def box30498_3_gram33 : Tree 12 := .close 27 0x40a6647560a4a054647242514051504154a02150541040ba549742a6b0524051504140ba95b765a7549776a275a2b0a250a2a072ba62
private theorem box30498_3_gram33_checked : box30498_3_gram33.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram31_right = true :=
  Tree.checkToFrom_close_eq box30498_3_gram33_run (by decide +kernel)

def box30498_3_gram31 : Tree 12 := .split 9 0x4051549795b7b497b762b052b7a5b2a550a2 2 10 (-99269610860844) box30498_3_gram32 box30498_3_gram33
private theorem box30498_3_gram31_checked : box30498_3_gram31.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram27_right = true :=
  Tree.checkToFrom_split_eq box30498_3_gram31_run box30498_3_gram31_left_eq box30498_3_gram31_right_eq box30498_3_gram32_checked box30498_3_gram33_checked

def box30498_3_gram27 : Tree 12 := .split 6 0xa072607270a676a2a082a072 5 10 (80181485769809) box30498_3_gram28 box30498_3_gram31
private theorem box30498_3_gram27_checked : box30498_3_gram27.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram26_left = true :=
  Tree.checkToFrom_split_eq box30498_3_gram27_run box30498_3_gram27_left_eq box30498_3_gram27_right_eq box30498_3_gram28_checked box30498_3_gram31_checked

private def box30498_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram26_right.bind (run row30498Orientation.signs 3 0xa072876276a2))).map Grid.toRows)
private def box30498_3_gram34_run0 : Option (Grid 12) := box30498_3_gram34_run0Rows.map Grid.ofRows
private theorem box30498_3_gram34_run0_eq : (box30498_3_gram26_right.bind (run row30498Orientation.signs 3 0xa072876276a2)) = box30498_3_gram34_run0 := by decide +kernel

private theorem box30498_3_gram34_run : box30498_3_gram26_right.bind (run row30498Orientation.signs 3 0xa072876276a2) = box30498_3_gram34_run0 :=
  box30498_3_gram34_run0_eq

private def box30498_3_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram34_run0 0 0 5 10 (80181485769809) false).map Grid.toRows)
private def box30498_3_gram34_left : Option (Grid 12) := box30498_3_gram34_leftRows.map Grid.ofRows
private theorem box30498_3_gram34_left_eq : splitChild? row30498Orientation.signs box30498_3_gram34_run0 0 0 5 10 (80181485769809) false = box30498_3_gram34_left := by decide +kernel

private def box30498_3_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram34_run0 0 0 5 10 (80181485769809) true).map Grid.toRows)
private def box30498_3_gram34_right : Option (Grid 12) := box30498_3_gram34_rightRows.map Grid.ofRows
private theorem box30498_3_gram34_right_eq : splitChild? row30498Orientation.signs box30498_3_gram34_run0 0 0 5 10 (80181485769809) true = box30498_3_gram34_right := by decide +kernel

private def box30498_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram34_left.bind (run row30498Orientation.signs 7 0x70a6a082b76265a7b7a5b2a582a5))).map Grid.toRows)
private def box30498_3_gram35_run0 : Option (Grid 12) := box30498_3_gram35_run0Rows.map Grid.ofRows
private theorem box30498_3_gram35_run0_eq : (box30498_3_gram34_left.bind (run row30498Orientation.signs 7 0x70a6a082b76265a7b7a5b2a582a5)) = box30498_3_gram35_run0 := by decide +kernel

private theorem box30498_3_gram35_run : box30498_3_gram34_left.bind (run row30498Orientation.signs 7 0x70a6a082b76265a7b7a5b2a582a5) = box30498_3_gram35_run0 :=
  box30498_3_gram35_run0_eq

private def box30498_3_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram35_run0 0 0 2 10 (-75714940659644) false).map Grid.toRows)
private def box30498_3_gram35_left : Option (Grid 12) := box30498_3_gram35_leftRows.map Grid.ofRows
private theorem box30498_3_gram35_left_eq : splitChild? row30498Orientation.signs box30498_3_gram35_run0 0 0 2 10 (-75714940659644) false = box30498_3_gram35_left := by decide +kernel

private def box30498_3_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram35_run0 0 0 2 10 (-75714940659644) true).map Grid.toRows)
private def box30498_3_gram35_right : Option (Grid 12) := box30498_3_gram35_rightRows.map Grid.ofRows
private theorem box30498_3_gram35_right_eq : splitChild? row30498Orientation.signs box30498_3_gram35_run0 0 0 2 10 (-75714940659644) true = box30498_3_gram35_right := by decide +kernel

private def box30498_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram35_left.bind (run row30498Orientation.signs 32 0x219797a692a67196a97697b596b5b7a592a571a5ba9596759175617595a491a4a954a1547154547171a5a175a194719471205497a975917591a461522150a120712095b7a975b76570a250a2a082a0727562215095b782a5b76576a275a265a270a250a2a082a072))).map Grid.toRows)
private def box30498_3_gram36_run0 : Option (Grid 12) := box30498_3_gram36_run0Rows.map Grid.ofRows
private theorem box30498_3_gram36_run0_eq : (box30498_3_gram35_left.bind (run row30498Orientation.signs 32 0x219797a692a67196a97697b596b5b7a592a571a5ba9596759175617595a491a4a954a1547154547171a5a175a194719471205497a975917591a461522150a120712095b7a975b76570a250a2a082a0727562215095b782a5b76576a275a265a270a250a2a082a072)) = box30498_3_gram36_run0 := by decide +kernel

private def box30498_3_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram36_run0.bind (run row30498Orientation.signs 20 0x219797a692a67196a97697b596b5b7a592a571a5ba9596759175617595a491a4a954a15471545471))).map Grid.toRows)
private def box30498_3_gram36_run32 : Option (Grid 12) := box30498_3_gram36_run32Rows.map Grid.ofRows
private theorem box30498_3_gram36_run32_eq : (box30498_3_gram36_run0.bind (run row30498Orientation.signs 20 0x219797a692a67196a97697b596b5b7a592a571a5ba9596759175617595a491a4a954a15471545471)) = box30498_3_gram36_run32 := by decide +kernel

private theorem box30498_3_gram36_run : box30498_3_gram35_left.bind (run row30498Orientation.signs 52 0x219797a692a67196a97697b596b5b7a592a571a5ba9596759175617595a491a4a954a1547154547171a5a175a194719471205497a975917591a461522150a120712095b7a975b76570a250a2a082a0727562215095b782a5b76576a275a265a270a250a2a082a072) = box30498_3_gram36_run32 :=
  run_from_eq row30498Orientation.signs 32 20 0x219797a692a67196a97697b596b5b7a592a571a5ba9596759175617595a491a4a954a1547154547171a5a175a194719471205497a975917591a461522150a120712095b7a975b76570a250a2a082a0727562215095b782a5b76576a275a265a270a250a2a082a072 box30498_3_gram36_run0_eq (box30498_3_gram36_run32_eq)

def box30498_3_gram36 : Tree 12 := .close 52 0x219797a692a67196a97697b596b5b7a592a571a5ba9596759175617595a491a4a954a1547154547171a5a175a194719471205497a975917591a461522150a120712095b7a975b76570a250a2a082a0727562215095b782a5b76576a275a265a270a250a2a082a072
private theorem box30498_3_gram36_checked : box30498_3_gram36.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram35_left = true :=
  Tree.checkToFrom_close_eq box30498_3_gram36_run (by decide +kernel)

private def box30498_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram35_right.bind (run row30498Orientation.signs 32 0xa69797a6a97696b596a49574a95464a26452547142517120549774a542a521a5a975a15454717120549754a1215095b7b76570a250a2a082b7627562a152215042a770a682a5b26576a265a250a2a072))).map Grid.toRows)
private def box30498_3_gram37_run0 : Option (Grid 12) := box30498_3_gram37_run0Rows.map Grid.ofRows
private theorem box30498_3_gram37_run0_eq : (box30498_3_gram35_right.bind (run row30498Orientation.signs 32 0xa69797a6a97696b596a49574a95464a26452547142517120549774a542a521a5a975a15454717120549754a1215095b7b76570a250a2a082b7627562a152215042a770a682a5b26576a265a250a2a072)) = box30498_3_gram37_run0 := by decide +kernel

private def box30498_3_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram37_run0.bind (run row30498Orientation.signs 8 0xa69797a6a97696b596a49574a95464a2))).map Grid.toRows)
private def box30498_3_gram37_run32 : Option (Grid 12) := box30498_3_gram37_run32Rows.map Grid.ofRows
private theorem box30498_3_gram37_run32_eq : (box30498_3_gram37_run0.bind (run row30498Orientation.signs 8 0xa69797a6a97696b596a49574a95464a2)) = box30498_3_gram37_run32 := by decide +kernel

private theorem box30498_3_gram37_run : box30498_3_gram35_right.bind (run row30498Orientation.signs 40 0xa69797a6a97696b596a49574a95464a26452547142517120549774a542a521a5a975a15454717120549754a1215095b7b76570a250a2a082b7627562a152215042a770a682a5b26576a265a250a2a072) = box30498_3_gram37_run32 :=
  run_from_eq row30498Orientation.signs 32 8 0xa69797a6a97696b596a49574a95464a26452547142517120549774a542a521a5a975a15454717120549754a1215095b7b76570a250a2a082b7627562a152215042a770a682a5b26576a265a250a2a072 box30498_3_gram37_run0_eq (box30498_3_gram37_run32_eq)

def box30498_3_gram37 : Tree 12 := .close 40 0xa69797a6a97696b596a49574a95464a26452547142517120549774a542a521a5a975a15454717120549754a1215095b7b76570a250a2a082b7627562a152215042a770a682a5b26576a265a250a2a072
private theorem box30498_3_gram37_checked : box30498_3_gram37.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram35_right = true :=
  Tree.checkToFrom_close_eq box30498_3_gram37_run (by decide +kernel)

def box30498_3_gram35 : Tree 12 := .split 7 0x70a6a082b76265a7b7a5b2a582a5 2 10 (-75714940659644) box30498_3_gram36 box30498_3_gram37
private theorem box30498_3_gram35_checked : box30498_3_gram35.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram34_left = true :=
  Tree.checkToFrom_split_eq box30498_3_gram35_run box30498_3_gram35_left_eq box30498_3_gram35_right_eq box30498_3_gram36_checked box30498_3_gram37_checked

private def box30498_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram34_right.bind (run row30498Orientation.signs 2 0x70a6b7a5))).map Grid.toRows)
private def box30498_3_gram38_run0 : Option (Grid 12) := box30498_3_gram38_run0Rows.map Grid.ofRows
private theorem box30498_3_gram38_run0_eq : (box30498_3_gram34_right.bind (run row30498Orientation.signs 2 0x70a6b7a5)) = box30498_3_gram38_run0 := by decide +kernel

private theorem box30498_3_gram38_run : box30498_3_gram34_right.bind (run row30498Orientation.signs 2 0x70a6b7a5) = box30498_3_gram38_run0 :=
  box30498_3_gram38_run0_eq

private def box30498_3_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram38_run0 0 0 2 10 (-75714940659644) false).map Grid.toRows)
private def box30498_3_gram38_left : Option (Grid 12) := box30498_3_gram38_leftRows.map Grid.ofRows
private theorem box30498_3_gram38_left_eq : splitChild? row30498Orientation.signs box30498_3_gram38_run0 0 0 2 10 (-75714940659644) false = box30498_3_gram38_left := by decide +kernel

private def box30498_3_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram38_run0 0 0 2 10 (-75714940659644) true).map Grid.toRows)
private def box30498_3_gram38_right : Option (Grid 12) := box30498_3_gram38_rightRows.map Grid.ofRows
private theorem box30498_3_gram38_right_eq : splitChild? row30498Orientation.signs box30498_3_gram38_run0 0 0 2 10 (-75714940659644) true = box30498_3_gram38_right := by decide +kernel

private def box30498_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram38_left.bind (run row30498Orientation.signs 12 0x95b7a082a0726072b76265a7b2a582a576a275a270a2a072))).map Grid.toRows)
private def box30498_3_gram39_run0 : Option (Grid 12) := box30498_3_gram39_run0Rows.map Grid.ofRows
private theorem box30498_3_gram39_run0_eq : (box30498_3_gram38_left.bind (run row30498Orientation.signs 12 0x95b7a082a0726072b76265a7b2a582a576a275a270a2a072)) = box30498_3_gram39_run0 := by decide +kernel

private theorem box30498_3_gram39_run : box30498_3_gram38_left.bind (run row30498Orientation.signs 12 0x95b7a082a0726072b76265a7b2a582a576a275a270a2a072) = box30498_3_gram39_run0 :=
  box30498_3_gram39_run0_eq

private def box30498_3_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram39_run0 0 0 5 10 (90740355872004) false).map Grid.toRows)
private def box30498_3_gram39_left : Option (Grid 12) := box30498_3_gram39_leftRows.map Grid.ofRows
private theorem box30498_3_gram39_left_eq : splitChild? row30498Orientation.signs box30498_3_gram39_run0 0 0 5 10 (90740355872004) false = box30498_3_gram39_left := by decide +kernel

private def box30498_3_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram39_run0 0 0 5 10 (90740355872004) true).map Grid.toRows)
private def box30498_3_gram39_right : Option (Grid 12) := box30498_3_gram39_rightRows.map Grid.ofRows
private theorem box30498_3_gram39_right_eq : splitChild? row30498Orientation.signs box30498_3_gram39_run0 0 0 5 10 (90740355872004) true = box30498_3_gram39_right := by decide +kernel

private def box30498_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram39_left.bind (run row30498Orientation.signs 26 0x50b660b5b0a450a4605240515041541040bab4975497ba75b7627562b052405195b754b7b497b7a5b2a5b765b26575a265a250a2))).map Grid.toRows)
private def box30498_3_gram40_run0 : Option (Grid 12) := box30498_3_gram40_run0Rows.map Grid.ofRows
private theorem box30498_3_gram40_run0_eq : (box30498_3_gram39_left.bind (run row30498Orientation.signs 26 0x50b660b5b0a450a4605240515041541040bab4975497ba75b7627562b052405195b754b7b497b7a5b2a5b765b26575a265a250a2)) = box30498_3_gram40_run0 := by decide +kernel

private theorem box30498_3_gram40_run : box30498_3_gram39_left.bind (run row30498Orientation.signs 26 0x50b660b5b0a450a4605240515041541040bab4975497ba75b7627562b052405195b754b7b497b7a5b2a5b765b26575a265a250a2) = box30498_3_gram40_run0 :=
  box30498_3_gram40_run0_eq

def box30498_3_gram40 : Tree 12 := .close 26 0x50b660b5b0a450a4605240515041541040bab4975497ba75b7627562b052405195b754b7b497b7a5b2a5b765b26575a265a250a2
private theorem box30498_3_gram40_checked : box30498_3_gram40.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram39_left = true :=
  Tree.checkToFrom_close_eq box30498_3_gram40_run (by decide +kernel)

private def box30498_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram39_right.bind (run row30498Orientation.signs 27 0xba60ba40b0a540a5b065a0b450a4b05240515041541040bab4975497ba62b762b052405195b75497b7a5b2a5b765b26575a265a250a2))).map Grid.toRows)
private def box30498_3_gram41_run0 : Option (Grid 12) := box30498_3_gram41_run0Rows.map Grid.ofRows
private theorem box30498_3_gram41_run0_eq : (box30498_3_gram39_right.bind (run row30498Orientation.signs 27 0xba60ba40b0a540a5b065a0b450a4b05240515041541040bab4975497ba62b762b052405195b75497b7a5b2a5b765b26575a265a250a2)) = box30498_3_gram41_run0 := by decide +kernel

private theorem box30498_3_gram41_run : box30498_3_gram39_right.bind (run row30498Orientation.signs 27 0xba60ba40b0a540a5b065a0b450a4b05240515041541040bab4975497ba62b762b052405195b75497b7a5b2a5b765b26575a265a250a2) = box30498_3_gram41_run0 :=
  box30498_3_gram41_run0_eq

def box30498_3_gram41 : Tree 12 := .close 27 0xba60ba40b0a540a5b065a0b450a4b05240515041541040bab4975497ba62b762b052405195b75497b7a5b2a5b765b26575a265a250a2
private theorem box30498_3_gram41_checked : box30498_3_gram41.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram39_right = true :=
  Tree.checkToFrom_close_eq box30498_3_gram41_run (by decide +kernel)

def box30498_3_gram39 : Tree 12 := .split 12 0x95b7a082a0726072b76265a7b2a582a576a275a270a2a072 5 10 (90740355872004) box30498_3_gram40 box30498_3_gram41
private theorem box30498_3_gram39_checked : box30498_3_gram39.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram38_left = true :=
  Tree.checkToFrom_split_eq box30498_3_gram39_run box30498_3_gram39_left_eq box30498_3_gram39_right_eq box30498_3_gram40_checked box30498_3_gram41_checked

private def box30498_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram38_right.bind (run row30498Orientation.signs 10 0xb762b265807387a265a770a682a576a275a2a072))).map Grid.toRows)
private def box30498_3_gram42_run0 : Option (Grid 12) := box30498_3_gram42_run0Rows.map Grid.ofRows
private theorem box30498_3_gram42_run0_eq : (box30498_3_gram38_right.bind (run row30498Orientation.signs 10 0xb762b265807387a265a770a682a576a275a2a072)) = box30498_3_gram42_run0 := by decide +kernel

private theorem box30498_3_gram42_run : box30498_3_gram38_right.bind (run row30498Orientation.signs 10 0xb762b265807387a265a770a682a576a275a2a072) = box30498_3_gram42_run0 :=
  box30498_3_gram42_run0_eq

private def box30498_3_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram42_run0 0 0 5 10 (90740355872004) false).map Grid.toRows)
private def box30498_3_gram42_left : Option (Grid 12) := box30498_3_gram42_leftRows.map Grid.ofRows
private theorem box30498_3_gram42_left_eq : splitChild? row30498Orientation.signs box30498_3_gram42_run0 0 0 5 10 (90740355872004) false = box30498_3_gram42_left := by decide +kernel

private def box30498_3_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram42_run0 0 0 5 10 (90740355872004) true).map Grid.toRows)
private def box30498_3_gram42_right : Option (Grid 12) := box30498_3_gram42_rightRows.map Grid.ofRows
private theorem box30498_3_gram42_right_eq : splitChild? row30498Orientation.signs box30498_3_gram42_run0 0 0 5 10 (90740355872004) true = box30498_3_gram42_right := by decide +kernel

private def box30498_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram42_left.bind (run row30498Orientation.signs 31 0x541040a550a4405150415410549740a550a4a0824051504195b7549740a5807387a250a2a082b762756295b754b7b4975497b7a582a5b765b26575a265a2))).map Grid.toRows)
private def box30498_3_gram43_run0 : Option (Grid 12) := box30498_3_gram43_run0Rows.map Grid.ofRows
private theorem box30498_3_gram43_run0_eq : (box30498_3_gram42_left.bind (run row30498Orientation.signs 31 0x541040a550a4405150415410549740a550a4a0824051504195b7549740a5807387a250a2a082b762756295b754b7b4975497b7a582a5b765b26575a265a2)) = box30498_3_gram43_run0 := by decide +kernel

private theorem box30498_3_gram43_run : box30498_3_gram42_left.bind (run row30498Orientation.signs 31 0x541040a550a4405150415410549740a550a4a0824051504195b7549740a5807387a250a2a082b762756295b754b7b4975497b7a582a5b765b26575a265a2) = box30498_3_gram43_run0 :=
  box30498_3_gram43_run0_eq

def box30498_3_gram43 : Tree 12 := .close 31 0x541040a550a4405150415410549740a550a4a0824051504195b7549740a5807387a250a2a082b762756295b754b7b4975497b7a582a5b765b26575a265a2
private theorem box30498_3_gram43_checked : box30498_3_gram43.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram42_left = true :=
  Tree.checkToFrom_close_eq box30498_3_gram43_run (by decide +kernel)

private def box30498_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram42_right.bind (run row30498Orientation.signs 32 0xa042405142a0428042a650a4a05484a2405150416480428054104210549784a540a550a2a0824051504140ba95b7b49754972185ba75807387a2b0a250a2a082b762b05295b7b7a582a581a5ba75b765b26575a265a250a2))).map Grid.toRows)
private def box30498_3_gram44_run0 : Option (Grid 12) := box30498_3_gram44_run0Rows.map Grid.ofRows
private theorem box30498_3_gram44_run0_eq : (box30498_3_gram42_right.bind (run row30498Orientation.signs 32 0xa042405142a0428042a650a4a05484a2405150416480428054104210549784a540a550a2a0824051504140ba95b7b49754972185ba75807387a2b0a250a2a082b762b05295b7b7a582a581a5ba75b765b26575a265a250a2)) = box30498_3_gram44_run0 := by decide +kernel

private def box30498_3_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram44_run0.bind (run row30498Orientation.signs 12 0xa042405142a0428042a650a4a05484a24051504164804280))).map Grid.toRows)
private def box30498_3_gram44_run32 : Option (Grid 12) := box30498_3_gram44_run32Rows.map Grid.ofRows
private theorem box30498_3_gram44_run32_eq : (box30498_3_gram44_run0.bind (run row30498Orientation.signs 12 0xa042405142a0428042a650a4a05484a24051504164804280)) = box30498_3_gram44_run32 := by decide +kernel

private theorem box30498_3_gram44_run : box30498_3_gram42_right.bind (run row30498Orientation.signs 44 0xa042405142a0428042a650a4a05484a2405150416480428054104210549784a540a550a2a0824051504140ba95b7b49754972185ba75807387a2b0a250a2a082b762b05295b7b7a582a581a5ba75b765b26575a265a250a2) = box30498_3_gram44_run32 :=
  run_from_eq row30498Orientation.signs 32 12 0xa042405142a0428042a650a4a05484a2405150416480428054104210549784a540a550a2a0824051504140ba95b7b49754972185ba75807387a2b0a250a2a082b762b05295b7b7a582a581a5ba75b765b26575a265a250a2 box30498_3_gram44_run0_eq (box30498_3_gram44_run32_eq)

def box30498_3_gram44 : Tree 12 := .close 44 0xa042405142a0428042a650a4a05484a2405150416480428054104210549784a540a550a2a0824051504140ba95b7b49754972185ba75807387a2b0a250a2a082b762b05295b7b7a582a581a5ba75b765b26575a265a250a2
private theorem box30498_3_gram44_checked : box30498_3_gram44.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram42_right = true :=
  Tree.checkToFrom_close_eq box30498_3_gram44_run (by decide +kernel)

def box30498_3_gram42 : Tree 12 := .split 10 0xb762b265807387a265a770a682a576a275a2a072 5 10 (90740355872004) box30498_3_gram43 box30498_3_gram44
private theorem box30498_3_gram42_checked : box30498_3_gram42.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram38_right = true :=
  Tree.checkToFrom_split_eq box30498_3_gram42_run box30498_3_gram42_left_eq box30498_3_gram42_right_eq box30498_3_gram43_checked box30498_3_gram44_checked

def box30498_3_gram38 : Tree 12 := .split 2 0x70a6b7a5 2 10 (-75714940659644) box30498_3_gram39 box30498_3_gram42
private theorem box30498_3_gram38_checked : box30498_3_gram38.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram34_right = true :=
  Tree.checkToFrom_split_eq box30498_3_gram38_run box30498_3_gram38_left_eq box30498_3_gram38_right_eq box30498_3_gram39_checked box30498_3_gram42_checked

def box30498_3_gram34 : Tree 12 := .split 3 0xa072876276a2 5 10 (80181485769809) box30498_3_gram35 box30498_3_gram38
private theorem box30498_3_gram34_checked : box30498_3_gram34.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram26_right = true :=
  Tree.checkToFrom_split_eq box30498_3_gram34_run box30498_3_gram34_left_eq box30498_3_gram34_right_eq box30498_3_gram35_checked box30498_3_gram38_checked

def box30498_3_gram26 : Tree 12 := .split 0 0x0 2 10 (-87492275760244) box30498_3_gram27 box30498_3_gram34
private theorem box30498_3_gram26_checked : box30498_3_gram26.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram12_right = true :=
  Tree.checkToFrom_split_eq box30498_3_gram26_run box30498_3_gram26_left_eq box30498_3_gram26_right_eq box30498_3_gram27_checked box30498_3_gram34_checked

def box30498_3_gram12 : Tree 12 := .split 1 0xa082 5 10 (59063745565420) box30498_3_gram13 box30498_3_gram26
theorem box30498_3_gram12_checked : box30498_3_gram12.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram11_left = true :=
  Tree.checkToFrom_split_eq box30498_3_gram12_run box30498_3_gram12_left_eq box30498_3_gram12_right_eq box30498_3_gram13_checked box30498_3_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
