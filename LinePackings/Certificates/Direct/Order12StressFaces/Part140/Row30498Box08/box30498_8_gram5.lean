module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box08.Bounds

/-! # Gram checks for row 30498 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram4_left.bind (run row30498Orientation.signs 1 0xa154))).map Grid.toRows)
private def box30498_8_gram5_run0 : Option (Grid 12) := box30498_8_gram5_run0Rows.map Grid.ofRows
private theorem box30498_8_gram5_run0_eq : (box30498_8_gram4_left.bind (run row30498Orientation.signs 1 0xa154)) = box30498_8_gram5_run0 := by decide +kernel

private theorem box30498_8_gram5_run : box30498_8_gram4_left.bind (run row30498Orientation.signs 1 0xa154) = box30498_8_gram5_run0 :=
  box30498_8_gram5_run0_eq

private def box30498_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram5_run0 0 0 2 10 (-91561698861648) false).map Grid.toRows)
private def box30498_8_gram5_left : Option (Grid 12) := box30498_8_gram5_leftRows.map Grid.ofRows
private theorem box30498_8_gram5_left_eq : splitChild? row30498Orientation.signs box30498_8_gram5_run0 0 0 2 10 (-91561698861648) false = box30498_8_gram5_left := by decide +kernel

private def box30498_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram5_run0 0 0 2 10 (-91561698861648) true).map Grid.toRows)
private def box30498_8_gram5_right : Option (Grid 12) := box30498_8_gram5_rightRows.map Grid.ofRows
private theorem box30498_8_gram5_right_eq : splitChild? row30498Orientation.signs box30498_8_gram5_run0 0 0 2 10 (-91561698861648) true = box30498_8_gram5_right := by decide +kernel

private def box30498_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram5_left.bind (run row30498Orientation.signs 13 0xa120712065a082a0215050a870a250a2a07270a676a2a082a072))).map Grid.toRows)
private def box30498_8_gram6_run0 : Option (Grid 12) := box30498_8_gram6_run0Rows.map Grid.ofRows
private theorem box30498_8_gram6_run0_eq : (box30498_8_gram5_left.bind (run row30498Orientation.signs 13 0xa120712065a082a0215050a870a250a2a07270a676a2a082a072)) = box30498_8_gram6_run0 := by decide +kernel

private theorem box30498_8_gram6_run : box30498_8_gram5_left.bind (run row30498Orientation.signs 13 0xa120712065a082a0215050a870a250a2a07270a676a2a082a072) = box30498_8_gram6_run0 :=
  box30498_8_gram6_run0_eq

private def box30498_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram6_run0 0 0 5 10 (41559269143757) false).map Grid.toRows)
private def box30498_8_gram6_left : Option (Grid 12) := box30498_8_gram6_leftRows.map Grid.ofRows
private theorem box30498_8_gram6_left_eq : splitChild? row30498Orientation.signs box30498_8_gram6_run0 0 0 5 10 (41559269143757) false = box30498_8_gram6_left := by decide +kernel

private def box30498_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram6_run0 0 0 5 10 (41559269143757) true).map Grid.toRows)
private def box30498_8_gram6_right : Option (Grid 12) := box30498_8_gram6_rightRows.map Grid.ofRows
private theorem box30498_8_gram6_right_eq : splitChild? row30498Orientation.signs box30498_8_gram6_run0 0 0 5 10 (41559269143757) true = box30498_8_gram6_right := by decide +kernel

private def box30498_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram6_left.bind (run row30498Orientation.signs 13 0x547174a5547174a554717120b7627562215050a8b7a5b2a565a2))).map Grid.toRows)
private def box30498_8_gram7_run0 : Option (Grid 12) := box30498_8_gram7_run0Rows.map Grid.ofRows
private theorem box30498_8_gram7_run0_eq : (box30498_8_gram6_left.bind (run row30498Orientation.signs 13 0x547174a5547174a554717120b7627562215050a8b7a5b2a565a2)) = box30498_8_gram7_run0 := by decide +kernel

private theorem box30498_8_gram7_run : box30498_8_gram6_left.bind (run row30498Orientation.signs 13 0x547174a5547174a554717120b7627562215050a8b7a5b2a565a2) = box30498_8_gram7_run0 :=
  box30498_8_gram7_run0_eq

private def box30498_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram7_run0 0 0 2 10 (-103116809605574) false).map Grid.toRows)
private def box30498_8_gram7_left : Option (Grid 12) := box30498_8_gram7_leftRows.map Grid.ofRows
private theorem box30498_8_gram7_left_eq : splitChild? row30498Orientation.signs box30498_8_gram7_run0 0 0 2 10 (-103116809605574) false = box30498_8_gram7_left := by decide +kernel

private def box30498_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram7_run0 0 0 2 10 (-103116809605574) true).map Grid.toRows)
private def box30498_8_gram7_right : Option (Grid 12) := box30498_8_gram7_rightRows.map Grid.ofRows
private theorem box30498_8_gram7_right_eq : splitChild? row30498Orientation.signs box30498_8_gram7_run0 0 0 2 10 (-103116809605574) true = box30498_8_gram7_right := by decide +kernel

private def box30498_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram7_left.bind (run row30498Orientation.signs 14 0xb794b754756254717120b49774a5b475b76576a275a265a270a2a082))).map Grid.toRows)
private def box30498_8_gram8_run0 : Option (Grid 12) := box30498_8_gram8_run0Rows.map Grid.ofRows
private theorem box30498_8_gram8_run0_eq : (box30498_8_gram7_left.bind (run row30498Orientation.signs 14 0xb794b754756254717120b49774a5b475b76576a275a265a270a2a082)) = box30498_8_gram8_run0 := by decide +kernel

private theorem box30498_8_gram8_run : box30498_8_gram7_left.bind (run row30498Orientation.signs 14 0xb794b754756254717120b49774a5b475b76576a275a265a270a2a082) = box30498_8_gram8_run0 :=
  box30498_8_gram8_run0_eq

def box30498_8_gram8 : Tree 12 := .close 14 0xb794b754756254717120b49774a5b475b76576a275a265a270a2a082
private theorem box30498_8_gram8_checked : box30498_8_gram8.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box30498_8_gram8_run (by decide +kernel)

private def box30498_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram7_right.bind (run row30498Orientation.signs 14 0xb795b7949574b75475625471712095b7b497b475b76576a265a270a2))).map Grid.toRows)
private def box30498_8_gram9_run0 : Option (Grid 12) := box30498_8_gram9_run0Rows.map Grid.ofRows
private theorem box30498_8_gram9_run0_eq : (box30498_8_gram7_right.bind (run row30498Orientation.signs 14 0xb795b7949574b75475625471712095b7b497b475b76576a265a270a2)) = box30498_8_gram9_run0 := by decide +kernel

private theorem box30498_8_gram9_run : box30498_8_gram7_right.bind (run row30498Orientation.signs 14 0xb795b7949574b75475625471712095b7b497b475b76576a265a270a2) = box30498_8_gram9_run0 :=
  box30498_8_gram9_run0_eq

def box30498_8_gram9 : Tree 12 := .close 14 0xb795b7949574b75475625471712095b7b497b475b76576a265a270a2
private theorem box30498_8_gram9_checked : box30498_8_gram9.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box30498_8_gram9_run (by decide +kernel)

def box30498_8_gram7 : Tree 12 := .split 13 0x547174a5547174a554717120b7627562215050a8b7a5b2a565a2 2 10 (-103116809605574) box30498_8_gram8 box30498_8_gram9
private theorem box30498_8_gram7_checked : box30498_8_gram7.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box30498_8_gram7_run box30498_8_gram7_left_eq box30498_8_gram7_right_eq box30498_8_gram8_checked box30498_8_gram9_checked

private def box30498_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram6_right.bind (run row30498Orientation.signs 20 0x74a5547174a5547174a5547154a17120a17570a2a082b7627562215050a8b7a5b2a582a565a250a2))).map Grid.toRows)
private def box30498_8_gram10_run0 : Option (Grid 12) := box30498_8_gram10_run0Rows.map Grid.ofRows
private theorem box30498_8_gram10_run0_eq : (box30498_8_gram6_right.bind (run row30498Orientation.signs 20 0x74a5547174a5547174a5547154a17120a17570a2a082b7627562215050a8b7a5b2a582a565a250a2)) = box30498_8_gram10_run0 := by decide +kernel

private theorem box30498_8_gram10_run : box30498_8_gram6_right.bind (run row30498Orientation.signs 20 0x74a5547174a5547174a5547154a17120a17570a2a082b7627562215050a8b7a5b2a582a565a250a2) = box30498_8_gram10_run0 :=
  box30498_8_gram10_run0_eq

private def box30498_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram10_run0 0 0 2 10 (-103116809605574) false).map Grid.toRows)
private def box30498_8_gram10_left : Option (Grid 12) := box30498_8_gram10_leftRows.map Grid.ofRows
private theorem box30498_8_gram10_left_eq : splitChild? row30498Orientation.signs box30498_8_gram10_run0 0 0 2 10 (-103116809605574) false = box30498_8_gram10_left := by decide +kernel

private def box30498_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram10_run0 0 0 2 10 (-103116809605574) true).map Grid.toRows)
private def box30498_8_gram10_right : Option (Grid 12) := box30498_8_gram10_rightRows.map Grid.ofRows
private theorem box30498_8_gram10_right_eq : splitChild? row30498Orientation.signs box30498_8_gram10_run0 0 0 2 10 (-103116809605574) true = box30498_8_gram10_right := by decide +kernel

private def box30498_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram10_left.bind (run row30498Orientation.signs 18 0xb7a5ba95b795a9759574a954b75475625471712095b7b497a975b76576a265a270a2a082))).map Grid.toRows)
private def box30498_8_gram11_run0 : Option (Grid 12) := box30498_8_gram11_run0Rows.map Grid.ofRows
private theorem box30498_8_gram11_run0_eq : (box30498_8_gram10_left.bind (run row30498Orientation.signs 18 0xb7a5ba95b795a9759574a954b75475625471712095b7b497a975b76576a265a270a2a082)) = box30498_8_gram11_run0 := by decide +kernel

private theorem box30498_8_gram11_run : box30498_8_gram10_left.bind (run row30498Orientation.signs 18 0xb7a5ba95b795a9759574a954b75475625471712095b7b497a975b76576a265a270a2a082) = box30498_8_gram11_run0 :=
  box30498_8_gram11_run0_eq

def box30498_8_gram11 : Tree 12 := .close 18 0xb7a5ba95b795a9759574a954b75475625471712095b7b497a975b76576a265a270a2a082
private theorem box30498_8_gram11_checked : box30498_8_gram11.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box30498_8_gram11_run (by decide +kernel)

private def box30498_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram10_right.bind (run row30498Orientation.signs 17 0xb975b7949574b7545471712095b7b49774a5b475b7657562215076a265a270a250a2))).map Grid.toRows)
private def box30498_8_gram12_run0 : Option (Grid 12) := box30498_8_gram12_run0Rows.map Grid.ofRows
private theorem box30498_8_gram12_run0_eq : (box30498_8_gram10_right.bind (run row30498Orientation.signs 17 0xb975b7949574b7545471712095b7b49774a5b475b7657562215076a265a270a250a2)) = box30498_8_gram12_run0 := by decide +kernel

private theorem box30498_8_gram12_run : box30498_8_gram10_right.bind (run row30498Orientation.signs 17 0xb975b7949574b7545471712095b7b49774a5b475b7657562215076a265a270a250a2) = box30498_8_gram12_run0 :=
  box30498_8_gram12_run0_eq

def box30498_8_gram12 : Tree 12 := .close 17 0xb975b7949574b7545471712095b7b49774a5b475b7657562215076a265a270a250a2
private theorem box30498_8_gram12_checked : box30498_8_gram12.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box30498_8_gram12_run (by decide +kernel)

def box30498_8_gram10 : Tree 12 := .split 20 0x74a5547174a5547174a5547154a17120a17570a2a082b7627562215050a8b7a5b2a582a565a250a2 2 10 (-103116809605574) box30498_8_gram11 box30498_8_gram12
private theorem box30498_8_gram10_checked : box30498_8_gram10.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box30498_8_gram10_run box30498_8_gram10_left_eq box30498_8_gram10_right_eq box30498_8_gram11_checked box30498_8_gram12_checked

def box30498_8_gram6 : Tree 12 := .split 13 0xa120712065a082a0215050a870a250a2a07270a676a2a082a072 5 10 (41559269143757) box30498_8_gram7 box30498_8_gram10
private theorem box30498_8_gram6_checked : box30498_8_gram6.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box30498_8_gram6_run box30498_8_gram6_left_eq box30498_8_gram6_right_eq box30498_8_gram7_checked box30498_8_gram10_checked

private def box30498_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram5_right.bind (run row30498Orientation.signs 10 0x7562a15265a2a072215065a770a676a250a2a062))).map Grid.toRows)
private def box30498_8_gram13_run0 : Option (Grid 12) := box30498_8_gram13_run0Rows.map Grid.ofRows
private theorem box30498_8_gram13_run0_eq : (box30498_8_gram5_right.bind (run row30498Orientation.signs 10 0x7562a15265a2a072215065a770a676a250a2a062)) = box30498_8_gram13_run0 := by decide +kernel

private theorem box30498_8_gram13_run : box30498_8_gram5_right.bind (run row30498Orientation.signs 10 0x7562a15265a2a072215065a770a676a250a2a062) = box30498_8_gram13_run0 :=
  box30498_8_gram13_run0_eq

private def box30498_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram13_run0 0 0 5 10 (41559269143757) false).map Grid.toRows)
private def box30498_8_gram13_left : Option (Grid 12) := box30498_8_gram13_leftRows.map Grid.ofRows
private theorem box30498_8_gram13_left_eq : splitChild? row30498Orientation.signs box30498_8_gram13_run0 0 0 5 10 (41559269143757) false = box30498_8_gram13_left := by decide +kernel

private def box30498_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram13_run0 0 0 5 10 (41559269143757) true).map Grid.toRows)
private def box30498_8_gram13_right : Option (Grid 12) := box30498_8_gram13_rightRows.map Grid.ofRows
private theorem box30498_8_gram13_right_eq : splitChild? row30498Orientation.signs box30498_8_gram13_run0 0 0 5 10 (41559269143757) true = box30498_8_gram13_right := by decide +kernel

private def box30498_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram13_left.bind (run row30498Orientation.signs 11 0x21a574a5a15461525471712021a5a15470a2876254a1))).map Grid.toRows)
private def box30498_8_gram14_run0 : Option (Grid 12) := box30498_8_gram14_run0Rows.map Grid.ofRows
private theorem box30498_8_gram14_run0_eq : (box30498_8_gram13_left.bind (run row30498Orientation.signs 11 0x21a574a5a15461525471712021a5a15470a2876254a1)) = box30498_8_gram14_run0 := by decide +kernel

private theorem box30498_8_gram14_run : box30498_8_gram13_left.bind (run row30498Orientation.signs 11 0x21a574a5a15461525471712021a5a15470a2876254a1) = box30498_8_gram14_run0 :=
  box30498_8_gram14_run0_eq

private def box30498_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram14_run0 0 0 2 10 (-80006588117722) false).map Grid.toRows)
private def box30498_8_gram14_left : Option (Grid 12) := box30498_8_gram14_leftRows.map Grid.ofRows
private theorem box30498_8_gram14_left_eq : splitChild? row30498Orientation.signs box30498_8_gram14_run0 0 0 2 10 (-80006588117722) false = box30498_8_gram14_left := by decide +kernel

private def box30498_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram14_run0 0 0 2 10 (-80006588117722) true).map Grid.toRows)
private def box30498_8_gram14_right : Option (Grid 12) := box30498_8_gram14_rightRows.map Grid.ofRows
private theorem box30498_8_gram14_right_eq : splitChild? row30498Orientation.signs box30498_8_gram14_run0 0 0 2 10 (-80006588117722) true = box30498_8_gram14_right := by decide +kernel

private def box30498_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram14_left.bind (run row30498Orientation.signs 32 0xa096a97696b576b5b79595749672a962a9425471b761968092809860421095b7429792a6908696b598a574a592a540a5a9759675b175b7949574a9548073547186a07120421095b787a574a540a5a975b475b7659574807387a270a2a0826072b762756261525471b7612150712050a887a574a582a5b26576a275a265a270a250a2a082a0725471))).map Grid.toRows)
private def box30498_8_gram15_run0 : Option (Grid 12) := box30498_8_gram15_run0Rows.map Grid.ofRows
private theorem box30498_8_gram15_run0_eq : (box30498_8_gram14_left.bind (run row30498Orientation.signs 32 0xa096a97696b576b5b79595749672a962a9425471b761968092809860421095b7429792a6908696b598a574a592a540a5a9759675b175b7949574a9548073547186a07120421095b787a574a540a5a975b475b7659574807387a270a2a0826072b762756261525471b7612150712050a887a574a582a5b26576a275a265a270a250a2a082a0725471)) = box30498_8_gram15_run0 := by decide +kernel

private def box30498_8_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram15_run0.bind (run row30498Orientation.signs 32 0xa096a97696b576b5b79595749672a962a9425471b761968092809860421095b7429792a6908696b598a574a592a540a5a9759675b175b7949574a9548073547186a07120421095b7))).map Grid.toRows)
private def box30498_8_gram15_run32 : Option (Grid 12) := box30498_8_gram15_run32Rows.map Grid.ofRows
private theorem box30498_8_gram15_run32_eq : (box30498_8_gram15_run0.bind (run row30498Orientation.signs 32 0xa096a97696b576b5b79595749672a962a9425471b761968092809860421095b7429792a6908696b598a574a592a540a5a9759675b175b7949574a9548073547186a07120421095b7)) = box30498_8_gram15_run32 := by decide +kernel

private def box30498_8_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram15_run32.bind (run row30498Orientation.signs 4 0xa096a97696b576b5))).map Grid.toRows)
private def box30498_8_gram15_run64 : Option (Grid 12) := box30498_8_gram15_run64Rows.map Grid.ofRows
private theorem box30498_8_gram15_run64_eq : (box30498_8_gram15_run32.bind (run row30498Orientation.signs 4 0xa096a97696b576b5)) = box30498_8_gram15_run64 := by decide +kernel

private theorem box30498_8_gram15_run : box30498_8_gram14_left.bind (run row30498Orientation.signs 68 0xa096a97696b576b5b79595749672a962a9425471b761968092809860421095b7429792a6908696b598a574a592a540a5a9759675b175b7949574a9548073547186a07120421095b787a574a540a5a975b475b7659574807387a270a2a0826072b762756261525471b7612150712050a887a574a582a5b26576a275a265a270a250a2a082a0725471) = box30498_8_gram15_run64 :=
  run_from_eq row30498Orientation.signs 32 36 0xa096a97696b576b5b79595749672a962a9425471b761968092809860421095b7429792a6908696b598a574a592a540a5a9759675b175b7949574a9548073547186a07120421095b787a574a540a5a975b475b7659574807387a270a2a0826072b762756261525471b7612150712050a887a574a582a5b26576a275a265a270a250a2a082a0725471 box30498_8_gram15_run0_eq (run_from_eq row30498Orientation.signs 32 4 0xa096a97696b576b5b79595749672a962a9425471b761968092809860421095b7429792a6908696b598a574a592a540a5a9759675b175b7949574a9548073547186a07120421095b7 box30498_8_gram15_run32_eq (box30498_8_gram15_run64_eq))

def box30498_8_gram15 : Tree 12 := .close 68 0xa096a97696b576b5b79595749672a962a9425471b761968092809860421095b7429792a6908696b598a574a592a540a5a9759675b175b7949574a9548073547186a07120421095b787a574a540a5a975b475b7659574807387a270a2a0826072b762756261525471b7612150712050a887a574a582a5b26576a275a265a270a250a2a082a0725471
private theorem box30498_8_gram15_checked : box30498_8_gram15.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box30498_8_gram15_run (by decide +kernel)

private def box30498_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram14_right.bind (run row30498Orientation.signs 32 0xa54154b7b497b7a674a5ba75b794b761b475b175b7945471b761712074a5b475b17561525471b7612150712074a570a250a2a082b7627562ba52615254712150712074a582a521a5b26576a275a265a270a250a2a072a152))).map Grid.toRows)
private def box30498_8_gram16_run0 : Option (Grid 12) := box30498_8_gram16_run0Rows.map Grid.ofRows
private theorem box30498_8_gram16_run0_eq : (box30498_8_gram14_right.bind (run row30498Orientation.signs 32 0xa54154b7b497b7a674a5ba75b794b761b475b175b7945471b761712074a5b475b17561525471b7612150712074a570a250a2a082b7627562ba52615254712150712074a582a521a5b26576a275a265a270a250a2a072a152)) = box30498_8_gram16_run0 := by decide +kernel

private def box30498_8_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram16_run0.bind (run row30498Orientation.signs 12 0xa54154b7b497b7a674a5ba75b794b761b475b175b7945471))).map Grid.toRows)
private def box30498_8_gram16_run32 : Option (Grid 12) := box30498_8_gram16_run32Rows.map Grid.ofRows
private theorem box30498_8_gram16_run32_eq : (box30498_8_gram16_run0.bind (run row30498Orientation.signs 12 0xa54154b7b497b7a674a5ba75b794b761b475b175b7945471)) = box30498_8_gram16_run32 := by decide +kernel

private theorem box30498_8_gram16_run : box30498_8_gram14_right.bind (run row30498Orientation.signs 44 0xa54154b7b497b7a674a5ba75b794b761b475b175b7945471b761712074a5b475b17561525471b7612150712074a570a250a2a082b7627562ba52615254712150712074a582a521a5b26576a275a265a270a250a2a072a152) = box30498_8_gram16_run32 :=
  run_from_eq row30498Orientation.signs 32 12 0xa54154b7b497b7a674a5ba75b794b761b475b175b7945471b761712074a5b475b17561525471b7612150712074a570a250a2a082b7627562ba52615254712150712074a582a521a5b26576a275a265a270a250a2a072a152 box30498_8_gram16_run0_eq (box30498_8_gram16_run32_eq)

def box30498_8_gram16 : Tree 12 := .close 44 0xa54154b7b497b7a674a5ba75b794b761b475b175b7945471b761712074a5b475b17561525471b7612150712074a570a250a2a082b7627562ba52615254712150712074a582a521a5b26576a275a265a270a250a2a072a152
private theorem box30498_8_gram16_checked : box30498_8_gram16.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box30498_8_gram16_run (by decide +kernel)

def box30498_8_gram14 : Tree 12 := .split 11 0x21a574a5a15461525471712021a5a15470a2876254a1 2 10 (-80006588117722) box30498_8_gram15 box30498_8_gram16
private theorem box30498_8_gram14_checked : box30498_8_gram14.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box30498_8_gram14_run box30498_8_gram14_left_eq box30498_8_gram14_right_eq box30498_8_gram15_checked box30498_8_gram16_checked

private def box30498_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram13_right.bind (run row30498Orientation.signs 18 0x74a5a1545471712074a521a5a15454712150712070a250a2a082756254a182a565a2a152))).map Grid.toRows)
private def box30498_8_gram17_run0 : Option (Grid 12) := box30498_8_gram17_run0Rows.map Grid.ofRows
private theorem box30498_8_gram17_run0_eq : (box30498_8_gram13_right.bind (run row30498Orientation.signs 18 0x74a5a1545471712074a521a5a15454712150712070a250a2a082756254a182a565a2a152)) = box30498_8_gram17_run0 := by decide +kernel

private theorem box30498_8_gram17_run : box30498_8_gram13_right.bind (run row30498Orientation.signs 18 0x74a5a1545471712074a521a5a15454712150712070a250a2a082756254a182a565a2a152) = box30498_8_gram17_run0 :=
  box30498_8_gram17_run0_eq

private def box30498_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram17_run0 0 0 2 10 (-80006588117722) false).map Grid.toRows)
private def box30498_8_gram17_left : Option (Grid 12) := box30498_8_gram17_leftRows.map Grid.ofRows
private theorem box30498_8_gram17_left_eq : splitChild? row30498Orientation.signs box30498_8_gram17_run0 0 0 2 10 (-80006588117722) false = box30498_8_gram17_left := by decide +kernel

private def box30498_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram17_run0 0 0 2 10 (-80006588117722) true).map Grid.toRows)
private def box30498_8_gram17_right : Option (Grid 12) := box30498_8_gram17_rightRows.map Grid.ofRows
private theorem box30498_8_gram17_right_eq : splitChild? row30498Orientation.signs box30498_8_gram17_run0 0 0 2 10 (-80006588117722) true = box30498_8_gram17_right := by decide +kernel

private def box30498_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram17_left.bind (run row30498Orientation.signs 32 0x52b6b2a6b27676b5b795ba75b275b79495745471712095b774a521a5b475b794a1545471712074a521a5b475b765b76275625471b761712074a5b2a576a275a265a270a2a08261525471))).map Grid.toRows)
private def box30498_8_gram18_run0 : Option (Grid 12) := box30498_8_gram18_run0Rows.map Grid.ofRows
private theorem box30498_8_gram18_run0_eq : (box30498_8_gram17_left.bind (run row30498Orientation.signs 32 0x52b6b2a6b27676b5b795ba75b275b79495745471712095b774a521a5b475b794a1545471712074a521a5b475b765b76275625471b761712074a5b2a576a275a265a270a2a08261525471)) = box30498_8_gram18_run0 := by decide +kernel

private def box30498_8_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram18_run0.bind (run row30498Orientation.signs 5 0x52b6b2a6b27676b5b795))).map Grid.toRows)
private def box30498_8_gram18_run32 : Option (Grid 12) := box30498_8_gram18_run32Rows.map Grid.ofRows
private theorem box30498_8_gram18_run32_eq : (box30498_8_gram18_run0.bind (run row30498Orientation.signs 5 0x52b6b2a6b27676b5b795)) = box30498_8_gram18_run32 := by decide +kernel

private theorem box30498_8_gram18_run : box30498_8_gram17_left.bind (run row30498Orientation.signs 37 0x52b6b2a6b27676b5b795ba75b275b79495745471712095b774a521a5b475b794a1545471712074a521a5b475b765b76275625471b761712074a5b2a576a275a265a270a2a08261525471) = box30498_8_gram18_run32 :=
  run_from_eq row30498Orientation.signs 32 5 0x52b6b2a6b27676b5b795ba75b275b79495745471712095b774a521a5b475b794a1545471712074a521a5b475b765b76275625471b761712074a5b2a576a275a265a270a2a08261525471 box30498_8_gram18_run0_eq (box30498_8_gram18_run32_eq)

def box30498_8_gram18 : Tree 12 := .close 37 0x52b6b2a6b27676b5b795ba75b275b79495745471712095b774a521a5b475b794a1545471712074a521a5b475b765b76275625471b761712074a5b2a576a275a265a270a2a08261525471
private theorem box30498_8_gram18_checked : box30498_8_gram18.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box30498_8_gram18_run (by decide +kernel)

private def box30498_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram17_right.bind (run row30498Orientation.signs 32 0x549774a5a975b4759175b7947194b7625471712095b7549774a521a5b475b2759175b794a154b7625471712095b7549774a521a5b475b275b794a154b7625471712095b7549774a521a5b475b275b794a1545471712095b7549774a521a5b475b794a1545471712095b7549774a521a5b475b794a1545471712095b7549774a521a5b475b794a154547195b7549774a5b475b7945471712095b774a521a5b475b794a1545471712074a521a5b475a1545471b761712074a521a5b175b765a15470a2a082b762756261525471b761712074a582a521a5b26576a275a265a270a261525471))).map Grid.toRows)
private def box30498_8_gram19_run0 : Option (Grid 12) := box30498_8_gram19_run0Rows.map Grid.ofRows
private theorem box30498_8_gram19_run0_eq : (box30498_8_gram17_right.bind (run row30498Orientation.signs 32 0x549774a5a975b4759175b7947194b7625471712095b7549774a521a5b475b2759175b794a154b7625471712095b7549774a521a5b475b275b794a154b7625471712095b7549774a521a5b475b275b794a1545471712095b7549774a521a5b475b794a1545471712095b7549774a521a5b475b794a1545471712095b7549774a521a5b475b794a154547195b7549774a5b475b7945471712095b774a521a5b475b794a1545471712074a521a5b475a1545471b761712074a521a5b175b765a15470a2a082b762756261525471b761712074a582a521a5b26576a275a265a270a261525471)) = box30498_8_gram19_run0 := by decide +kernel

private def box30498_8_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram19_run0.bind (run row30498Orientation.signs 32 0x549774a5a975b4759175b7947194b7625471712095b7549774a521a5b475b2759175b794a154b7625471712095b7549774a521a5b475b275b794a154b7625471712095b7549774a521a5b475b275b794a1545471712095b7549774a521a5b475b794a1545471712095b7549774a521a5b475b794a1545471712095b7549774a521a5b475b794a154547195b7549774a5b475b7945471712095b774a521a5b475b794a154))).map Grid.toRows)
private def box30498_8_gram19_run32 : Option (Grid 12) := box30498_8_gram19_run32Rows.map Grid.ofRows
private theorem box30498_8_gram19_run32_eq : (box30498_8_gram19_run0.bind (run row30498Orientation.signs 32 0x549774a5a975b4759175b7947194b7625471712095b7549774a521a5b475b2759175b794a154b7625471712095b7549774a521a5b475b275b794a154b7625471712095b7549774a521a5b475b275b794a1545471712095b7549774a521a5b475b794a1545471712095b7549774a521a5b475b794a1545471712095b7549774a521a5b475b794a154547195b7549774a5b475b7945471712095b774a521a5b475b794a154)) = box30498_8_gram19_run32 := by decide +kernel

private def box30498_8_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram19_run32.bind (run row30498Orientation.signs 32 0x549774a5a975b4759175b7947194b7625471712095b7549774a521a5b475b2759175b794a154b7625471712095b7549774a521a5b475b275b794a154b7625471712095b7549774a521a5b475b275b794a1545471712095b7549774a521a5b475b794a154))).map Grid.toRows)
private def box30498_8_gram19_run64 : Option (Grid 12) := box30498_8_gram19_run64Rows.map Grid.ofRows
private theorem box30498_8_gram19_run64_eq : (box30498_8_gram19_run32.bind (run row30498Orientation.signs 32 0x549774a5a975b4759175b7947194b7625471712095b7549774a521a5b475b2759175b794a154b7625471712095b7549774a521a5b475b275b794a154b7625471712095b7549774a521a5b475b275b794a1545471712095b7549774a521a5b475b794a154)) = box30498_8_gram19_run64 := by decide +kernel

private def box30498_8_gram19_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram19_run64.bind (run row30498Orientation.signs 18 0x549774a5a975b4759175b7947194b7625471712095b7549774a521a5b475b2759175b794))).map Grid.toRows)
private def box30498_8_gram19_run96 : Option (Grid 12) := box30498_8_gram19_run96Rows.map Grid.ofRows
private theorem box30498_8_gram19_run96_eq : (box30498_8_gram19_run64.bind (run row30498Orientation.signs 18 0x549774a5a975b4759175b7947194b7625471712095b7549774a521a5b475b2759175b794)) = box30498_8_gram19_run96 := by decide +kernel

private theorem box30498_8_gram19_run : box30498_8_gram17_right.bind (run row30498Orientation.signs 114 0x549774a5a975b4759175b7947194b7625471712095b7549774a521a5b475b2759175b794a154b7625471712095b7549774a521a5b475b275b794a154b7625471712095b7549774a521a5b475b275b794a1545471712095b7549774a521a5b475b794a1545471712095b7549774a521a5b475b794a1545471712095b7549774a521a5b475b794a154547195b7549774a5b475b7945471712095b774a521a5b475b794a1545471712074a521a5b475a1545471b761712074a521a5b175b765a15470a2a082b762756261525471b761712074a582a521a5b26576a275a265a270a261525471) = box30498_8_gram19_run96 :=
  run_from_eq row30498Orientation.signs 32 82 0x549774a5a975b4759175b7947194b7625471712095b7549774a521a5b475b2759175b794a154b7625471712095b7549774a521a5b475b275b794a154b7625471712095b7549774a521a5b475b275b794a1545471712095b7549774a521a5b475b794a1545471712095b7549774a521a5b475b794a1545471712095b7549774a521a5b475b794a154547195b7549774a5b475b7945471712095b774a521a5b475b794a1545471712074a521a5b475a1545471b761712074a521a5b175b765a15470a2a082b762756261525471b761712074a582a521a5b26576a275a265a270a261525471 box30498_8_gram19_run0_eq (run_from_eq row30498Orientation.signs 32 50 0x549774a5a975b4759175b7947194b7625471712095b7549774a521a5b475b2759175b794a154b7625471712095b7549774a521a5b475b275b794a154b7625471712095b7549774a521a5b475b275b794a1545471712095b7549774a521a5b475b794a1545471712095b7549774a521a5b475b794a1545471712095b7549774a521a5b475b794a154547195b7549774a5b475b7945471712095b774a521a5b475b794a154 box30498_8_gram19_run32_eq (run_from_eq row30498Orientation.signs 32 18 0x549774a5a975b4759175b7947194b7625471712095b7549774a521a5b475b2759175b794a154b7625471712095b7549774a521a5b475b275b794a154b7625471712095b7549774a521a5b475b275b794a1545471712095b7549774a521a5b475b794a154 box30498_8_gram19_run64_eq (box30498_8_gram19_run96_eq)))

private def box30498_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram19_run96 0 0 5 10 (51223386516589) false).map Grid.toRows)
private def box30498_8_gram19_left : Option (Grid 12) := box30498_8_gram19_leftRows.map Grid.ofRows
private theorem box30498_8_gram19_left_eq : splitChild? row30498Orientation.signs box30498_8_gram19_run96 0 0 5 10 (51223386516589) false = box30498_8_gram19_left := by decide +kernel

private def box30498_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram19_run96 0 0 5 10 (51223386516589) true).map Grid.toRows)
private def box30498_8_gram19_right : Option (Grid 12) := box30498_8_gram19_rightRows.map Grid.ofRows
private theorem box30498_8_gram19_right_eq : splitChild? row30498Orientation.signs box30498_8_gram19_run96 0 0 5 10 (51223386516589) true = box30498_8_gram19_right := by decide +kernel

private def box30498_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram19_left.bind (run row30498Orientation.signs 12 0x754171b954b7b497b7a674a5ba75b76591a4b79465a2a152))).map Grid.toRows)
private def box30498_8_gram20_run0 : Option (Grid 12) := box30498_8_gram20_run0Rows.map Grid.ofRows
private theorem box30498_8_gram20_run0_eq : (box30498_8_gram19_left.bind (run row30498Orientation.signs 12 0x754171b954b7b497b7a674a5ba75b76591a4b79465a2a152)) = box30498_8_gram20_run0 := by decide +kernel

private theorem box30498_8_gram20_run : box30498_8_gram19_left.bind (run row30498Orientation.signs 12 0x754171b954b7b497b7a674a5ba75b76591a4b79465a2a152) = box30498_8_gram20_run0 :=
  box30498_8_gram20_run0_eq

def box30498_8_gram20 : Tree 12 := .close 12 0x754171b954b7b497b7a674a5ba75b76591a4b79465a2a152
private theorem box30498_8_gram20_checked : box30498_8_gram20.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box30498_8_gram20_run (by decide +kernel)

private def box30498_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram19_right.bind (run row30498Orientation.signs 18 0x97545471754171b995b754b7b49774a571a5b475b175b76591a4b794a19465a2a1525471))).map Grid.toRows)
private def box30498_8_gram21_run0 : Option (Grid 12) := box30498_8_gram21_run0Rows.map Grid.ofRows
private theorem box30498_8_gram21_run0_eq : (box30498_8_gram19_right.bind (run row30498Orientation.signs 18 0x97545471754171b995b754b7b49774a571a5b475b175b76591a4b794a19465a2a1525471)) = box30498_8_gram21_run0 := by decide +kernel

private theorem box30498_8_gram21_run : box30498_8_gram19_right.bind (run row30498Orientation.signs 18 0x97545471754171b995b754b7b49774a571a5b475b175b76591a4b794a19465a2a1525471) = box30498_8_gram21_run0 :=
  box30498_8_gram21_run0_eq

def box30498_8_gram21 : Tree 12 := .close 18 0x97545471754171b995b754b7b49774a571a5b475b175b76591a4b794a19465a2a1525471
private theorem box30498_8_gram21_checked : box30498_8_gram21.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box30498_8_gram21_run (by decide +kernel)

def box30498_8_gram19 : Tree 12 := .split 114 0x549774a5a975b4759175b7947194b7625471712095b7549774a521a5b475b2759175b794a154b7625471712095b7549774a521a5b475b275b794a154b7625471712095b7549774a521a5b475b275b794a1545471712095b7549774a521a5b475b794a1545471712095b7549774a521a5b475b794a1545471712095b7549774a521a5b475b794a154547195b7549774a5b475b7945471712095b774a521a5b475b794a1545471712074a521a5b475a1545471b761712074a521a5b175b765a15470a2a082b762756261525471b761712074a582a521a5b26576a275a265a270a261525471 5 10 (51223386516589) box30498_8_gram20 box30498_8_gram21
private theorem box30498_8_gram19_checked : box30498_8_gram19.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram17_right = true :=
  Tree.checkToFrom_split_eq box30498_8_gram19_run box30498_8_gram19_left_eq box30498_8_gram19_right_eq box30498_8_gram20_checked box30498_8_gram21_checked

def box30498_8_gram17 : Tree 12 := .split 18 0x74a5a1545471712074a521a5a15454712150712070a250a2a082756254a182a565a2a152 2 10 (-80006588117722) box30498_8_gram18 box30498_8_gram19
private theorem box30498_8_gram17_checked : box30498_8_gram17.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box30498_8_gram17_run box30498_8_gram17_left_eq box30498_8_gram17_right_eq box30498_8_gram18_checked box30498_8_gram19_checked

def box30498_8_gram13 : Tree 12 := .split 10 0x7562a15265a2a072215065a770a676a250a2a062 5 10 (41559269143757) box30498_8_gram14 box30498_8_gram17
private theorem box30498_8_gram13_checked : box30498_8_gram13.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box30498_8_gram13_run box30498_8_gram13_left_eq box30498_8_gram13_right_eq box30498_8_gram14_checked box30498_8_gram17_checked

def box30498_8_gram5 : Tree 12 := .split 1 0xa154 2 10 (-91561698861648) box30498_8_gram6 box30498_8_gram13
theorem box30498_8_gram5_checked : box30498_8_gram5.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box30498_8_gram5_run box30498_8_gram5_left_eq box30498_8_gram5_right_eq box30498_8_gram6_checked box30498_8_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
