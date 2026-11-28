module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box10.Bounds

/-! # Gram checks for row 30498 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30498_10_gram5_run : box30498_10_gram4_left.bind (run row30498Orientation.signs 0 0x0) = box30498_10_gram4_left :=
  run_from_zero row30498Orientation.signs 0 box30498_10_gram4_left

private def box30498_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram4_left 0 0 2 10 (-92325316922573) false).map Grid.toRows)
private def box30498_10_gram5_left : Option (Grid 12) := box30498_10_gram5_leftRows.map Grid.ofRows
private theorem box30498_10_gram5_left_eq : splitChild? row30498Orientation.signs box30498_10_gram4_left 0 0 2 10 (-92325316922573) false = box30498_10_gram5_left := by decide +kernel

private def box30498_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram4_left 0 0 2 10 (-92325316922573) true).map Grid.toRows)
private def box30498_10_gram5_right : Option (Grid 12) := box30498_10_gram5_rightRows.map Grid.ofRows
private theorem box30498_10_gram5_right_eq : splitChild? row30498Orientation.signs box30498_10_gram4_left 0 0 2 10 (-92325316922573) true = box30498_10_gram5_right := by decide +kernel

private def box30498_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram5_left.bind (run row30498Orientation.signs 8 0x82a0a07265a076a270a250a2a082a072))).map Grid.toRows)
private def box30498_10_gram6_run0 : Option (Grid 12) := box30498_10_gram6_run0Rows.map Grid.ofRows
private theorem box30498_10_gram6_run0_eq : (box30498_10_gram5_left.bind (run row30498Orientation.signs 8 0x82a0a07265a076a270a250a2a082a072)) = box30498_10_gram6_run0 := by decide +kernel

private theorem box30498_10_gram6_run : box30498_10_gram5_left.bind (run row30498Orientation.signs 8 0x82a0a07265a076a270a250a2a082a072) = box30498_10_gram6_run0 :=
  box30498_10_gram6_run0_eq

private def box30498_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram6_run0 0 0 5 10 (42963172597807) false).map Grid.toRows)
private def box30498_10_gram6_left : Option (Grid 12) := box30498_10_gram6_leftRows.map Grid.ofRows
private theorem box30498_10_gram6_left_eq : splitChild? row30498Orientation.signs box30498_10_gram6_run0 0 0 5 10 (42963172597807) false = box30498_10_gram6_left := by decide +kernel

private def box30498_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram6_run0 0 0 5 10 (42963172597807) true).map Grid.toRows)
private def box30498_10_gram6_right : Option (Grid 12) := box30498_10_gram6_rightRows.map Grid.ofRows
private theorem box30498_10_gram6_right_eq : splitChild? row30498Orientation.signs box30498_10_gram6_run0 0 0 5 10 (42963172597807) true = box30498_10_gram6_right := by decide +kernel

private def box30498_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram6_left.bind (run row30498Orientation.signs 20 0x74a5547174a5547174a5547174a5547174a55471a0827120b7627562215050a8b7a5b2a565a250a2))).map Grid.toRows)
private def box30498_10_gram7_run0 : Option (Grid 12) := box30498_10_gram7_run0Rows.map Grid.ofRows
private theorem box30498_10_gram7_run0_eq : (box30498_10_gram6_left.bind (run row30498Orientation.signs 20 0x74a5547174a5547174a5547174a5547174a55471a0827120b7627562215050a8b7a5b2a565a250a2)) = box30498_10_gram7_run0 := by decide +kernel

private theorem box30498_10_gram7_run : box30498_10_gram6_left.bind (run row30498Orientation.signs 20 0x74a5547174a5547174a5547174a5547174a55471a0827120b7627562215050a8b7a5b2a565a250a2) = box30498_10_gram7_run0 :=
  box30498_10_gram7_run0_eq

private def box30498_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram7_run0 0 0 2 10 (-103645249932293) false).map Grid.toRows)
private def box30498_10_gram7_left : Option (Grid 12) := box30498_10_gram7_leftRows.map Grid.ofRows
private theorem box30498_10_gram7_left_eq : splitChild? row30498Orientation.signs box30498_10_gram7_run0 0 0 2 10 (-103645249932293) false = box30498_10_gram7_left := by decide +kernel

private def box30498_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram7_run0 0 0 2 10 (-103645249932293) true).map Grid.toRows)
private def box30498_10_gram7_right : Option (Grid 12) := box30498_10_gram7_rightRows.map Grid.ofRows
private theorem box30498_10_gram7_right_eq : splitChild? row30498Orientation.signs box30498_10_gram7_run0 0 0 2 10 (-103645249932293) true = box30498_10_gram7_right := by decide +kernel

private def box30498_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram7_left.bind (run row30498Orientation.signs 15 0xb795b7949574b75475625471712095b7b497b475b76576a265a270a2a082))).map Grid.toRows)
private def box30498_10_gram8_run0 : Option (Grid 12) := box30498_10_gram8_run0Rows.map Grid.ofRows
private theorem box30498_10_gram8_run0_eq : (box30498_10_gram7_left.bind (run row30498Orientation.signs 15 0xb795b7949574b75475625471712095b7b497b475b76576a265a270a2a082)) = box30498_10_gram8_run0 := by decide +kernel

private theorem box30498_10_gram8_run : box30498_10_gram7_left.bind (run row30498Orientation.signs 15 0xb795b7949574b75475625471712095b7b497b475b76576a265a270a2a082) = box30498_10_gram8_run0 :=
  box30498_10_gram8_run0_eq

def box30498_10_gram8 : Tree 12 := .close 15 0xb795b7949574b75475625471712095b7b497b475b76576a265a270a2a082
private theorem box30498_10_gram8_checked : box30498_10_gram8.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box30498_10_gram8_run (by decide +kernel)

private def box30498_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram7_right.bind (run row30498Orientation.signs 19 0x65b96597957697b596b59675b765b794957475625471712095b7b497b475b76576a265a270a2))).map Grid.toRows)
private def box30498_10_gram9_run0 : Option (Grid 12) := box30498_10_gram9_run0Rows.map Grid.ofRows
private theorem box30498_10_gram9_run0_eq : (box30498_10_gram7_right.bind (run row30498Orientation.signs 19 0x65b96597957697b596b59675b765b794957475625471712095b7b497b475b76576a265a270a2)) = box30498_10_gram9_run0 := by decide +kernel

private theorem box30498_10_gram9_run : box30498_10_gram7_right.bind (run row30498Orientation.signs 19 0x65b96597957697b596b59675b765b794957475625471712095b7b497b475b76576a265a270a2) = box30498_10_gram9_run0 :=
  box30498_10_gram9_run0_eq

def box30498_10_gram9 : Tree 12 := .close 19 0x65b96597957697b596b59675b765b794957475625471712095b7b497b475b76576a265a270a2
private theorem box30498_10_gram9_checked : box30498_10_gram9.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box30498_10_gram9_run (by decide +kernel)

def box30498_10_gram7 : Tree 12 := .split 20 0x74a5547174a5547174a5547174a5547174a55471a0827120b7627562215050a8b7a5b2a565a250a2 2 10 (-103645249932293) box30498_10_gram8 box30498_10_gram9
private theorem box30498_10_gram7_checked : box30498_10_gram7.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box30498_10_gram7_run box30498_10_gram7_left_eq box30498_10_gram7_right_eq box30498_10_gram8_checked box30498_10_gram9_checked

private def box30498_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram6_right.bind (run row30498Orientation.signs 18 0x74a5547174a5547174a55471712070a2a082b7627562215050a8b7a5b2a582a565a250a2))).map Grid.toRows)
private def box30498_10_gram10_run0 : Option (Grid 12) := box30498_10_gram10_run0Rows.map Grid.ofRows
private theorem box30498_10_gram10_run0_eq : (box30498_10_gram6_right.bind (run row30498Orientation.signs 18 0x74a5547174a5547174a55471712070a2a082b7627562215050a8b7a5b2a582a565a250a2)) = box30498_10_gram10_run0 := by decide +kernel

private theorem box30498_10_gram10_run : box30498_10_gram6_right.bind (run row30498Orientation.signs 18 0x74a5547174a5547174a55471712070a2a082b7627562215050a8b7a5b2a582a565a250a2) = box30498_10_gram10_run0 :=
  box30498_10_gram10_run0_eq

private def box30498_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram10_run0 0 0 2 10 (-103645249932293) false).map Grid.toRows)
private def box30498_10_gram10_left : Option (Grid 12) := box30498_10_gram10_leftRows.map Grid.ofRows
private theorem box30498_10_gram10_left_eq : splitChild? row30498Orientation.signs box30498_10_gram10_run0 0 0 2 10 (-103645249932293) false = box30498_10_gram10_left := by decide +kernel

private def box30498_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram10_run0 0 0 2 10 (-103645249932293) true).map Grid.toRows)
private def box30498_10_gram10_right : Option (Grid 12) := box30498_10_gram10_rightRows.map Grid.ofRows
private theorem box30498_10_gram10_right_eq : splitChild? row30498Orientation.signs box30498_10_gram10_run0 0 0 2 10 (-103645249932293) true = box30498_10_gram10_right := by decide +kernel

private def box30498_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram10_left.bind (run row30498Orientation.signs 32 0x5042547142514051754171205497429797a692a642a6957696b574a5a975967564759574a9549273756254712150a930712050a895b732a7b76576a265a270a250a2a382a082a07282a0))).map Grid.toRows)
private def box30498_10_gram11_run0 : Option (Grid 12) := box30498_10_gram11_run0Rows.map Grid.ofRows
private theorem box30498_10_gram11_run0_eq : (box30498_10_gram10_left.bind (run row30498Orientation.signs 32 0x5042547142514051754171205497429797a692a642a6957696b574a5a975967564759574a9549273756254712150a930712050a895b732a7b76576a265a270a250a2a382a082a07282a0)) = box30498_10_gram11_run0 := by decide +kernel

private def box30498_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram11_run0.bind (run row30498Orientation.signs 5 0x50425471425140517541))).map Grid.toRows)
private def box30498_10_gram11_run32 : Option (Grid 12) := box30498_10_gram11_run32Rows.map Grid.ofRows
private theorem box30498_10_gram11_run32_eq : (box30498_10_gram11_run0.bind (run row30498Orientation.signs 5 0x50425471425140517541)) = box30498_10_gram11_run32 := by decide +kernel

private theorem box30498_10_gram11_run : box30498_10_gram10_left.bind (run row30498Orientation.signs 37 0x5042547142514051754171205497429797a692a642a6957696b574a5a975967564759574a9549273756254712150a930712050a895b732a7b76576a265a270a250a2a382a082a07282a0) = box30498_10_gram11_run32 :=
  run_from_eq row30498Orientation.signs 32 5 0x5042547142514051754171205497429797a692a642a6957696b574a5a975967564759574a9549273756254712150a930712050a895b732a7b76576a265a270a250a2a382a082a07282a0 box30498_10_gram11_run0_eq (box30498_10_gram11_run32_eq)

def box30498_10_gram11 : Tree 12 := .close 37 0x5042547142514051754171205497429797a692a642a6957696b574a5a975967564759574a9549273756254712150a930712050a895b732a7b76576a265a270a250a2a382a082a07282a0
private theorem box30498_10_gram11_checked : box30498_10_gram11.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box30498_10_gram11_run (by decide +kernel)

private def box30498_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram10_right.bind (run row30498Orientation.signs 16 0x76b5b795b79495745471712095b774a5b475b7657562215076a265a270a250a2))).map Grid.toRows)
private def box30498_10_gram12_run0 : Option (Grid 12) := box30498_10_gram12_run0Rows.map Grid.ofRows
private theorem box30498_10_gram12_run0_eq : (box30498_10_gram10_right.bind (run row30498Orientation.signs 16 0x76b5b795b79495745471712095b774a5b475b7657562215076a265a270a250a2)) = box30498_10_gram12_run0 := by decide +kernel

private theorem box30498_10_gram12_run : box30498_10_gram10_right.bind (run row30498Orientation.signs 16 0x76b5b795b79495745471712095b774a5b475b7657562215076a265a270a250a2) = box30498_10_gram12_run0 :=
  box30498_10_gram12_run0_eq

def box30498_10_gram12 : Tree 12 := .close 16 0x76b5b795b79495745471712095b774a5b475b7657562215076a265a270a250a2
private theorem box30498_10_gram12_checked : box30498_10_gram12.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box30498_10_gram12_run (by decide +kernel)

def box30498_10_gram10 : Tree 12 := .split 18 0x74a5547174a5547174a55471712070a2a082b7627562215050a8b7a5b2a582a565a250a2 2 10 (-103645249932293) box30498_10_gram11 box30498_10_gram12
private theorem box30498_10_gram10_checked : box30498_10_gram10.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box30498_10_gram10_run box30498_10_gram10_left_eq box30498_10_gram10_right_eq box30498_10_gram11_checked box30498_10_gram12_checked

def box30498_10_gram6 : Tree 12 := .split 8 0x82a0a07265a076a270a250a2a082a072 5 10 (42963172597807) box30498_10_gram7 box30498_10_gram10
private theorem box30498_10_gram6_checked : box30498_10_gram6.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box30498_10_gram6_run box30498_10_gram6_left_eq box30498_10_gram6_right_eq box30498_10_gram7_checked box30498_10_gram10_checked

private def box30498_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram5_right.bind (run row30498Orientation.signs 8 0x70a2a152215065a770a676a250a2a072))).map Grid.toRows)
private def box30498_10_gram13_run0 : Option (Grid 12) := box30498_10_gram13_run0Rows.map Grid.ofRows
private theorem box30498_10_gram13_run0_eq : (box30498_10_gram5_right.bind (run row30498Orientation.signs 8 0x70a2a152215065a770a676a250a2a072)) = box30498_10_gram13_run0 := by decide +kernel

private theorem box30498_10_gram13_run : box30498_10_gram5_right.bind (run row30498Orientation.signs 8 0x70a2a152215065a770a676a250a2a072) = box30498_10_gram13_run0 :=
  box30498_10_gram13_run0_eq

private def box30498_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram13_run0 0 0 5 10 (42963172597807) false).map Grid.toRows)
private def box30498_10_gram13_left : Option (Grid 12) := box30498_10_gram13_leftRows.map Grid.ofRows
private theorem box30498_10_gram13_left_eq : splitChild? row30498Orientation.signs box30498_10_gram13_run0 0 0 5 10 (42963172597807) false = box30498_10_gram13_left := by decide +kernel

private def box30498_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram13_run0 0 0 5 10 (42963172597807) true).map Grid.toRows)
private def box30498_10_gram13_right : Option (Grid 12) := box30498_10_gram13_rightRows.map Grid.ofRows
private theorem box30498_10_gram13_right_eq : splitChild? row30498Orientation.signs box30498_10_gram13_run0 0 0 5 10 (42963172597807) true = box30498_10_gram13_right := by decide +kernel

private def box30498_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram13_left.bind (run row30498Orientation.signs 4 0x21a5a15475a254a1))).map Grid.toRows)
private def box30498_10_gram14_run0 : Option (Grid 12) := box30498_10_gram14_run0Rows.map Grid.ofRows
private theorem box30498_10_gram14_run0_eq : (box30498_10_gram13_left.bind (run row30498Orientation.signs 4 0x21a5a15475a254a1)) = box30498_10_gram14_run0 := by decide +kernel

private theorem box30498_10_gram14_run : box30498_10_gram13_left.bind (run row30498Orientation.signs 4 0x21a5a15475a254a1) = box30498_10_gram14_run0 :=
  box30498_10_gram14_run0_eq

private def box30498_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram14_run0 0 0 2 10 (-81005383912853) false).map Grid.toRows)
private def box30498_10_gram14_left : Option (Grid 12) := box30498_10_gram14_leftRows.map Grid.ofRows
private theorem box30498_10_gram14_left_eq : splitChild? row30498Orientation.signs box30498_10_gram14_run0 0 0 2 10 (-81005383912853) false = box30498_10_gram14_left := by decide +kernel

private def box30498_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram14_run0 0 0 2 10 (-81005383912853) true).map Grid.toRows)
private def box30498_10_gram14_right : Option (Grid 12) := box30498_10_gram14_rightRows.map Grid.ofRows
private theorem box30498_10_gram14_right_eq : splitChild? row30498Orientation.signs box30498_10_gram14_run0 0 0 2 10 (-81005383912853) true = box30498_10_gram14_right := by decide +kernel

private def box30498_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram14_left.bind (run row30498Orientation.signs 32 0xa54154b7b497b7a674a5ba75b794b76154b7b49774a5b475b175b7945471b76174a5b475b1755471b761712074a5b76570a2a082b7627562ba526152547182a02150712050a874a582a5b26576a275a265a270a250a2a082a072a15254717120))).map Grid.toRows)
private def box30498_10_gram15_run0 : Option (Grid 12) := box30498_10_gram15_run0Rows.map Grid.ofRows
private theorem box30498_10_gram15_run0_eq : (box30498_10_gram14_left.bind (run row30498Orientation.signs 32 0xa54154b7b497b7a674a5ba75b794b76154b7b49774a5b475b175b7945471b76174a5b475b1755471b761712074a5b76570a2a082b7627562ba526152547182a02150712050a874a582a5b26576a275a265a270a250a2a082a072a15254717120)) = box30498_10_gram15_run0 := by decide +kernel

private def box30498_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram15_run0.bind (run row30498Orientation.signs 16 0xa54154b7b497b7a674a5ba75b794b76154b7b49774a5b475b175b7945471b761))).map Grid.toRows)
private def box30498_10_gram15_run32 : Option (Grid 12) := box30498_10_gram15_run32Rows.map Grid.ofRows
private theorem box30498_10_gram15_run32_eq : (box30498_10_gram15_run0.bind (run row30498Orientation.signs 16 0xa54154b7b497b7a674a5ba75b794b76154b7b49774a5b475b175b7945471b761)) = box30498_10_gram15_run32 := by decide +kernel

private theorem box30498_10_gram15_run : box30498_10_gram14_left.bind (run row30498Orientation.signs 48 0xa54154b7b497b7a674a5ba75b794b76154b7b49774a5b475b175b7945471b76174a5b475b1755471b761712074a5b76570a2a082b7627562ba526152547182a02150712050a874a582a5b26576a275a265a270a250a2a082a072a15254717120) = box30498_10_gram15_run32 :=
  run_from_eq row30498Orientation.signs 32 16 0xa54154b7b497b7a674a5ba75b794b76154b7b49774a5b475b175b7945471b76174a5b475b1755471b761712074a5b76570a2a082b7627562ba526152547182a02150712050a874a582a5b26576a275a265a270a250a2a082a072a15254717120 box30498_10_gram15_run0_eq (box30498_10_gram15_run32_eq)

def box30498_10_gram15 : Tree 12 := .close 48 0xa54154b7b497b7a674a5ba75b794b76154b7b49774a5b475b175b7945471b76174a5b475b1755471b761712074a5b76570a2a082b7627562ba526152547182a02150712050a874a582a5b26576a275a265a270a250a2a082a072a15254717120
private theorem box30498_10_gram15_checked : box30498_10_gram15.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box30498_10_gram15_run (by decide +kernel)

private def box30498_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram14_right.bind (run row30498Orientation.signs 32 0xa97595b7b791b761b175917591a4b761a975b17595b7b794b761b475b175b7945471b76174a5b475b17561525471b7612150712074a521a5a185b765817387a270a250a2a082b76287627562615254712150712031a874a582a581a521a5b26576a275a265a270a250a2a382a072a15254717120))).map Grid.toRows)
private def box30498_10_gram16_run0 : Option (Grid 12) := box30498_10_gram16_run0Rows.map Grid.ofRows
private theorem box30498_10_gram16_run0_eq : (box30498_10_gram14_right.bind (run row30498Orientation.signs 32 0xa97595b7b791b761b175917591a4b761a975b17595b7b794b761b475b175b7945471b76174a5b475b17561525471b7612150712074a521a5a185b765817387a270a250a2a082b76287627562615254712150712031a874a582a581a521a5b26576a275a265a270a250a2a382a072a15254717120)) = box30498_10_gram16_run0 := by decide +kernel

private def box30498_10_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram16_run0.bind (run row30498Orientation.signs 26 0xa97595b7b791b761b175917591a4b761a975b17595b7b794b761b475b175b7945471b76174a5b475b17561525471b76121507120))).map Grid.toRows)
private def box30498_10_gram16_run32 : Option (Grid 12) := box30498_10_gram16_run32Rows.map Grid.ofRows
private theorem box30498_10_gram16_run32_eq : (box30498_10_gram16_run0.bind (run row30498Orientation.signs 26 0xa97595b7b791b761b175917591a4b761a975b17595b7b794b761b475b175b7945471b76174a5b475b17561525471b76121507120)) = box30498_10_gram16_run32 := by decide +kernel

private theorem box30498_10_gram16_run : box30498_10_gram14_right.bind (run row30498Orientation.signs 58 0xa97595b7b791b761b175917591a4b761a975b17595b7b794b761b475b175b7945471b76174a5b475b17561525471b7612150712074a521a5a185b765817387a270a250a2a082b76287627562615254712150712031a874a582a581a521a5b26576a275a265a270a250a2a382a072a15254717120) = box30498_10_gram16_run32 :=
  run_from_eq row30498Orientation.signs 32 26 0xa97595b7b791b761b175917591a4b761a975b17595b7b794b761b475b175b7945471b76174a5b475b17561525471b7612150712074a521a5a185b765817387a270a250a2a082b76287627562615254712150712031a874a582a581a521a5b26576a275a265a270a250a2a382a072a15254717120 box30498_10_gram16_run0_eq (box30498_10_gram16_run32_eq)

private def box30498_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram16_run32 0 0 5 10 (33684445731028) false).map Grid.toRows)
private def box30498_10_gram16_left : Option (Grid 12) := box30498_10_gram16_leftRows.map Grid.ofRows
private theorem box30498_10_gram16_left_eq : splitChild? row30498Orientation.signs box30498_10_gram16_run32 0 0 5 10 (33684445731028) false = box30498_10_gram16_left := by decide +kernel

private def box30498_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram16_run32 0 0 5 10 (33684445731028) true).map Grid.toRows)
private def box30498_10_gram16_right : Option (Grid 12) := box30498_10_gram16_rightRows.map Grid.ofRows
private theorem box30498_10_gram16_right_eq : splitChild? row30498Orientation.signs box30498_10_gram16_run32 0 0 5 10 (33684445731028) true = box30498_10_gram16_right := by decide +kernel

private def box30498_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram16_left.bind (run row30498Orientation.signs 4 0x10a881a5a185a152))).map Grid.toRows)
private def box30498_10_gram17_run0 : Option (Grid 12) := box30498_10_gram17_run0Rows.map Grid.ofRows
private theorem box30498_10_gram17_run0_eq : (box30498_10_gram16_left.bind (run row30498Orientation.signs 4 0x10a881a5a185a152)) = box30498_10_gram17_run0 := by decide +kernel

private theorem box30498_10_gram17_run : box30498_10_gram16_left.bind (run row30498Orientation.signs 4 0x10a881a5a185a152) = box30498_10_gram17_run0 :=
  box30498_10_gram17_run0_eq

def box30498_10_gram17 : Tree 12 := .close 4 0x10a881a5a185a152
private theorem box30498_10_gram17_checked : box30498_10_gram17.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box30498_10_gram17_run (by decide +kernel)

private def box30498_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram16_right.bind (run row30498Orientation.signs 26 0x754171b954b7b497b7a674a5ba75b17591a47562ba52b7915471712074a521a5a185a975b1759175b765b26591a475a265a2a152))).map Grid.toRows)
private def box30498_10_gram18_run0 : Option (Grid 12) := box30498_10_gram18_run0Rows.map Grid.ofRows
private theorem box30498_10_gram18_run0_eq : (box30498_10_gram16_right.bind (run row30498Orientation.signs 26 0x754171b954b7b497b7a674a5ba75b17591a47562ba52b7915471712074a521a5a185a975b1759175b765b26591a475a265a2a152)) = box30498_10_gram18_run0 := by decide +kernel

private theorem box30498_10_gram18_run : box30498_10_gram16_right.bind (run row30498Orientation.signs 26 0x754171b954b7b497b7a674a5ba75b17591a47562ba52b7915471712074a521a5a185a975b1759175b765b26591a475a265a2a152) = box30498_10_gram18_run0 :=
  box30498_10_gram18_run0_eq

def box30498_10_gram18 : Tree 12 := .close 26 0x754171b954b7b497b7a674a5ba75b17591a47562ba52b7915471712074a521a5a185a975b1759175b765b26591a475a265a2a152
private theorem box30498_10_gram18_checked : box30498_10_gram18.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box30498_10_gram18_run (by decide +kernel)

def box30498_10_gram16 : Tree 12 := .split 58 0xa97595b7b791b761b175917591a4b761a975b17595b7b794b761b475b175b7945471b76174a5b475b17561525471b7612150712074a521a5a185b765817387a270a250a2a082b76287627562615254712150712031a874a582a581a521a5b26576a275a265a270a250a2a382a072a15254717120 5 10 (33684445731028) box30498_10_gram17 box30498_10_gram18
private theorem box30498_10_gram16_checked : box30498_10_gram16.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box30498_10_gram16_run box30498_10_gram16_left_eq box30498_10_gram16_right_eq box30498_10_gram17_checked box30498_10_gram18_checked

def box30498_10_gram14 : Tree 12 := .split 4 0x21a5a15475a254a1 2 10 (-81005383912853) box30498_10_gram15 box30498_10_gram16
private theorem box30498_10_gram14_checked : box30498_10_gram14.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box30498_10_gram14_run box30498_10_gram14_left_eq box30498_10_gram14_right_eq box30498_10_gram15_checked box30498_10_gram16_checked

private def box30498_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram13_right.bind (run row30498Orientation.signs 6 0x7562b05254a1b26565a2a152))).map Grid.toRows)
private def box30498_10_gram19_run0 : Option (Grid 12) := box30498_10_gram19_run0Rows.map Grid.ofRows
private theorem box30498_10_gram19_run0_eq : (box30498_10_gram13_right.bind (run row30498Orientation.signs 6 0x7562b05254a1b26565a2a152)) = box30498_10_gram19_run0 := by decide +kernel

private theorem box30498_10_gram19_run : box30498_10_gram13_right.bind (run row30498Orientation.signs 6 0x7562b05254a1b26565a2a152) = box30498_10_gram19_run0 :=
  box30498_10_gram19_run0_eq

private def box30498_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram19_run0 0 0 2 10 (-81005383912853) false).map Grid.toRows)
private def box30498_10_gram19_left : Option (Grid 12) := box30498_10_gram19_leftRows.map Grid.ofRows
private theorem box30498_10_gram19_left_eq : splitChild? row30498Orientation.signs box30498_10_gram19_run0 0 0 2 10 (-81005383912853) false = box30498_10_gram19_left := by decide +kernel

private def box30498_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram19_run0 0 0 2 10 (-81005383912853) true).map Grid.toRows)
private def box30498_10_gram19_right : Option (Grid 12) := box30498_10_gram19_rightRows.map Grid.ofRows
private theorem box30498_10_gram19_right_eq : splitChild? row30498Orientation.signs box30498_10_gram19_run0 0 0 2 10 (-81005383912853) true = box30498_10_gram19_right := by decide +kernel

private def box30498_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram19_left.bind (run row30498Orientation.signs 32 0x754171b954b7b497b7a674a5b795ba75b175b79495749174b7625471ba60b0a995b754b7b497b2a690a696b574a571a5ba75a975b475b275b794a1949574a954b0a2ba62b7625471712095b7549774a521a5a975b475b2759175b794a194547195b754b7b49774a5a975b4759175b7945471b06195b7549774a5b475b7945471712095b774a5b4755471b7612150712074a5b76570a250a2a0826072b7627562615254712150712074a582a5b26576a275a265a270a250a2a082a07254717120))).map Grid.toRows)
private def box30498_10_gram20_run0 : Option (Grid 12) := box30498_10_gram20_run0Rows.map Grid.ofRows
private theorem box30498_10_gram20_run0_eq : (box30498_10_gram19_left.bind (run row30498Orientation.signs 32 0x754171b954b7b497b7a674a5b795ba75b175b79495749174b7625471ba60b0a995b754b7b497b2a690a696b574a571a5ba75a975b475b275b794a1949574a954b0a2ba62b7625471712095b7549774a521a5a975b475b2759175b794a194547195b754b7b49774a5a975b4759175b7945471b06195b7549774a5b475b7945471712095b774a5b4755471b7612150712074a5b76570a250a2a0826072b7627562615254712150712074a582a5b26576a275a265a270a250a2a082a07254717120)) = box30498_10_gram20_run0 := by decide +kernel

private def box30498_10_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram20_run0.bind (run row30498Orientation.signs 32 0x754171b954b7b497b7a674a5b795ba75b175b79495749174b7625471ba60b0a995b754b7b497b2a690a696b574a571a5ba75a975b475b275b794a1949574a954b0a2ba62b7625471712095b7549774a521a5a975b475b2759175b794a194547195b754b7b49774a5a975b4759175b7945471b06195b7549774a5b475b7945471))).map Grid.toRows)
private def box30498_10_gram20_run32 : Option (Grid 12) := box30498_10_gram20_run32Rows.map Grid.ofRows
private theorem box30498_10_gram20_run32_eq : (box30498_10_gram20_run0.bind (run row30498Orientation.signs 32 0x754171b954b7b497b7a674a5b795ba75b175b79495749174b7625471ba60b0a995b754b7b497b2a690a696b574a571a5ba75a975b475b275b794a1949574a954b0a2ba62b7625471712095b7549774a521a5a975b475b2759175b794a194547195b754b7b49774a5a975b4759175b7945471b06195b7549774a5b475b7945471)) = box30498_10_gram20_run32 := by decide +kernel

private def box30498_10_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram20_run32.bind (run row30498Orientation.signs 32 0x754171b954b7b497b7a674a5b795ba75b175b79495749174b7625471ba60b0a995b754b7b497b2a690a696b574a571a5ba75a975b475b275b794a1949574a954))).map Grid.toRows)
private def box30498_10_gram20_run64 : Option (Grid 12) := box30498_10_gram20_run64Rows.map Grid.ofRows
private theorem box30498_10_gram20_run64_eq : (box30498_10_gram20_run32.bind (run row30498Orientation.signs 32 0x754171b954b7b497b7a674a5b795ba75b175b79495749174b7625471ba60b0a995b754b7b497b2a690a696b574a571a5ba75a975b475b275b794a1949574a954)) = box30498_10_gram20_run64 := by decide +kernel

private theorem box30498_10_gram20_run : box30498_10_gram19_left.bind (run row30498Orientation.signs 96 0x754171b954b7b497b7a674a5b795ba75b175b79495749174b7625471ba60b0a995b754b7b497b2a690a696b574a571a5ba75a975b475b275b794a1949574a954b0a2ba62b7625471712095b7549774a521a5a975b475b2759175b794a194547195b754b7b49774a5a975b4759175b7945471b06195b7549774a5b475b7945471712095b774a5b4755471b7612150712074a5b76570a250a2a0826072b7627562615254712150712074a582a5b26576a275a265a270a250a2a082a07254717120) = box30498_10_gram20_run64 :=
  run_from_eq row30498Orientation.signs 32 64 0x754171b954b7b497b7a674a5b795ba75b175b79495749174b7625471ba60b0a995b754b7b497b2a690a696b574a571a5ba75a975b475b275b794a1949574a954b0a2ba62b7625471712095b7549774a521a5a975b475b2759175b794a194547195b754b7b49774a5a975b4759175b7945471b06195b7549774a5b475b7945471712095b774a5b4755471b7612150712074a5b76570a250a2a0826072b7627562615254712150712074a582a5b26576a275a265a270a250a2a082a07254717120 box30498_10_gram20_run0_eq (run_from_eq row30498Orientation.signs 32 32 0x754171b954b7b497b7a674a5b795ba75b175b79495749174b7625471ba60b0a995b754b7b497b2a690a696b574a571a5ba75a975b475b275b794a1949574a954b0a2ba62b7625471712095b7549774a521a5a975b475b2759175b794a194547195b754b7b49774a5a975b4759175b7945471b06195b7549774a5b475b7945471 box30498_10_gram20_run32_eq (box30498_10_gram20_run64_eq))

def box30498_10_gram20 : Tree 12 := .close 96 0x754171b954b7b497b7a674a5b795ba75b175b79495749174b7625471ba60b0a995b754b7b497b2a690a696b574a571a5ba75a975b475b275b794a1949574a954b0a2ba62b7625471712095b7549774a521a5a975b475b2759175b794a194547195b754b7b49774a5a975b4759175b7945471b06195b7549774a5b475b7945471712095b774a5b4755471b7612150712074a5b76570a250a2a0826072b7627562615254712150712074a582a5b26576a275a265a270a250a2a082a07254717120
private theorem box30498_10_gram20_checked : box30498_10_gram20.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box30498_10_gram20_run (by decide +kernel)

private def box30498_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram19_right.bind (run row30498Orientation.signs 32 0x547174a53274a154547174a5547174a542a554714210a39774a540a5a9755471b761712095b774a5b17561525471b76121507120b76570a250a2a082b76275626152215082a5b26576a265a250a2a072))).map Grid.toRows)
private def box30498_10_gram21_run0 : Option (Grid 12) := box30498_10_gram21_run0Rows.map Grid.ofRows
private theorem box30498_10_gram21_run0_eq : (box30498_10_gram19_right.bind (run row30498Orientation.signs 32 0x547174a53274a154547174a5547174a542a554714210a39774a540a5a9755471b761712095b774a5b17561525471b76121507120b76570a250a2a082b76275626152215082a5b26576a265a250a2a072)) = box30498_10_gram21_run0 := by decide +kernel

private def box30498_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram21_run0.bind (run row30498Orientation.signs 8 0x547174a53274a154547174a5547174a5))).map Grid.toRows)
private def box30498_10_gram21_run32 : Option (Grid 12) := box30498_10_gram21_run32Rows.map Grid.ofRows
private theorem box30498_10_gram21_run32_eq : (box30498_10_gram21_run0.bind (run row30498Orientation.signs 8 0x547174a53274a154547174a5547174a5)) = box30498_10_gram21_run32 := by decide +kernel

private theorem box30498_10_gram21_run : box30498_10_gram19_right.bind (run row30498Orientation.signs 40 0x547174a53274a154547174a5547174a542a554714210a39774a540a5a9755471b761712095b774a5b17561525471b76121507120b76570a250a2a082b76275626152215082a5b26576a265a250a2a072) = box30498_10_gram21_run32 :=
  run_from_eq row30498Orientation.signs 32 8 0x547174a53274a154547174a5547174a542a554714210a39774a540a5a9755471b761712095b774a5b17561525471b76121507120b76570a250a2a082b76275626152215082a5b26576a265a250a2a072 box30498_10_gram21_run0_eq (box30498_10_gram21_run32_eq)

private def box30498_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram21_run32 0 0 5 10 (52241899464586) false).map Grid.toRows)
private def box30498_10_gram21_left : Option (Grid 12) := box30498_10_gram21_leftRows.map Grid.ofRows
private theorem box30498_10_gram21_left_eq : splitChild? row30498Orientation.signs box30498_10_gram21_run32 0 0 5 10 (52241899464586) false = box30498_10_gram21_left := by decide +kernel

private def box30498_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_10_gram21_run32 0 0 5 10 (52241899464586) true).map Grid.toRows)
private def box30498_10_gram21_right : Option (Grid 12) := box30498_10_gram21_rightRows.map Grid.ofRows
private theorem box30498_10_gram21_right_eq : splitChild? row30498Orientation.signs box30498_10_gram21_run32 0 0 5 10 (52241899464586) true = box30498_10_gram21_right := by decide +kernel

private def box30498_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram21_left.bind (run row30498Orientation.signs 32 0x917696b576b571a5b7957195917591a461a495749754a1547154645261525471425171b995b754b7b49774a5a975b17591a4b7945471712095b75497a975b475b765b79470a2a08275625471712095b774a582a542a521a5b475b765a15465a2a152))).map Grid.toRows)
private def box30498_10_gram22_run0 : Option (Grid 12) := box30498_10_gram22_run0Rows.map Grid.ofRows
private theorem box30498_10_gram22_run0_eq : (box30498_10_gram21_left.bind (run row30498Orientation.signs 32 0x917696b576b571a5b7957195917591a461a495749754a1547154645261525471425171b995b754b7b49774a5a975b17591a4b7945471712095b75497a975b475b765b79470a2a08275625471712095b774a582a542a521a5b475b765a15465a2a152)) = box30498_10_gram22_run0 := by decide +kernel

private def box30498_10_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram22_run0.bind (run row30498Orientation.signs 17 0x917696b576b571a5b7957195917591a461a495749754a15471546452615254714251))).map Grid.toRows)
private def box30498_10_gram22_run32 : Option (Grid 12) := box30498_10_gram22_run32Rows.map Grid.ofRows
private theorem box30498_10_gram22_run32_eq : (box30498_10_gram22_run0.bind (run row30498Orientation.signs 17 0x917696b576b571a5b7957195917591a461a495749754a15471546452615254714251)) = box30498_10_gram22_run32 := by decide +kernel

private theorem box30498_10_gram22_run : box30498_10_gram21_left.bind (run row30498Orientation.signs 49 0x917696b576b571a5b7957195917591a461a495749754a1547154645261525471425171b995b754b7b49774a5a975b17591a4b7945471712095b75497a975b475b765b79470a2a08275625471712095b774a582a542a521a5b475b765a15465a2a152) = box30498_10_gram22_run32 :=
  run_from_eq row30498Orientation.signs 32 17 0x917696b576b571a5b7957195917591a461a495749754a1547154645261525471425171b995b754b7b49774a5a975b17591a4b7945471712095b75497a975b475b765b79470a2a08275625471712095b774a582a542a521a5b475b765a15465a2a152 box30498_10_gram22_run0_eq (box30498_10_gram22_run32_eq)

def box30498_10_gram22 : Tree 12 := .close 49 0x917696b576b571a5b7957195917591a461a495749754a1547154645261525471425171b995b754b7b49774a5a975b17591a4b7945471712095b75497a975b475b765b79470a2a08275625471712095b774a582a542a521a5b475b765a15465a2a152
private theorem box30498_10_gram22_checked : box30498_10_gram22.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box30498_10_gram22_run (by decide +kernel)

private def box30498_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram21_right.bind (run row30498Orientation.signs 32 0xb254b47343b1b791b391b4715471b371437174514251b741316043b971b961a954b796a7b497429797a692a696b574a571a5b795a9759675b475b275b175917591a495749274a954a1547154b79163915471b3714251316071b995b754b7b49796b574a592a5a975b475917571b491a4b794957461525471712095b763a7b497549774a521a5a975b475b175b794a1945471712095b7549774a521a5a975b4759175b765b794a15470a2a382a082608275625471712095b774a582a521a5b475b76565a2a152))).map Grid.toRows)
private def box30498_10_gram23_run0 : Option (Grid 12) := box30498_10_gram23_run0Rows.map Grid.ofRows
private theorem box30498_10_gram23_run0_eq : (box30498_10_gram21_right.bind (run row30498Orientation.signs 32 0xb254b47343b1b791b391b4715471b371437174514251b741316043b971b961a954b796a7b497429797a692a696b574a571a5b795a9759675b475b275b175917591a495749274a954a1547154b79163915471b3714251316071b995b754b7b49796b574a592a5a975b475917571b491a4b794957461525471712095b763a7b497549774a521a5a975b475b175b794a1945471712095b7549774a521a5a975b4759175b765b794a15470a2a382a082608275625471712095b774a582a521a5b475b76565a2a152)) = box30498_10_gram23_run0 := by decide +kernel

private def box30498_10_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram23_run0.bind (run row30498Orientation.signs 32 0xb254b47343b1b791b391b4715471b371437174514251b741316043b971b961a954b796a7b497429797a692a696b574a571a5b795a9759675b475b275b175917591a495749274a954a1547154b79163915471b3714251316071b995b754b7b49796b574a592a5a975b475917571b491a4b794957461525471712095b763a7b497549774a521a5))).map Grid.toRows)
private def box30498_10_gram23_run32 : Option (Grid 12) := box30498_10_gram23_run32Rows.map Grid.ofRows
private theorem box30498_10_gram23_run32_eq : (box30498_10_gram23_run0.bind (run row30498Orientation.signs 32 0xb254b47343b1b791b391b4715471b371437174514251b741316043b971b961a954b796a7b497429797a692a696b574a571a5b795a9759675b475b275b175917591a495749274a954a1547154b79163915471b3714251316071b995b754b7b49796b574a592a5a975b475917571b491a4b794957461525471712095b763a7b497549774a521a5)) = box30498_10_gram23_run32 := by decide +kernel

private def box30498_10_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram23_run32.bind (run row30498Orientation.signs 32 0xb254b47343b1b791b391b4715471b371437174514251b741316043b971b961a954b796a7b497429797a692a696b574a571a5b795a9759675b475b275b175917591a495749274))).map Grid.toRows)
private def box30498_10_gram23_run64 : Option (Grid 12) := box30498_10_gram23_run64Rows.map Grid.ofRows
private theorem box30498_10_gram23_run64_eq : (box30498_10_gram23_run32.bind (run row30498Orientation.signs 32 0xb254b47343b1b791b391b4715471b371437174514251b741316043b971b961a954b796a7b497429797a692a696b574a571a5b795a9759675b475b275b175917591a495749274)) = box30498_10_gram23_run64 := by decide +kernel

private def box30498_10_gram23_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram23_run64.bind (run row30498Orientation.signs 3 0xb254b47343b1))).map Grid.toRows)
private def box30498_10_gram23_run96 : Option (Grid 12) := box30498_10_gram23_run96Rows.map Grid.ofRows
private theorem box30498_10_gram23_run96_eq : (box30498_10_gram23_run64.bind (run row30498Orientation.signs 3 0xb254b47343b1)) = box30498_10_gram23_run96 := by decide +kernel

private theorem box30498_10_gram23_run : box30498_10_gram21_right.bind (run row30498Orientation.signs 99 0xb254b47343b1b791b391b4715471b371437174514251b741316043b971b961a954b796a7b497429797a692a696b574a571a5b795a9759675b475b275b175917591a495749274a954a1547154b79163915471b3714251316071b995b754b7b49796b574a592a5a975b475917571b491a4b794957461525471712095b763a7b497549774a521a5a975b475b175b794a1945471712095b7549774a521a5a975b4759175b765b794a15470a2a382a082608275625471712095b774a582a521a5b475b76565a2a152) = box30498_10_gram23_run96 :=
  run_from_eq row30498Orientation.signs 32 67 0xb254b47343b1b791b391b4715471b371437174514251b741316043b971b961a954b796a7b497429797a692a696b574a571a5b795a9759675b475b275b175917591a495749274a954a1547154b79163915471b3714251316071b995b754b7b49796b574a592a5a975b475917571b491a4b794957461525471712095b763a7b497549774a521a5a975b475b175b794a1945471712095b7549774a521a5a975b4759175b765b794a15470a2a382a082608275625471712095b774a582a521a5b475b76565a2a152 box30498_10_gram23_run0_eq (run_from_eq row30498Orientation.signs 32 35 0xb254b47343b1b791b391b4715471b371437174514251b741316043b971b961a954b796a7b497429797a692a696b574a571a5b795a9759675b475b275b175917591a495749274a954a1547154b79163915471b3714251316071b995b754b7b49796b574a592a5a975b475917571b491a4b794957461525471712095b763a7b497549774a521a5 box30498_10_gram23_run32_eq (run_from_eq row30498Orientation.signs 32 3 0xb254b47343b1b791b391b4715471b371437174514251b741316043b971b961a954b796a7b497429797a692a696b574a571a5b795a9759675b475b275b175917591a495749274 box30498_10_gram23_run64_eq (box30498_10_gram23_run96_eq)))

def box30498_10_gram23 : Tree 12 := .close 99 0xb254b47343b1b791b391b4715471b371437174514251b741316043b971b961a954b796a7b497429797a692a696b574a571a5b795a9759675b475b275b175917591a495749274a954a1547154b79163915471b3714251316071b995b754b7b49796b574a592a5a975b475917571b491a4b794957461525471712095b763a7b497549774a521a5a975b475b175b794a1945471712095b7549774a521a5a975b4759175b765b794a15470a2a382a082608275625471712095b774a582a521a5b475b76565a2a152
private theorem box30498_10_gram23_checked : box30498_10_gram23.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box30498_10_gram23_run (by decide +kernel)

def box30498_10_gram21 : Tree 12 := .split 40 0x547174a53274a154547174a5547174a542a554714210a39774a540a5a9755471b761712095b774a5b17561525471b76121507120b76570a250a2a082b76275626152215082a5b26576a265a250a2a072 5 10 (52241899464586) box30498_10_gram22 box30498_10_gram23
private theorem box30498_10_gram21_checked : box30498_10_gram21.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box30498_10_gram21_run box30498_10_gram21_left_eq box30498_10_gram21_right_eq box30498_10_gram22_checked box30498_10_gram23_checked

def box30498_10_gram19 : Tree 12 := .split 6 0x7562b05254a1b26565a2a152 2 10 (-81005383912853) box30498_10_gram20 box30498_10_gram21
private theorem box30498_10_gram19_checked : box30498_10_gram19.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box30498_10_gram19_run box30498_10_gram19_left_eq box30498_10_gram19_right_eq box30498_10_gram20_checked box30498_10_gram21_checked

def box30498_10_gram13 : Tree 12 := .split 8 0x70a2a152215065a770a676a250a2a072 5 10 (42963172597807) box30498_10_gram14 box30498_10_gram19
private theorem box30498_10_gram13_checked : box30498_10_gram13.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box30498_10_gram13_run box30498_10_gram13_left_eq box30498_10_gram13_right_eq box30498_10_gram14_checked box30498_10_gram19_checked

def box30498_10_gram5 : Tree 12 := .split 0 0x0 2 10 (-92325316922573) box30498_10_gram6 box30498_10_gram13
theorem box30498_10_gram5_checked : box30498_10_gram5.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box30498_10_gram5_run box30498_10_gram5_left_eq box30498_10_gram5_right_eq box30498_10_gram6_checked box30498_10_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
