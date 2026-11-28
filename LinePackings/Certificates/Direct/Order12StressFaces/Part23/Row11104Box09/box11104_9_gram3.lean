module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box09.Bounds

/-! # Gram checks for row 11104 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11104_9_gram3_run : box11104_9_gram2_left.bind (run row11104Orientation.signs 0 0x0) = box11104_9_gram2_left :=
  run_from_zero row11104Orientation.signs 0 box11104_9_gram2_left

private def box11104_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram2_left 0 0 3 4 (63244974698219) false).map Grid.toRows)
private def box11104_9_gram3_left : Option (Grid 12) := box11104_9_gram3_leftRows.map Grid.ofRows
private theorem box11104_9_gram3_left_eq : splitChild? row11104Orientation.signs box11104_9_gram2_left 0 0 3 4 (63244974698219) false = box11104_9_gram3_left := by decide +kernel

private def box11104_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram2_left 0 0 3 4 (63244974698219) true).map Grid.toRows)
private def box11104_9_gram3_right : Option (Grid 12) := box11104_9_gram3_rightRows.map Grid.ofRows
private theorem box11104_9_gram3_right_eq : splitChild? row11104Orientation.signs box11104_9_gram2_left 0 0 3 4 (63244974698219) true = box11104_9_gram3_right := by decide +kernel

private theorem box11104_9_gram4_run : box11104_9_gram3_left.bind (run row11104Orientation.signs 0 0x0) = box11104_9_gram3_left :=
  run_from_zero row11104Orientation.signs 0 box11104_9_gram3_left

private def box11104_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram3_left 0 0 3 6 (45621913099331) false).map Grid.toRows)
private def box11104_9_gram4_left : Option (Grid 12) := box11104_9_gram4_leftRows.map Grid.ofRows
private theorem box11104_9_gram4_left_eq : splitChild? row11104Orientation.signs box11104_9_gram3_left 0 0 3 6 (45621913099331) false = box11104_9_gram4_left := by decide +kernel

private def box11104_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram3_left 0 0 3 6 (45621913099331) true).map Grid.toRows)
private def box11104_9_gram4_right : Option (Grid 12) := box11104_9_gram4_rightRows.map Grid.ofRows
private theorem box11104_9_gram4_right_eq : splitChild? row11104Orientation.signs box11104_9_gram3_left 0 0 3 6 (45621913099331) true = box11104_9_gram4_right := by decide +kernel

private def box11104_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram4_left.bind (run row11104Orientation.signs 15 0x216321303210216332102163321021633260603232602140406360326031))).map Grid.toRows)
private def box11104_9_gram5_run0 : Option (Grid 12) := box11104_9_gram5_run0Rows.map Grid.ofRows
private theorem box11104_9_gram5_run0_eq : (box11104_9_gram4_left.bind (run row11104Orientation.signs 15 0x216321303210216332102163321021633260603232602140406360326031)) = box11104_9_gram5_run0 := by decide +kernel

private theorem box11104_9_gram5_run : box11104_9_gram4_left.bind (run row11104Orientation.signs 15 0x216321303210216332102163321021633260603232602140406360326031) = box11104_9_gram5_run0 :=
  box11104_9_gram5_run0_eq

private def box11104_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram5_run0 0 0 3 4 (43281190780066) false).map Grid.toRows)
private def box11104_9_gram5_left : Option (Grid 12) := box11104_9_gram5_leftRows.map Grid.ofRows
private theorem box11104_9_gram5_left_eq : splitChild? row11104Orientation.signs box11104_9_gram5_run0 0 0 3 4 (43281190780066) false = box11104_9_gram5_left := by decide +kernel

private def box11104_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram5_run0 0 0 3 4 (43281190780066) true).map Grid.toRows)
private def box11104_9_gram5_right : Option (Grid 12) := box11104_9_gram5_rightRows.map Grid.ofRows
private theorem box11104_9_gram5_right_eq : splitChild? row11104Orientation.signs box11104_9_gram5_run0 0 0 3 4 (43281190780066) true = box11104_9_gram5_right := by decide +kernel

private def box11104_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram5_left.bind (run row11104Orientation.signs 32 0xb1a6b176a176b6a4a164a65465a354a3b4835463a653a643a3426532b6718490b1803240a7b9b3a9b0a9a3b7a285a964a354b183b07354634263a6538043a0426532a761a8908490324054baa7b9a0b9b0a9a197b3a5b584a964a354a154b683b48354634263a653a253a643824351438043a342a04265328490324054bab584a254b483546342635163804365328490324054bab584b48354634263804365328490324042638043903184903240a097b073426370634063904393418631903160313240a3b7b39793649164426371634063914381436143a34193416341a04140313210))).map Grid.toRows)
private def box11104_9_gram6_run0 : Option (Grid 12) := box11104_9_gram6_run0Rows.map Grid.ofRows
private theorem box11104_9_gram6_run0_eq : (box11104_9_gram5_left.bind (run row11104Orientation.signs 32 0xb1a6b176a176b6a4a164a65465a354a3b4835463a653a643a3426532b6718490b1803240a7b9b3a9b0a9a3b7a285a964a354b183b07354634263a6538043a0426532a761a8908490324054baa7b9a0b9b0a9a197b3a5b584a964a354a154b683b48354634263a653a253a643824351438043a342a04265328490324054bab584a254b483546342635163804365328490324054bab584b48354634263804365328490324042638043903184903240a097b073426370634063904393418631903160313240a3b7b39793649164426371634063914381436143a34193416341a04140313210)) = box11104_9_gram6_run0 := by decide +kernel

private def box11104_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram6_run0.bind (run row11104Orientation.signs 32 0xb1a6b176a176b6a4a164a65465a354a3b4835463a653a643a3426532b6718490b1803240a7b9b3a9b0a9a3b7a285a964a354b183b07354634263a6538043a0426532a761a8908490324054baa7b9a0b9b0a9a197b3a5b584a964a354a154b683b48354634263a653a253a643824351438043a342a04265328490324054bab584a254b483546342635163804365328490324054bab584b483546342638043653284903240))).map Grid.toRows)
private def box11104_9_gram6_run32 : Option (Grid 12) := box11104_9_gram6_run32Rows.map Grid.ofRows
private theorem box11104_9_gram6_run32_eq : (box11104_9_gram6_run0.bind (run row11104Orientation.signs 32 0xb1a6b176a176b6a4a164a65465a354a3b4835463a653a643a3426532b6718490b1803240a7b9b3a9b0a9a3b7a285a964a354b183b07354634263a6538043a0426532a761a8908490324054baa7b9a0b9b0a9a197b3a5b584a964a354a154b683b48354634263a653a253a643824351438043a342a04265328490324054bab584a254b483546342635163804365328490324054bab584b483546342638043653284903240)) = box11104_9_gram6_run32 := by decide +kernel

private def box11104_9_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram6_run32.bind (run row11104Orientation.signs 32 0xb1a6b176a176b6a4a164a65465a354a3b4835463a653a643a3426532b6718490b1803240a7b9b3a9b0a9a3b7a285a964a354b183b07354634263a6538043a0426532a761a8908490324054baa7b9a0b9b0a9a197b3a5b584a964a354a154b683b4835463))).map Grid.toRows)
private def box11104_9_gram6_run64 : Option (Grid 12) := box11104_9_gram6_run64Rows.map Grid.ofRows
private theorem box11104_9_gram6_run64_eq : (box11104_9_gram6_run32.bind (run row11104Orientation.signs 32 0xb1a6b176a176b6a4a164a65465a354a3b4835463a653a643a3426532b6718490b1803240a7b9b3a9b0a9a3b7a285a964a354b183b07354634263a6538043a0426532a761a8908490324054baa7b9a0b9b0a9a197b3a5b584a964a354a154b683b4835463)) = box11104_9_gram6_run64 := by decide +kernel

private def box11104_9_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram6_run64.bind (run row11104Orientation.signs 18 0xb1a6b176a176b6a4a164a65465a354a3b4835463a653a643a3426532b6718490b1803240))).map Grid.toRows)
private def box11104_9_gram6_run96 : Option (Grid 12) := box11104_9_gram6_run96Rows.map Grid.ofRows
private theorem box11104_9_gram6_run96_eq : (box11104_9_gram6_run64.bind (run row11104Orientation.signs 18 0xb1a6b176a176b6a4a164a65465a354a3b4835463a653a643a3426532b6718490b1803240)) = box11104_9_gram6_run96 := by decide +kernel

private theorem box11104_9_gram6_run : box11104_9_gram5_left.bind (run row11104Orientation.signs 114 0xb1a6b176a176b6a4a164a65465a354a3b4835463a653a643a3426532b6718490b1803240a7b9b3a9b0a9a3b7a285a964a354b183b07354634263a6538043a0426532a761a8908490324054baa7b9a0b9b0a9a197b3a5b584a964a354a154b683b48354634263a653a253a643824351438043a342a04265328490324054bab584a254b483546342635163804365328490324054bab584b48354634263804365328490324042638043903184903240a097b073426370634063904393418631903160313240a3b7b39793649164426371634063914381436143a34193416341a04140313210) = box11104_9_gram6_run96 :=
  run_from_eq row11104Orientation.signs 32 82 0xb1a6b176a176b6a4a164a65465a354a3b4835463a653a643a3426532b6718490b1803240a7b9b3a9b0a9a3b7a285a964a354b183b07354634263a6538043a0426532a761a8908490324054baa7b9a0b9b0a9a197b3a5b584a964a354a154b683b48354634263a653a253a643824351438043a342a04265328490324054bab584a254b483546342635163804365328490324054bab584b48354634263804365328490324042638043903184903240a097b073426370634063904393418631903160313240a3b7b39793649164426371634063914381436143a34193416341a04140313210 box11104_9_gram6_run0_eq (run_from_eq row11104Orientation.signs 32 50 0xb1a6b176a176b6a4a164a65465a354a3b4835463a653a643a3426532b6718490b1803240a7b9b3a9b0a9a3b7a285a964a354b183b07354634263a6538043a0426532a761a8908490324054baa7b9a0b9b0a9a197b3a5b584a964a354a154b683b48354634263a653a253a643824351438043a342a04265328490324054bab584a254b483546342635163804365328490324054bab584b483546342638043653284903240 box11104_9_gram6_run32_eq (run_from_eq row11104Orientation.signs 32 18 0xb1a6b176a176b6a4a164a65465a354a3b4835463a653a643a3426532b6718490b1803240a7b9b3a9b0a9a3b7a285a964a354b183b07354634263a6538043a0426532a761a8908490324054baa7b9a0b9b0a9a197b3a5b584a964a354a154b683b4835463 box11104_9_gram6_run64_eq (box11104_9_gram6_run96_eq)))

def box11104_9_gram6 : Tree 12 := .close 114 0xb1a6b176a176b6a4a164a65465a354a3b4835463a653a643a3426532b6718490b1803240a7b9b3a9b0a9a3b7a285a964a354b183b07354634263a6538043a0426532a761a8908490324054baa7b9a0b9b0a9a197b3a5b584a964a354a154b683b48354634263a653a253a643824351438043a342a04265328490324054bab584a254b483546342635163804365328490324054bab584b48354634263804365328490324042638043903184903240a097b073426370634063904393418631903160313240a3b7b39793649164426371634063914381436143a34193416341a04140313210
private theorem box11104_9_gram6_checked : box11104_9_gram6.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box11104_9_gram6_run (by decide +kernel)

private def box11104_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram5_right.bind (run row11104Orientation.signs 25 0xb3a7a365a764a364a653a64365323240a3b7a764a3644263a653653232407430a3b7b3979364426370636043a34140313210))).map Grid.toRows)
private def box11104_9_gram7_run0 : Option (Grid 12) := box11104_9_gram7_run0Rows.map Grid.ofRows
private theorem box11104_9_gram7_run0_eq : (box11104_9_gram5_right.bind (run row11104Orientation.signs 25 0xb3a7a365a764a364a653a64365323240a3b7a764a3644263a653653232407430a3b7b3979364426370636043a34140313210)) = box11104_9_gram7_run0 := by decide +kernel

private theorem box11104_9_gram7_run : box11104_9_gram5_right.bind (run row11104Orientation.signs 25 0xb3a7a365a764a364a653a64365323240a3b7a764a3644263a653653232407430a3b7b3979364426370636043a34140313210) = box11104_9_gram7_run0 :=
  box11104_9_gram7_run0_eq

def box11104_9_gram7 : Tree 12 := .close 25 0xb3a7a365a764a364a653a64365323240a3b7a764a3644263a653653232407430a3b7b3979364426370636043a34140313210
private theorem box11104_9_gram7_checked : box11104_9_gram7.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box11104_9_gram7_run (by decide +kernel)

def box11104_9_gram5 : Tree 12 := .split 15 0x216321303210216332102163321021633260603232602140406360326031 3 4 (43281190780066) box11104_9_gram6 box11104_9_gram7
private theorem box11104_9_gram5_checked : box11104_9_gram5.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box11104_9_gram5_run box11104_9_gram5_left_eq box11104_9_gram5_right_eq box11104_9_gram6_checked box11104_9_gram7_checked

private theorem box11104_9_gram8_run : box11104_9_gram4_right.bind (run row11104Orientation.signs 0 0x0) = box11104_9_gram4_right :=
  run_from_zero row11104Orientation.signs 0 box11104_9_gram4_right

private def box11104_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram4_right 0 0 3 4 (43281190780066) false).map Grid.toRows)
private def box11104_9_gram8_left : Option (Grid 12) := box11104_9_gram8_leftRows.map Grid.ofRows
private theorem box11104_9_gram8_left_eq : splitChild? row11104Orientation.signs box11104_9_gram4_right 0 0 3 4 (43281190780066) false = box11104_9_gram8_left := by decide +kernel

private def box11104_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram4_right 0 0 3 4 (43281190780066) true).map Grid.toRows)
private def box11104_9_gram8_right : Option (Grid 12) := box11104_9_gram8_rightRows.map Grid.ofRows
private theorem box11104_9_gram8_right_eq : splitChild? row11104Orientation.signs box11104_9_gram4_right 0 0 3 4 (43281190780066) true = box11104_9_gram8_right := by decide +kernel

private def box11104_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram8_left.bind (run row11104Orientation.signs 7 0x7263326060316543614360434031))).map Grid.toRows)
private def box11104_9_gram9_run0 : Option (Grid 12) := box11104_9_gram9_run0Rows.map Grid.ofRows
private theorem box11104_9_gram9_run0_eq : (box11104_9_gram8_left.bind (run row11104Orientation.signs 7 0x7263326060316543614360434031)) = box11104_9_gram9_run0 := by decide +kernel

private theorem box11104_9_gram9_run : box11104_9_gram8_left.bind (run row11104Orientation.signs 7 0x7263326060316543614360434031) = box11104_9_gram9_run0 :=
  box11104_9_gram9_run0_eq

private def box11104_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram9_run0 0 0 3 6 (56774166218040) false).map Grid.toRows)
private def box11104_9_gram9_left : Option (Grid 12) := box11104_9_gram9_leftRows.map Grid.ofRows
private theorem box11104_9_gram9_left_eq : splitChild? row11104Orientation.signs box11104_9_gram9_run0 0 0 3 6 (56774166218040) false = box11104_9_gram9_left := by decide +kernel

private def box11104_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram9_run0 0 0 3 6 (56774166218040) true).map Grid.toRows)
private def box11104_9_gram9_right : Option (Grid 12) := box11104_9_gram9_rightRows.map Grid.ofRows
private theorem box11104_9_gram9_right_eq : splitChild? row11104Orientation.signs box11104_9_gram9_run0 0 0 3 6 (56774166218040) true = box11104_9_gram9_right := by decide +kernel

private def box11104_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram9_left.bind (run row11104Orientation.signs 15 0x4263324042637063406360313260a3b7b397a19793647163614360436031))).map Grid.toRows)
private def box11104_9_gram10_run0 : Option (Grid 12) := box11104_9_gram10_run0Rows.map Grid.ofRows
private theorem box11104_9_gram10_run0_eq : (box11104_9_gram9_left.bind (run row11104Orientation.signs 15 0x4263324042637063406360313260a3b7b397a19793647163614360436031)) = box11104_9_gram10_run0 := by decide +kernel

private theorem box11104_9_gram10_run : box11104_9_gram9_left.bind (run row11104Orientation.signs 15 0x4263324042637063406360313260a3b7b397a19793647163614360436031) = box11104_9_gram10_run0 :=
  box11104_9_gram10_run0_eq

private def box11104_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram10_run0 0 0 3 4 (33299298820990) false).map Grid.toRows)
private def box11104_9_gram10_left : Option (Grid 12) := box11104_9_gram10_leftRows.map Grid.ofRows
private theorem box11104_9_gram10_left_eq : splitChild? row11104Orientation.signs box11104_9_gram10_run0 0 0 3 4 (33299298820990) false = box11104_9_gram10_left := by decide +kernel

private def box11104_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram10_run0 0 0 3 4 (33299298820990) true).map Grid.toRows)
private def box11104_9_gram10_right : Option (Grid 12) := box11104_9_gram10_rightRows.map Grid.ofRows
private theorem box11104_9_gram10_right_eq : splitChild? row11104Orientation.signs box11104_9_gram10_run0 0 0 3 4 (33299298820990) true = box11104_9_gram10_right := by decide +kernel

private def box11104_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram10_left.bind (run row11104Orientation.signs 8 0x42a5a274746354637263653263417430))).map Grid.toRows)
private def box11104_9_gram11_run0 : Option (Grid 12) := box11104_9_gram11_run0Rows.map Grid.ofRows
private theorem box11104_9_gram11_run0_eq : (box11104_9_gram10_left.bind (run row11104Orientation.signs 8 0x42a5a274746354637263653263417430)) = box11104_9_gram11_run0 := by decide +kernel

private theorem box11104_9_gram11_run : box11104_9_gram10_left.bind (run row11104Orientation.signs 8 0x42a5a274746354637263653263417430) = box11104_9_gram11_run0 :=
  box11104_9_gram11_run0_eq

def box11104_9_gram11 : Tree 12 := .close 8 0x42a5a274746354637263653263417430
private theorem box11104_9_gram11_checked : box11104_9_gram11.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box11104_9_gram11_run (by decide +kernel)

private def box11104_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram10_right.bind (run row11104Orientation.signs 23 0xa25454a3a2435432a3413240a197a37642a5a674a274a76497647463546372634263a6536532a341403132407430))).map Grid.toRows)
private def box11104_9_gram12_run0 : Option (Grid 12) := box11104_9_gram12_run0Rows.map Grid.ofRows
private theorem box11104_9_gram12_run0_eq : (box11104_9_gram10_right.bind (run row11104Orientation.signs 23 0xa25454a3a2435432a3413240a197a37642a5a674a274a76497647463546372634263a6536532a341403132407430)) = box11104_9_gram12_run0 := by decide +kernel

private theorem box11104_9_gram12_run : box11104_9_gram10_right.bind (run row11104Orientation.signs 23 0xa25454a3a2435432a3413240a197a37642a5a674a274a76497647463546372634263a6536532a341403132407430) = box11104_9_gram12_run0 :=
  box11104_9_gram12_run0_eq

def box11104_9_gram12 : Tree 12 := .close 23 0xa25454a3a2435432a3413240a197a37642a5a674a274a76497647463546372634263a6536532a341403132407430
private theorem box11104_9_gram12_checked : box11104_9_gram12.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box11104_9_gram12_run (by decide +kernel)

def box11104_9_gram10 : Tree 12 := .split 15 0x4263324042637063406360313260a3b7b397a19793647163614360436031 3 4 (33299298820990) box11104_9_gram11 box11104_9_gram12
private theorem box11104_9_gram10_checked : box11104_9_gram10.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box11104_9_gram10_run box11104_9_gram10_left_eq box11104_9_gram10_right_eq box11104_9_gram11_checked box11104_9_gram12_checked

private def box11104_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram9_right.bind (run row11104Orientation.signs 12 0xa376a6747463653232607430706340636043756265326031))).map Grid.toRows)
private def box11104_9_gram13_run0 : Option (Grid 12) := box11104_9_gram13_run0Rows.map Grid.ofRows
private theorem box11104_9_gram13_run0_eq : (box11104_9_gram9_right.bind (run row11104Orientation.signs 12 0xa376a6747463653232607430706340636043756265326031)) = box11104_9_gram13_run0 := by decide +kernel

private theorem box11104_9_gram13_run : box11104_9_gram9_right.bind (run row11104Orientation.signs 12 0xa376a6747463653232607430706340636043756265326031) = box11104_9_gram13_run0 :=
  box11104_9_gram13_run0_eq

private def box11104_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram13_run0 0 0 3 4 (33299298820990) false).map Grid.toRows)
private def box11104_9_gram13_left : Option (Grid 12) := box11104_9_gram13_leftRows.map Grid.ofRows
private theorem box11104_9_gram13_left_eq : splitChild? row11104Orientation.signs box11104_9_gram13_run0 0 0 3 4 (33299298820990) false = box11104_9_gram13_left := by decide +kernel

private def box11104_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram13_run0 0 0 3 4 (33299298820990) true).map Grid.toRows)
private def box11104_9_gram13_right : Option (Grid 12) := box11104_9_gram13_rightRows.map Grid.ofRows
private theorem box11104_9_gram13_right_eq : splitChild? row11104Orientation.signs box11104_9_gram13_run0 0 0 3 4 (33299298820990) true = box11104_9_gram13_right := by decide +kernel

private def box11104_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram13_left.bind (run row11104Orientation.signs 19 0x75a454a37563546365327561a3613260a376a764a164746371635163a64361436043a3414031))).map Grid.toRows)
private def box11104_9_gram14_run0 : Option (Grid 12) := box11104_9_gram14_run0Rows.map Grid.ofRows
private theorem box11104_9_gram14_run0_eq : (box11104_9_gram13_left.bind (run row11104Orientation.signs 19 0x75a454a37563546365327561a3613260a376a764a164746371635163a64361436043a3414031)) = box11104_9_gram14_run0 := by decide +kernel

private theorem box11104_9_gram14_run : box11104_9_gram13_left.bind (run row11104Orientation.signs 19 0x75a454a37563546365327561a3613260a376a764a164746371635163a64361436043a3414031) = box11104_9_gram14_run0 :=
  box11104_9_gram14_run0_eq

def box11104_9_gram14 : Tree 12 := .close 19 0x75a454a37563546365327561a3613260a376a764a164746371635163a64361436043a3414031
private theorem box11104_9_gram14_checked : box11104_9_gram14.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box11104_9_gram14_run (by decide +kernel)

private def box11104_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram13_right.bind (run row11104Orientation.signs 21 0xa764a75454a375635463a653754365325432a3413240a19775a4976454a37463546342637163a3414031))).map Grid.toRows)
private def box11104_9_gram15_run0 : Option (Grid 12) := box11104_9_gram15_run0Rows.map Grid.ofRows
private theorem box11104_9_gram15_run0_eq : (box11104_9_gram13_right.bind (run row11104Orientation.signs 21 0xa764a75454a375635463a653754365325432a3413240a19775a4976454a37463546342637163a3414031)) = box11104_9_gram15_run0 := by decide +kernel

private theorem box11104_9_gram15_run : box11104_9_gram13_right.bind (run row11104Orientation.signs 21 0xa764a75454a375635463a653754365325432a3413240a19775a4976454a37463546342637163a3414031) = box11104_9_gram15_run0 :=
  box11104_9_gram15_run0_eq

def box11104_9_gram15 : Tree 12 := .close 21 0xa764a75454a375635463a653754365325432a3413240a19775a4976454a37463546342637163a3414031
private theorem box11104_9_gram15_checked : box11104_9_gram15.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box11104_9_gram15_run (by decide +kernel)

def box11104_9_gram13 : Tree 12 := .split 12 0xa376a6747463653232607430706340636043756265326031 3 4 (33299298820990) box11104_9_gram14 box11104_9_gram15
private theorem box11104_9_gram13_checked : box11104_9_gram13.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram9_right = true :=
  Tree.checkToFrom_split_eq box11104_9_gram13_run box11104_9_gram13_left_eq box11104_9_gram13_right_eq box11104_9_gram14_checked box11104_9_gram15_checked

def box11104_9_gram9 : Tree 12 := .split 7 0x7263326060316543614360434031 3 6 (56774166218040) box11104_9_gram10 box11104_9_gram13
private theorem box11104_9_gram9_checked : box11104_9_gram9.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box11104_9_gram9_run box11104_9_gram9_left_eq box11104_9_gram9_right_eq box11104_9_gram10_checked box11104_9_gram13_checked

private def box11104_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram8_right.bind (run row11104Orientation.signs 32 0xa543a34254a7547674a5a37575a4a76454a375635463a653a2537532653275613240a376a265a674a764a3647463726342635163a6537562653232407430a3b7b397936470636043a3414031))).map Grid.toRows)
private def box11104_9_gram16_run0 : Option (Grid 12) := box11104_9_gram16_run0Rows.map Grid.ofRows
private theorem box11104_9_gram16_run0_eq : (box11104_9_gram8_right.bind (run row11104Orientation.signs 32 0xa543a34254a7547674a5a37575a4a76454a375635463a653a2537532653275613240a376a265a674a764a3647463726342635163a6537562653232407430a3b7b397936470636043a3414031)) = box11104_9_gram16_run0 := by decide +kernel

private def box11104_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram16_run0.bind (run row11104Orientation.signs 6 0xa543a34254a7547674a5a375))).map Grid.toRows)
private def box11104_9_gram16_run32 : Option (Grid 12) := box11104_9_gram16_run32Rows.map Grid.ofRows
private theorem box11104_9_gram16_run32_eq : (box11104_9_gram16_run0.bind (run row11104Orientation.signs 6 0xa543a34254a7547674a5a375)) = box11104_9_gram16_run32 := by decide +kernel

private theorem box11104_9_gram16_run : box11104_9_gram8_right.bind (run row11104Orientation.signs 38 0xa543a34254a7547674a5a37575a4a76454a375635463a653a2537532653275613240a376a265a674a764a3647463726342635163a6537562653232407430a3b7b397936470636043a3414031) = box11104_9_gram16_run32 :=
  run_from_eq row11104Orientation.signs 32 6 0xa543a34254a7547674a5a37575a4a76454a375635463a653a2537532653275613240a376a265a674a764a3647463726342635163a6537562653232407430a3b7b397936470636043a3414031 box11104_9_gram16_run0_eq (box11104_9_gram16_run32_eq)

def box11104_9_gram16 : Tree 12 := .close 38 0xa543a34254a7547674a5a37575a4a76454a375635463a653a2537532653275613240a376a265a674a764a3647463726342635163a6537562653232407430a3b7b397936470636043a3414031
private theorem box11104_9_gram16_checked : box11104_9_gram16.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box11104_9_gram16_run (by decide +kernel)

def box11104_9_gram8 : Tree 12 := .split 0 0x0 3 4 (43281190780066) box11104_9_gram9 box11104_9_gram16
private theorem box11104_9_gram8_checked : box11104_9_gram8.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box11104_9_gram8_run box11104_9_gram8_left_eq box11104_9_gram8_right_eq box11104_9_gram9_checked box11104_9_gram16_checked

def box11104_9_gram4 : Tree 12 := .split 0 0x0 3 6 (45621913099331) box11104_9_gram5 box11104_9_gram8
private theorem box11104_9_gram4_checked : box11104_9_gram4.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box11104_9_gram4_run box11104_9_gram4_left_eq box11104_9_gram4_right_eq box11104_9_gram5_checked box11104_9_gram8_checked

private def box11104_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram3_right.bind (run row11104Orientation.signs 5 0x32409364a342a3414031))).map Grid.toRows)
private def box11104_9_gram17_run0 : Option (Grid 12) := box11104_9_gram17_run0Rows.map Grid.ofRows
private theorem box11104_9_gram17_run0_eq : (box11104_9_gram3_right.bind (run row11104Orientation.signs 5 0x32409364a342a3414031)) = box11104_9_gram17_run0 := by decide +kernel

private theorem box11104_9_gram17_run : box11104_9_gram3_right.bind (run row11104Orientation.signs 5 0x32409364a342a3414031) = box11104_9_gram17_run0 :=
  box11104_9_gram17_run0_eq

private def box11104_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram17_run0 0 0 3 6 (45621913099331) false).map Grid.toRows)
private def box11104_9_gram17_left : Option (Grid 12) := box11104_9_gram17_leftRows.map Grid.ofRows
private theorem box11104_9_gram17_left_eq : splitChild? row11104Orientation.signs box11104_9_gram17_run0 0 0 3 6 (45621913099331) false = box11104_9_gram17_left := by decide +kernel

private def box11104_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram17_run0 0 0 3 6 (45621913099331) true).map Grid.toRows)
private def box11104_9_gram17_right : Option (Grid 12) := box11104_9_gram17_rightRows.map Grid.ofRows
private theorem box11104_9_gram17_right_eq : splitChild? row11104Orientation.signs box11104_9_gram17_run0 0 0 3 6 (45621913099331) true = box11104_9_gram17_right := by decide +kernel

private def box11104_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram17_left.bind (run row11104Orientation.signs 4 0xa2659364a6536532))).map Grid.toRows)
private def box11104_9_gram18_run0 : Option (Grid 12) := box11104_9_gram18_run0Rows.map Grid.ofRows
private theorem box11104_9_gram18_run0_eq : (box11104_9_gram17_left.bind (run row11104Orientation.signs 4 0xa2659364a6536532)) = box11104_9_gram18_run0 := by decide +kernel

private theorem box11104_9_gram18_run : box11104_9_gram17_left.bind (run row11104Orientation.signs 4 0xa2659364a6536532) = box11104_9_gram18_run0 :=
  box11104_9_gram18_run0_eq

private def box11104_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram18_run0 0 0 3 4 (83208758616372) false).map Grid.toRows)
private def box11104_9_gram18_left : Option (Grid 12) := box11104_9_gram18_leftRows.map Grid.ofRows
private theorem box11104_9_gram18_left_eq : splitChild? row11104Orientation.signs box11104_9_gram18_run0 0 0 3 4 (83208758616372) false = box11104_9_gram18_left := by decide +kernel

private def box11104_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram18_run0 0 0 3 4 (83208758616372) true).map Grid.toRows)
private def box11104_9_gram18_right : Option (Grid 12) := box11104_9_gram18_rightRows.map Grid.ofRows
private theorem box11104_9_gram18_right_eq : splitChild? row11104Orientation.signs box11104_9_gram18_run0 0 0 3 4 (83208758616372) true = box11104_9_gram18_right := by decide +kernel

private def box11104_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram18_left.bind (run row11104Orientation.signs 32 0xa764a65454a35463a643a34265323240a7b9a3b7a964a7644263a653a253a342a6326532a34032407430b397a097936442637063a25390436043a042904140313240))).map Grid.toRows)
private def box11104_9_gram19_run0 : Option (Grid 12) := box11104_9_gram19_run0Rows.map Grid.ofRows
private theorem box11104_9_gram19_run0_eq : (box11104_9_gram18_left.bind (run row11104Orientation.signs 32 0xa764a65454a35463a643a34265323240a7b9a3b7a964a7644263a653a253a342a6326532a34032407430b397a097936442637063a25390436043a042904140313240)) = box11104_9_gram19_run0 := by decide +kernel

private def box11104_9_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram19_run0.bind (run row11104Orientation.signs 1 0xa764))).map Grid.toRows)
private def box11104_9_gram19_run32 : Option (Grid 12) := box11104_9_gram19_run32Rows.map Grid.ofRows
private theorem box11104_9_gram19_run32_eq : (box11104_9_gram19_run0.bind (run row11104Orientation.signs 1 0xa764)) = box11104_9_gram19_run32 := by decide +kernel

private theorem box11104_9_gram19_run : box11104_9_gram18_left.bind (run row11104Orientation.signs 33 0xa764a65454a35463a643a34265323240a7b9a3b7a964a7644263a653a253a342a6326532a34032407430b397a097936442637063a25390436043a042904140313240) = box11104_9_gram19_run32 :=
  run_from_eq row11104Orientation.signs 32 1 0xa764a65454a35463a643a34265323240a7b9a3b7a964a7644263a653a253a342a6326532a34032407430b397a097936442637063a25390436043a042904140313240 box11104_9_gram19_run0_eq (box11104_9_gram19_run32_eq)

def box11104_9_gram19 : Tree 12 := .close 33 0xa764a65454a35463a643a34265323240a7b9a3b7a964a7644263a653a253a342a6326532a34032407430b397a097936442637063a25390436043a042904140313240
private theorem box11104_9_gram19_checked : box11104_9_gram19.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box11104_9_gram19_run (by decide +kernel)

private def box11104_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram18_right.bind (run row11104Orientation.signs 32 0xa073a352a342a04242a0a240a7b9a097a964a653a2539062a342a042a63265326032a340a2403240a0974263a25392439043a342a042a3403240a09793647063a25390436043a342a042a341904140313240))).map Grid.toRows)
private def box11104_9_gram20_run0 : Option (Grid 12) := box11104_9_gram20_run0Rows.map Grid.ofRows
private theorem box11104_9_gram20_run0_eq : (box11104_9_gram18_right.bind (run row11104Orientation.signs 32 0xa073a352a342a04242a0a240a7b9a097a964a653a2539062a342a042a63265326032a340a2403240a0974263a25392439043a342a042a3403240a09793647063a25390436043a342a042a341904140313240)) = box11104_9_gram20_run0 := by decide +kernel

private def box11104_9_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram20_run0.bind (run row11104Orientation.signs 9 0xa073a352a342a04242a0a240a7b9a097a964))).map Grid.toRows)
private def box11104_9_gram20_run32 : Option (Grid 12) := box11104_9_gram20_run32Rows.map Grid.ofRows
private theorem box11104_9_gram20_run32_eq : (box11104_9_gram20_run0.bind (run row11104Orientation.signs 9 0xa073a352a342a04242a0a240a7b9a097a964)) = box11104_9_gram20_run32 := by decide +kernel

private theorem box11104_9_gram20_run : box11104_9_gram18_right.bind (run row11104Orientation.signs 41 0xa073a352a342a04242a0a240a7b9a097a964a653a2539062a342a042a63265326032a340a2403240a0974263a25392439043a342a042a3403240a09793647063a25390436043a342a042a341904140313240) = box11104_9_gram20_run32 :=
  run_from_eq row11104Orientation.signs 32 9 0xa073a352a342a04242a0a240a7b9a097a964a653a2539062a342a042a63265326032a340a2403240a0974263a25392439043a342a042a3403240a09793647063a25390436043a342a042a341904140313240 box11104_9_gram20_run0_eq (box11104_9_gram20_run32_eq)

def box11104_9_gram20 : Tree 12 := .close 41 0xa073a352a342a04242a0a240a7b9a097a964a653a2539062a342a042a63265326032a340a2403240a0974263a25392439043a342a042a3403240a09793647063a25390436043a342a042a341904140313240
private theorem box11104_9_gram20_checked : box11104_9_gram20.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box11104_9_gram20_run (by decide +kernel)

def box11104_9_gram18 : Tree 12 := .split 4 0xa2659364a6536532 3 4 (83208758616372) box11104_9_gram19 box11104_9_gram20
private theorem box11104_9_gram18_checked : box11104_9_gram18.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box11104_9_gram18_run box11104_9_gram18_left_eq box11104_9_gram18_right_eq box11104_9_gram19_checked box11104_9_gram20_checked

private def box11104_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram17_right.bind (run row11104Orientation.signs 5 0xa253a265a65392436532))).map Grid.toRows)
private def box11104_9_gram21_run0 : Option (Grid 12) := box11104_9_gram21_run0Rows.map Grid.ofRows
private theorem box11104_9_gram21_run0_eq : (box11104_9_gram17_right.bind (run row11104Orientation.signs 5 0xa253a265a65392436532)) = box11104_9_gram21_run0 := by decide +kernel

private theorem box11104_9_gram21_run : box11104_9_gram17_right.bind (run row11104Orientation.signs 5 0xa253a265a65392436532) = box11104_9_gram21_run0 :=
  box11104_9_gram21_run0_eq

private def box11104_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram21_run0 0 0 3 4 (83208758616372) false).map Grid.toRows)
private def box11104_9_gram21_left : Option (Grid 12) := box11104_9_gram21_leftRows.map Grid.ofRows
private theorem box11104_9_gram21_left_eq : splitChild? row11104Orientation.signs box11104_9_gram21_run0 0 0 3 4 (83208758616372) false = box11104_9_gram21_left := by decide +kernel

private def box11104_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_9_gram21_run0 0 0 3 4 (83208758616372) true).map Grid.toRows)
private def box11104_9_gram21_right : Option (Grid 12) := box11104_9_gram21_rightRows.map Grid.ofRows
private theorem box11104_9_gram21_right_eq : splitChild? row11104Orientation.signs box11104_9_gram21_run0 0 0 3 4 (83208758616372) true = box11104_9_gram21_right := by decide +kernel

private def box11104_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram21_left.bind (run row11104Orientation.signs 31 0xa673a763a653a643a372a342a732a376a764a3647263a653a253a342a6326532a34032407430a09742637063a253904360439362a042a341904140313240))).map Grid.toRows)
private def box11104_9_gram22_run0 : Option (Grid 12) := box11104_9_gram22_run0Rows.map Grid.ofRows
private theorem box11104_9_gram22_run0_eq : (box11104_9_gram21_left.bind (run row11104Orientation.signs 31 0xa673a763a653a643a372a342a732a376a764a3647263a653a253a342a6326532a34032407430a09742637063a253904360439362a042a341904140313240)) = box11104_9_gram22_run0 := by decide +kernel

private theorem box11104_9_gram22_run : box11104_9_gram21_left.bind (run row11104Orientation.signs 31 0xa673a763a653a643a372a342a732a376a764a3647263a653a253a342a6326532a34032407430a09742637063a253904360439362a042a341904140313240) = box11104_9_gram22_run0 :=
  box11104_9_gram22_run0_eq

def box11104_9_gram22 : Tree 12 := .close 31 0xa673a763a653a643a372a342a732a376a764a3647263a653a253a342a6326532a34032407430a09742637063a253904360439362a042a341904140313240
private theorem box11104_9_gram22_checked : box11104_9_gram22.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box11104_9_gram22_run (by decide +kernel)

private def box11104_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram21_right.bind (run row11104Orientation.signs 32 0xa73272a0a240a7b970a9a097a376a964a653a253a643a3729062a342a042a7326532a340a2403240a097926472634263a25390439062a342a0426032a3403240a0979364926442637063a253924390439362a342a042a341904140313240))).map Grid.toRows)
private def box11104_9_gram23_run0 : Option (Grid 12) := box11104_9_gram23_run0Rows.map Grid.ofRows
private theorem box11104_9_gram23_run0_eq : (box11104_9_gram21_right.bind (run row11104Orientation.signs 32 0xa73272a0a240a7b970a9a097a376a964a653a253a643a3729062a342a042a7326532a340a2403240a097926472634263a25390439062a342a0426032a3403240a0979364926442637063a253924390439362a342a042a341904140313240)) = box11104_9_gram23_run0 := by decide +kernel

private def box11104_9_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_9_gram23_run0.bind (run row11104Orientation.signs 15 0xa73272a0a240a7b970a9a097a376a964a653a253a643a3729062a342a042))).map Grid.toRows)
private def box11104_9_gram23_run32 : Option (Grid 12) := box11104_9_gram23_run32Rows.map Grid.ofRows
private theorem box11104_9_gram23_run32_eq : (box11104_9_gram23_run0.bind (run row11104Orientation.signs 15 0xa73272a0a240a7b970a9a097a376a964a653a253a643a3729062a342a042)) = box11104_9_gram23_run32 := by decide +kernel

private theorem box11104_9_gram23_run : box11104_9_gram21_right.bind (run row11104Orientation.signs 47 0xa73272a0a240a7b970a9a097a376a964a653a253a643a3729062a342a042a7326532a340a2403240a097926472634263a25390439062a342a0426032a3403240a0979364926442637063a253924390439362a342a042a341904140313240) = box11104_9_gram23_run32 :=
  run_from_eq row11104Orientation.signs 32 15 0xa73272a0a240a7b970a9a097a376a964a653a253a643a3729062a342a042a7326532a340a2403240a097926472634263a25390439062a342a0426032a3403240a0979364926442637063a253924390439362a342a042a341904140313240 box11104_9_gram23_run0_eq (box11104_9_gram23_run32_eq)

def box11104_9_gram23 : Tree 12 := .close 47 0xa73272a0a240a7b970a9a097a376a964a653a253a643a3729062a342a042a7326532a340a2403240a097926472634263a25390439062a342a0426032a3403240a0979364926442637063a253924390439362a342a042a341904140313240
private theorem box11104_9_gram23_checked : box11104_9_gram23.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box11104_9_gram23_run (by decide +kernel)

def box11104_9_gram21 : Tree 12 := .split 5 0xa253a265a65392436532 3 4 (83208758616372) box11104_9_gram22 box11104_9_gram23
private theorem box11104_9_gram21_checked : box11104_9_gram21.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box11104_9_gram21_run box11104_9_gram21_left_eq box11104_9_gram21_right_eq box11104_9_gram22_checked box11104_9_gram23_checked

def box11104_9_gram17 : Tree 12 := .split 5 0x32409364a342a3414031 3 6 (45621913099331) box11104_9_gram18 box11104_9_gram21
private theorem box11104_9_gram17_checked : box11104_9_gram17.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box11104_9_gram17_run box11104_9_gram17_left_eq box11104_9_gram17_right_eq box11104_9_gram18_checked box11104_9_gram21_checked

def box11104_9_gram3 : Tree 12 := .split 0 0x0 3 4 (63244974698219) box11104_9_gram4 box11104_9_gram17
theorem box11104_9_gram3_checked : box11104_9_gram3.checkToFrom row11104Orientation.signs (fun _ => false) box11104_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box11104_9_gram3_run box11104_9_gram3_left_eq box11104_9_gram3_right_eq box11104_9_gram4_checked box11104_9_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
