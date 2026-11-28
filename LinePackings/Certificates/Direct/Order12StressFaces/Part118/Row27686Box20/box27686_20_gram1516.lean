module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram1516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1498_right.bind (run row27686Orientation.signs 2 0x924075a1))).map Grid.toRows)
private def box27686_20_gram1516_run0 : Option (Grid 12) := box27686_20_gram1516_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1516_run0_eq : (box27686_20_gram1498_right.bind (run row27686Orientation.signs 2 0x924075a1)) = box27686_20_gram1516_run0 := by decide +kernel

private theorem box27686_20_gram1516_run : box27686_20_gram1498_right.bind (run row27686Orientation.signs 2 0x924075a1) = box27686_20_gram1516_run0 :=
  box27686_20_gram1516_run0_eq

private def box27686_20_gram1516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1516_run0 0 0 3 7 (76987106416912) false).map Grid.toRows)
private def box27686_20_gram1516_left : Option (Grid 12) := box27686_20_gram1516_leftRows.map Grid.ofRows
private theorem box27686_20_gram1516_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1516_run0 0 0 3 7 (76987106416912) false = box27686_20_gram1516_left := by decide +kernel

private def box27686_20_gram1516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1516_run0 0 0 3 7 (76987106416912) true).map Grid.toRows)
private def box27686_20_gram1516_right : Option (Grid 12) := box27686_20_gram1516_rightRows.map Grid.ofRows
private theorem box27686_20_gram1516_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1516_run0 0 0 3 7 (76987106416912) true = box27686_20_gram1516_right := by decide +kernel

private theorem box27686_20_gram1517_run : box27686_20_gram1516_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1516_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1516_left

private def box27686_20_gram1517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1516_left 0 0 1 7 (-81674856769581) false).map Grid.toRows)
private def box27686_20_gram1517_left : Option (Grid 12) := box27686_20_gram1517_leftRows.map Grid.ofRows
private theorem box27686_20_gram1517_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1516_left 0 0 1 7 (-81674856769581) false = box27686_20_gram1517_left := by decide +kernel

private def box27686_20_gram1517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1516_left 0 0 1 7 (-81674856769581) true).map Grid.toRows)
private def box27686_20_gram1517_right : Option (Grid 12) := box27686_20_gram1517_rightRows.map Grid.ofRows
private theorem box27686_20_gram1517_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1516_left 0 0 1 7 (-81674856769581) true = box27686_20_gram1517_right := by decide +kernel

private def box27686_20_gram1518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1517_left.bind (run row27686Orientation.signs 26 0x84a7217380736372957132709740765363725371705154314031327087a35073914375a1a471a371637153714371327175317031))).map Grid.toRows)
private def box27686_20_gram1518_run0 : Option (Grid 12) := box27686_20_gram1518_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1518_run0_eq : (box27686_20_gram1517_left.bind (run row27686Orientation.signs 26 0x84a7217380736372957132709740765363725371705154314031327087a35073914375a1a471a371637153714371327175317031)) = box27686_20_gram1518_run0 := by decide +kernel

private theorem box27686_20_gram1518_run : box27686_20_gram1517_left.bind (run row27686Orientation.signs 26 0x84a7217380736372957132709740765363725371705154314031327087a35073914375a1a471a371637153714371327175317031) = box27686_20_gram1518_run0 :=
  box27686_20_gram1518_run0_eq

private def box27686_20_gram1518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1518_run0 0 0 1 10 (150397822255976) false).map Grid.toRows)
private def box27686_20_gram1518_left : Option (Grid 12) := box27686_20_gram1518_leftRows.map Grid.ofRows
private theorem box27686_20_gram1518_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1518_run0 0 0 1 10 (150397822255976) false = box27686_20_gram1518_left := by decide +kernel

private def box27686_20_gram1518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1518_run0 0 0 1 10 (150397822255976) true).map Grid.toRows)
private def box27686_20_gram1518_right : Option (Grid 12) := box27686_20_gram1518_rightRows.map Grid.ofRows
private theorem box27686_20_gram1518_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1518_run0 0 0 1 10 (150397822255976) true = box27686_20_gram1518_right := by decide +kernel

private def box27686_20_gram1519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1518_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967598738621762182a09740954086b961a5967587a396a390a38193a9839873a273827321738073a3414031a621762132a0a9409740954061a587a390a38793a983a2732173a3514351a0515031a6213270a940984084a761a587a38493a273a65376536352547153717051a3419840a6755273a07375a1a471a051))).map Grid.toRows)
private def box27686_20_gram1519_run0 : Option (Grid 12) := box27686_20_gram1519_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1519_run0_eq : (box27686_20_gram1518_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967598738621762182a09740954086b961a5967587a396a390a38193a9839873a273827321738073a3414031a621762132a0a9409740954061a587a390a38793a983a2732173a3514351a0515031a6213270a940984084a761a587a38493a273a65376536352547153717051a3419840a6755273a07375a1a471a051)) = box27686_20_gram1519_run0 := by decide +kernel

private def box27686_20_gram1519_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1519_run0.bind (run row27686Orientation.signs 32 0x86b996b898b6967598738621762182a09740954086b961a5967587a396a390a38193a9839873a273827321738073a3414031a621762132a0a9409740954061a587a3))).map Grid.toRows)
private def box27686_20_gram1519_run32 : Option (Grid 12) := box27686_20_gram1519_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1519_run32_eq : (box27686_20_gram1519_run0.bind (run row27686Orientation.signs 32 0x86b996b898b6967598738621762182a09740954086b961a5967587a396a390a38193a9839873a273827321738073a3414031a621762132a0a9409740954061a587a3)) = box27686_20_gram1519_run32 := by decide +kernel

private def box27686_20_gram1519_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1519_run32.bind (run row27686Orientation.signs 1 0x86b9))).map Grid.toRows)
private def box27686_20_gram1519_run64 : Option (Grid 12) := box27686_20_gram1519_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1519_run64_eq : (box27686_20_gram1519_run32.bind (run row27686Orientation.signs 1 0x86b9)) = box27686_20_gram1519_run64 := by decide +kernel

private theorem box27686_20_gram1519_run : box27686_20_gram1518_left.bind (run row27686Orientation.signs 65 0x86b996b898b6967598738621762182a09740954086b961a5967587a396a390a38193a9839873a273827321738073a3414031a621762132a0a9409740954061a587a390a38793a983a2732173a3514351a0515031a6213270a940984084a761a587a38493a273a65376536352547153717051a3419840a6755273a07375a1a471a051) = box27686_20_gram1519_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x86b996b898b6967598738621762182a09740954086b961a5967587a396a390a38193a9839873a273827321738073a3414031a621762132a0a9409740954061a587a390a38793a983a2732173a3514351a0515031a6213270a940984084a761a587a38493a273a65376536352547153717051a3419840a6755273a07375a1a471a051 box27686_20_gram1519_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x86b996b898b6967598738621762182a09740954086b961a5967587a396a390a38193a9839873a273827321738073a3414031a621762132a0a9409740954061a587a3 box27686_20_gram1519_run32_eq (box27686_20_gram1519_run64_eq))

def box27686_20_gram1519 : Tree 12 := .close 65 0x86b996b898b6967598738621762182a09740954086b961a5967587a396a390a38193a9839873a273827321738073a3414031a621762132a0a9409740954061a587a390a38793a983a2732173a3514351a0515031a6213270a940984084a761a587a38493a273a65376536352547153717051a3419840a6755273a07375a1a471a051
private theorem box27686_20_gram1519_checked : box27686_20_gram1519.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1518_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1519_run (by decide +kernel)

private def box27686_20_gram1520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1518_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967595a375a3a98398739571a3518621762182a0a940974086b961a5a37587a396a390a380a38193a983a2732173a073a6537653914363525371a341403132a0a940984084a743a7a675a37587a38493a2735273a07375a182a1a471a451a351a0519840))).map Grid.toRows)
private def box27686_20_gram1520_run0 : Option (Grid 12) := box27686_20_gram1520_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1520_run0_eq : (box27686_20_gram1518_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967595a375a3a98398739571a3518621762182a0a940974086b961a5a37587a396a390a380a38193a983a2732173a073a6537653914363525371a341403132a0a940984084a743a7a675a37587a38493a2735273a07375a182a1a471a451a351a0519840)) = box27686_20_gram1520_run0 := by decide +kernel

private def box27686_20_gram1520_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1520_run0.bind (run row27686Orientation.signs 21 0x86b996b898b6967595a375a3a98398739571a3518621762182a0a940974086b961a5a37587a396a390a3))).map Grid.toRows)
private def box27686_20_gram1520_run32 : Option (Grid 12) := box27686_20_gram1520_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1520_run32_eq : (box27686_20_gram1520_run0.bind (run row27686Orientation.signs 21 0x86b996b898b6967595a375a3a98398739571a3518621762182a0a940974086b961a5a37587a396a390a3)) = box27686_20_gram1520_run32 := by decide +kernel

private theorem box27686_20_gram1520_run : box27686_20_gram1518_right.bind (run row27686Orientation.signs 53 0x86b996b898b6967595a375a3a98398739571a3518621762182a0a940974086b961a5a37587a396a390a380a38193a983a2732173a073a6537653914363525371a341403132a0a940984084a743a7a675a37587a38493a2735273a07375a182a1a471a451a351a0519840) = box27686_20_gram1520_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x86b996b898b6967595a375a3a98398739571a3518621762182a0a940974086b961a5a37587a396a390a380a38193a983a2732173a073a6537653914363525371a341403132a0a940984084a743a7a675a37587a38493a2735273a07375a182a1a471a451a351a0519840 box27686_20_gram1520_run0_eq (box27686_20_gram1520_run32_eq)

def box27686_20_gram1520 : Tree 12 := .close 53 0x86b996b898b6967595a375a3a98398739571a3518621762182a0a940974086b961a5a37587a396a390a380a38193a983a2732173a073a6537653914363525371a341403132a0a940984084a743a7a675a37587a38493a2735273a07375a182a1a471a451a351a0519840
private theorem box27686_20_gram1520_checked : box27686_20_gram1520.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1518_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1520_run (by decide +kernel)

def box27686_20_gram1518 : Tree 12 := .split 26 0x84a7217380736372957132709740765363725371705154314031327087a35073914375a1a471a371637153714371327175317031 1 10 (150397822255976) box27686_20_gram1519 box27686_20_gram1520
private theorem box27686_20_gram1518_checked : box27686_20_gram1518.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1517_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1518_run box27686_20_gram1518_left_eq box27686_20_gram1518_right_eq box27686_20_gram1519_checked box27686_20_gram1520_checked

private def box27686_20_gram1521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1517_right.bind (run row27686Orientation.signs 4 0x5031507353717031))).map Grid.toRows)
private def box27686_20_gram1521_run0 : Option (Grid 12) := box27686_20_gram1521_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1521_run0_eq : (box27686_20_gram1517_right.bind (run row27686Orientation.signs 4 0x5031507353717031)) = box27686_20_gram1521_run0 := by decide +kernel

private theorem box27686_20_gram1521_run : box27686_20_gram1517_right.bind (run row27686Orientation.signs 4 0x5031507353717031) = box27686_20_gram1521_run0 :=
  box27686_20_gram1521_run0_eq

private def box27686_20_gram1521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1521_run0 0 0 1 10 (150397822255976) false).map Grid.toRows)
private def box27686_20_gram1521_left : Option (Grid 12) := box27686_20_gram1521_leftRows.map Grid.ofRows
private theorem box27686_20_gram1521_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1521_run0 0 0 1 10 (150397822255976) false = box27686_20_gram1521_left := by decide +kernel

private def box27686_20_gram1521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1521_run0 0 0 1 10 (150397822255976) true).map Grid.toRows)
private def box27686_20_gram1521_right : Option (Grid 12) := box27686_20_gram1521_rightRows.map Grid.ofRows
private theorem box27686_20_gram1521_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1521_run0 0 0 1 10 (150397822255976) true = box27686_20_gram1521_right := by decide +kernel

private def box27686_20_gram1522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1521_left.bind (run row27686Orientation.signs 18 0x7653637276536372a051503140313270984084a743a787a380735371705175a1a471a371))).map Grid.toRows)
private def box27686_20_gram1522_run0 : Option (Grid 12) := box27686_20_gram1522_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1522_run0_eq : (box27686_20_gram1521_left.bind (run row27686Orientation.signs 18 0x7653637276536372a051503140313270984084a743a787a380735371705175a1a471a371)) = box27686_20_gram1522_run0 := by decide +kernel

private theorem box27686_20_gram1522_run : box27686_20_gram1521_left.bind (run row27686Orientation.signs 18 0x7653637276536372a051503140313270984084a743a787a380735371705175a1a471a371) = box27686_20_gram1522_run0 :=
  box27686_20_gram1522_run0_eq

private def box27686_20_gram1522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1522_run0 0 0 3 7 (71047113064894) false).map Grid.toRows)
private def box27686_20_gram1522_left : Option (Grid 12) := box27686_20_gram1522_leftRows.map Grid.ofRows
private theorem box27686_20_gram1522_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1522_run0 0 0 3 7 (71047113064894) false = box27686_20_gram1522_left := by decide +kernel

private def box27686_20_gram1522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1522_run0 0 0 3 7 (71047113064894) true).map Grid.toRows)
private def box27686_20_gram1522_right : Option (Grid 12) := box27686_20_gram1522_rightRows.map Grid.ofRows
private theorem box27686_20_gram1522_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1522_run0 0 0 3 7 (71047113064894) true = box27686_20_gram1522_right := by decide +kernel

private def box27686_20_gram1523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1522_left.bind (run row27686Orientation.signs 32 0xa083a073a38270828072826186b996b898b661a59671a6218621762182a761a5879381939873827380739143a621974043a761a587a3a65390436352a3414031a2735273217332a03270984084a743a787a380a384936372a37153717031))).map Grid.toRows)
private def box27686_20_gram1523_run0 : Option (Grid 12) := box27686_20_gram1523_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1523_run0_eq : (box27686_20_gram1522_left.bind (run row27686Orientation.signs 32 0xa083a073a38270828072826186b996b898b661a59671a6218621762182a761a5879381939873827380739143a621974043a761a587a3a65390436352a3414031a2735273217332a03270984084a743a787a380a384936372a37153717031)) = box27686_20_gram1523_run0 := by decide +kernel

private def box27686_20_gram1523_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1523_run0.bind (run row27686Orientation.signs 15 0xa083a073a38270828072826186b996b898b661a59671a6218621762182a7))).map Grid.toRows)
private def box27686_20_gram1523_run32 : Option (Grid 12) := box27686_20_gram1523_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1523_run32_eq : (box27686_20_gram1523_run0.bind (run row27686Orientation.signs 15 0xa083a073a38270828072826186b996b898b661a59671a6218621762182a7)) = box27686_20_gram1523_run32 := by decide +kernel

private theorem box27686_20_gram1523_run : box27686_20_gram1522_left.bind (run row27686Orientation.signs 47 0xa083a073a38270828072826186b996b898b661a59671a6218621762182a761a5879381939873827380739143a621974043a761a587a3a65390436352a3414031a2735273217332a03270984084a743a787a380a384936372a37153717031) = box27686_20_gram1523_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xa083a073a38270828072826186b996b898b661a59671a6218621762182a761a5879381939873827380739143a621974043a761a587a3a65390436352a3414031a2735273217332a03270984084a743a787a380a384936372a37153717031 box27686_20_gram1523_run0_eq (box27686_20_gram1523_run32_eq)

def box27686_20_gram1523 : Tree 12 := .close 47 0xa083a073a38270828072826186b996b898b661a59671a6218621762182a761a5879381939873827380739143a621974043a761a587a3a65390436352a3414031a2735273217332a03270984084a743a787a380a384936372a37153717031
private theorem box27686_20_gram1523_checked : box27686_20_gram1523.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1522_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1523_run (by decide +kernel)

private def box27686_20_gram1524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1522_right.bind (run row27686Orientation.signs 32 0x409884a798b687a3a382873296718261862186b961a5967581939671a6217621984082a761a587939571a62198a084a082a0a940974061a58493a27321738073a65391439043635240313270984084a743a787a352736372a371537132717031))).map Grid.toRows)
private def box27686_20_gram1524_run0 : Option (Grid 12) := box27686_20_gram1524_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1524_run0_eq : (box27686_20_gram1522_right.bind (run row27686Orientation.signs 32 0x409884a798b687a3a382873296718261862186b961a5967581939671a6217621984082a761a587939571a62198a084a082a0a940974061a58493a27321738073a65391439043635240313270984084a743a787a352736372a371537132717031)) = box27686_20_gram1524_run0 := by decide +kernel

private def box27686_20_gram1524_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1524_run0.bind (run row27686Orientation.signs 16 0x409884a798b687a3a382873296718261862186b961a5967581939671a6217621))).map Grid.toRows)
private def box27686_20_gram1524_run32 : Option (Grid 12) := box27686_20_gram1524_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1524_run32_eq : (box27686_20_gram1524_run0.bind (run row27686Orientation.signs 16 0x409884a798b687a3a382873296718261862186b961a5967581939671a6217621)) = box27686_20_gram1524_run32 := by decide +kernel

private theorem box27686_20_gram1524_run : box27686_20_gram1522_right.bind (run row27686Orientation.signs 48 0x409884a798b687a3a382873296718261862186b961a5967581939671a6217621984082a761a587939571a62198a084a082a0a940974061a58493a27321738073a65391439043635240313270984084a743a787a352736372a371537132717031) = box27686_20_gram1524_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x409884a798b687a3a382873296718261862186b961a5967581939671a6217621984082a761a587939571a62198a084a082a0a940974061a58493a27321738073a65391439043635240313270984084a743a787a352736372a371537132717031 box27686_20_gram1524_run0_eq (box27686_20_gram1524_run32_eq)

def box27686_20_gram1524 : Tree 12 := .close 48 0x409884a798b687a3a382873296718261862186b961a5967581939671a6217621984082a761a587939571a62198a084a082a0a940974061a58493a27321738073a65391439043635240313270984084a743a787a352736372a371537132717031
private theorem box27686_20_gram1524_checked : box27686_20_gram1524.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1522_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1524_run (by decide +kernel)

def box27686_20_gram1522 : Tree 12 := .split 18 0x7653637276536372a051503140313270984084a743a787a380735371705175a1a471a371 3 7 (71047113064894) box27686_20_gram1523 box27686_20_gram1524
private theorem box27686_20_gram1522_checked : box27686_20_gram1522.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1521_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1522_run box27686_20_gram1522_left_eq box27686_20_gram1522_right_eq box27686_20_gram1523_checked box27686_20_gram1524_checked

private def box27686_20_gram1525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1521_right.bind (run row27686Orientation.signs 20 0x63727653637232a7527376536372a351327053717051403143a732a7a67587a375a154a1a471a371))).map Grid.toRows)
private def box27686_20_gram1525_run0 : Option (Grid 12) := box27686_20_gram1525_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1525_run0_eq : (box27686_20_gram1521_right.bind (run row27686Orientation.signs 20 0x63727653637232a7527376536372a351327053717051403143a732a7a67587a375a154a1a471a371)) = box27686_20_gram1525_run0 := by decide +kernel

private theorem box27686_20_gram1525_run : box27686_20_gram1521_right.bind (run row27686Orientation.signs 20 0x63727653637232a7527376536372a351327053717051403143a732a7a67587a375a154a1a471a371) = box27686_20_gram1525_run0 :=
  box27686_20_gram1525_run0_eq

private def box27686_20_gram1525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1525_run0 0 0 3 7 (71047113064894) false).map Grid.toRows)
private def box27686_20_gram1525_left : Option (Grid 12) := box27686_20_gram1525_leftRows.map Grid.ofRows
private theorem box27686_20_gram1525_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1525_run0 0 0 3 7 (71047113064894) false = box27686_20_gram1525_left := by decide +kernel

private def box27686_20_gram1525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1525_run0 0 0 3 7 (71047113064894) true).map Grid.toRows)
private def box27686_20_gram1525_right : Option (Grid 12) := box27686_20_gram1525_rightRows.map Grid.ofRows
private theorem box27686_20_gram1525_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1525_run0 0 0 3 7 (71047113064894) true = box27686_20_gram1525_right := by decide +kernel

private def box27686_20_gram1526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1525_left.bind (run row27686Orientation.signs 32 0x61b8b19898b696718621762186b961a5967581939873827396719571a6217621974061a587a3b193a2732173765391439043a3414031a6213270984084a743a761a587a3a27321738073a6536352a37170313270))).map Grid.toRows)
private def box27686_20_gram1526_run0 : Option (Grid 12) := box27686_20_gram1526_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1526_run0_eq : (box27686_20_gram1525_left.bind (run row27686Orientation.signs 32 0x61b8b19898b696718621762186b961a5967581939873827396719571a6217621974061a587a3b193a2732173765391439043a3414031a6213270984084a743a761a587a3a27321738073a6536352a37170313270)) = box27686_20_gram1526_run0 := by decide +kernel

private def box27686_20_gram1526_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1526_run0.bind (run row27686Orientation.signs 10 0x61b8b19898b696718621762186b961a596758193))).map Grid.toRows)
private def box27686_20_gram1526_run32 : Option (Grid 12) := box27686_20_gram1526_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1526_run32_eq : (box27686_20_gram1526_run0.bind (run row27686Orientation.signs 10 0x61b8b19898b696718621762186b961a596758193)) = box27686_20_gram1526_run32 := by decide +kernel

private theorem box27686_20_gram1526_run : box27686_20_gram1525_left.bind (run row27686Orientation.signs 42 0x61b8b19898b696718621762186b961a5967581939873827396719571a6217621974061a587a3b193a2732173765391439043a3414031a6213270984084a743a761a587a3a27321738073a6536352a37170313270) = box27686_20_gram1526_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x61b8b19898b696718621762186b961a5967581939873827396719571a6217621974061a587a3b193a2732173765391439043a3414031a6213270984084a743a761a587a3a27321738073a6536352a37170313270 box27686_20_gram1526_run0_eq (box27686_20_gram1526_run32_eq)

def box27686_20_gram1526 : Tree 12 := .close 42 0x61b8b19898b696718621762186b961a5967581939873827396719571a6217621974061a587a3b193a2732173765391439043a3414031a6213270984084a743a761a587a3a27321738073a6536352a37170313270
private theorem box27686_20_gram1526_checked : box27686_20_gram1526.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1525_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1526_run (by decide +kernel)

private def box27686_20_gram1527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1525_right.bind (run row27686Orientation.signs 32 0x98b698739671862176219740213086b998b661a5967581939873827395439143904395714031a6218621762132a09740213043a732a761a587a38193a273827391439043a451a351a051543150314031a62132709840213084a743a732a761a587a3a2738073a6536352a37163715371327170313270))).map Grid.toRows)
private def box27686_20_gram1527_run0 : Option (Grid 12) := box27686_20_gram1527_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1527_run0_eq : (box27686_20_gram1525_right.bind (run row27686Orientation.signs 32 0x98b698739671862176219740213086b998b661a5967581939873827395439143904395714031a6218621762132a09740213043a732a761a587a38193a273827391439043a451a351a051543150314031a62132709840213084a743a732a761a587a3a2738073a6536352a37163715371327170313270)) = box27686_20_gram1527_run0 := by decide +kernel

private def box27686_20_gram1527_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1527_run0.bind (run row27686Orientation.signs 27 0x98b698739671862176219740213086b998b661a5967581939873827395439143904395714031a6218621762132a09740213043a732a7))).map Grid.toRows)
private def box27686_20_gram1527_run32 : Option (Grid 12) := box27686_20_gram1527_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1527_run32_eq : (box27686_20_gram1527_run0.bind (run row27686Orientation.signs 27 0x98b698739671862176219740213086b998b661a5967581939873827395439143904395714031a6218621762132a09740213043a732a7)) = box27686_20_gram1527_run32 := by decide +kernel

private theorem box27686_20_gram1527_run : box27686_20_gram1525_right.bind (run row27686Orientation.signs 59 0x98b698739671862176219740213086b998b661a5967581939873827395439143904395714031a6218621762132a09740213043a732a761a587a38193a273827391439043a451a351a051543150314031a62132709840213084a743a732a761a587a3a2738073a6536352a37163715371327170313270) = box27686_20_gram1527_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x98b698739671862176219740213086b998b661a5967581939873827395439143904395714031a6218621762132a09740213043a732a761a587a38193a273827391439043a451a351a051543150314031a62132709840213084a743a732a761a587a3a2738073a6536352a37163715371327170313270 box27686_20_gram1527_run0_eq (box27686_20_gram1527_run32_eq)

def box27686_20_gram1527 : Tree 12 := .close 59 0x98b698739671862176219740213086b998b661a5967581939873827395439143904395714031a6218621762132a09740213043a732a761a587a38193a273827391439043a451a351a051543150314031a62132709840213084a743a732a761a587a3a2738073a6536352a37163715371327170313270
private theorem box27686_20_gram1527_checked : box27686_20_gram1527.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1525_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1527_run (by decide +kernel)

def box27686_20_gram1525 : Tree 12 := .split 20 0x63727653637232a7527376536372a351327053717051403143a732a7a67587a375a154a1a471a371 3 7 (71047113064894) box27686_20_gram1526 box27686_20_gram1527
private theorem box27686_20_gram1525_checked : box27686_20_gram1525.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1521_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1525_run box27686_20_gram1525_left_eq box27686_20_gram1525_right_eq box27686_20_gram1526_checked box27686_20_gram1527_checked

def box27686_20_gram1521 : Tree 12 := .split 4 0x5031507353717031 1 10 (150397822255976) box27686_20_gram1522 box27686_20_gram1525
private theorem box27686_20_gram1521_checked : box27686_20_gram1521.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1517_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1521_run box27686_20_gram1521_left_eq box27686_20_gram1521_right_eq box27686_20_gram1522_checked box27686_20_gram1525_checked

def box27686_20_gram1517 : Tree 12 := .split 0 0x0 1 7 (-81674856769581) box27686_20_gram1518 box27686_20_gram1521
private theorem box27686_20_gram1517_checked : box27686_20_gram1517.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1516_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1517_run box27686_20_gram1517_left_eq box27686_20_gram1517_right_eq box27686_20_gram1518_checked box27686_20_gram1521_checked

private def box27686_20_gram1528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1516_right.bind (run row27686Orientation.signs 3 0x507332717531))).map Grid.toRows)
private def box27686_20_gram1528_run0 : Option (Grid 12) := box27686_20_gram1528_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1528_run0_eq : (box27686_20_gram1516_right.bind (run row27686Orientation.signs 3 0x507332717531)) = box27686_20_gram1528_run0 := by decide +kernel

private theorem box27686_20_gram1528_run : box27686_20_gram1516_right.bind (run row27686Orientation.signs 3 0x507332717531) = box27686_20_gram1528_run0 :=
  box27686_20_gram1528_run0_eq

private def box27686_20_gram1528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1528_run0 0 0 1 7 (-81674856769581) false).map Grid.toRows)
private def box27686_20_gram1528_left : Option (Grid 12) := box27686_20_gram1528_leftRows.map Grid.ofRows
private theorem box27686_20_gram1528_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1528_run0 0 0 1 7 (-81674856769581) false = box27686_20_gram1528_left := by decide +kernel

private def box27686_20_gram1528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1528_run0 0 0 1 7 (-81674856769581) true).map Grid.toRows)
private def box27686_20_gram1528_right : Option (Grid 12) := box27686_20_gram1528_rightRows.map Grid.ofRows
private theorem box27686_20_gram1528_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1528_run0 0 0 1 7 (-81674856769581) true = box27686_20_gram1528_right := by decide +kernel

private def box27686_20_gram1529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1528_left.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_20_gram1529_run0 : Option (Grid 12) := box27686_20_gram1529_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1529_run0_eq : (box27686_20_gram1528_left.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_20_gram1529_run0 := by decide +kernel

private theorem box27686_20_gram1529_run : box27686_20_gram1528_left.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_20_gram1529_run0 :=
  box27686_20_gram1529_run0_eq

def box27686_20_gram1529 : Tree 12 := .close 2 0xa1757531
private theorem box27686_20_gram1529_checked : box27686_20_gram1529.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1528_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1529_run (by decide +kernel)

private def box27686_20_gram1530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1528_right.bind (run row27686Orientation.signs 16 0x63727653637232705371705154315031403143a7807375a1a471a37153717031))).map Grid.toRows)
private def box27686_20_gram1530_run0 : Option (Grid 12) := box27686_20_gram1530_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1530_run0_eq : (box27686_20_gram1528_right.bind (run row27686Orientation.signs 16 0x63727653637232705371705154315031403143a7807375a1a471a37153717031)) = box27686_20_gram1530_run0 := by decide +kernel

private theorem box27686_20_gram1530_run : box27686_20_gram1528_right.bind (run row27686Orientation.signs 16 0x63727653637232705371705154315031403143a7807375a1a471a37153717031) = box27686_20_gram1530_run0 :=
  box27686_20_gram1530_run0_eq

private def box27686_20_gram1530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1530_run0 0 0 1 10 (150397822255976) false).map Grid.toRows)
private def box27686_20_gram1530_left : Option (Grid 12) := box27686_20_gram1530_leftRows.map Grid.ofRows
private theorem box27686_20_gram1530_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1530_run0 0 0 1 10 (150397822255976) false = box27686_20_gram1530_left := by decide +kernel

private def box27686_20_gram1530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1530_run0 0 0 1 10 (150397822255976) true).map Grid.toRows)
private def box27686_20_gram1530_right : Option (Grid 12) := box27686_20_gram1530_rightRows.map Grid.ofRows
private theorem box27686_20_gram1530_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1530_run0 0 0 1 10 (150397822255976) true = box27686_20_gram1530_right := by decide +kernel

private def box27686_20_gram1531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1530_left.bind (run row27686Orientation.signs 32 0x9762768196719271976186b996b898b661a592a38193a9839843a67196718621762186b996b884a743a798b661a596758732a67195718261a451543186217621984086b99675617581939843954391439571762198a084a082a0a940974043a761a584938073765391439043a45154314031a62121a0984043a761a587a38493a2732173a6536352a451a3514351a05154315031403184a032709840527354715371705184a743a787a375a1a471a351a051))).map Grid.toRows)
private def box27686_20_gram1531_run0 : Option (Grid 12) := box27686_20_gram1531_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1531_run0_eq : (box27686_20_gram1530_left.bind (run row27686Orientation.signs 32 0x9762768196719271976186b996b898b661a592a38193a9839843a67196718621762186b996b884a743a798b661a596758732a67195718261a451543186217621984086b99675617581939843954391439571762198a084a082a0a940974043a761a584938073765391439043a45154314031a62121a0984043a761a587a38493a2732173a6536352a451a3514351a05154315031403184a032709840527354715371705184a743a787a375a1a471a351a051)) = box27686_20_gram1531_run0 := by decide +kernel

private def box27686_20_gram1531_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1531_run0.bind (run row27686Orientation.signs 32 0x9762768196719271976186b996b898b661a592a38193a9839843a67196718621762186b996b884a743a798b661a596758732a67195718261a451543186217621984086b99675617581939843954391439571762198a084a082a0a940974043a761a584938073765391439043a45154314031))).map Grid.toRows)
private def box27686_20_gram1531_run32 : Option (Grid 12) := box27686_20_gram1531_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1531_run32_eq : (box27686_20_gram1531_run0.bind (run row27686Orientation.signs 32 0x9762768196719271976186b996b898b661a592a38193a9839843a67196718621762186b996b884a743a798b661a596758732a67195718261a451543186217621984086b99675617581939843954391439571762198a084a082a0a940974043a761a584938073765391439043a45154314031)) = box27686_20_gram1531_run32 := by decide +kernel

private def box27686_20_gram1531_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1531_run32.bind (run row27686Orientation.signs 25 0x9762768196719271976186b996b898b661a592a38193a9839843a67196718621762186b996b884a743a798b661a596758732))).map Grid.toRows)
private def box27686_20_gram1531_run64 : Option (Grid 12) := box27686_20_gram1531_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1531_run64_eq : (box27686_20_gram1531_run32.bind (run row27686Orientation.signs 25 0x9762768196719271976186b996b898b661a592a38193a9839843a67196718621762186b996b884a743a798b661a596758732)) = box27686_20_gram1531_run64 := by decide +kernel

private theorem box27686_20_gram1531_run : box27686_20_gram1530_left.bind (run row27686Orientation.signs 89 0x9762768196719271976186b996b898b661a592a38193a9839843a67196718621762186b996b884a743a798b661a596758732a67195718261a451543186217621984086b99675617581939843954391439571762198a084a082a0a940974043a761a584938073765391439043a45154314031a62121a0984043a761a587a38493a2732173a6536352a451a3514351a05154315031403184a032709840527354715371705184a743a787a375a1a471a351a051) = box27686_20_gram1531_run64 :=
  run_from_eq row27686Orientation.signs 32 57 0x9762768196719271976186b996b898b661a592a38193a9839843a67196718621762186b996b884a743a798b661a596758732a67195718261a451543186217621984086b99675617581939843954391439571762198a084a082a0a940974043a761a584938073765391439043a45154314031a62121a0984043a761a587a38493a2732173a6536352a451a3514351a05154315031403184a032709840527354715371705184a743a787a375a1a471a351a051 box27686_20_gram1531_run0_eq (run_from_eq row27686Orientation.signs 32 25 0x9762768196719271976186b996b898b661a592a38193a9839843a67196718621762186b996b884a743a798b661a596758732a67195718261a451543186217621984086b99675617581939843954391439571762198a084a082a0a940974043a761a584938073765391439043a45154314031 box27686_20_gram1531_run32_eq (box27686_20_gram1531_run64_eq))

def box27686_20_gram1531 : Tree 12 := .close 89 0x9762768196719271976186b996b898b661a592a38193a9839843a67196718621762186b996b884a743a798b661a596758732a67195718261a451543186217621984086b99675617581939843954391439571762198a084a082a0a940974043a761a584938073765391439043a45154314031a62121a0984043a761a587a38493a2732173a6536352a451a3514351a05154315031403184a032709840527354715371705184a743a787a375a1a471a351a051
private theorem box27686_20_gram1531_checked : box27686_20_gram1531.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1530_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1531_run (by decide +kernel)

private def box27686_20_gram1532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1530_right.bind (run row27686Orientation.signs 32 0x9462964264816471927142719761926196317621213086b963a996b898b661a59675637592a38193a671a6218621762142a032a0a940984097409540213086b984a732a796756175975487a390a38193a2738273954391439571a3514351a05150314031762132a0a94098409740213084a743a742a761a5a37587a390a3a2737653914354715371a451705154314031a62132a0a940213043a732a761a5a675a375a273a07375a1a471a451a351a051))).map Grid.toRows)
private def box27686_20_gram1532_run0 : Option (Grid 12) := box27686_20_gram1532_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1532_run0_eq : (box27686_20_gram1530_right.bind (run row27686Orientation.signs 32 0x9462964264816471927142719761926196317621213086b963a996b898b661a59675637592a38193a671a6218621762142a032a0a940984097409540213086b984a732a796756175975487a390a38193a2738273954391439571a3514351a05150314031762132a0a94098409740213084a743a742a761a5a37587a390a3a2737653914354715371a451705154314031a62132a0a940213043a732a761a5a675a375a273a07375a1a471a451a351a051)) = box27686_20_gram1532_run0 := by decide +kernel

private def box27686_20_gram1532_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1532_run0.bind (run row27686Orientation.signs 32 0x9462964264816471927142719761926196317621213086b963a996b898b661a59675637592a38193a671a6218621762142a032a0a940984097409540213086b984a732a796756175975487a390a38193a2738273954391439571a3514351a05150314031762132a0a940984097402130))).map Grid.toRows)
private def box27686_20_gram1532_run32 : Option (Grid 12) := box27686_20_gram1532_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1532_run32_eq : (box27686_20_gram1532_run0.bind (run row27686Orientation.signs 32 0x9462964264816471927142719761926196317621213086b963a996b898b661a59675637592a38193a671a6218621762142a032a0a940984097409540213086b984a732a796756175975487a390a38193a2738273954391439571a3514351a05150314031762132a0a940984097402130)) = box27686_20_gram1532_run32 := by decide +kernel

private def box27686_20_gram1532_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1532_run32.bind (run row27686Orientation.signs 24 0x9462964264816471927142719761926196317621213086b963a996b898b661a59675637592a38193a671a62186217621))).map Grid.toRows)
private def box27686_20_gram1532_run64 : Option (Grid 12) := box27686_20_gram1532_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1532_run64_eq : (box27686_20_gram1532_run32.bind (run row27686Orientation.signs 24 0x9462964264816471927142719761926196317621213086b963a996b898b661a59675637592a38193a671a62186217621)) = box27686_20_gram1532_run64 := by decide +kernel

private theorem box27686_20_gram1532_run : box27686_20_gram1530_right.bind (run row27686Orientation.signs 88 0x9462964264816471927142719761926196317621213086b963a996b898b661a59675637592a38193a671a6218621762142a032a0a940984097409540213086b984a732a796756175975487a390a38193a2738273954391439571a3514351a05150314031762132a0a94098409740213084a743a742a761a5a37587a390a3a2737653914354715371a451705154314031a62132a0a940213043a732a761a5a675a375a273a07375a1a471a451a351a051) = box27686_20_gram1532_run64 :=
  run_from_eq row27686Orientation.signs 32 56 0x9462964264816471927142719761926196317621213086b963a996b898b661a59675637592a38193a671a6218621762142a032a0a940984097409540213086b984a732a796756175975487a390a38193a2738273954391439571a3514351a05150314031762132a0a94098409740213084a743a742a761a5a37587a390a3a2737653914354715371a451705154314031a62132a0a940213043a732a761a5a675a375a273a07375a1a471a451a351a051 box27686_20_gram1532_run0_eq (run_from_eq row27686Orientation.signs 32 24 0x9462964264816471927142719761926196317621213086b963a996b898b661a59675637592a38193a671a6218621762142a032a0a940984097409540213086b984a732a796756175975487a390a38193a2738273954391439571a3514351a05150314031762132a0a940984097402130 box27686_20_gram1532_run32_eq (box27686_20_gram1532_run64_eq))

def box27686_20_gram1532 : Tree 12 := .close 88 0x9462964264816471927142719761926196317621213086b963a996b898b661a59675637592a38193a671a6218621762142a032a0a940984097409540213086b984a732a796756175975487a390a38193a2738273954391439571a3514351a05150314031762132a0a94098409740213084a743a742a761a5a37587a390a3a2737653914354715371a451705154314031a62132a0a940213043a732a761a5a675a375a273a07375a1a471a451a351a051
private theorem box27686_20_gram1532_checked : box27686_20_gram1532.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1530_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1532_run (by decide +kernel)

def box27686_20_gram1530 : Tree 12 := .split 16 0x63727653637232705371705154315031403143a7807375a1a471a37153717031 1 10 (150397822255976) box27686_20_gram1531 box27686_20_gram1532
private theorem box27686_20_gram1530_checked : box27686_20_gram1530.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1528_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1530_run box27686_20_gram1530_left_eq box27686_20_gram1530_right_eq box27686_20_gram1531_checked box27686_20_gram1532_checked

def box27686_20_gram1528 : Tree 12 := .split 3 0x507332717531 1 7 (-81674856769581) box27686_20_gram1529 box27686_20_gram1530
private theorem box27686_20_gram1528_checked : box27686_20_gram1528.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1516_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1528_run box27686_20_gram1528_left_eq box27686_20_gram1528_right_eq box27686_20_gram1529_checked box27686_20_gram1530_checked

def box27686_20_gram1516 : Tree 12 := .split 2 0x924075a1 3 7 (76987106416912) box27686_20_gram1517 box27686_20_gram1528
theorem box27686_20_gram1516_checked : box27686_20_gram1516.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1498_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1516_run box27686_20_gram1516_left_eq box27686_20_gram1516_right_eq box27686_20_gram1517_checked box27686_20_gram1528_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
