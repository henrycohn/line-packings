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
private def box27686_20_gram1499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1498_left.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_20_gram1499_run0 : Option (Grid 12) := box27686_20_gram1499_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1499_run0_eq : (box27686_20_gram1498_left.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_20_gram1499_run0 := by decide +kernel

private theorem box27686_20_gram1499_run : box27686_20_gram1498_left.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_20_gram1499_run0 :=
  box27686_20_gram1499_run0_eq

private def box27686_20_gram1499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1499_run0 0 0 3 7 (76987106416912) false).map Grid.toRows)
private def box27686_20_gram1499_left : Option (Grid 12) := box27686_20_gram1499_leftRows.map Grid.ofRows
private theorem box27686_20_gram1499_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1499_run0 0 0 3 7 (76987106416912) false = box27686_20_gram1499_left := by decide +kernel

private def box27686_20_gram1499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1499_run0 0 0 3 7 (76987106416912) true).map Grid.toRows)
private def box27686_20_gram1499_right : Option (Grid 12) := box27686_20_gram1499_rightRows.map Grid.ofRows
private theorem box27686_20_gram1499_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1499_run0 0 0 3 7 (76987106416912) true = box27686_20_gram1499_right := by decide +kernel

private theorem box27686_20_gram1500_run : box27686_20_gram1499_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1499_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1499_left

private def box27686_20_gram1500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1499_left 0 0 1 7 (-81674856769581) false).map Grid.toRows)
private def box27686_20_gram1500_left : Option (Grid 12) := box27686_20_gram1500_leftRows.map Grid.ofRows
private theorem box27686_20_gram1500_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1499_left 0 0 1 7 (-81674856769581) false = box27686_20_gram1500_left := by decide +kernel

private def box27686_20_gram1500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1499_left 0 0 1 7 (-81674856769581) true).map Grid.toRows)
private def box27686_20_gram1500_right : Option (Grid 12) := box27686_20_gram1500_rightRows.map Grid.ofRows
private theorem box27686_20_gram1500_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1499_left 0 0 1 7 (-81674856769581) true = box27686_20_gram1500_right := by decide +kernel

private def box27686_20_gram1501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1500_left.bind (run row27686Orientation.signs 29 0x84938193984084936372503184a09840974084a780737653637254314031327087a384939173a0739143a471a371637153714371327175317031))).map Grid.toRows)
private def box27686_20_gram1501_run0 : Option (Grid 12) := box27686_20_gram1501_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1501_run0_eq : (box27686_20_gram1500_left.bind (run row27686Orientation.signs 29 0x84938193984084936372503184a09840974084a780737653637254314031327087a384939173a0739143a471a371637153714371327175317031)) = box27686_20_gram1501_run0 := by decide +kernel

private theorem box27686_20_gram1501_run : box27686_20_gram1500_left.bind (run row27686Orientation.signs 29 0x84938193984084936372503184a09840974084a780737653637254314031327087a384939173a0739143a471a371637153714371327175317031) = box27686_20_gram1501_run0 :=
  box27686_20_gram1501_run0_eq

private def box27686_20_gram1501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1501_run0 0 0 1 10 (127490167093844) false).map Grid.toRows)
private def box27686_20_gram1501_left : Option (Grid 12) := box27686_20_gram1501_leftRows.map Grid.ofRows
private theorem box27686_20_gram1501_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1501_run0 0 0 1 10 (127490167093844) false = box27686_20_gram1501_left := by decide +kernel

private def box27686_20_gram1501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1501_run0 0 0 1 10 (127490167093844) true).map Grid.toRows)
private def box27686_20_gram1501_right : Option (Grid 12) := box27686_20_gram1501_rightRows.map Grid.ofRows
private theorem box27686_20_gram1501_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1501_run0 0 0 1 10 (127490167093844) true = box27686_20_gram1501_right := by decide +kernel

private def box27686_20_gram1502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1501_left.bind (run row27686Orientation.signs 16 0xa1949174a983978387a18741a341a490a940a08487a380a3a983a471a051a341))).map Grid.toRows)
private def box27686_20_gram1502_run0 : Option (Grid 12) := box27686_20_gram1502_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1502_run0_eq : (box27686_20_gram1501_left.bind (run row27686Orientation.signs 16 0xa1949174a983978387a18741a341a490a940a08487a380a3a983a471a051a341)) = box27686_20_gram1502_run0 := by decide +kernel

private theorem box27686_20_gram1502_run : box27686_20_gram1501_left.bind (run row27686Orientation.signs 16 0xa1949174a983978387a18741a341a490a940a08487a380a3a983a471a051a341) = box27686_20_gram1502_run0 :=
  box27686_20_gram1502_run0_eq

def box27686_20_gram1502 : Tree 12 := .close 16 0xa1949174a983978387a18741a341a490a940a08487a380a3a983a471a051a341
private theorem box27686_20_gram1502_checked : box27686_20_gram1502.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1501_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1502_run (by decide +kernel)

private def box27686_20_gram1503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1501_right.bind (run row27686Orientation.signs 32 0x98b6967596a39783a65376329571862186b963a996b882a761a5a68585a48573827387a18741a621862184a082a021a0a94098409740954086b982a761a580a498a396a390a38193a27391738073a6537653635287a185718741a34184a0a490a94090a3819397835273917321738073637287a19571a051503198a03270a94097a387a390a38193a98398738073765353717051a341a940a67587a3a07375a154a1a471a051a341))).map Grid.toRows)
private def box27686_20_gram1503_run0 : Option (Grid 12) := box27686_20_gram1503_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1503_run0_eq : (box27686_20_gram1501_right.bind (run row27686Orientation.signs 32 0x98b6967596a39783a65376329571862186b963a996b882a761a5a68585a48573827387a18741a621862184a082a021a0a94098409740954086b982a761a580a498a396a390a38193a27391738073a6537653635287a185718741a34184a0a490a94090a3819397835273917321738073637287a19571a051503198a03270a94097a387a390a38193a98398738073765353717051a341a940a67587a3a07375a154a1a471a051a341)) = box27686_20_gram1503_run0 := by decide +kernel

private def box27686_20_gram1503_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1503_run0.bind (run row27686Orientation.signs 32 0x98b6967596a39783a65376329571862186b963a996b882a761a5a68585a48573827387a18741a621862184a082a021a0a94098409740954086b982a761a580a498a396a390a38193a27391738073a6537653635287a185718741a34184a0a490a94090a381939783))).map Grid.toRows)
private def box27686_20_gram1503_run32 : Option (Grid 12) := box27686_20_gram1503_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1503_run32_eq : (box27686_20_gram1503_run0.bind (run row27686Orientation.signs 32 0x98b6967596a39783a65376329571862186b963a996b882a761a5a68585a48573827387a18741a621862184a082a021a0a94098409740954086b982a761a580a498a396a390a38193a27391738073a6537653635287a185718741a34184a0a490a94090a381939783)) = box27686_20_gram1503_run32 := by decide +kernel

private def box27686_20_gram1503_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1503_run32.bind (run row27686Orientation.signs 20 0x98b6967596a39783a65376329571862186b963a996b882a761a5a68585a48573827387a18741a621))).map Grid.toRows)
private def box27686_20_gram1503_run64 : Option (Grid 12) := box27686_20_gram1503_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1503_run64_eq : (box27686_20_gram1503_run32.bind (run row27686Orientation.signs 20 0x98b6967596a39783a65376329571862186b963a996b882a761a5a68585a48573827387a18741a621)) = box27686_20_gram1503_run64 := by decide +kernel

private theorem box27686_20_gram1503_run : box27686_20_gram1501_right.bind (run row27686Orientation.signs 84 0x98b6967596a39783a65376329571862186b963a996b882a761a5a68585a48573827387a18741a621862184a082a021a0a94098409740954086b982a761a580a498a396a390a38193a27391738073a6537653635287a185718741a34184a0a490a94090a3819397835273917321738073637287a19571a051503198a03270a94097a387a390a38193a98398738073765353717051a341a940a67587a3a07375a154a1a471a051a341) = box27686_20_gram1503_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0x98b6967596a39783a65376329571862186b963a996b882a761a5a68585a48573827387a18741a621862184a082a021a0a94098409740954086b982a761a580a498a396a390a38193a27391738073a6537653635287a185718741a34184a0a490a94090a3819397835273917321738073637287a19571a051503198a03270a94097a387a390a38193a98398738073765353717051a341a940a67587a3a07375a154a1a471a051a341 box27686_20_gram1503_run0_eq (run_from_eq row27686Orientation.signs 32 20 0x98b6967596a39783a65376329571862186b963a996b882a761a5a68585a48573827387a18741a621862184a082a021a0a94098409740954086b982a761a580a498a396a390a38193a27391738073a6537653635287a185718741a34184a0a490a94090a381939783 box27686_20_gram1503_run32_eq (box27686_20_gram1503_run64_eq))

def box27686_20_gram1503 : Tree 12 := .close 84 0x98b6967596a39783a65376329571862186b963a996b882a761a5a68585a48573827387a18741a621862184a082a021a0a94098409740954086b982a761a580a498a396a390a38193a27391738073a6537653635287a185718741a34184a0a490a94090a3819397835273917321738073637287a19571a051503198a03270a94097a387a390a38193a98398738073765353717051a341a940a67587a3a07375a154a1a471a051a341
private theorem box27686_20_gram1503_checked : box27686_20_gram1503.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1501_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1503_run (by decide +kernel)

def box27686_20_gram1501 : Tree 12 := .split 29 0x84938193984084936372503184a09840974084a780737653637254314031327087a384939173a0739143a471a371637153714371327175317031 1 10 (127490167093844) box27686_20_gram1502 box27686_20_gram1503
private theorem box27686_20_gram1501_checked : box27686_20_gram1501.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1500_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1501_run box27686_20_gram1501_left_eq box27686_20_gram1501_right_eq box27686_20_gram1502_checked box27686_20_gram1503_checked

private def box27686_20_gram1504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1500_right.bind (run row27686Orientation.signs 13 0x84939840403184a787a3849380739143a471a371637143717031))).map Grid.toRows)
private def box27686_20_gram1504_run0 : Option (Grid 12) := box27686_20_gram1504_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1504_run0_eq : (box27686_20_gram1500_right.bind (run row27686Orientation.signs 13 0x84939840403184a787a3849380739143a471a371637143717031)) = box27686_20_gram1504_run0 := by decide +kernel

private theorem box27686_20_gram1504_run : box27686_20_gram1500_right.bind (run row27686Orientation.signs 13 0x84939840403184a787a3849380739143a471a371637143717031) = box27686_20_gram1504_run0 :=
  box27686_20_gram1504_run0_eq

private def box27686_20_gram1504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1504_run0 0 0 1 10 (127490167093844) false).map Grid.toRows)
private def box27686_20_gram1504_left : Option (Grid 12) := box27686_20_gram1504_leftRows.map Grid.ofRows
private theorem box27686_20_gram1504_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1504_run0 0 0 1 10 (127490167093844) false = box27686_20_gram1504_left := by decide +kernel

private def box27686_20_gram1504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1504_run0 0 0 1 10 (127490167093844) true).map Grid.toRows)
private def box27686_20_gram1504_right : Option (Grid 12) := box27686_20_gram1504_rightRows.map Grid.ofRows
private theorem box27686_20_gram1504_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1504_run0 0 0 1 10 (127490167093844) true = box27686_20_gram1504_right := by decide +kernel

private def box27686_20_gram1505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1504_left.bind (run row27686Orientation.signs 32 0x87a187418490819398739173807387a180919731903184a09180917498a3819397839173807387a1874184938193a983978398438471a34198a084a0a94087a380a3a983a073a471a371a051))).map Grid.toRows)
private def box27686_20_gram1505_run0 : Option (Grid 12) := box27686_20_gram1505_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1505_run0_eq : (box27686_20_gram1504_left.bind (run row27686Orientation.signs 32 0x87a187418490819398739173807387a180919731903184a09180917498a3819397839173807387a1874184938193a983978398438471a34198a084a0a94087a380a3a983a073a471a371a051)) = box27686_20_gram1505_run0 := by decide +kernel

private def box27686_20_gram1505_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1505_run0.bind (run row27686Orientation.signs 6 0x87a187418490819398739173))).map Grid.toRows)
private def box27686_20_gram1505_run32 : Option (Grid 12) := box27686_20_gram1505_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1505_run32_eq : (box27686_20_gram1505_run0.bind (run row27686Orientation.signs 6 0x87a187418490819398739173)) = box27686_20_gram1505_run32 := by decide +kernel

private theorem box27686_20_gram1505_run : box27686_20_gram1504_left.bind (run row27686Orientation.signs 38 0x87a187418490819398739173807387a180919731903184a09180917498a3819397839173807387a1874184938193a983978398438471a34198a084a0a94087a380a3a983a073a471a371a051) = box27686_20_gram1505_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x87a187418490819398739173807387a180919731903184a09180917498a3819397839173807387a1874184938193a983978398438471a34198a084a0a94087a380a3a983a073a471a371a051 box27686_20_gram1505_run0_eq (box27686_20_gram1505_run32_eq)

def box27686_20_gram1505 : Tree 12 := .close 38 0x87a187418490819398739173807387a180919731903184a09180917498a3819397839173807387a1874184938193a983978398438471a34198a084a0a94087a380a3a983a073a471a371a051
private theorem box27686_20_gram1505_checked : box27686_20_gram1505.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1504_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1505_run (by decide +kernel)

private def box27686_20_gram1506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1504_right.bind (run row27686Orientation.signs 14 0x984084a080738493984084a7a67587a380a3a07375a1a471a051a341))).map Grid.toRows)
private def box27686_20_gram1506_run0 : Option (Grid 12) := box27686_20_gram1506_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1506_run0_eq : (box27686_20_gram1504_right.bind (run row27686Orientation.signs 14 0x984084a080738493984084a7a67587a380a3a07375a1a471a051a341)) = box27686_20_gram1506_run0 := by decide +kernel

private theorem box27686_20_gram1506_run : box27686_20_gram1504_right.bind (run row27686Orientation.signs 14 0x984084a080738493984084a7a67587a380a3a07375a1a471a051a341) = box27686_20_gram1506_run0 :=
  box27686_20_gram1506_run0_eq

private def box27686_20_gram1506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1506_run0 0 0 3 7 (71047113064894) false).map Grid.toRows)
private def box27686_20_gram1506_left : Option (Grid 12) := box27686_20_gram1506_leftRows.map Grid.ofRows
private theorem box27686_20_gram1506_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1506_run0 0 0 3 7 (71047113064894) false = box27686_20_gram1506_left := by decide +kernel

private def box27686_20_gram1506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1506_run0 0 0 3 7 (71047113064894) true).map Grid.toRows)
private def box27686_20_gram1506_right : Option (Grid 12) := box27686_20_gram1506_rightRows.map Grid.ofRows
private theorem box27686_20_gram1506_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1506_run0 0 0 3 7 (71047113064894) true = box27686_20_gram1506_right := by decide +kernel

private def box27686_20_gram1507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1506_left.bind (run row27686Orientation.signs 32 0x862186b996b882a796a561a59873827387a195718741a621862186b961a596a38193a27382739173a653635232a0a9409840974084a7917497835273217380739043637287a1a051874150314031327084938193a983765391436372a3715371437170313270))).map Grid.toRows)
private def box27686_20_gram1507_run0 : Option (Grid 12) := box27686_20_gram1507_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1507_run0_eq : (box27686_20_gram1506_left.bind (run row27686Orientation.signs 32 0x862186b996b882a796a561a59873827387a195718741a621862186b961a596a38193a27382739173a653635232a0a9409840974084a7917497835273217380739043637287a1a051874150314031327084938193a983765391436372a3715371437170313270)) = box27686_20_gram1507_run0 := by decide +kernel

private def box27686_20_gram1507_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1507_run0.bind (run row27686Orientation.signs 19 0x862186b996b882a796a561a59873827387a195718741a621862186b961a596a38193a2738273))).map Grid.toRows)
private def box27686_20_gram1507_run32 : Option (Grid 12) := box27686_20_gram1507_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1507_run32_eq : (box27686_20_gram1507_run0.bind (run row27686Orientation.signs 19 0x862186b996b882a796a561a59873827387a195718741a621862186b961a596a38193a2738273)) = box27686_20_gram1507_run32 := by decide +kernel

private theorem box27686_20_gram1507_run : box27686_20_gram1506_left.bind (run row27686Orientation.signs 51 0x862186b996b882a796a561a59873827387a195718741a621862186b961a596a38193a27382739173a653635232a0a9409840974084a7917497835273217380739043637287a1a051874150314031327084938193a983765391436372a3715371437170313270) = box27686_20_gram1507_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x862186b996b882a796a561a59873827387a195718741a621862186b961a596a38193a27382739173a653635232a0a9409840974084a7917497835273217380739043637287a1a051874150314031327084938193a983765391436372a3715371437170313270 box27686_20_gram1507_run0_eq (box27686_20_gram1507_run32_eq)

def box27686_20_gram1507 : Tree 12 := .close 51 0x862186b996b882a796a561a59873827387a195718741a621862186b961a596a38193a27382739173a653635232a0a9409840974084a7917497835273217380739043637287a1a051874150314031327084938193a983765391436372a3715371437170313270
private theorem box27686_20_gram1507_checked : box27686_20_gram1507.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1506_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1507_run (by decide +kernel)

private def box27686_20_gram1508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1506_right.bind (run row27686Orientation.signs 32 0x826186b996b896a561a5827387a19571a6218621a980a9409840974082a761a5819391738073a65363528741903184a091749783a2738273527321738073637287a1a0518741503132708193765391436372a37153714371327170313270))).map Grid.toRows)
private def box27686_20_gram1508_run0 : Option (Grid 12) := box27686_20_gram1508_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1508_run0_eq : (box27686_20_gram1506_right.bind (run row27686Orientation.signs 32 0x826186b996b896a561a5827387a19571a6218621a980a9409840974082a761a5819391738073a65363528741903184a091749783a2738273527321738073637287a1a0518741503132708193765391436372a37153714371327170313270)) = box27686_20_gram1508_run0 := by decide +kernel

private def box27686_20_gram1508_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1508_run0.bind (run row27686Orientation.signs 15 0x826186b996b896a561a5827387a19571a6218621a980a9409840974082a7))).map Grid.toRows)
private def box27686_20_gram1508_run32 : Option (Grid 12) := box27686_20_gram1508_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1508_run32_eq : (box27686_20_gram1508_run0.bind (run row27686Orientation.signs 15 0x826186b996b896a561a5827387a19571a6218621a980a9409840974082a7)) = box27686_20_gram1508_run32 := by decide +kernel

private theorem box27686_20_gram1508_run : box27686_20_gram1506_right.bind (run row27686Orientation.signs 47 0x826186b996b896a561a5827387a19571a6218621a980a9409840974082a761a5819391738073a65363528741903184a091749783a2738273527321738073637287a1a0518741503132708193765391436372a37153714371327170313270) = box27686_20_gram1508_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x826186b996b896a561a5827387a19571a6218621a980a9409840974082a761a5819391738073a65363528741903184a091749783a2738273527321738073637287a1a0518741503132708193765391436372a37153714371327170313270 box27686_20_gram1508_run0_eq (box27686_20_gram1508_run32_eq)

def box27686_20_gram1508 : Tree 12 := .close 47 0x826186b996b896a561a5827387a19571a6218621a980a9409840974082a761a5819391738073a65363528741903184a091749783a2738273527321738073637287a1a0518741503132708193765391436372a37153714371327170313270
private theorem box27686_20_gram1508_checked : box27686_20_gram1508.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1506_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1508_run (by decide +kernel)

def box27686_20_gram1506 : Tree 12 := .split 14 0x984084a080738493984084a7a67587a380a3a07375a1a471a051a341 3 7 (71047113064894) box27686_20_gram1507 box27686_20_gram1508
private theorem box27686_20_gram1506_checked : box27686_20_gram1506.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1504_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1506_run box27686_20_gram1506_left_eq box27686_20_gram1506_right_eq box27686_20_gram1507_checked box27686_20_gram1508_checked

def box27686_20_gram1504 : Tree 12 := .split 13 0x84939840403184a787a3849380739143a471a371637143717031 1 10 (127490167093844) box27686_20_gram1505 box27686_20_gram1506
private theorem box27686_20_gram1504_checked : box27686_20_gram1504.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1500_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1504_run box27686_20_gram1504_left_eq box27686_20_gram1504_right_eq box27686_20_gram1505_checked box27686_20_gram1506_checked

def box27686_20_gram1500 : Tree 12 := .split 0 0x0 1 7 (-81674856769581) box27686_20_gram1501 box27686_20_gram1504
private theorem box27686_20_gram1500_checked : box27686_20_gram1500.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1499_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1500_run box27686_20_gram1500_left_eq box27686_20_gram1500_right_eq box27686_20_gram1501_checked box27686_20_gram1504_checked

private def box27686_20_gram1509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1499_right.bind (run row27686Orientation.signs 2 0x32717531))).map Grid.toRows)
private def box27686_20_gram1509_run0 : Option (Grid 12) := box27686_20_gram1509_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1509_run0_eq : (box27686_20_gram1499_right.bind (run row27686Orientation.signs 2 0x32717531)) = box27686_20_gram1509_run0 := by decide +kernel

private theorem box27686_20_gram1509_run : box27686_20_gram1499_right.bind (run row27686Orientation.signs 2 0x32717531) = box27686_20_gram1509_run0 :=
  box27686_20_gram1509_run0_eq

private def box27686_20_gram1509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1509_run0 0 0 1 7 (-81674856769581) false).map Grid.toRows)
private def box27686_20_gram1509_left : Option (Grid 12) := box27686_20_gram1509_leftRows.map Grid.ofRows
private theorem box27686_20_gram1509_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1509_run0 0 0 1 7 (-81674856769581) false = box27686_20_gram1509_left := by decide +kernel

private def box27686_20_gram1509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1509_run0 0 0 1 7 (-81674856769581) true).map Grid.toRows)
private def box27686_20_gram1509_right : Option (Grid 12) := box27686_20_gram1509_rightRows.map Grid.ofRows
private theorem box27686_20_gram1509_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1509_run0 0 0 1 7 (-81674856769581) true = box27686_20_gram1509_right := by decide +kernel

private def box27686_20_gram1510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1509_left.bind (run row27686Orientation.signs 32 0x93a8a398a980a940984090a8a08480739843403187a084a0a08484938073435198a084a0a940984087a38493403184a7a375a073807375a1a4715471a37153714371873175317031))).map Grid.toRows)
private def box27686_20_gram1510_run0 : Option (Grid 12) := box27686_20_gram1510_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1510_run0_eq : (box27686_20_gram1509_left.bind (run row27686Orientation.signs 32 0x93a8a398a980a940984090a8a08480739843403187a084a0a08484938073435198a084a0a940984087a38493403184a7a375a073807375a1a4715471a37153714371873175317031)) = box27686_20_gram1510_run0 := by decide +kernel

private def box27686_20_gram1510_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1510_run0.bind (run row27686Orientation.signs 4 0x93a8a398a980a940))).map Grid.toRows)
private def box27686_20_gram1510_run32 : Option (Grid 12) := box27686_20_gram1510_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1510_run32_eq : (box27686_20_gram1510_run0.bind (run row27686Orientation.signs 4 0x93a8a398a980a940)) = box27686_20_gram1510_run32 := by decide +kernel

private theorem box27686_20_gram1510_run : box27686_20_gram1509_left.bind (run row27686Orientation.signs 36 0x93a8a398a980a940984090a8a08480739843403187a084a0a08484938073435198a084a0a940984087a38493403184a7a375a073807375a1a4715471a37153714371873175317031) = box27686_20_gram1510_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x93a8a398a980a940984090a8a08480739843403187a084a0a08484938073435198a084a0a940984087a38493403184a7a375a073807375a1a4715471a37153714371873175317031 box27686_20_gram1510_run0_eq (box27686_20_gram1510_run32_eq)

def box27686_20_gram1510 : Tree 12 := .close 36 0x93a8a398a980a940984090a8a08480739843403187a084a0a08484938073435198a084a0a940984087a38493403184a7a375a073807375a1a4715471a37153714371873175317031
private theorem box27686_20_gram1510_checked : box27686_20_gram1510.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1509_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1510_run (by decide +kernel)

private def box27686_20_gram1511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1509_right.bind (run row27686Orientation.signs 17 0x81939840849384a09840403184a084a787a3a073807350739143a471a37143717031))).map Grid.toRows)
private def box27686_20_gram1511_run0 : Option (Grid 12) := box27686_20_gram1511_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1511_run0_eq : (box27686_20_gram1509_right.bind (run row27686Orientation.signs 17 0x81939840849384a09840403184a084a787a3a073807350739143a471a37143717031)) = box27686_20_gram1511_run0 := by decide +kernel

private theorem box27686_20_gram1511_run : box27686_20_gram1509_right.bind (run row27686Orientation.signs 17 0x81939840849384a09840403184a084a787a3a073807350739143a471a37143717031) = box27686_20_gram1511_run0 :=
  box27686_20_gram1511_run0_eq

private def box27686_20_gram1511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1511_run0 0 0 1 10 (127490167093844) false).map Grid.toRows)
private def box27686_20_gram1511_left : Option (Grid 12) := box27686_20_gram1511_leftRows.map Grid.ofRows
private theorem box27686_20_gram1511_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1511_run0 0 0 1 10 (127490167093844) false = box27686_20_gram1511_left := by decide +kernel

private def box27686_20_gram1511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1511_run0 0 0 1 10 (127490167093844) true).map Grid.toRows)
private def box27686_20_gram1511_right : Option (Grid 12) := box27686_20_gram1511_rightRows.map Grid.ofRows
private theorem box27686_20_gram1511_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1511_run0 0 0 1 10 (127490167093844) true = box27686_20_gram1511_right := by decide +kernel

private def box27686_20_gram1512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1511_left.bind (run row27686Orientation.signs 18 0x8174817387a1849081939173903198a091749783807387a1a940984084a787a3a471a371))).map Grid.toRows)
private def box27686_20_gram1512_run0 : Option (Grid 12) := box27686_20_gram1512_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1512_run0_eq : (box27686_20_gram1511_left.bind (run row27686Orientation.signs 18 0x8174817387a1849081939173903198a091749783807387a1a940984084a787a3a471a371)) = box27686_20_gram1512_run0 := by decide +kernel

private theorem box27686_20_gram1512_run : box27686_20_gram1511_left.bind (run row27686Orientation.signs 18 0x8174817387a1849081939173903198a091749783807387a1a940984084a787a3a471a371) = box27686_20_gram1512_run0 :=
  box27686_20_gram1512_run0_eq

def box27686_20_gram1512 : Tree 12 := .close 18 0x8174817387a1849081939173903198a091749783807387a1a940984084a787a3a471a371
private theorem box27686_20_gram1512_checked : box27686_20_gram1512.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1511_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1512_run (by decide +kernel)

private def box27686_20_gram1513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1511_right.bind (run row27686Orientation.signs 13 0x637284a05273765363723270984080735371705187a375a1a371))).map Grid.toRows)
private def box27686_20_gram1513_run0 : Option (Grid 12) := box27686_20_gram1513_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1513_run0_eq : (box27686_20_gram1511_right.bind (run row27686Orientation.signs 13 0x637284a05273765363723270984080735371705187a375a1a371)) = box27686_20_gram1513_run0 := by decide +kernel

private theorem box27686_20_gram1513_run : box27686_20_gram1511_right.bind (run row27686Orientation.signs 13 0x637284a05273765363723270984080735371705187a375a1a371) = box27686_20_gram1513_run0 :=
  box27686_20_gram1513_run0_eq

private def box27686_20_gram1513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1513_run0 0 0 3 7 (82927099768930) false).map Grid.toRows)
private def box27686_20_gram1513_left : Option (Grid 12) := box27686_20_gram1513_leftRows.map Grid.ofRows
private theorem box27686_20_gram1513_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1513_run0 0 0 3 7 (82927099768930) false = box27686_20_gram1513_left := by decide +kernel

private def box27686_20_gram1513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1513_run0 0 0 3 7 (82927099768930) true).map Grid.toRows)
private def box27686_20_gram1513_right : Option (Grid 12) := box27686_20_gram1513_rightRows.map Grid.ofRows
private theorem box27686_20_gram1513_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1513_run0 0 0 3 7 (82927099768930) true = box27686_20_gram1513_right := by decide +kernel

private def box27686_20_gram1514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1513_left.bind (run row27686Orientation.signs 32 0x86b996b898b696759843967195718621762184a0974061a591749783827321738073a6537653635287a1a051874150314031327087a384938193527398439143a3715371437170313270))).map Grid.toRows)
private def box27686_20_gram1514_run0 : Option (Grid 12) := box27686_20_gram1514_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1514_run0_eq : (box27686_20_gram1513_left.bind (run row27686Orientation.signs 32 0x86b996b898b696759843967195718621762184a0974061a591749783827321738073a6537653635287a1a051874150314031327087a384938193527398439143a3715371437170313270)) = box27686_20_gram1514_run0 := by decide +kernel

private def box27686_20_gram1514_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1514_run0.bind (run row27686Orientation.signs 5 0x86b996b898b696759843))).map Grid.toRows)
private def box27686_20_gram1514_run32 : Option (Grid 12) := box27686_20_gram1514_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1514_run32_eq : (box27686_20_gram1514_run0.bind (run row27686Orientation.signs 5 0x86b996b898b696759843)) = box27686_20_gram1514_run32 := by decide +kernel

private theorem box27686_20_gram1514_run : box27686_20_gram1513_left.bind (run row27686Orientation.signs 37 0x86b996b898b696759843967195718621762184a0974061a591749783827321738073a6537653635287a1a051874150314031327087a384938193527398439143a3715371437170313270) = box27686_20_gram1514_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x86b996b898b696759843967195718621762184a0974061a591749783827321738073a6537653635287a1a051874150314031327087a384938193527398439143a3715371437170313270 box27686_20_gram1514_run0_eq (box27686_20_gram1514_run32_eq)

def box27686_20_gram1514 : Tree 12 := .close 37 0x86b996b898b696759843967195718621762184a0974061a591749783827321738073a6537653635287a1a051874150314031327087a384938193527398439143a3715371437170313270
private theorem box27686_20_gram1514_checked : box27686_20_gram1514.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1513_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1514_run (by decide +kernel)

private def box27686_20_gram1515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1513_right.bind (run row27686Orientation.signs 32 0x862186b996b89675617598a396a3a98397838673827398439543635287a19571a3518741762187a084a0a9409740213061a5849381935273a0738073a6537653914363525471a37163715371437132717051753170313270))).map Grid.toRows)
private def box27686_20_gram1515_run0 : Option (Grid 12) := box27686_20_gram1515_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1515_run0_eq : (box27686_20_gram1513_right.bind (run row27686Orientation.signs 32 0x862186b996b89675617598a396a3a98397838673827398439543635287a19571a3518741762187a084a0a9409740213061a5849381935273a0738073a6537653914363525471a37163715371437132717051753170313270)) = box27686_20_gram1515_run0 := by decide +kernel

private def box27686_20_gram1515_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1515_run0.bind (run row27686Orientation.signs 12 0x862186b996b89675617598a396a3a9839783867382739843))).map Grid.toRows)
private def box27686_20_gram1515_run32 : Option (Grid 12) := box27686_20_gram1515_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1515_run32_eq : (box27686_20_gram1515_run0.bind (run row27686Orientation.signs 12 0x862186b996b89675617598a396a3a9839783867382739843)) = box27686_20_gram1515_run32 := by decide +kernel

private theorem box27686_20_gram1515_run : box27686_20_gram1513_right.bind (run row27686Orientation.signs 44 0x862186b996b89675617598a396a3a98397838673827398439543635287a19571a3518741762187a084a0a9409740213061a5849381935273a0738073a6537653914363525471a37163715371437132717051753170313270) = box27686_20_gram1515_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x862186b996b89675617598a396a3a98397838673827398439543635287a19571a3518741762187a084a0a9409740213061a5849381935273a0738073a6537653914363525471a37163715371437132717051753170313270 box27686_20_gram1515_run0_eq (box27686_20_gram1515_run32_eq)

def box27686_20_gram1515 : Tree 12 := .close 44 0x862186b996b89675617598a396a3a98397838673827398439543635287a19571a3518741762187a084a0a9409740213061a5849381935273a0738073a6537653914363525471a37163715371437132717051753170313270
private theorem box27686_20_gram1515_checked : box27686_20_gram1515.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1513_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1515_run (by decide +kernel)

def box27686_20_gram1513 : Tree 12 := .split 13 0x637284a05273765363723270984080735371705187a375a1a371 3 7 (82927099768930) box27686_20_gram1514 box27686_20_gram1515
private theorem box27686_20_gram1513_checked : box27686_20_gram1513.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1511_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1513_run box27686_20_gram1513_left_eq box27686_20_gram1513_right_eq box27686_20_gram1514_checked box27686_20_gram1515_checked

def box27686_20_gram1511 : Tree 12 := .split 17 0x81939840849384a09840403184a084a787a3a073807350739143a471a37143717031 1 10 (127490167093844) box27686_20_gram1512 box27686_20_gram1513
private theorem box27686_20_gram1511_checked : box27686_20_gram1511.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1509_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1511_run box27686_20_gram1511_left_eq box27686_20_gram1511_right_eq box27686_20_gram1512_checked box27686_20_gram1513_checked

def box27686_20_gram1509 : Tree 12 := .split 2 0x32717531 1 7 (-81674856769581) box27686_20_gram1510 box27686_20_gram1511
private theorem box27686_20_gram1509_checked : box27686_20_gram1509.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1499_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1509_run box27686_20_gram1509_left_eq box27686_20_gram1509_right_eq box27686_20_gram1510_checked box27686_20_gram1511_checked

def box27686_20_gram1499 : Tree 12 := .split 3 0xa051507375a1 3 7 (76987106416912) box27686_20_gram1500 box27686_20_gram1509
theorem box27686_20_gram1499_checked : box27686_20_gram1499.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1498_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1499_run box27686_20_gram1499_left_eq box27686_20_gram1499_right_eq box27686_20_gram1500_checked box27686_20_gram1509_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
