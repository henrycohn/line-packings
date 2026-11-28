module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box15.Bounds

/-! # Gram checks for row 27688 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27688_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram66_right.bind (run row27688Orientation.signs 3 0xa387a0877031))).map Grid.toRows)
private def box27688_15_gram74_run0 : Option (Grid 12) := box27688_15_gram74_run0Rows.map Grid.ofRows
private theorem box27688_15_gram74_run0_eq : (box27688_15_gram66_right.bind (run row27688Orientation.signs 3 0xa387a0877031)) = box27688_15_gram74_run0 := by decide +kernel

private theorem box27688_15_gram74_run : box27688_15_gram66_right.bind (run row27688Orientation.signs 3 0xa387a0877031) = box27688_15_gram74_run0 :=
  box27688_15_gram74_run0_eq

private def box27688_15_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram74_run0 0 0 1 7 (-77951992372148) false).map Grid.toRows)
private def box27688_15_gram74_left : Option (Grid 12) := box27688_15_gram74_leftRows.map Grid.ofRows
private theorem box27688_15_gram74_left_eq : splitChild? row27688Orientation.signs box27688_15_gram74_run0 0 0 1 7 (-77951992372148) false = box27688_15_gram74_left := by decide +kernel

private def box27688_15_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram74_run0 0 0 1 7 (-77951992372148) true).map Grid.toRows)
private def box27688_15_gram74_right : Option (Grid 12) := box27688_15_gram74_rightRows.map Grid.ofRows
private theorem box27688_15_gram74_right_eq : splitChild? row27688Orientation.signs box27688_15_gram74_run0 0 0 1 7 (-77951992372148) true = box27688_15_gram74_right := by decide +kernel

private def box27688_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram74_left.bind (run row27688Orientation.signs 31 0xb571b193b371b1a5b193b571b371b1a5b193b571b371b1a5b193b571a9409140b3a9b1a575a3b1939043a4714031a940a173a0739143a471637143717031))).map Grid.toRows)
private def box27688_15_gram75_run0 : Option (Grid 12) := box27688_15_gram75_run0Rows.map Grid.ofRows
private theorem box27688_15_gram75_run0_eq : (box27688_15_gram74_left.bind (run row27688Orientation.signs 31 0xb571b193b371b1a5b193b571b371b1a5b193b571b371b1a5b193b571a9409140b3a9b1a575a3b1939043a4714031a940a173a0739143a471637143717031)) = box27688_15_gram75_run0 := by decide +kernel

private theorem box27688_15_gram75_run : box27688_15_gram74_left.bind (run row27688Orientation.signs 31 0xb571b193b371b1a5b193b571b371b1a5b193b571b371b1a5b193b571a9409140b3a9b1a575a3b1939043a4714031a940a173a0739143a471637143717031) = box27688_15_gram75_run0 :=
  box27688_15_gram75_run0_eq

private def box27688_15_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram75_run0 0 0 3 7 (43906137629937) false).map Grid.toRows)
private def box27688_15_gram75_left : Option (Grid 12) := box27688_15_gram75_leftRows.map Grid.ofRows
private theorem box27688_15_gram75_left_eq : splitChild? row27688Orientation.signs box27688_15_gram75_run0 0 0 3 7 (43906137629937) false = box27688_15_gram75_left := by decide +kernel

private def box27688_15_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram75_run0 0 0 3 7 (43906137629937) true).map Grid.toRows)
private def box27688_15_gram75_right : Option (Grid 12) := box27688_15_gram75_rightRows.map Grid.ofRows
private theorem box27688_15_gram75_right_eq : splitChild? row27688Orientation.signs box27688_15_gram75_run0 0 0 3 7 (43906137629937) true = box27688_15_gram75_right := by decide +kernel

private def box27688_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram75_left.bind (run row27688Orientation.signs 32 0x657276527632753276b163b752b6b1a5a175617575a3b193b273b56276327532b571b371537163b9b39752b661a5b26596a375a3b193b2735273a6536352b571b371537132a0a94097409140a620b39752b6b1a575a3b193b2735273a173a0739043b571a471b3715371403132a0327097409140b3a9a387a187a087b1a575a3b193a1738173a07380739143904363726072b37153714371973170313270))).map Grid.toRows)
private def box27688_15_gram76_run0 : Option (Grid 12) := box27688_15_gram76_run0Rows.map Grid.ofRows
private theorem box27688_15_gram76_run0_eq : (box27688_15_gram75_left.bind (run row27688Orientation.signs 32 0x657276527632753276b163b752b6b1a5a175617575a3b193b273b56276327532b571b371537163b9b39752b661a5b26596a375a3b193b2735273a6536352b571b371537132a0a94097409140a620b39752b6b1a575a3b193b2735273a173a0739043b571a471b3715371403132a0327097409140b3a9a387a187a087b1a575a3b193a1738173a07380739143904363726072b37153714371973170313270)) = box27688_15_gram76_run0 := by decide +kernel

private def box27688_15_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram76_run0.bind (run row27688Orientation.signs 32 0x657276527632753276b163b752b6b1a5a175617575a3b193b273b56276327532b571b371537163b9b39752b661a5b26596a375a3b193b2735273a6536352b571b371537132a0a94097409140a620b39752b6b1a575a3b193b2735273a173))).map Grid.toRows)
private def box27688_15_gram76_run32 : Option (Grid 12) := box27688_15_gram76_run32Rows.map Grid.ofRows
private theorem box27688_15_gram76_run32_eq : (box27688_15_gram76_run0.bind (run row27688Orientation.signs 32 0x657276527632753276b163b752b6b1a5a175617575a3b193b273b56276327532b571b371537163b9b39752b661a5b26596a375a3b193b2735273a6536352b571b371537132a0a94097409140a620b39752b6b1a575a3b193b2735273a173)) = box27688_15_gram76_run32 := by decide +kernel

private def box27688_15_gram76_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram76_run32.bind (run row27688Orientation.signs 15 0x657276527632753276b163b752b6b1a5a175617575a3b193b273b5627632))).map Grid.toRows)
private def box27688_15_gram76_run64 : Option (Grid 12) := box27688_15_gram76_run64Rows.map Grid.ofRows
private theorem box27688_15_gram76_run64_eq : (box27688_15_gram76_run32.bind (run row27688Orientation.signs 15 0x657276527632753276b163b752b6b1a5a175617575a3b193b273b5627632)) = box27688_15_gram76_run64 := by decide +kernel

private theorem box27688_15_gram76_run : box27688_15_gram75_left.bind (run row27688Orientation.signs 79 0x657276527632753276b163b752b6b1a5a175617575a3b193b273b56276327532b571b371537163b9b39752b661a5b26596a375a3b193b2735273a6536352b571b371537132a0a94097409140a620b39752b6b1a575a3b193b2735273a173a0739043b571a471b3715371403132a0327097409140b3a9a387a187a087b1a575a3b193a1738173a07380739143904363726072b37153714371973170313270) = box27688_15_gram76_run64 :=
  run_from_eq row27688Orientation.signs 32 47 0x657276527632753276b163b752b6b1a5a175617575a3b193b273b56276327532b571b371537163b9b39752b661a5b26596a375a3b193b2735273a6536352b571b371537132a0a94097409140a620b39752b6b1a575a3b193b2735273a173a0739043b571a471b3715371403132a0327097409140b3a9a387a187a087b1a575a3b193a1738173a07380739143904363726072b37153714371973170313270 box27688_15_gram76_run0_eq (run_from_eq row27688Orientation.signs 32 15 0x657276527632753276b163b752b6b1a5a175617575a3b193b273b56276327532b571b371537163b9b39752b661a5b26596a375a3b193b2735273a6536352b571b371537132a0a94097409140a620b39752b6b1a575a3b193b2735273a173 box27688_15_gram76_run32_eq (box27688_15_gram76_run64_eq))

def box27688_15_gram76 : Tree 12 := .close 79 0x657276527632753276b163b752b6b1a5a175617575a3b193b273b56276327532b571b371537163b9b39752b661a5b26596a375a3b193b2735273a6536352b571b371537132a0a94097409140a620b39752b6b1a575a3b193b2735273a173a0739043b571a471b3715371403132a0327097409140b3a9a387a187a087b1a575a3b193a1738173a07380739143904363726072b37153714371973170313270
private theorem box27688_15_gram76_checked : box27688_15_gram76.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram75_left = true :=
  Tree.checkToFrom_close_eq box27688_15_gram76_run (by decide +kernel)

private def box27688_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram75_right.bind (run row27688Orientation.signs 32 0x21b6b17661a5b193b273b3a2a652a6217621914052b6b265b273a273527321736152b571b371537132a0b3a952b6b1a5b5a375a352a3b193a973b273a273a1732173a073b3715371403132a032709740b3a9a387a087b1a575a3b193807391439043537143717031))).map Grid.toRows)
private def box27688_15_gram77_run0 : Option (Grid 12) := box27688_15_gram77_run0Rows.map Grid.ofRows
private theorem box27688_15_gram77_run0_eq : (box27688_15_gram75_right.bind (run row27688Orientation.signs 32 0x21b6b17661a5b193b273b3a2a652a6217621914052b6b265b273a273527321736152b571b371537132a0b3a952b6b1a5b5a375a352a3b193a973b273a273a1732173a073b3715371403132a032709740b3a9a387a087b1a575a3b193807391439043537143717031)) = box27688_15_gram77_run0 := by decide +kernel

private def box27688_15_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram77_run0.bind (run row27688Orientation.signs 20 0x21b6b17661a5b193b273b3a2a652a6217621914052b6b265b273a273527321736152b571b3715371))).map Grid.toRows)
private def box27688_15_gram77_run32 : Option (Grid 12) := box27688_15_gram77_run32Rows.map Grid.ofRows
private theorem box27688_15_gram77_run32_eq : (box27688_15_gram77_run0.bind (run row27688Orientation.signs 20 0x21b6b17661a5b193b273b3a2a652a6217621914052b6b265b273a273527321736152b571b3715371)) = box27688_15_gram77_run32 := by decide +kernel

private theorem box27688_15_gram77_run : box27688_15_gram75_right.bind (run row27688Orientation.signs 52 0x21b6b17661a5b193b273b3a2a652a6217621914052b6b265b273a273527321736152b571b371537132a0b3a952b6b1a5b5a375a352a3b193a973b273a273a1732173a073b3715371403132a032709740b3a9a387a087b1a575a3b193807391439043537143717031) = box27688_15_gram77_run32 :=
  run_from_eq row27688Orientation.signs 32 20 0x21b6b17661a5b193b273b3a2a652a6217621914052b6b265b273a273527321736152b571b371537132a0b3a952b6b1a5b5a375a352a3b193a973b273a273a1732173a073b3715371403132a032709740b3a9a387a087b1a575a3b193807391439043537143717031 box27688_15_gram77_run0_eq (box27688_15_gram77_run32_eq)

def box27688_15_gram77 : Tree 12 := .close 52 0x21b6b17661a5b193b273b3a2a652a6217621914052b6b265b273a273527321736152b571b371537132a0b3a952b6b1a5b5a375a352a3b193a973b273a273a1732173a073b3715371403132a032709740b3a9a387a087b1a575a3b193807391439043537143717031
private theorem box27688_15_gram77_checked : box27688_15_gram77.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram75_right = true :=
  Tree.checkToFrom_close_eq box27688_15_gram77_run (by decide +kernel)

def box27688_15_gram75 : Tree 12 := .split 31 0xb571b193b371b1a5b193b571b371b1a5b193b571b371b1a5b193b571a9409140b3a9b1a575a3b1939043a4714031a940a173a0739143a471637143717031 3 7 (43906137629937) box27688_15_gram76 box27688_15_gram77
private theorem box27688_15_gram75_checked : box27688_15_gram75.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram74_left = true :=
  Tree.checkToFrom_split_eq box27688_15_gram75_run box27688_15_gram75_left_eq box27688_15_gram75_right_eq box27688_15_gram76_checked box27688_15_gram77_checked

private def box27688_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram74_right.bind (run row27688Orientation.signs 25 0xb1a5b193b571b371b1a575a3b193b571b3715371b3a9b1a5b571a94075a3b1939043a4714031b173a173a073914343717031))).map Grid.toRows)
private def box27688_15_gram78_run0 : Option (Grid 12) := box27688_15_gram78_run0Rows.map Grid.ofRows
private theorem box27688_15_gram78_run0_eq : (box27688_15_gram74_right.bind (run row27688Orientation.signs 25 0xb1a5b193b571b371b1a575a3b193b571b3715371b3a9b1a5b571a94075a3b1939043a4714031b173a173a073914343717031)) = box27688_15_gram78_run0 := by decide +kernel

private theorem box27688_15_gram78_run : box27688_15_gram74_right.bind (run row27688Orientation.signs 25 0xb1a5b193b571b371b1a575a3b193b571b3715371b3a9b1a5b571a94075a3b1939043a4714031b173a173a073914343717031) = box27688_15_gram78_run0 :=
  box27688_15_gram78_run0_eq

private def box27688_15_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram78_run0 0 0 3 7 (43906137629937) false).map Grid.toRows)
private def box27688_15_gram78_left : Option (Grid 12) := box27688_15_gram78_leftRows.map Grid.ofRows
private theorem box27688_15_gram78_left_eq : splitChild? row27688Orientation.signs box27688_15_gram78_run0 0 0 3 7 (43906137629937) false = box27688_15_gram78_left := by decide +kernel

private def box27688_15_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram78_run0 0 0 3 7 (43906137629937) true).map Grid.toRows)
private def box27688_15_gram78_right : Option (Grid 12) := box27688_15_gram78_rightRows.map Grid.ofRows
private theorem box27688_15_gram78_right_eq : splitChild? row27688Orientation.signs box27688_15_gram78_run0 0 0 3 7 (43906137629937) true = box27688_15_gram78_right := by decide +kernel

private def box27688_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram78_left.bind (run row27688Orientation.signs 32 0x52b6b2735273b3a2b562b5715371b3a952b6b26575a3b193b273a27352737532b571b371537132a0a9409140b3a952b6b1a575a390a3b193b2735273a173a073b571a471b3715371403132a03270a9409140b3a9a387a187a087b1a575a3b193a1738173a073807391439043b371537143717031))).map Grid.toRows)
private def box27688_15_gram79_run0 : Option (Grid 12) := box27688_15_gram79_run0Rows.map Grid.ofRows
private theorem box27688_15_gram79_run0_eq : (box27688_15_gram78_left.bind (run row27688Orientation.signs 32 0x52b6b2735273b3a2b562b5715371b3a952b6b26575a3b193b273a27352737532b571b371537132a0a9409140b3a952b6b1a575a390a3b193b2735273a173a073b571a471b3715371403132a03270a9409140b3a9a387a187a087b1a575a3b193a1738173a073807391439043b371537143717031)) = box27688_15_gram79_run0 := by decide +kernel

private def box27688_15_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram79_run0.bind (run row27688Orientation.signs 26 0x52b6b2735273b3a2b562b5715371b3a952b6b26575a3b193b273a27352737532b571b371537132a0a9409140b3a952b6b1a575a3))).map Grid.toRows)
private def box27688_15_gram79_run32 : Option (Grid 12) := box27688_15_gram79_run32Rows.map Grid.ofRows
private theorem box27688_15_gram79_run32_eq : (box27688_15_gram79_run0.bind (run row27688Orientation.signs 26 0x52b6b2735273b3a2b562b5715371b3a952b6b26575a3b193b273a27352737532b571b371537132a0a9409140b3a952b6b1a575a3)) = box27688_15_gram79_run32 := by decide +kernel

private theorem box27688_15_gram79_run : box27688_15_gram78_left.bind (run row27688Orientation.signs 58 0x52b6b2735273b3a2b562b5715371b3a952b6b26575a3b193b273a27352737532b571b371537132a0a9409140b3a952b6b1a575a390a3b193b2735273a173a073b571a471b3715371403132a03270a9409140b3a9a387a187a087b1a575a3b193a1738173a073807391439043b371537143717031) = box27688_15_gram79_run32 :=
  run_from_eq row27688Orientation.signs 32 26 0x52b6b2735273b3a2b562b5715371b3a952b6b26575a3b193b273a27352737532b571b371537132a0a9409140b3a952b6b1a575a390a3b193b2735273a173a073b571a471b3715371403132a03270a9409140b3a9a387a187a087b1a575a3b193a1738173a073807391439043b371537143717031 box27688_15_gram79_run0_eq (box27688_15_gram79_run32_eq)

def box27688_15_gram79 : Tree 12 := .close 58 0x52b6b2735273b3a2b562b5715371b3a952b6b26575a3b193b273a27352737532b571b371537132a0a9409140b3a952b6b1a575a390a3b193b2735273a173a073b571a471b3715371403132a03270a9409140b3a9a387a187a087b1a575a3b193a1738173a073807391439043b371537143717031
private theorem box27688_15_gram79_checked : box27688_15_gram79.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram78_left = true :=
  Tree.checkToFrom_close_eq box27688_15_gram79_run (by decide +kernel)

private def box27688_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram78_right.bind (run row27688Orientation.signs 23 0x7152753252b6b5a375a352a3b273a2732173b371537132a03270b3a9a387a087b1a575a3b193a1738073b3717031))).map Grid.toRows)
private def box27688_15_gram80_run0 : Option (Grid 12) := box27688_15_gram80_run0Rows.map Grid.ofRows
private theorem box27688_15_gram80_run0_eq : (box27688_15_gram78_right.bind (run row27688Orientation.signs 23 0x7152753252b6b5a375a352a3b273a2732173b371537132a03270b3a9a387a087b1a575a3b193a1738073b3717031)) = box27688_15_gram80_run0 := by decide +kernel

private theorem box27688_15_gram80_run : box27688_15_gram78_right.bind (run row27688Orientation.signs 23 0x7152753252b6b5a375a352a3b273a2732173b371537132a03270b3a9a387a087b1a575a3b193a1738073b3717031) = box27688_15_gram80_run0 :=
  box27688_15_gram80_run0_eq

def box27688_15_gram80 : Tree 12 := .close 23 0x7152753252b6b5a375a352a3b273a2732173b371537132a03270b3a9a387a087b1a575a3b193a1738073b3717031
private theorem box27688_15_gram80_checked : box27688_15_gram80.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram78_right = true :=
  Tree.checkToFrom_close_eq box27688_15_gram80_run (by decide +kernel)

def box27688_15_gram78 : Tree 12 := .split 25 0xb1a5b193b571b371b1a575a3b193b571b3715371b3a9b1a5b571a94075a3b1939043a4714031b173a173a073914343717031 3 7 (43906137629937) box27688_15_gram79 box27688_15_gram80
private theorem box27688_15_gram78_checked : box27688_15_gram78.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram74_right = true :=
  Tree.checkToFrom_split_eq box27688_15_gram78_run box27688_15_gram78_left_eq box27688_15_gram78_right_eq box27688_15_gram79_checked box27688_15_gram80_checked

def box27688_15_gram74 : Tree 12 := .split 3 0xa387a0877031 1 7 (-77951992372148) box27688_15_gram75 box27688_15_gram78
theorem box27688_15_gram74_checked : box27688_15_gram74.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram66_right = true :=
  Tree.checkToFrom_split_eq box27688_15_gram74_run box27688_15_gram74_left_eq box27688_15_gram74_right_eq box27688_15_gram75_checked box27688_15_gram78_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
