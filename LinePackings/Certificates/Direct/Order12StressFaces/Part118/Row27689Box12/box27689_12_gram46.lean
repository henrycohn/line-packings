module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box12.Bounds

/-! # Gram checks for row 27689 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27689_12_gram46_run : box27689_12_gram32_right.bind (run row27689Orientation.signs 0 0x0) = box27689_12_gram32_right :=
  run_from_zero row27689Orientation.signs 0 box27689_12_gram32_right

private def box27689_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram32_right 0 0 1 7 (-48724680901513) false).map Grid.toRows)
private def box27689_12_gram46_left : Option (Grid 12) := box27689_12_gram46_leftRows.map Grid.ofRows
private theorem box27689_12_gram46_left_eq : splitChild? row27689Orientation.signs box27689_12_gram32_right 0 0 1 7 (-48724680901513) false = box27689_12_gram46_left := by decide +kernel

private def box27689_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram32_right 0 0 1 7 (-48724680901513) true).map Grid.toRows)
private def box27689_12_gram46_right : Option (Grid 12) := box27689_12_gram46_rightRows.map Grid.ofRows
private theorem box27689_12_gram46_right_eq : splitChild? row27689Orientation.signs box27689_12_gram32_right 0 0 1 7 (-48724680901513) true = box27689_12_gram46_right := by decide +kernel

private def box27689_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram46_left.bind (run row27689Orientation.signs 7 0xa4719541a0879143547143717031))).map Grid.toRows)
private def box27689_12_gram47_run0 : Option (Grid 12) := box27689_12_gram47_run0Rows.map Grid.ofRows
private theorem box27689_12_gram47_run0_eq : (box27689_12_gram46_left.bind (run row27689Orientation.signs 7 0xa4719541a0879143547143717031)) = box27689_12_gram47_run0 := by decide +kernel

private theorem box27689_12_gram47_run : box27689_12_gram46_left.bind (run row27689Orientation.signs 7 0xa4719541a0879143547143717031) = box27689_12_gram47_run0 :=
  box27689_12_gram47_run0_eq

private def box27689_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram47_run0 0 0 3 7 (64015979835056) false).map Grid.toRows)
private def box27689_12_gram47_left : Option (Grid 12) := box27689_12_gram47_leftRows.map Grid.ofRows
private theorem box27689_12_gram47_left_eq : splitChild? row27689Orientation.signs box27689_12_gram47_run0 0 0 3 7 (64015979835056) false = box27689_12_gram47_left := by decide +kernel

private def box27689_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram47_run0 0 0 3 7 (64015979835056) true).map Grid.toRows)
private def box27689_12_gram47_right : Option (Grid 12) := box27689_12_gram47_rightRows.map Grid.ofRows
private theorem box27689_12_gram47_right_eq : splitChild? row27689Orientation.signs box27689_12_gram47_run0 0 0 3 7 (64015979835056) true = box27689_12_gram47_right := by decide +kernel

private def box27689_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram47_left.bind (run row27689Orientation.signs 6 0x43a7b175b573b387a38775a3))).map Grid.toRows)
private def box27689_12_gram48_run0 : Option (Grid 12) := box27689_12_gram48_run0Rows.map Grid.ofRows
private theorem box27689_12_gram48_run0_eq : (box27689_12_gram47_left.bind (run row27689Orientation.signs 6 0x43a7b175b573b387a38775a3)) = box27689_12_gram48_run0 := by decide +kernel

private theorem box27689_12_gram48_run : box27689_12_gram47_left.bind (run row27689Orientation.signs 6 0x43a7b175b573b387a38775a3) = box27689_12_gram48_run0 :=
  box27689_12_gram48_run0_eq

private def box27689_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram48_run0 0 0 1 7 (-59792940610040) false).map Grid.toRows)
private def box27689_12_gram48_left : Option (Grid 12) := box27689_12_gram48_leftRows.map Grid.ofRows
private theorem box27689_12_gram48_left_eq : splitChild? row27689Orientation.signs box27689_12_gram48_run0 0 0 1 7 (-59792940610040) false = box27689_12_gram48_left := by decide +kernel

private def box27689_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram48_run0 0 0 1 7 (-59792940610040) true).map Grid.toRows)
private def box27689_12_gram48_right : Option (Grid 12) := box27689_12_gram48_rightRows.map Grid.ofRows
private theorem box27689_12_gram48_right_eq : splitChild? row27689Orientation.signs box27689_12_gram48_run0 0 0 1 7 (-59792940610040) true = box27689_12_gram48_right := by decide +kernel

private def box27689_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram48_left.bind (run row27689Orientation.signs 6 0x75a363725371327075a37031))).map Grid.toRows)
private def box27689_12_gram49_run0 : Option (Grid 12) := box27689_12_gram49_run0Rows.map Grid.ofRows
private theorem box27689_12_gram49_run0_eq : (box27689_12_gram48_left.bind (run row27689Orientation.signs 6 0x75a363725371327075a37031)) = box27689_12_gram49_run0 := by decide +kernel

private theorem box27689_12_gram49_run : box27689_12_gram48_left.bind (run row27689Orientation.signs 6 0x75a363725371327075a37031) = box27689_12_gram49_run0 :=
  box27689_12_gram49_run0_eq

private def box27689_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram49_run0 0 0 3 7 (58455419446841) false).map Grid.toRows)
private def box27689_12_gram49_left : Option (Grid 12) := box27689_12_gram49_leftRows.map Grid.ofRows
private theorem box27689_12_gram49_left_eq : splitChild? row27689Orientation.signs box27689_12_gram49_run0 0 0 3 7 (58455419446841) false = box27689_12_gram49_left := by decide +kernel

private def box27689_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram49_run0 0 0 3 7 (58455419446841) true).map Grid.toRows)
private def box27689_12_gram49_right : Option (Grid 12) := box27689_12_gram49_rightRows.map Grid.ofRows
private theorem box27689_12_gram49_right_eq : splitChild? row27689Orientation.signs box27689_12_gram49_run0 0 0 3 7 (58455419446841) true = box27689_12_gram49_right := by decide +kernel

private def box27689_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram49_left.bind (run row27689Orientation.signs 32 0x21b6b17661a5b174b273a652a632762132a0b49063b952b6968586b4b39498738573b273a2735273217390436352b57195715371973132a0b4909840974043a752b661a5648575a3b193b0838573b273a2735273a173a073a65391439043635264818671b571a47184715471537197414031327043a7b387a38775a3b1935273a173817380739143537143717031))).map Grid.toRows)
private def box27689_12_gram50_run0 : Option (Grid 12) := box27689_12_gram50_run0Rows.map Grid.ofRows
private theorem box27689_12_gram50_run0_eq : (box27689_12_gram49_left.bind (run row27689Orientation.signs 32 0x21b6b17661a5b174b273a652a632762132a0b49063b952b6968586b4b39498738573b273a2735273217390436352b57195715371973132a0b4909840974043a752b661a5648575a3b193b0838573b273a2735273a173a073a65391439043635264818671b571a47184715471537197414031327043a7b387a38775a3b1935273a173817380739143537143717031)) = box27689_12_gram50_run0 := by decide +kernel

private def box27689_12_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram50_run0.bind (run row27689Orientation.signs 32 0x21b6b17661a5b174b273a652a632762132a0b49063b952b6968586b4b39498738573b273a2735273217390436352b57195715371973132a0b4909840974043a752b661a5648575a3b193b0838573))).map Grid.toRows)
private def box27689_12_gram50_run32 : Option (Grid 12) := box27689_12_gram50_run32Rows.map Grid.ofRows
private theorem box27689_12_gram50_run32_eq : (box27689_12_gram50_run0.bind (run row27689Orientation.signs 32 0x21b6b17661a5b174b273a652a632762132a0b49063b952b6968586b4b39498738573b273a2735273217390436352b57195715371973132a0b4909840974043a752b661a5648575a3b193b0838573)) = box27689_12_gram50_run32 := by decide +kernel

private def box27689_12_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram50_run32.bind (run row27689Orientation.signs 7 0x21b6b17661a5b174b273a652a632))).map Grid.toRows)
private def box27689_12_gram50_run64 : Option (Grid 12) := box27689_12_gram50_run64Rows.map Grid.ofRows
private theorem box27689_12_gram50_run64_eq : (box27689_12_gram50_run32.bind (run row27689Orientation.signs 7 0x21b6b17661a5b174b273a652a632)) = box27689_12_gram50_run64 := by decide +kernel

private theorem box27689_12_gram50_run : box27689_12_gram49_left.bind (run row27689Orientation.signs 71 0x21b6b17661a5b174b273a652a632762132a0b49063b952b6968586b4b39498738573b273a2735273217390436352b57195715371973132a0b4909840974043a752b661a5648575a3b193b0838573b273a2735273a173a073a65391439043635264818671b571a47184715471537197414031327043a7b387a38775a3b1935273a173817380739143537143717031) = box27689_12_gram50_run64 :=
  run_from_eq row27689Orientation.signs 32 39 0x21b6b17661a5b174b273a652a632762132a0b49063b952b6968586b4b39498738573b273a2735273217390436352b57195715371973132a0b4909840974043a752b661a5648575a3b193b0838573b273a2735273a173a073a65391439043635264818671b571a47184715471537197414031327043a7b387a38775a3b1935273a173817380739143537143717031 box27689_12_gram50_run0_eq (run_from_eq row27689Orientation.signs 32 7 0x21b6b17661a5b174b273a652a632762132a0b49063b952b6968586b4b39498738573b273a2735273217390436352b57195715371973132a0b4909840974043a752b661a5648575a3b193b0838573 box27689_12_gram50_run32_eq (box27689_12_gram50_run64_eq))

def box27689_12_gram50 : Tree 12 := .close 71 0x21b6b17661a5b174b273a652a632762132a0b49063b952b6968586b4b39498738573b273a2735273217390436352b57195715371973132a0b4909840974043a752b661a5648575a3b193b0838573b273a2735273a173a073a65391439043635264818671b571a47184715471537197414031327043a7b387a38775a3b1935273a173817380739143537143717031
private theorem box27689_12_gram50_checked : box27689_12_gram50.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram49_left = true :=
  Tree.checkToFrom_close_eq box27689_12_gram50_run (by decide +kernel)

private def box27689_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram49_right.bind (run row27689Orientation.signs 32 0x806363726072763286b176b1b78163b8b186b175617575a3b193b372b562763286b176b1b2815371b261862132a063b952b6b17663756175b193b273a27382735273217391439671b571762132a0974043a7617575a3b193a273217391439043a47153714031762132a043a761a575a3a273a1732173a073a6536352a47197313270a387a18752738173807391435371437170313270))).map Grid.toRows)
private def box27689_12_gram51_run0 : Option (Grid 12) := box27689_12_gram51_run0Rows.map Grid.ofRows
private theorem box27689_12_gram51_run0_eq : (box27689_12_gram49_right.bind (run row27689Orientation.signs 32 0x806363726072763286b176b1b78163b8b186b175617575a3b193b372b562763286b176b1b2815371b261862132a063b952b6b17663756175b193b273a27382735273217391439671b571762132a0974043a7617575a3b193a273217391439043a47153714031762132a043a761a575a3a273a1732173a073a6536352a47197313270a387a18752738173807391435371437170313270)) = box27689_12_gram51_run0 := by decide +kernel

private def box27689_12_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram51_run0.bind (run row27689Orientation.signs 32 0x806363726072763286b176b1b78163b8b186b175617575a3b193b372b562763286b176b1b2815371b261862132a063b952b6b17663756175b193b273a27382735273217391439671b571762132a0974043a7617575a3))).map Grid.toRows)
private def box27689_12_gram51_run32 : Option (Grid 12) := box27689_12_gram51_run32Rows.map Grid.ofRows
private theorem box27689_12_gram51_run32_eq : (box27689_12_gram51_run0.bind (run row27689Orientation.signs 32 0x806363726072763286b176b1b78163b8b186b175617575a3b193b372b562763286b176b1b2815371b261862132a063b952b6b17663756175b193b273a27382735273217391439671b571762132a0974043a7617575a3)) = box27689_12_gram51_run32 := by decide +kernel

private def box27689_12_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram51_run32.bind (run row27689Orientation.signs 11 0x806363726072763286b176b1b78163b8b186b1756175))).map Grid.toRows)
private def box27689_12_gram51_run64 : Option (Grid 12) := box27689_12_gram51_run64Rows.map Grid.ofRows
private theorem box27689_12_gram51_run64_eq : (box27689_12_gram51_run32.bind (run row27689Orientation.signs 11 0x806363726072763286b176b1b78163b8b186b1756175)) = box27689_12_gram51_run64 := by decide +kernel

private theorem box27689_12_gram51_run : box27689_12_gram49_right.bind (run row27689Orientation.signs 75 0x806363726072763286b176b1b78163b8b186b175617575a3b193b372b562763286b176b1b2815371b261862132a063b952b6b17663756175b193b273a27382735273217391439671b571762132a0974043a7617575a3b193a273217391439043a47153714031762132a043a761a575a3a273a1732173a073a6536352a47197313270a387a18752738173807391435371437170313270) = box27689_12_gram51_run64 :=
  run_from_eq row27689Orientation.signs 32 43 0x806363726072763286b176b1b78163b8b186b175617575a3b193b372b562763286b176b1b2815371b261862132a063b952b6b17663756175b193b273a27382735273217391439671b571762132a0974043a7617575a3b193a273217391439043a47153714031762132a043a761a575a3a273a1732173a073a6536352a47197313270a387a18752738173807391435371437170313270 box27689_12_gram51_run0_eq (run_from_eq row27689Orientation.signs 32 11 0x806363726072763286b176b1b78163b8b186b175617575a3b193b372b562763286b176b1b2815371b261862132a063b952b6b17663756175b193b273a27382735273217391439671b571762132a0974043a7617575a3 box27689_12_gram51_run32_eq (box27689_12_gram51_run64_eq))

def box27689_12_gram51 : Tree 12 := .close 75 0x806363726072763286b176b1b78163b8b186b175617575a3b193b372b562763286b176b1b2815371b261862132a063b952b6b17663756175b193b273a27382735273217391439671b571762132a0974043a7617575a3b193a273217391439043a47153714031762132a043a761a575a3a273a1732173a073a6536352a47197313270a387a18752738173807391435371437170313270
private theorem box27689_12_gram51_checked : box27689_12_gram51.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram49_right = true :=
  Tree.checkToFrom_close_eq box27689_12_gram51_run (by decide +kernel)

def box27689_12_gram49 : Tree 12 := .split 6 0x75a363725371327075a37031 3 7 (58455419446841) box27689_12_gram50 box27689_12_gram51
private theorem box27689_12_gram49_checked : box27689_12_gram49.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram48_left = true :=
  Tree.checkToFrom_split_eq box27689_12_gram49_run box27689_12_gram49_left_eq box27689_12_gram49_right_eq box27689_12_gram50_checked box27689_12_gram51_checked

private def box27689_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram48_right.bind (run row27689Orientation.signs 32 0x63b7b176617560b4b394b064b0836072763276b16471b341b49063b964b7b1766175b394b174b083b072763276b19671b261b34132a0b49063b9b1769175617597b4b083a273b17321739753b072763276b19671b261b341b49063b995b6b576b17664856175b072763286b176b19671b26163b9b1766175b573763276b19671537163b9b175617575a3763296715371762132a063b9617575a3967153717621617597b4a2732173762132a0b490617575a3b083a2732173807370515031762132a061a5a2732173a65395436352957154715371974132a09140957475a38573a273527363728671547153714031327075a3b173a1738173a07350739143537143717031))).map Grid.toRows)
private def box27689_12_gram52_run0 : Option (Grid 12) := box27689_12_gram52_run0Rows.map Grid.ofRows
private theorem box27689_12_gram52_run0_eq : (box27689_12_gram48_right.bind (run row27689Orientation.signs 32 0x63b7b176617560b4b394b064b0836072763276b16471b341b49063b964b7b1766175b394b174b083b072763276b19671b261b34132a0b49063b9b1769175617597b4b083a273b17321739753b072763276b19671b261b341b49063b995b6b576b17664856175b072763286b176b19671b26163b9b1766175b573763276b19671537163b9b175617575a3763296715371762132a063b9617575a3967153717621617597b4a2732173762132a0b490617575a3b083a2732173807370515031762132a061a5a2732173a65395436352957154715371974132a09140957475a38573a273527363728671547153714031327075a3b173a1738173a07350739143537143717031)) = box27689_12_gram52_run0 := by decide +kernel

private def box27689_12_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram52_run0.bind (run row27689Orientation.signs 32 0x63b7b176617560b4b394b064b0836072763276b16471b341b49063b964b7b1766175b394b174b083b072763276b19671b261b34132a0b49063b9b1769175617597b4b083a273b17321739753b072763276b19671b261b341b49063b995b6b576b17664856175b072763286b176b19671b26163b9b1766175b573763276b19671537163b9b175617575a3763296715371762132a063b9617575a3967153717621617597b4a2732173762132a0b490617575a3b083a2732173807370515031762132a061a5))).map Grid.toRows)
private def box27689_12_gram52_run32 : Option (Grid 12) := box27689_12_gram52_run32Rows.map Grid.ofRows
private theorem box27689_12_gram52_run32_eq : (box27689_12_gram52_run0.bind (run row27689Orientation.signs 32 0x63b7b176617560b4b394b064b0836072763276b16471b341b49063b964b7b1766175b394b174b083b072763276b19671b261b34132a0b49063b9b1769175617597b4b083a273b17321739753b072763276b19671b261b341b49063b995b6b576b17664856175b072763286b176b19671b26163b9b1766175b573763276b19671537163b9b175617575a3763296715371762132a063b9617575a3967153717621617597b4a2732173762132a0b490617575a3b083a2732173807370515031762132a061a5)) = box27689_12_gram52_run32 := by decide +kernel

private def box27689_12_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram52_run32.bind (run row27689Orientation.signs 32 0x63b7b176617560b4b394b064b0836072763276b16471b341b49063b964b7b1766175b394b174b083b072763276b19671b261b34132a0b49063b9b1769175617597b4b083a273b17321739753b072763276b19671b261b341b49063b995b6b576b17664856175b072763286b176b19671b26163b9b1766175b573763276b19671537163b9))).map Grid.toRows)
private def box27689_12_gram52_run64 : Option (Grid 12) := box27689_12_gram52_run64Rows.map Grid.ofRows
private theorem box27689_12_gram52_run64_eq : (box27689_12_gram52_run32.bind (run row27689Orientation.signs 32 0x63b7b176617560b4b394b064b0836072763276b16471b341b49063b964b7b1766175b394b174b083b072763276b19671b261b34132a0b49063b9b1769175617597b4b083a273b17321739753b072763276b19671b261b341b49063b995b6b576b17664856175b072763286b176b19671b26163b9b1766175b573763276b19671537163b9)) = box27689_12_gram52_run64 := by decide +kernel

private def box27689_12_gram52_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram52_run64.bind (run row27689Orientation.signs 32 0x63b7b176617560b4b394b064b0836072763276b16471b341b49063b964b7b1766175b394b174b083b072763276b19671b261b34132a0b49063b9b1769175617597b4b083))).map Grid.toRows)
private def box27689_12_gram52_run96 : Option (Grid 12) := box27689_12_gram52_run96Rows.map Grid.ofRows
private theorem box27689_12_gram52_run96_eq : (box27689_12_gram52_run64.bind (run row27689Orientation.signs 32 0x63b7b176617560b4b394b064b0836072763276b16471b341b49063b964b7b1766175b394b174b083b072763276b19671b261b34132a0b49063b9b1769175617597b4b083)) = box27689_12_gram52_run96 := by decide +kernel

private def box27689_12_gram52_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram52_run96.bind (run row27689Orientation.signs 2 0x63b7b176))).map Grid.toRows)
private def box27689_12_gram52_run128 : Option (Grid 12) := box27689_12_gram52_run128Rows.map Grid.ofRows
private theorem box27689_12_gram52_run128_eq : (box27689_12_gram52_run96.bind (run row27689Orientation.signs 2 0x63b7b176)) = box27689_12_gram52_run128 := by decide +kernel

private theorem box27689_12_gram52_run : box27689_12_gram48_right.bind (run row27689Orientation.signs 130 0x63b7b176617560b4b394b064b0836072763276b16471b341b49063b964b7b1766175b394b174b083b072763276b19671b261b34132a0b49063b9b1769175617597b4b083a273b17321739753b072763276b19671b261b341b49063b995b6b576b17664856175b072763286b176b19671b26163b9b1766175b573763276b19671537163b9b175617575a3763296715371762132a063b9617575a3967153717621617597b4a2732173762132a0b490617575a3b083a2732173807370515031762132a061a5a2732173a65395436352957154715371974132a09140957475a38573a273527363728671547153714031327075a3b173a1738173a07350739143537143717031) = box27689_12_gram52_run128 :=
  run_from_eq row27689Orientation.signs 32 98 0x63b7b176617560b4b394b064b0836072763276b16471b341b49063b964b7b1766175b394b174b083b072763276b19671b261b34132a0b49063b9b1769175617597b4b083a273b17321739753b072763276b19671b261b341b49063b995b6b576b17664856175b072763286b176b19671b26163b9b1766175b573763276b19671537163b9b175617575a3763296715371762132a063b9617575a3967153717621617597b4a2732173762132a0b490617575a3b083a2732173807370515031762132a061a5a2732173a65395436352957154715371974132a09140957475a38573a273527363728671547153714031327075a3b173a1738173a07350739143537143717031 box27689_12_gram52_run0_eq (run_from_eq row27689Orientation.signs 32 66 0x63b7b176617560b4b394b064b0836072763276b16471b341b49063b964b7b1766175b394b174b083b072763276b19671b261b34132a0b49063b9b1769175617597b4b083a273b17321739753b072763276b19671b261b341b49063b995b6b576b17664856175b072763286b176b19671b26163b9b1766175b573763276b19671537163b9b175617575a3763296715371762132a063b9617575a3967153717621617597b4a2732173762132a0b490617575a3b083a2732173807370515031762132a061a5 box27689_12_gram52_run32_eq (run_from_eq row27689Orientation.signs 32 34 0x63b7b176617560b4b394b064b0836072763276b16471b341b49063b964b7b1766175b394b174b083b072763276b19671b261b34132a0b49063b9b1769175617597b4b083a273b17321739753b072763276b19671b261b341b49063b995b6b576b17664856175b072763286b176b19671b26163b9b1766175b573763276b19671537163b9 box27689_12_gram52_run64_eq (run_from_eq row27689Orientation.signs 32 2 0x63b7b176617560b4b394b064b0836072763276b16471b341b49063b964b7b1766175b394b174b083b072763276b19671b261b34132a0b49063b9b1769175617597b4b083 box27689_12_gram52_run96_eq (box27689_12_gram52_run128_eq))))

private def box27689_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram52_run128 0 0 3 7 (58455419446841) false).map Grid.toRows)
private def box27689_12_gram52_left : Option (Grid 12) := box27689_12_gram52_leftRows.map Grid.ofRows
private theorem box27689_12_gram52_left_eq : splitChild? row27689Orientation.signs box27689_12_gram52_run128 0 0 3 7 (58455419446841) false = box27689_12_gram52_left := by decide +kernel

private def box27689_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram52_run128 0 0 3 7 (58455419446841) true).map Grid.toRows)
private def box27689_12_gram52_right : Option (Grid 12) := box27689_12_gram52_rightRows.map Grid.ofRows
private theorem box27689_12_gram52_right_eq : splitChild? row27689Orientation.signs box27689_12_gram52_run128 0 0 3 7 (58455419446841) true = box27689_12_gram52_right := by decide +kernel

private def box27689_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram52_left.bind (run row27689Orientation.signs 11 0x7063637260727062763276b1b78170313270b1606310))).map Grid.toRows)
private def box27689_12_gram53_run0 : Option (Grid 12) := box27689_12_gram53_run0Rows.map Grid.ofRows
private theorem box27689_12_gram53_run0_eq : (box27689_12_gram52_left.bind (run row27689Orientation.signs 11 0x7063637260727062763276b1b78170313270b1606310)) = box27689_12_gram53_run0 := by decide +kernel

private theorem box27689_12_gram53_run : box27689_12_gram52_left.bind (run row27689Orientation.signs 11 0x7063637260727062763276b1b78170313270b1606310) = box27689_12_gram53_run0 :=
  box27689_12_gram53_run0_eq

def box27689_12_gram53 : Tree 12 := .close 11 0x7063637260727062763276b1b78170313270b1606310
private theorem box27689_12_gram53_checked : box27689_12_gram53.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram52_left = true :=
  Tree.checkToFrom_close_eq box27689_12_gram53_run (by decide +kernel)

private def box27689_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram52_right.bind (run row27689Orientation.signs 8 0x706363726072706276b1b7817031b160))).map Grid.toRows)
private def box27689_12_gram54_run0 : Option (Grid 12) := box27689_12_gram54_run0Rows.map Grid.ofRows
private theorem box27689_12_gram54_run0_eq : (box27689_12_gram52_right.bind (run row27689Orientation.signs 8 0x706363726072706276b1b7817031b160)) = box27689_12_gram54_run0 := by decide +kernel

private theorem box27689_12_gram54_run : box27689_12_gram52_right.bind (run row27689Orientation.signs 8 0x706363726072706276b1b7817031b160) = box27689_12_gram54_run0 :=
  box27689_12_gram54_run0_eq

def box27689_12_gram54 : Tree 12 := .close 8 0x706363726072706276b1b7817031b160
private theorem box27689_12_gram54_checked : box27689_12_gram54.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram52_right = true :=
  Tree.checkToFrom_close_eq box27689_12_gram54_run (by decide +kernel)

def box27689_12_gram52 : Tree 12 := .split 130 0x63b7b176617560b4b394b064b0836072763276b16471b341b49063b964b7b1766175b394b174b083b072763276b19671b261b34132a0b49063b9b1769175617597b4b083a273b17321739753b072763276b19671b261b341b49063b995b6b576b17664856175b072763286b176b19671b26163b9b1766175b573763276b19671537163b9b175617575a3763296715371762132a063b9617575a3967153717621617597b4a2732173762132a0b490617575a3b083a2732173807370515031762132a061a5a2732173a65395436352957154715371974132a09140957475a38573a273527363728671547153714031327075a3b173a1738173a07350739143537143717031 3 7 (58455419446841) box27689_12_gram53 box27689_12_gram54
private theorem box27689_12_gram52_checked : box27689_12_gram52.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram48_right = true :=
  Tree.checkToFrom_split_eq box27689_12_gram52_run box27689_12_gram52_left_eq box27689_12_gram52_right_eq box27689_12_gram53_checked box27689_12_gram54_checked

def box27689_12_gram48 : Tree 12 := .split 6 0x43a7b175b573b387a38775a3 1 7 (-59792940610040) box27689_12_gram49 box27689_12_gram52
private theorem box27689_12_gram48_checked : box27689_12_gram48.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram47_left = true :=
  Tree.checkToFrom_split_eq box27689_12_gram48_run box27689_12_gram48_left_eq box27689_12_gram48_right_eq box27689_12_gram49_checked box27689_12_gram52_checked

private def box27689_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram47_right.bind (run row27689Orientation.signs 8 0x507375a36372327043a7b387a3877031))).map Grid.toRows)
private def box27689_12_gram55_run0 : Option (Grid 12) := box27689_12_gram55_run0Rows.map Grid.ofRows
private theorem box27689_12_gram55_run0_eq : (box27689_12_gram47_right.bind (run row27689Orientation.signs 8 0x507375a36372327043a7b387a3877031)) = box27689_12_gram55_run0 := by decide +kernel

private theorem box27689_12_gram55_run : box27689_12_gram47_right.bind (run row27689Orientation.signs 8 0x507375a36372327043a7b387a3877031) = box27689_12_gram55_run0 :=
  box27689_12_gram55_run0_eq

private def box27689_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram55_run0 0 0 1 7 (-59792940610040) false).map Grid.toRows)
private def box27689_12_gram55_left : Option (Grid 12) := box27689_12_gram55_leftRows.map Grid.ofRows
private theorem box27689_12_gram55_left_eq : splitChild? row27689Orientation.signs box27689_12_gram55_run0 0 0 1 7 (-59792940610040) false = box27689_12_gram55_left := by decide +kernel

private def box27689_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram55_run0 0 0 1 7 (-59792940610040) true).map Grid.toRows)
private def box27689_12_gram55_right : Option (Grid 12) := box27689_12_gram55_rightRows.map Grid.ofRows
private theorem box27689_12_gram55_right_eq : splitChild? row27689Orientation.signs box27689_12_gram55_run0 0 0 1 7 (-59792940610040) true = box27689_12_gram55_right := by decide +kernel

private def box27689_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram55_left.bind (run row27689Orientation.signs 4 0x637575a353717031))).map Grid.toRows)
private def box27689_12_gram56_run0 : Option (Grid 12) := box27689_12_gram56_run0Rows.map Grid.ofRows
private theorem box27689_12_gram56_run0_eq : (box27689_12_gram55_left.bind (run row27689Orientation.signs 4 0x637575a353717031)) = box27689_12_gram56_run0 := by decide +kernel

private theorem box27689_12_gram56_run : box27689_12_gram55_left.bind (run row27689Orientation.signs 4 0x637575a353717031) = box27689_12_gram56_run0 :=
  box27689_12_gram56_run0_eq

private def box27689_12_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram56_run0 0 0 3 7 (69576540223271) false).map Grid.toRows)
private def box27689_12_gram56_left : Option (Grid 12) := box27689_12_gram56_leftRows.map Grid.ofRows
private theorem box27689_12_gram56_left_eq : splitChild? row27689Orientation.signs box27689_12_gram56_run0 0 0 3 7 (69576540223271) false = box27689_12_gram56_left := by decide +kernel

private def box27689_12_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram56_run0 0 0 3 7 (69576540223271) true).map Grid.toRows)
private def box27689_12_gram56_right : Option (Grid 12) := box27689_12_gram56_rightRows.map Grid.ofRows
private theorem box27689_12_gram56_right_eq : splitChild? row27689Orientation.signs box27689_12_gram56_run0 0 0 3 7 (69576540223271) true = box27689_12_gram56_right := by decide +kernel

private def box27689_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram56_left.bind (run row27689Orientation.signs 32 0x81b6b1766175b17476328621b49063b863756175b07286b1b26186217621b176617582737621617575a3b193b083617321739043635240313270b387a38752738173807391435371437170313270))).map Grid.toRows)
private def box27689_12_gram57_run0 : Option (Grid 12) := box27689_12_gram57_run0Rows.map Grid.ofRows
private theorem box27689_12_gram57_run0_eq : (box27689_12_gram56_left.bind (run row27689Orientation.signs 32 0x81b6b1766175b17476328621b49063b863756175b07286b1b26186217621b176617582737621617575a3b193b083617321739043635240313270b387a38752738173807391435371437170313270)) = box27689_12_gram57_run0 := by decide +kernel

private def box27689_12_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram57_run0.bind (run row27689Orientation.signs 7 0x81b6b1766175b17476328621b490))).map Grid.toRows)
private def box27689_12_gram57_run32 : Option (Grid 12) := box27689_12_gram57_run32Rows.map Grid.ofRows
private theorem box27689_12_gram57_run32_eq : (box27689_12_gram57_run0.bind (run row27689Orientation.signs 7 0x81b6b1766175b17476328621b490)) = box27689_12_gram57_run32 := by decide +kernel

private theorem box27689_12_gram57_run : box27689_12_gram56_left.bind (run row27689Orientation.signs 39 0x81b6b1766175b17476328621b49063b863756175b07286b1b26186217621b176617582737621617575a3b193b083617321739043635240313270b387a38752738173807391435371437170313270) = box27689_12_gram57_run32 :=
  run_from_eq row27689Orientation.signs 32 7 0x81b6b1766175b17476328621b49063b863756175b07286b1b26186217621b176617582737621617575a3b193b083617321739043635240313270b387a38752738173807391435371437170313270 box27689_12_gram57_run0_eq (box27689_12_gram57_run32_eq)

def box27689_12_gram57 : Tree 12 := .close 39 0x81b6b1766175b17476328621b49063b863756175b07286b1b26186217621b176617582737621617575a3b193b083617321739043635240313270b387a38752738173807391435371437170313270
private theorem box27689_12_gram57_checked : box27689_12_gram57.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram56_left = true :=
  Tree.checkToFrom_close_eq box27689_12_gram57_run (by decide +kernel)

private def box27689_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram56_right.bind (run row27689Orientation.signs 32 0x43b9b475b375b562b281b26152b6b176617575a35273b571547153717621b2a8617575a3b193ba7382736173217363523270a3875273817391435371437170313270))).map Grid.toRows)
private def box27689_12_gram58_run0 : Option (Grid 12) := box27689_12_gram58_run0Rows.map Grid.ofRows
private theorem box27689_12_gram58_run0_eq : (box27689_12_gram56_right.bind (run row27689Orientation.signs 32 0x43b9b475b375b562b281b26152b6b176617575a35273b571547153717621b2a8617575a3b193ba7382736173217363523270a3875273817391435371437170313270)) = box27689_12_gram58_run0 := by decide +kernel

private def box27689_12_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram58_run0.bind (run row27689Orientation.signs 1 0x43b9))).map Grid.toRows)
private def box27689_12_gram58_run32 : Option (Grid 12) := box27689_12_gram58_run32Rows.map Grid.ofRows
private theorem box27689_12_gram58_run32_eq : (box27689_12_gram58_run0.bind (run row27689Orientation.signs 1 0x43b9)) = box27689_12_gram58_run32 := by decide +kernel

private theorem box27689_12_gram58_run : box27689_12_gram56_right.bind (run row27689Orientation.signs 33 0x43b9b475b375b562b281b26152b6b176617575a35273b571547153717621b2a8617575a3b193ba7382736173217363523270a3875273817391435371437170313270) = box27689_12_gram58_run32 :=
  run_from_eq row27689Orientation.signs 32 1 0x43b9b475b375b562b281b26152b6b176617575a35273b571547153717621b2a8617575a3b193ba7382736173217363523270a3875273817391435371437170313270 box27689_12_gram58_run0_eq (box27689_12_gram58_run32_eq)

def box27689_12_gram58 : Tree 12 := .close 33 0x43b9b475b375b562b281b26152b6b176617575a35273b571547153717621b2a8617575a3b193ba7382736173217363523270a3875273817391435371437170313270
private theorem box27689_12_gram58_checked : box27689_12_gram58.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram56_right = true :=
  Tree.checkToFrom_close_eq box27689_12_gram58_run (by decide +kernel)

def box27689_12_gram56 : Tree 12 := .split 4 0x637575a353717031 3 7 (69576540223271) box27689_12_gram57 box27689_12_gram58
private theorem box27689_12_gram56_checked : box27689_12_gram56.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram55_left = true :=
  Tree.checkToFrom_split_eq box27689_12_gram56_run box27689_12_gram56_left_eq box27689_12_gram56_right_eq box27689_12_gram57_checked box27689_12_gram58_checked

private def box27689_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram55_right.bind (run row27689Orientation.signs 32 0x617576216175762161752173762132a06175a27332a061a597b475a3a273a653635270515031b49052732173a073a4715371403132706375b08475a3b083a17380739143537143717031))).map Grid.toRows)
private def box27689_12_gram59_run0 : Option (Grid 12) := box27689_12_gram59_run0Rows.map Grid.ofRows
private theorem box27689_12_gram59_run0_eq : (box27689_12_gram55_right.bind (run row27689Orientation.signs 32 0x617576216175762161752173762132a06175a27332a061a597b475a3a273a653635270515031b49052732173a073a4715371403132706375b08475a3b083a17380739143537143717031)) = box27689_12_gram59_run0 := by decide +kernel

private def box27689_12_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram59_run0.bind (run row27689Orientation.signs 5 0x61757621617576216175))).map Grid.toRows)
private def box27689_12_gram59_run32 : Option (Grid 12) := box27689_12_gram59_run32Rows.map Grid.ofRows
private theorem box27689_12_gram59_run32_eq : (box27689_12_gram59_run0.bind (run row27689Orientation.signs 5 0x61757621617576216175)) = box27689_12_gram59_run32 := by decide +kernel

private theorem box27689_12_gram59_run : box27689_12_gram55_right.bind (run row27689Orientation.signs 37 0x617576216175762161752173762132a06175a27332a061a597b475a3a273a653635270515031b49052732173a073a4715371403132706375b08475a3b083a17380739143537143717031) = box27689_12_gram59_run32 :=
  run_from_eq row27689Orientation.signs 32 5 0x617576216175762161752173762132a06175a27332a061a597b475a3a273a653635270515031b49052732173a073a4715371403132706375b08475a3b083a17380739143537143717031 box27689_12_gram59_run0_eq (box27689_12_gram59_run32_eq)

private def box27689_12_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram59_run32 0 0 3 7 (69576540223271) false).map Grid.toRows)
private def box27689_12_gram59_left : Option (Grid 12) := box27689_12_gram59_leftRows.map Grid.ofRows
private theorem box27689_12_gram59_left_eq : splitChild? row27689Orientation.signs box27689_12_gram59_run32 0 0 3 7 (69576540223271) false = box27689_12_gram59_left := by decide +kernel

private def box27689_12_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram59_run32 0 0 3 7 (69576540223271) true).map Grid.toRows)
private def box27689_12_gram59_right : Option (Grid 12) := box27689_12_gram59_rightRows.map Grid.ofRows
private theorem box27689_12_gram59_right_eq : splitChild? row27689Orientation.signs box27689_12_gram59_run32 0 0 3 7 (69576540223271) true = box27689_12_gram59_right := by decide +kernel

private def box27689_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram59_left.bind (run row27689Orientation.signs 32 0xb265b573b2735273b753b372b562b781b281b26132a052b6b176617575a3b193b573b273a273827352732173763263715371762132a063b9b387a387a27381732173a0739143967143719731703176213270))).map Grid.toRows)
private def box27689_12_gram60_run0 : Option (Grid 12) := box27689_12_gram60_run0Rows.map Grid.ofRows
private theorem box27689_12_gram60_run0_eq : (box27689_12_gram59_left.bind (run row27689Orientation.signs 32 0xb265b573b2735273b753b372b562b781b281b26132a052b6b176617575a3b193b573b273a273827352732173763263715371762132a063b9b387a387a27381732173a0739143967143719731703176213270)) = box27689_12_gram60_run0 := by decide +kernel

private def box27689_12_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram60_run0.bind (run row27689Orientation.signs 9 0xb265b573b2735273b753b372b562b781b281))).map Grid.toRows)
private def box27689_12_gram60_run32 : Option (Grid 12) := box27689_12_gram60_run32Rows.map Grid.ofRows
private theorem box27689_12_gram60_run32_eq : (box27689_12_gram60_run0.bind (run row27689Orientation.signs 9 0xb265b573b2735273b753b372b562b781b281)) = box27689_12_gram60_run32 := by decide +kernel

private theorem box27689_12_gram60_run : box27689_12_gram59_left.bind (run row27689Orientation.signs 41 0xb265b573b2735273b753b372b562b781b281b26132a052b6b176617575a3b193b573b273a273827352732173763263715371762132a063b9b387a387a27381732173a0739143967143719731703176213270) = box27689_12_gram60_run32 :=
  run_from_eq row27689Orientation.signs 32 9 0xb265b573b2735273b753b372b562b781b281b26132a052b6b176617575a3b193b573b273a273827352732173763263715371762132a063b9b387a387a27381732173a0739143967143719731703176213270 box27689_12_gram60_run0_eq (box27689_12_gram60_run32_eq)

def box27689_12_gram60 : Tree 12 := .close 41 0xb265b573b2735273b753b372b562b781b281b26132a052b6b176617575a3b193b573b273a273827352732173763263715371762132a063b9b387a387a27381732173a0739143967143719731703176213270
private theorem box27689_12_gram60_checked : box27689_12_gram60.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram59_left = true :=
  Tree.checkToFrom_close_eq box27689_12_gram60_run (by decide +kernel)

private def box27689_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram59_right.bind (run row27689Orientation.signs 32 0x70b6b07676b5b785b76585b475a3b0836083b5738573b37263726072b562763286b176b1b781b281547163715371b26182618621762132a0b49063b852b6b1766175b08475a352a390a3b193b573a27382732173a073b56286b184715371b26140318621762132a0a940b2a8b387a387b175617575a3b193b083ba73b573a2738273527381732173a0738073914353714371703176213270))).map Grid.toRows)
private def box27689_12_gram61_run0 : Option (Grid 12) := box27689_12_gram61_run0Rows.map Grid.ofRows
private theorem box27689_12_gram61_run0_eq : (box27689_12_gram59_right.bind (run row27689Orientation.signs 32 0x70b6b07676b5b785b76585b475a3b0836083b5738573b37263726072b562763286b176b1b781b281547163715371b26182618621762132a0b49063b852b6b1766175b08475a352a390a3b193b573a27382732173a073b56286b184715371b26140318621762132a0a940b2a8b387a387b175617575a3b193b083ba73b573a2738273527381732173a0738073914353714371703176213270)) = box27689_12_gram61_run0 := by decide +kernel

private def box27689_12_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram61_run0.bind (run row27689Orientation.signs 32 0x70b6b07676b5b785b76585b475a3b0836083b5738573b37263726072b562763286b176b1b781b281547163715371b26182618621762132a0b49063b852b6b1766175b08475a352a390a3b193b573a27382732173a073b562))).map Grid.toRows)
private def box27689_12_gram61_run32 : Option (Grid 12) := box27689_12_gram61_run32Rows.map Grid.ofRows
private theorem box27689_12_gram61_run32_eq : (box27689_12_gram61_run0.bind (run row27689Orientation.signs 32 0x70b6b07676b5b785b76585b475a3b0836083b5738573b37263726072b562763286b176b1b781b281547163715371b26182618621762132a0b49063b852b6b1766175b08475a352a390a3b193b573a27382732173a073b562)) = box27689_12_gram61_run32 := by decide +kernel

private def box27689_12_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram61_run32.bind (run row27689Orientation.signs 12 0x70b6b07676b5b785b76585b475a3b0836083b5738573b372))).map Grid.toRows)
private def box27689_12_gram61_run64 : Option (Grid 12) := box27689_12_gram61_run64Rows.map Grid.ofRows
private theorem box27689_12_gram61_run64_eq : (box27689_12_gram61_run32.bind (run row27689Orientation.signs 12 0x70b6b07676b5b785b76585b475a3b0836083b5738573b372)) = box27689_12_gram61_run64 := by decide +kernel

private theorem box27689_12_gram61_run : box27689_12_gram59_right.bind (run row27689Orientation.signs 76 0x70b6b07676b5b785b76585b475a3b0836083b5738573b37263726072b562763286b176b1b781b281547163715371b26182618621762132a0b49063b852b6b1766175b08475a352a390a3b193b573a27382732173a073b56286b184715371b26140318621762132a0a940b2a8b387a387b175617575a3b193b083ba73b573a2738273527381732173a0738073914353714371703176213270) = box27689_12_gram61_run64 :=
  run_from_eq row27689Orientation.signs 32 44 0x70b6b07676b5b785b76585b475a3b0836083b5738573b37263726072b562763286b176b1b781b281547163715371b26182618621762132a0b49063b852b6b1766175b08475a352a390a3b193b573a27382732173a073b56286b184715371b26140318621762132a0a940b2a8b387a387b175617575a3b193b083ba73b573a2738273527381732173a0738073914353714371703176213270 box27689_12_gram61_run0_eq (run_from_eq row27689Orientation.signs 32 12 0x70b6b07676b5b785b76585b475a3b0836083b5738573b37263726072b562763286b176b1b781b281547163715371b26182618621762132a0b49063b852b6b1766175b08475a352a390a3b193b573a27382732173a073b562 box27689_12_gram61_run32_eq (box27689_12_gram61_run64_eq))

def box27689_12_gram61 : Tree 12 := .close 76 0x70b6b07676b5b785b76585b475a3b0836083b5738573b37263726072b562763286b176b1b781b281547163715371b26182618621762132a0b49063b852b6b1766175b08475a352a390a3b193b573a27382732173a073b56286b184715371b26140318621762132a0a940b2a8b387a387b175617575a3b193b083ba73b573a2738273527381732173a0738073914353714371703176213270
private theorem box27689_12_gram61_checked : box27689_12_gram61.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram59_right = true :=
  Tree.checkToFrom_close_eq box27689_12_gram61_run (by decide +kernel)

def box27689_12_gram59 : Tree 12 := .split 37 0x617576216175762161752173762132a06175a27332a061a597b475a3a273a653635270515031b49052732173a073a4715371403132706375b08475a3b083a17380739143537143717031 3 7 (69576540223271) box27689_12_gram60 box27689_12_gram61
private theorem box27689_12_gram59_checked : box27689_12_gram59.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram55_right = true :=
  Tree.checkToFrom_split_eq box27689_12_gram59_run box27689_12_gram59_left_eq box27689_12_gram59_right_eq box27689_12_gram60_checked box27689_12_gram61_checked

def box27689_12_gram55 : Tree 12 := .split 8 0x507375a36372327043a7b387a3877031 1 7 (-59792940610040) box27689_12_gram56 box27689_12_gram59
private theorem box27689_12_gram55_checked : box27689_12_gram55.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram47_right = true :=
  Tree.checkToFrom_split_eq box27689_12_gram55_run box27689_12_gram55_left_eq box27689_12_gram55_right_eq box27689_12_gram56_checked box27689_12_gram59_checked

def box27689_12_gram47 : Tree 12 := .split 7 0xa4719541a0879143547143717031 3 7 (64015979835056) box27689_12_gram48 box27689_12_gram55
private theorem box27689_12_gram47_checked : box27689_12_gram47.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram46_left = true :=
  Tree.checkToFrom_split_eq box27689_12_gram47_run box27689_12_gram47_left_eq box27689_12_gram47_right_eq box27689_12_gram48_checked box27689_12_gram55_checked

private def box27689_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram46_right.bind (run row27689Orientation.signs 2 0xa0877031))).map Grid.toRows)
private def box27689_12_gram62_run0 : Option (Grid 12) := box27689_12_gram62_run0Rows.map Grid.ofRows
private theorem box27689_12_gram62_run0_eq : (box27689_12_gram46_right.bind (run row27689Orientation.signs 2 0xa0877031)) = box27689_12_gram62_run0 := by decide +kernel

private theorem box27689_12_gram62_run : box27689_12_gram46_right.bind (run row27689Orientation.signs 2 0xa0877031) = box27689_12_gram62_run0 :=
  box27689_12_gram62_run0_eq

private def box27689_12_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram62_run0 0 0 3 7 (64015979835056) false).map Grid.toRows)
private def box27689_12_gram62_left : Option (Grid 12) := box27689_12_gram62_leftRows.map Grid.ofRows
private theorem box27689_12_gram62_left_eq : splitChild? row27689Orientation.signs box27689_12_gram62_run0 0 0 3 7 (64015979835056) false = box27689_12_gram62_left := by decide +kernel

private def box27689_12_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram62_run0 0 0 3 7 (64015979835056) true).map Grid.toRows)
private def box27689_12_gram62_right : Option (Grid 12) := box27689_12_gram62_rightRows.map Grid.ofRows
private theorem box27689_12_gram62_right_eq : splitChild? row27689Orientation.signs box27689_12_gram62_run0 0 0 3 7 (64015979835056) true = box27689_12_gram62_right := by decide +kernel

private def box27689_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram62_left.bind (run row27689Orientation.signs 15 0x75a3a273537132a075a3a27332a0a273a0733210b387a387217370313270))).map Grid.toRows)
private def box27689_12_gram63_run0 : Option (Grid 12) := box27689_12_gram63_run0Rows.map Grid.ofRows
private theorem box27689_12_gram63_run0_eq : (box27689_12_gram62_left.bind (run row27689Orientation.signs 15 0x75a3a273537132a075a3a27332a0a273a0733210b387a387217370313270)) = box27689_12_gram63_run0 := by decide +kernel

private theorem box27689_12_gram63_run : box27689_12_gram62_left.bind (run row27689Orientation.signs 15 0x75a3a273537132a075a3a27332a0a273a0733210b387a387217370313270) = box27689_12_gram63_run0 :=
  box27689_12_gram63_run0_eq

private def box27689_12_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram63_run0 0 0 1 7 (-37656421192986) false).map Grid.toRows)
private def box27689_12_gram63_left : Option (Grid 12) := box27689_12_gram63_leftRows.map Grid.ofRows
private theorem box27689_12_gram63_left_eq : splitChild? row27689Orientation.signs box27689_12_gram63_run0 0 0 1 7 (-37656421192986) false = box27689_12_gram63_left := by decide +kernel

private def box27689_12_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram63_run0 0 0 1 7 (-37656421192986) true).map Grid.toRows)
private def box27689_12_gram63_right : Option (Grid 12) := box27689_12_gram63_rightRows.map Grid.ofRows
private theorem box27689_12_gram63_right_eq : splitChild? row27689Orientation.signs box27689_12_gram63_run0 0 0 1 7 (-37656421192986) true = box27689_12_gram63_right := by decide +kernel

private def box27689_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram63_left.bind (run row27689Orientation.signs 22 0x21a7a175217575a3a1732173a25353a2a352753232a052b6b573b273a2735273537132a075a3a07353717031))).map Grid.toRows)
private def box27689_12_gram64_run0 : Option (Grid 12) := box27689_12_gram64_run0Rows.map Grid.ofRows
private theorem box27689_12_gram64_run0_eq : (box27689_12_gram63_left.bind (run row27689Orientation.signs 22 0x21a7a175217575a3a1732173a25353a2a352753232a052b6b573b273a2735273537132a075a3a07353717031)) = box27689_12_gram64_run0 := by decide +kernel

private theorem box27689_12_gram64_run : box27689_12_gram63_left.bind (run row27689Orientation.signs 22 0x21a7a175217575a3a1732173a25353a2a352753232a052b6b573b273a2735273537132a075a3a07353717031) = box27689_12_gram64_run0 :=
  box27689_12_gram64_run0_eq

def box27689_12_gram64 : Tree 12 := .close 22 0x21a7a175217575a3a1732173a25353a2a352753232a052b6b573b273a2735273537132a075a3a07353717031
private theorem box27689_12_gram64_checked : box27689_12_gram64.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram63_left = true :=
  Tree.checkToFrom_close_eq box27689_12_gram64_run (by decide +kernel)

private def box27689_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram63_right.bind (run row27689Orientation.signs 8 0x52b6b573b273527332a0a07353717031))).map Grid.toRows)
private def box27689_12_gram65_run0 : Option (Grid 12) := box27689_12_gram65_run0Rows.map Grid.ofRows
private theorem box27689_12_gram65_run0_eq : (box27689_12_gram63_right.bind (run row27689Orientation.signs 8 0x52b6b573b273527332a0a07353717031)) = box27689_12_gram65_run0 := by decide +kernel

private theorem box27689_12_gram65_run : box27689_12_gram63_right.bind (run row27689Orientation.signs 8 0x52b6b573b273527332a0a07353717031) = box27689_12_gram65_run0 :=
  box27689_12_gram65_run0_eq

def box27689_12_gram65 : Tree 12 := .close 8 0x52b6b573b273527332a0a07353717031
private theorem box27689_12_gram65_checked : box27689_12_gram65.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram63_right = true :=
  Tree.checkToFrom_close_eq box27689_12_gram65_run (by decide +kernel)

def box27689_12_gram63 : Tree 12 := .split 15 0x75a3a273537132a075a3a27332a0a273a0733210b387a387217370313270 1 7 (-37656421192986) box27689_12_gram64 box27689_12_gram65
private theorem box27689_12_gram63_checked : box27689_12_gram63.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram62_left = true :=
  Tree.checkToFrom_split_eq box27689_12_gram63_run box27689_12_gram63_left_eq box27689_12_gram63_right_eq box27689_12_gram64_checked box27689_12_gram65_checked

private def box27689_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram62_right.bind (run row27689Orientation.signs 24 0xb2a875a3827376b2615232a0b2a8a273827352732173537132a075a3ba73a273a07332a0b387a387a273a07370313270))).map Grid.toRows)
private def box27689_12_gram66_run0 : Option (Grid 12) := box27689_12_gram66_run0Rows.map Grid.ofRows
private theorem box27689_12_gram66_run0_eq : (box27689_12_gram62_right.bind (run row27689Orientation.signs 24 0xb2a875a3827376b2615232a0b2a8a273827352732173537132a075a3ba73a273a07332a0b387a387a273a07370313270)) = box27689_12_gram66_run0 := by decide +kernel

private theorem box27689_12_gram66_run : box27689_12_gram62_right.bind (run row27689Orientation.signs 24 0xb2a875a3827376b2615232a0b2a8a273827352732173537132a075a3ba73a273a07332a0b387a387a273a07370313270) = box27689_12_gram66_run0 :=
  box27689_12_gram66_run0_eq

private def box27689_12_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram66_run0 0 0 1 7 (-37656421192986) false).map Grid.toRows)
private def box27689_12_gram66_left : Option (Grid 12) := box27689_12_gram66_leftRows.map Grid.ofRows
private theorem box27689_12_gram66_left_eq : splitChild? row27689Orientation.signs box27689_12_gram66_run0 0 0 1 7 (-37656421192986) false = box27689_12_gram66_left := by decide +kernel

private def box27689_12_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_12_gram66_run0 0 0 1 7 (-37656421192986) true).map Grid.toRows)
private def box27689_12_gram66_right : Option (Grid 12) := box27689_12_gram66_rightRows.map Grid.ofRows
private theorem box27689_12_gram66_right_eq : splitChild? row27689Orientation.signs box27689_12_gram66_run0 0 0 1 7 (-37656421192986) true = box27689_12_gram66_right := by decide +kernel

private def box27689_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram66_left.bind (run row27689Orientation.signs 32 0x75627652753276b1b78152b6b175617575a3b573b173b56253717621b2a852b6b1756175b265ba73b273827352732173762132a052b6b375617575a3b573a27381732173a07353717031))).map Grid.toRows)
private def box27689_12_gram67_run0 : Option (Grid 12) := box27689_12_gram67_run0Rows.map Grid.ofRows
private theorem box27689_12_gram67_run0_eq : (box27689_12_gram66_left.bind (run row27689Orientation.signs 32 0x75627652753276b1b78152b6b175617575a3b573b173b56253717621b2a852b6b1756175b265ba73b273827352732173762132a052b6b375617575a3b573a27381732173a07353717031)) = box27689_12_gram67_run0 := by decide +kernel

private def box27689_12_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram67_run0.bind (run row27689Orientation.signs 5 0x75627652753276b1b781))).map Grid.toRows)
private def box27689_12_gram67_run32 : Option (Grid 12) := box27689_12_gram67_run32Rows.map Grid.ofRows
private theorem box27689_12_gram67_run32_eq : (box27689_12_gram67_run0.bind (run row27689Orientation.signs 5 0x75627652753276b1b781)) = box27689_12_gram67_run32 := by decide +kernel

private theorem box27689_12_gram67_run : box27689_12_gram66_left.bind (run row27689Orientation.signs 37 0x75627652753276b1b78152b6b175617575a3b573b173b56253717621b2a852b6b1756175b265ba73b273827352732173762132a052b6b375617575a3b573a27381732173a07353717031) = box27689_12_gram67_run32 :=
  run_from_eq row27689Orientation.signs 32 5 0x75627652753276b1b78152b6b175617575a3b573b173b56253717621b2a852b6b1756175b265ba73b273827352732173762132a052b6b375617575a3b573a27381732173a07353717031 box27689_12_gram67_run0_eq (box27689_12_gram67_run32_eq)

def box27689_12_gram67 : Tree 12 := .close 37 0x75627652753276b1b78152b6b175617575a3b573b173b56253717621b2a852b6b1756175b265ba73b273827352732173762132a052b6b375617575a3b573a27381732173a07353717031
private theorem box27689_12_gram67_checked : box27689_12_gram67.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram66_left = true :=
  Tree.checkToFrom_close_eq box27689_12_gram67_run (by decide +kernel)

private def box27689_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_12_gram66_right.bind (run row27689Orientation.signs 10 0x52b6b573b273527332a0b37575a3a07353717031))).map Grid.toRows)
private def box27689_12_gram68_run0 : Option (Grid 12) := box27689_12_gram68_run0Rows.map Grid.ofRows
private theorem box27689_12_gram68_run0_eq : (box27689_12_gram66_right.bind (run row27689Orientation.signs 10 0x52b6b573b273527332a0b37575a3a07353717031)) = box27689_12_gram68_run0 := by decide +kernel

private theorem box27689_12_gram68_run : box27689_12_gram66_right.bind (run row27689Orientation.signs 10 0x52b6b573b273527332a0b37575a3a07353717031) = box27689_12_gram68_run0 :=
  box27689_12_gram68_run0_eq

def box27689_12_gram68 : Tree 12 := .close 10 0x52b6b573b273527332a0b37575a3a07353717031
private theorem box27689_12_gram68_checked : box27689_12_gram68.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram66_right = true :=
  Tree.checkToFrom_close_eq box27689_12_gram68_run (by decide +kernel)

def box27689_12_gram66 : Tree 12 := .split 24 0xb2a875a3827376b2615232a0b2a8a273827352732173537132a075a3ba73a273a07332a0b387a387a273a07370313270 1 7 (-37656421192986) box27689_12_gram67 box27689_12_gram68
private theorem box27689_12_gram66_checked : box27689_12_gram66.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram62_right = true :=
  Tree.checkToFrom_split_eq box27689_12_gram66_run box27689_12_gram66_left_eq box27689_12_gram66_right_eq box27689_12_gram67_checked box27689_12_gram68_checked

def box27689_12_gram62 : Tree 12 := .split 2 0xa0877031 3 7 (64015979835056) box27689_12_gram63 box27689_12_gram66
private theorem box27689_12_gram62_checked : box27689_12_gram62.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram46_right = true :=
  Tree.checkToFrom_split_eq box27689_12_gram62_run box27689_12_gram62_left_eq box27689_12_gram62_right_eq box27689_12_gram63_checked box27689_12_gram66_checked

def box27689_12_gram46 : Tree 12 := .split 0 0x0 1 7 (-48724680901513) box27689_12_gram47 box27689_12_gram62
theorem box27689_12_gram46_checked : box27689_12_gram46.checkToFrom row27689Orientation.signs (fun _ => false) box27689_12_gram32_right = true :=
  Tree.checkToFrom_split_eq box27689_12_gram46_run box27689_12_gram46_left_eq box27689_12_gram46_right_eq box27689_12_gram47_checked box27689_12_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
