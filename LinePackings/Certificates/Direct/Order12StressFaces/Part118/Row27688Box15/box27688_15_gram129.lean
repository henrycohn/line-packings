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
private def box27688_15_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram109_right.bind (run row27688Orientation.signs 8 0x43a7b573a47197a375a3a387a0877031))).map Grid.toRows)
private def box27688_15_gram129_run0 : Option (Grid 12) := box27688_15_gram129_run0Rows.map Grid.ofRows
private theorem box27688_15_gram129_run0_eq : (box27688_15_gram109_right.bind (run row27688Orientation.signs 8 0x43a7b573a47197a375a3a387a0877031)) = box27688_15_gram129_run0 := by decide +kernel

private theorem box27688_15_gram129_run : box27688_15_gram109_right.bind (run row27688Orientation.signs 8 0x43a7b573a47197a375a3a387a0877031) = box27688_15_gram129_run0 :=
  box27688_15_gram129_run0_eq

private def box27688_15_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram129_run0 0 0 1 7 (-61926785565966) false).map Grid.toRows)
private def box27688_15_gram129_left : Option (Grid 12) := box27688_15_gram129_leftRows.map Grid.ofRows
private theorem box27688_15_gram129_left_eq : splitChild? row27688Orientation.signs box27688_15_gram129_run0 0 0 1 7 (-61926785565966) false = box27688_15_gram129_left := by decide +kernel

private def box27688_15_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram129_run0 0 0 1 7 (-61926785565966) true).map Grid.toRows)
private def box27688_15_gram129_right : Option (Grid 12) := box27688_15_gram129_rightRows.map Grid.ofRows
private theorem box27688_15_gram129_right_eq : splitChild? row27688Orientation.signs box27688_15_gram129_run0 0 0 1 7 (-61926785565966) true = box27688_15_gram129_right := by decide +kernel

private def box27688_15_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram129_left.bind (run row27688Orientation.signs 6 0xa4714031a187817363714371))).map Grid.toRows)
private def box27688_15_gram130_run0 : Option (Grid 12) := box27688_15_gram130_run0Rows.map Grid.ofRows
private theorem box27688_15_gram130_run0_eq : (box27688_15_gram129_left.bind (run row27688Orientation.signs 6 0xa4714031a187817363714371)) = box27688_15_gram130_run0 := by decide +kernel

private theorem box27688_15_gram130_run : box27688_15_gram129_left.bind (run row27688Orientation.signs 6 0xa4714031a187817363714371) = box27688_15_gram130_run0 :=
  box27688_15_gram130_run0_eq

private def box27688_15_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram130_run0 0 0 3 7 (57935903306273) false).map Grid.toRows)
private def box27688_15_gram130_left : Option (Grid 12) := box27688_15_gram130_leftRows.map Grid.ofRows
private theorem box27688_15_gram130_left_eq : splitChild? row27688Orientation.signs box27688_15_gram130_run0 0 0 3 7 (57935903306273) false = box27688_15_gram130_left := by decide +kernel

private def box27688_15_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram130_run0 0 0 3 7 (57935903306273) true).map Grid.toRows)
private def box27688_15_gram130_right : Option (Grid 12) := box27688_15_gram130_rightRows.map Grid.ofRows
private theorem box27688_15_gram130_right_eq : splitChild? row27688Orientation.signs box27688_15_gram130_run0 0 0 3 7 (57935903306273) true = box27688_15_gram130_right := by decide +kernel

private def box27688_15_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram130_left.bind (run row27688Orientation.signs 32 0x706276b16031b160613060b963b7b07661a5b7a396a390a3a673b073a6536072763276b1b341a9b0b490631063b960b9b176b076617596a3a673b173b073a6536372b0726072763276b1b371b261a94063b9b176b3a5617596a375a390a3a673b173a65363527632537163b9b3a952b6b3a5b17596a375a3b573b2735273a653635261525371a94063b9b3a952b6b3a596a375a390a3b573b2735273a653635253714031a940b3a943a752b6b3a5a67575a390a3b573b2735273a47153714031a940b3a943a7b3a575a390a3b573a1732173a0736372a471537140313270a94043a7a387a187b37575a38173a073537143717031))).map Grid.toRows)
private def box27688_15_gram131_run0 : Option (Grid 12) := box27688_15_gram131_run0Rows.map Grid.ofRows
private theorem box27688_15_gram131_run0_eq : (box27688_15_gram130_left.bind (run row27688Orientation.signs 32 0x706276b16031b160613060b963b7b07661a5b7a396a390a3a673b073a6536072763276b1b341a9b0b490631063b960b9b176b076617596a3a673b173b073a6536372b0726072763276b1b371b261a94063b9b176b3a5617596a375a390a3a673b173a65363527632537163b9b3a952b6b3a5b17596a375a3b573b2735273a653635261525371a94063b9b3a952b6b3a596a375a390a3b573b2735273a653635253714031a940b3a943a752b6b3a5a67575a390a3b573b2735273a47153714031a940b3a943a7b3a575a390a3b573a1732173a0736372a471537140313270a94043a7a387a187b37575a38173a073537143717031)) = box27688_15_gram131_run0 := by decide +kernel

private def box27688_15_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram131_run0.bind (run row27688Orientation.signs 32 0x706276b16031b160613060b963b7b07661a5b7a396a390a3a673b073a6536072763276b1b341a9b0b490631063b960b9b176b076617596a3a673b173b073a6536372b0726072763276b1b371b261a94063b9b176b3a5617596a375a390a3a673b173a65363527632537163b9b3a952b6b3a5b17596a375a3b573b2735273a653635261525371a94063b9b3a952b6b3a596a375a390a3b573b2735273a653635253714031a940b3a943a752b6b3a5a67575a390a3))).map Grid.toRows)
private def box27688_15_gram131_run32 : Option (Grid 12) := box27688_15_gram131_run32Rows.map Grid.ofRows
private theorem box27688_15_gram131_run32_eq : (box27688_15_gram131_run0.bind (run row27688Orientation.signs 32 0x706276b16031b160613060b963b7b07661a5b7a396a390a3a673b073a6536072763276b1b341a9b0b490631063b960b9b176b076617596a3a673b173b073a6536372b0726072763276b1b371b261a94063b9b176b3a5617596a375a390a3a673b173a65363527632537163b9b3a952b6b3a5b17596a375a3b573b2735273a653635261525371a94063b9b3a952b6b3a596a375a390a3b573b2735273a653635253714031a940b3a943a752b6b3a5a67575a390a3)) = box27688_15_gram131_run32 := by decide +kernel

private def box27688_15_gram131_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram131_run32.bind (run row27688Orientation.signs 32 0x706276b16031b160613060b963b7b07661a5b7a396a390a3a673b073a6536072763276b1b341a9b0b490631063b960b9b176b076617596a3a673b173b073a6536372b0726072763276b1b371b261a94063b9b176b3a5617596a375a390a3a673b173a65363527632537163b9b3a952b6b3a5b175))).map Grid.toRows)
private def box27688_15_gram131_run64 : Option (Grid 12) := box27688_15_gram131_run64Rows.map Grid.ofRows
private theorem box27688_15_gram131_run64_eq : (box27688_15_gram131_run32.bind (run row27688Orientation.signs 32 0x706276b16031b160613060b963b7b07661a5b7a396a390a3a673b073a6536072763276b1b341a9b0b490631063b960b9b176b076617596a3a673b173b073a6536372b0726072763276b1b371b261a94063b9b176b3a5617596a375a390a3a673b173a65363527632537163b9b3a952b6b3a5b175)) = box27688_15_gram131_run64 := by decide +kernel

private def box27688_15_gram131_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram131_run64.bind (run row27688Orientation.signs 26 0x706276b16031b160613060b963b7b07661a5b7a396a390a3a673b073a6536072763276b1b341a9b0b490631063b960b9b176b076))).map Grid.toRows)
private def box27688_15_gram131_run96 : Option (Grid 12) := box27688_15_gram131_run96Rows.map Grid.ofRows
private theorem box27688_15_gram131_run96_eq : (box27688_15_gram131_run64.bind (run row27688Orientation.signs 26 0x706276b16031b160613060b963b7b07661a5b7a396a390a3a673b073a6536072763276b1b341a9b0b490631063b960b9b176b076)) = box27688_15_gram131_run96 := by decide +kernel

private theorem box27688_15_gram131_run : box27688_15_gram130_left.bind (run row27688Orientation.signs 122 0x706276b16031b160613060b963b7b07661a5b7a396a390a3a673b073a6536072763276b1b341a9b0b490631063b960b9b176b076617596a3a673b173b073a6536372b0726072763276b1b371b261a94063b9b176b3a5617596a375a390a3a673b173a65363527632537163b9b3a952b6b3a5b17596a375a3b573b2735273a653635261525371a94063b9b3a952b6b3a596a375a390a3b573b2735273a653635253714031a940b3a943a752b6b3a5a67575a390a3b573b2735273a47153714031a940b3a943a7b3a575a390a3b573a1732173a0736372a471537140313270a94043a7a387a187b37575a38173a073537143717031) = box27688_15_gram131_run96 :=
  run_from_eq row27688Orientation.signs 32 90 0x706276b16031b160613060b963b7b07661a5b7a396a390a3a673b073a6536072763276b1b341a9b0b490631063b960b9b176b076617596a3a673b173b073a6536372b0726072763276b1b371b261a94063b9b176b3a5617596a375a390a3a673b173a65363527632537163b9b3a952b6b3a5b17596a375a3b573b2735273a653635261525371a94063b9b3a952b6b3a596a375a390a3b573b2735273a653635253714031a940b3a943a752b6b3a5a67575a390a3b573b2735273a47153714031a940b3a943a7b3a575a390a3b573a1732173a0736372a471537140313270a94043a7a387a187b37575a38173a073537143717031 box27688_15_gram131_run0_eq (run_from_eq row27688Orientation.signs 32 58 0x706276b16031b160613060b963b7b07661a5b7a396a390a3a673b073a6536072763276b1b341a9b0b490631063b960b9b176b076617596a3a673b173b073a6536372b0726072763276b1b371b261a94063b9b176b3a5617596a375a390a3a673b173a65363527632537163b9b3a952b6b3a5b17596a375a3b573b2735273a653635261525371a94063b9b3a952b6b3a596a375a390a3b573b2735273a653635253714031a940b3a943a752b6b3a5a67575a390a3 box27688_15_gram131_run32_eq (run_from_eq row27688Orientation.signs 32 26 0x706276b16031b160613060b963b7b07661a5b7a396a390a3a673b073a6536072763276b1b341a9b0b490631063b960b9b176b076617596a3a673b173b073a6536372b0726072763276b1b371b261a94063b9b176b3a5617596a375a390a3a673b173a65363527632537163b9b3a952b6b3a5b175 box27688_15_gram131_run64_eq (box27688_15_gram131_run96_eq)))

def box27688_15_gram131 : Tree 12 := .close 122 0x706276b16031b160613060b963b7b07661a5b7a396a390a3a673b073a6536072763276b1b341a9b0b490631063b960b9b176b076617596a3a673b173b073a6536372b0726072763276b1b371b261a94063b9b176b3a5617596a375a390a3a673b173a65363527632537163b9b3a952b6b3a5b17596a375a3b573b2735273a653635261525371a94063b9b3a952b6b3a596a375a390a3b573b2735273a653635253714031a940b3a943a752b6b3a5a67575a390a3b573b2735273a47153714031a940b3a943a7b3a575a390a3b573a1732173a0736372a471537140313270a94043a7a387a187b37575a38173a073537143717031
private theorem box27688_15_gram131_checked : box27688_15_gram131.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram130_left = true :=
  Tree.checkToFrom_close_eq box27688_15_gram131_run (by decide +kernel)

private def box27688_15_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram130_right.bind (run row27688Orientation.signs 32 0x52b65273b562b27121a52185b175b265b5a375a35371b1a752b6b5a375a352a3b273a2738273a173b571b37153713270b3a7b1a7a387a187b17575a3b173817353717031))).map Grid.toRows)
private def box27688_15_gram132_run0 : Option (Grid 12) := box27688_15_gram132_run0Rows.map Grid.ofRows
private theorem box27688_15_gram132_run0_eq : (box27688_15_gram130_right.bind (run row27688Orientation.signs 32 0x52b65273b562b27121a52185b175b265b5a375a35371b1a752b6b5a375a352a3b273a2738273a173b571b37153713270b3a7b1a7a387a187b17575a3b173817353717031)) = box27688_15_gram132_run0 := by decide +kernel

private def box27688_15_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram132_run0.bind (run row27688Orientation.signs 2 0x52b65273))).map Grid.toRows)
private def box27688_15_gram132_run32 : Option (Grid 12) := box27688_15_gram132_run32Rows.map Grid.ofRows
private theorem box27688_15_gram132_run32_eq : (box27688_15_gram132_run0.bind (run row27688Orientation.signs 2 0x52b65273)) = box27688_15_gram132_run32 := by decide +kernel

private theorem box27688_15_gram132_run : box27688_15_gram130_right.bind (run row27688Orientation.signs 34 0x52b65273b562b27121a52185b175b265b5a375a35371b1a752b6b5a375a352a3b273a2738273a173b571b37153713270b3a7b1a7a387a187b17575a3b173817353717031) = box27688_15_gram132_run32 :=
  run_from_eq row27688Orientation.signs 32 2 0x52b65273b562b27121a52185b175b265b5a375a35371b1a752b6b5a375a352a3b273a2738273a173b571b37153713270b3a7b1a7a387a187b17575a3b173817353717031 box27688_15_gram132_run0_eq (box27688_15_gram132_run32_eq)

def box27688_15_gram132 : Tree 12 := .close 34 0x52b65273b562b27121a52185b175b265b5a375a35371b1a752b6b5a375a352a3b273a2738273a173b571b37153713270b3a7b1a7a387a187b17575a3b173817353717031
private theorem box27688_15_gram132_checked : box27688_15_gram132.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram130_right = true :=
  Tree.checkToFrom_close_eq box27688_15_gram132_run (by decide +kernel)

def box27688_15_gram130 : Tree 12 := .split 6 0xa4714031a187817363714371 3 7 (57935903306273) box27688_15_gram131 box27688_15_gram132
private theorem box27688_15_gram130_checked : box27688_15_gram130.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram129_left = true :=
  Tree.checkToFrom_split_eq box27688_15_gram130_run box27688_15_gram130_left_eq box27688_15_gram130_right_eq box27688_15_gram131_checked box27688_15_gram132_checked

private def box27688_15_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram129_right.bind (run row27688Orientation.signs 10 0xb3a975a35371a940b175b17491749173a073a471))).map Grid.toRows)
private def box27688_15_gram133_run0 : Option (Grid 12) := box27688_15_gram133_run0Rows.map Grid.ofRows
private theorem box27688_15_gram133_run0_eq : (box27688_15_gram129_right.bind (run row27688Orientation.signs 10 0xb3a975a35371a940b175b17491749173a073a471)) = box27688_15_gram133_run0 := by decide +kernel

private theorem box27688_15_gram133_run : box27688_15_gram129_right.bind (run row27688Orientation.signs 10 0xb3a975a35371a940b175b17491749173a073a471) = box27688_15_gram133_run0 :=
  box27688_15_gram133_run0_eq

private def box27688_15_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram133_run0 0 0 3 7 (57935903306273) false).map Grid.toRows)
private def box27688_15_gram133_left : Option (Grid 12) := box27688_15_gram133_leftRows.map Grid.ofRows
private theorem box27688_15_gram133_left_eq : splitChild? row27688Orientation.signs box27688_15_gram133_run0 0 0 3 7 (57935903306273) false = box27688_15_gram133_left := by decide +kernel

private def box27688_15_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram133_run0 0 0 3 7 (57935903306273) true).map Grid.toRows)
private def box27688_15_gram133_right : Option (Grid 12) := box27688_15_gram133_rightRows.map Grid.ofRows
private theorem box27688_15_gram133_right_eq : splitChild? row27688Orientation.signs box27688_15_gram133_run0 0 0 3 7 (57935903306273) true = box27688_15_gram133_right := by decide +kernel

private def box27688_15_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram133_left.bind (run row27688Orientation.signs 32 0x753252b6327575a3b573b273527353a2537132a0b3a952b6b3a575a3a973b573b273a2735273a073b37153713270b3a9a387b17575a3a973b573b173b371537197317031))).map Grid.toRows)
private def box27688_15_gram134_run0 : Option (Grid 12) := box27688_15_gram134_run0Rows.map Grid.ofRows
private theorem box27688_15_gram134_run0_eq : (box27688_15_gram133_left.bind (run row27688Orientation.signs 32 0x753252b6327575a3b573b273527353a2537132a0b3a952b6b3a575a3a973b573b273a2735273a073b37153713270b3a9a387b17575a3a973b573b173b371537197317031)) = box27688_15_gram134_run0 := by decide +kernel

private def box27688_15_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram134_run0.bind (run row27688Orientation.signs 2 0x753252b6))).map Grid.toRows)
private def box27688_15_gram134_run32 : Option (Grid 12) := box27688_15_gram134_run32Rows.map Grid.ofRows
private theorem box27688_15_gram134_run32_eq : (box27688_15_gram134_run0.bind (run row27688Orientation.signs 2 0x753252b6)) = box27688_15_gram134_run32 := by decide +kernel

private theorem box27688_15_gram134_run : box27688_15_gram133_left.bind (run row27688Orientation.signs 34 0x753252b6327575a3b573b273527353a2537132a0b3a952b6b3a575a3a973b573b273a2735273a073b37153713270b3a9a387b17575a3a973b573b173b371537197317031) = box27688_15_gram134_run32 :=
  run_from_eq row27688Orientation.signs 32 2 0x753252b6327575a3b573b273527353a2537132a0b3a952b6b3a575a3a973b573b273a2735273a073b37153713270b3a9a387b17575a3a973b573b173b371537197317031 box27688_15_gram134_run0_eq (box27688_15_gram134_run32_eq)

def box27688_15_gram134 : Tree 12 := .close 34 0x753252b6327575a3b573b273527353a2537132a0b3a952b6b3a575a3a973b573b273a2735273a073b37153713270b3a9a387b17575a3a973b573b173b371537197317031
private theorem box27688_15_gram134_checked : box27688_15_gram134.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram133_left = true :=
  Tree.checkToFrom_close_eq box27688_15_gram134_run (by decide +kernel)

private def box27688_15_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram133_right.bind (run row27688Orientation.signs 20 0x7532537152b6b5a375a352a3b273a273b571b37153713270b3a7b1a7a387a187b17575a353717031))).map Grid.toRows)
private def box27688_15_gram135_run0 : Option (Grid 12) := box27688_15_gram135_run0Rows.map Grid.ofRows
private theorem box27688_15_gram135_run0_eq : (box27688_15_gram133_right.bind (run row27688Orientation.signs 20 0x7532537152b6b5a375a352a3b273a273b571b37153713270b3a7b1a7a387a187b17575a353717031)) = box27688_15_gram135_run0 := by decide +kernel

private theorem box27688_15_gram135_run : box27688_15_gram133_right.bind (run row27688Orientation.signs 20 0x7532537152b6b5a375a352a3b273a273b571b37153713270b3a7b1a7a387a187b17575a353717031) = box27688_15_gram135_run0 :=
  box27688_15_gram135_run0_eq

def box27688_15_gram135 : Tree 12 := .close 20 0x7532537152b6b5a375a352a3b273a273b571b37153713270b3a7b1a7a387a187b17575a353717031
private theorem box27688_15_gram135_checked : box27688_15_gram135.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram133_right = true :=
  Tree.checkToFrom_close_eq box27688_15_gram135_run (by decide +kernel)

def box27688_15_gram133 : Tree 12 := .split 10 0xb3a975a35371a940b175b17491749173a073a471 3 7 (57935903306273) box27688_15_gram134 box27688_15_gram135
private theorem box27688_15_gram133_checked : box27688_15_gram133.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram129_right = true :=
  Tree.checkToFrom_split_eq box27688_15_gram133_run box27688_15_gram133_left_eq box27688_15_gram133_right_eq box27688_15_gram134_checked box27688_15_gram135_checked

def box27688_15_gram129 : Tree 12 := .split 8 0x43a7b573a47197a375a3a387a0877031 1 7 (-61926785565966) box27688_15_gram130 box27688_15_gram133
theorem box27688_15_gram129_checked : box27688_15_gram129.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram109_right = true :=
  Tree.checkToFrom_split_eq box27688_15_gram129_run box27688_15_gram129_left_eq box27688_15_gram129_right_eq box27688_15_gram130_checked box27688_15_gram133_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
