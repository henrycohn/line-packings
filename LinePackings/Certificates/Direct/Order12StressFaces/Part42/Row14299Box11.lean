module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part42.Row14299Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part42.Row14299Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14299 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14299_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14299Pattern row14299Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box14299_11_start : Option (Grid 12) := box14299_11_startRows.map Grid.ofRows
private theorem box14299_11_start_eq : (some (angleStart row14299Pattern row14299Cuts (208221114021707, 208590549928640))) = box14299_11_start := by decide +kernel

private def box14299_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_11_start.bind (run row14299Orientation.signs 13 0x213032102130321021303210213032102130321021303210a093))).map Grid.toRows)
private def box14299_11_gram0_run0 : Option (Grid 12) := box14299_11_gram0_run0Rows.map Grid.ofRows
private theorem box14299_11_gram0_run0_eq : (box14299_11_start.bind (run row14299Orientation.signs 13 0x213032102130321021303210213032102130321021303210a093)) = box14299_11_gram0_run0 := by decide +kernel

private theorem box14299_11_gram0_run : box14299_11_start.bind (run row14299Orientation.signs 13 0x213032102130321021303210213032102130321021303210a093) = box14299_11_gram0_run0 :=
  box14299_11_gram0_run0_eq

private def box14299_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_11_gram0_run0 0 0 3 11 (-98586660685314) false).map Grid.toRows)
private def box14299_11_gram0_left : Option (Grid 12) := box14299_11_gram0_leftRows.map Grid.ofRows
private theorem box14299_11_gram0_left_eq : splitChild? row14299Orientation.signs box14299_11_gram0_run0 0 0 3 11 (-98586660685314) false = box14299_11_gram0_left := by decide +kernel

private def box14299_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_11_gram0_run0 0 0 3 11 (-98586660685314) true).map Grid.toRows)
private def box14299_11_gram0_right : Option (Grid 12) := box14299_11_gram0_rightRows.map Grid.ofRows
private theorem box14299_11_gram0_right_eq : splitChild? row14299Orientation.signs box14299_11_gram0_run0 0 0 3 11 (-98586660685314) true = box14299_11_gram0_right := by decide +kernel

private def box14299_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_11_gram0_left.bind (run row14299Orientation.signs 32 0x90b3b0734031b390431090b3b0734031b39090b3b073b39090b3b073b39090b3b073b390b073b39090b3b073b390b073b390b07343a1b390b073b390b073b390b097b093b073))).map Grid.toRows)
private def box14299_11_gram1_run0 : Option (Grid 12) := box14299_11_gram1_run0Rows.map Grid.ofRows
private theorem box14299_11_gram1_run0_eq : (box14299_11_gram0_left.bind (run row14299Orientation.signs 32 0x90b3b0734031b390431090b3b0734031b39090b3b073b39090b3b073b39090b3b073b390b073b39090b3b073b390b073b390b07343a1b390b073b390b073b390b097b093b073)) = box14299_11_gram1_run0 := by decide +kernel

private def box14299_11_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_11_gram1_run0.bind (run row14299Orientation.signs 3 0x90b3b0734031))).map Grid.toRows)
private def box14299_11_gram1_run32 : Option (Grid 12) := box14299_11_gram1_run32Rows.map Grid.ofRows
private theorem box14299_11_gram1_run32_eq : (box14299_11_gram1_run0.bind (run row14299Orientation.signs 3 0x90b3b0734031)) = box14299_11_gram1_run32 := by decide +kernel

private theorem box14299_11_gram1_run : box14299_11_gram0_left.bind (run row14299Orientation.signs 35 0x90b3b0734031b390431090b3b0734031b39090b3b073b39090b3b073b39090b3b073b390b073b39090b3b073b390b073b390b07343a1b390b073b390b073b390b097b093b073) = box14299_11_gram1_run32 :=
  run_from_eq row14299Orientation.signs 32 3 0x90b3b0734031b390431090b3b0734031b39090b3b073b39090b3b073b39090b3b073b390b073b39090b3b073b390b073b390b07343a1b390b073b390b073b390b097b093b073 box14299_11_gram1_run0_eq (box14299_11_gram1_run32_eq)

private def box14299_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_11_gram1_run32 0 0 3 4 (96713601567472) false).map Grid.toRows)
private def box14299_11_gram1_left : Option (Grid 12) := box14299_11_gram1_leftRows.map Grid.ofRows
private theorem box14299_11_gram1_left_eq : splitChild? row14299Orientation.signs box14299_11_gram1_run32 0 0 3 4 (96713601567472) false = box14299_11_gram1_left := by decide +kernel

private def box14299_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_11_gram1_run32 0 0 3 4 (96713601567472) true).map Grid.toRows)
private def box14299_11_gram1_right : Option (Grid 12) := box14299_11_gram1_rightRows.map Grid.ofRows
private theorem box14299_11_gram1_right_eq : splitChild? row14299Orientation.signs box14299_11_gram1_run32 0 0 3 4 (96713601567472) true = box14299_11_gram1_right := by decide +kernel

private def box14299_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_11_gram1_left.bind (run row14299Orientation.signs 32 0x72a6a27172a6a271723070b972a69783a7818731b940a89587b390b381a3b073a843a54384b0b3909840a895538490b3b0738073a54384b0b3909840538487b390b3b073807384b0b39087b390b3b0738073a2314031b390a39487b390b3b07343a1a731b3905394a19490b3b073914343a1b390a19490b3b073914343a1b390a19490b3b073b39090b3b0739143b390))).map Grid.toRows)
private def box14299_11_gram2_run0 : Option (Grid 12) := box14299_11_gram2_run0Rows.map Grid.ofRows
private theorem box14299_11_gram2_run0_eq : (box14299_11_gram1_left.bind (run row14299Orientation.signs 32 0x72a6a27172a6a271723070b972a69783a7818731b940a89587b390b381a3b073a843a54384b0b3909840a895538490b3b0738073a54384b0b3909840538487b390b3b073807384b0b39087b390b3b0738073a2314031b390a39487b390b3b07343a1a731b3905394a19490b3b073914343a1b390a19490b3b073914343a1b390a19490b3b073b39090b3b0739143b390)) = box14299_11_gram2_run0 := by decide +kernel

private def box14299_11_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_11_gram2_run0.bind (run row14299Orientation.signs 32 0x72a6a27172a6a271723070b972a69783a7818731b940a89587b390b381a3b073a843a54384b0b3909840a895538490b3b0738073a54384b0b3909840538487b390b3b073807384b0b39087b390b3b073))).map Grid.toRows)
private def box14299_11_gram2_run32 : Option (Grid 12) := box14299_11_gram2_run32Rows.map Grid.ofRows
private theorem box14299_11_gram2_run32_eq : (box14299_11_gram2_run0.bind (run row14299Orientation.signs 32 0x72a6a27172a6a271723070b972a69783a7818731b940a89587b390b381a3b073a843a54384b0b3909840a895538490b3b0738073a54384b0b3909840538487b390b3b073807384b0b39087b390b3b073)) = box14299_11_gram2_run32 := by decide +kernel

private def box14299_11_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_11_gram2_run32.bind (run row14299Orientation.signs 8 0x72a6a27172a6a271723070b972a69783))).map Grid.toRows)
private def box14299_11_gram2_run64 : Option (Grid 12) := box14299_11_gram2_run64Rows.map Grid.ofRows
private theorem box14299_11_gram2_run64_eq : (box14299_11_gram2_run32.bind (run row14299Orientation.signs 8 0x72a6a27172a6a271723070b972a69783)) = box14299_11_gram2_run64 := by decide +kernel

private theorem box14299_11_gram2_run : box14299_11_gram1_left.bind (run row14299Orientation.signs 72 0x72a6a27172a6a271723070b972a69783a7818731b940a89587b390b381a3b073a843a54384b0b3909840a895538490b3b0738073a54384b0b3909840538487b390b3b073807384b0b39087b390b3b0738073a2314031b390a39487b390b3b07343a1a731b3905394a19490b3b073914343a1b390a19490b3b073914343a1b390a19490b3b073b39090b3b0739143b390) = box14299_11_gram2_run64 :=
  run_from_eq row14299Orientation.signs 32 40 0x72a6a27172a6a271723070b972a69783a7818731b940a89587b390b381a3b073a843a54384b0b3909840a895538490b3b0738073a54384b0b3909840538487b390b3b073807384b0b39087b390b3b0738073a2314031b390a39487b390b3b07343a1a731b3905394a19490b3b073914343a1b390a19490b3b073914343a1b390a19490b3b073b39090b3b0739143b390 box14299_11_gram2_run0_eq (run_from_eq row14299Orientation.signs 32 8 0x72a6a27172a6a271723070b972a69783a7818731b940a89587b390b381a3b073a843a54384b0b3909840a895538490b3b0738073a54384b0b3909840538487b390b3b073807384b0b39087b390b3b073 box14299_11_gram2_run32_eq (box14299_11_gram2_run64_eq))

private def box14299_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_11_gram2_run64 0 0 3 11 (-120587767395129) false).map Grid.toRows)
private def box14299_11_gram2_left : Option (Grid 12) := box14299_11_gram2_leftRows.map Grid.ofRows
private theorem box14299_11_gram2_left_eq : splitChild? row14299Orientation.signs box14299_11_gram2_run64 0 0 3 11 (-120587767395129) false = box14299_11_gram2_left := by decide +kernel

private def box14299_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_11_gram2_run64 0 0 3 11 (-120587767395129) true).map Grid.toRows)
private def box14299_11_gram2_right : Option (Grid 12) := box14299_11_gram2_rightRows.map Grid.ofRows
private theorem box14299_11_gram2_right_eq : splitChild? row14299Orientation.signs box14299_11_gram2_run64 0 0 3 11 (-120587767395129) true = box14299_11_gram2_right := by decide +kernel

private def box14299_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_11_gram2_left.bind (run row14299Orientation.signs 1 0xb093))).map Grid.toRows)
private def box14299_11_gram3_run0 : Option (Grid 12) := box14299_11_gram3_run0Rows.map Grid.ofRows
private theorem box14299_11_gram3_run0_eq : (box14299_11_gram2_left.bind (run row14299Orientation.signs 1 0xb093)) = box14299_11_gram3_run0 := by decide +kernel

private theorem box14299_11_gram3_run : box14299_11_gram2_left.bind (run row14299Orientation.signs 1 0xb093) = box14299_11_gram3_run0 :=
  box14299_11_gram3_run0_eq

def box14299_11_gram3 : Tree 12 := .close 1 0xb093
private theorem box14299_11_gram3_checked : box14299_11_gram3.checkToFrom row14299Orientation.signs (fun _ => false) box14299_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box14299_11_gram3_run (by decide +kernel)

private def box14299_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_11_gram2_right.bind (run row14299Orientation.signs 11 0xa0766072a781a7317230713072a6a09487b370b3a271))).map Grid.toRows)
private def box14299_11_gram4_run0 : Option (Grid 12) := box14299_11_gram4_run0Rows.map Grid.ofRows
private theorem box14299_11_gram4_run0_eq : (box14299_11_gram2_right.bind (run row14299Orientation.signs 11 0xa0766072a781a7317230713072a6a09487b370b3a271)) = box14299_11_gram4_run0 := by decide +kernel

private theorem box14299_11_gram4_run : box14299_11_gram2_right.bind (run row14299Orientation.signs 11 0xa0766072a781a7317230713072a6a09487b370b3a271) = box14299_11_gram4_run0 :=
  box14299_11_gram4_run0_eq

def box14299_11_gram4 : Tree 12 := .close 11 0xa0766072a781a7317230713072a6a09487b370b3a271
private theorem box14299_11_gram4_checked : box14299_11_gram4.checkToFrom row14299Orientation.signs (fun _ => false) box14299_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box14299_11_gram4_run (by decide +kernel)

def box14299_11_gram2 : Tree 12 := .split 72 0x72a6a27172a6a271723070b972a69783a7818731b940a89587b390b381a3b073a843a54384b0b3909840a895538490b3b0738073a54384b0b3909840538487b390b3b073807384b0b39087b390b3b0738073a2314031b390a39487b390b3b07343a1a731b3905394a19490b3b073914343a1b390a19490b3b073914343a1b390a19490b3b073b39090b3b0739143b390 3 11 (-120587767395129) box14299_11_gram3 box14299_11_gram4
private theorem box14299_11_gram2_checked : box14299_11_gram2.checkToFrom row14299Orientation.signs (fun _ => false) box14299_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box14299_11_gram2_run box14299_11_gram2_left_eq box14299_11_gram2_right_eq box14299_11_gram3_checked box14299_11_gram4_checked

private def box14299_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_11_gram1_right.bind (run row14299Orientation.signs 5 0x30b770b3b04340314310))).map Grid.toRows)
private def box14299_11_gram5_run0 : Option (Grid 12) := box14299_11_gram5_run0Rows.map Grid.ofRows
private theorem box14299_11_gram5_run0_eq : (box14299_11_gram1_right.bind (run row14299Orientation.signs 5 0x30b770b3b04340314310)) = box14299_11_gram5_run0 := by decide +kernel

private theorem box14299_11_gram5_run : box14299_11_gram1_right.bind (run row14299Orientation.signs 5 0x30b770b3b04340314310) = box14299_11_gram5_run0 :=
  box14299_11_gram5_run0_eq

def box14299_11_gram5 : Tree 12 := .close 5 0x30b770b3b04340314310
private theorem box14299_11_gram5_checked : box14299_11_gram5.checkToFrom row14299Orientation.signs (fun _ => false) box14299_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box14299_11_gram5_run (by decide +kernel)

def box14299_11_gram1 : Tree 12 := .split 35 0x90b3b0734031b390431090b3b0734031b39090b3b073b39090b3b073b39090b3b073b390b073b39090b3b073b390b073b390b07343a1b390b073b390b073b390b097b093b073 3 4 (96713601567472) box14299_11_gram2 box14299_11_gram5
private theorem box14299_11_gram1_checked : box14299_11_gram1.checkToFrom row14299Orientation.signs (fun _ => false) box14299_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box14299_11_gram1_run box14299_11_gram1_left_eq box14299_11_gram1_right_eq box14299_11_gram2_checked box14299_11_gram5_checked

private def box14299_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_11_gram0_right.bind (run row14299Orientation.signs 19 0x97834031431043a1403198404310a194917397834031984043104031431040314310403143a1))).map Grid.toRows)
private def box14299_11_gram6_run0 : Option (Grid 12) := box14299_11_gram6_run0Rows.map Grid.ofRows
private theorem box14299_11_gram6_run0_eq : (box14299_11_gram0_right.bind (run row14299Orientation.signs 19 0x97834031431043a1403198404310a194917397834031984043104031431040314310403143a1)) = box14299_11_gram6_run0 := by decide +kernel

private theorem box14299_11_gram6_run : box14299_11_gram0_right.bind (run row14299Orientation.signs 19 0x97834031431043a1403198404310a194917397834031984043104031431040314310403143a1) = box14299_11_gram6_run0 :=
  box14299_11_gram6_run0_eq

private def box14299_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_11_gram6_run0 0 0 3 4 (96668594882113) false).map Grid.toRows)
private def box14299_11_gram6_left : Option (Grid 12) := box14299_11_gram6_leftRows.map Grid.ofRows
private theorem box14299_11_gram6_left_eq : splitChild? row14299Orientation.signs box14299_11_gram6_run0 0 0 3 4 (96668594882113) false = box14299_11_gram6_left := by decide +kernel

private def box14299_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_11_gram6_run0 0 0 3 4 (96668594882113) true).map Grid.toRows)
private def box14299_11_gram6_right : Option (Grid 12) := box14299_11_gram6_rightRows.map Grid.ofRows
private theorem box14299_11_gram6_right_eq : splitChild? row14299Orientation.signs box14299_11_gram6_run0 0 0 3 4 (96668594882113) true = box14299_11_gram6_right := by decide +kernel

private def box14299_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_11_gram6_left.bind (run row14299Orientation.signs 10 0xa895a54343a1a73153985394a194984091434031))).map Grid.toRows)
private def box14299_11_gram7_run0 : Option (Grid 12) := box14299_11_gram7_run0Rows.map Grid.ofRows
private theorem box14299_11_gram7_run0_eq : (box14299_11_gram6_left.bind (run row14299Orientation.signs 10 0xa895a54343a1a73153985394a194984091434031)) = box14299_11_gram7_run0 := by decide +kernel

private theorem box14299_11_gram7_run : box14299_11_gram6_left.bind (run row14299Orientation.signs 10 0xa895a54343a1a73153985394a194984091434031) = box14299_11_gram7_run0 :=
  box14299_11_gram7_run0_eq

private def box14299_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_11_gram7_run0 0 0 3 11 (-62587411084886) false).map Grid.toRows)
private def box14299_11_gram7_left : Option (Grid 12) := box14299_11_gram7_leftRows.map Grid.ofRows
private theorem box14299_11_gram7_left_eq : splitChild? row14299Orientation.signs box14299_11_gram7_run0 0 0 3 11 (-62587411084886) false = box14299_11_gram7_left := by decide +kernel

private def box14299_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_11_gram7_run0 0 0 3 11 (-62587411084886) true).map Grid.toRows)
private def box14299_11_gram7_right : Option (Grid 12) := box14299_11_gram7_rightRows.map Grid.ofRows
private theorem box14299_11_gram7_right_eq : splitChild? row14299Orientation.signs box14299_11_gram7_run0 0 0 3 11 (-62587411084886) true = box14299_11_gram7_right := by decide +kernel

private def box14299_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_11_gram7_left.bind (run row14299Orientation.signs 3 0x84b0b093b073))).map Grid.toRows)
private def box14299_11_gram8_run0 : Option (Grid 12) := box14299_11_gram8_run0Rows.map Grid.ofRows
private theorem box14299_11_gram8_run0_eq : (box14299_11_gram7_left.bind (run row14299Orientation.signs 3 0x84b0b093b073)) = box14299_11_gram8_run0 := by decide +kernel

private theorem box14299_11_gram8_run : box14299_11_gram7_left.bind (run row14299Orientation.signs 3 0x84b0b093b073) = box14299_11_gram8_run0 :=
  box14299_11_gram8_run0_eq

private def box14299_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_11_gram8_run0 0 0 3 4 (77724454086017) false).map Grid.toRows)
private def box14299_11_gram8_left : Option (Grid 12) := box14299_11_gram8_leftRows.map Grid.ofRows
private theorem box14299_11_gram8_left_eq : splitChild? row14299Orientation.signs box14299_11_gram8_run0 0 0 3 4 (77724454086017) false = box14299_11_gram8_left := by decide +kernel

private def box14299_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_11_gram8_run0 0 0 3 4 (77724454086017) true).map Grid.toRows)
private def box14299_11_gram8_right : Option (Grid 12) := box14299_11_gram8_rightRows.map Grid.ofRows
private theorem box14299_11_gram8_right_eq : splitChild? row14299Orientation.signs box14299_11_gram8_run0 0 0 3 4 (77724454086017) true = box14299_11_gram8_right := by decide +kernel

private def box14299_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_11_gram8_left.bind (run row14299Orientation.signs 18 0xa0767093a78360ba60b996b7b6a7a895a0944093a7839783ba43a8439843a543a043a341))).map Grid.toRows)
private def box14299_11_gram9_run0 : Option (Grid 12) := box14299_11_gram9_run0Rows.map Grid.ofRows
private theorem box14299_11_gram9_run0_eq : (box14299_11_gram8_left.bind (run row14299Orientation.signs 18 0xa0767093a78360ba60b996b7b6a7a895a0944093a7839783ba43a8439843a543a043a341)) = box14299_11_gram9_run0 := by decide +kernel

private theorem box14299_11_gram9_run : box14299_11_gram8_left.bind (run row14299Orientation.signs 18 0xa0767093a78360ba60b996b7b6a7a895a0944093a7839783ba43a8439843a543a043a341) = box14299_11_gram9_run0 :=
  box14299_11_gram9_run0_eq

def box14299_11_gram9 : Tree 12 := .close 18 0xa0767093a78360ba60b996b7b6a7a895a0944093a7839783ba43a8439843a543a043a341
private theorem box14299_11_gram9_checked : box14299_11_gram9.checkToFrom row14299Orientation.signs (fun _ => false) box14299_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box14299_11_gram9_run (by decide +kernel)

private def box14299_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_11_gram8_right.bind (run row14299Orientation.signs 22 0xa076a783607272a6a895a783a731a231a5909840a830a895a394a194a09470839843a5439143904380434031))).map Grid.toRows)
private def box14299_11_gram10_run0 : Option (Grid 12) := box14299_11_gram10_run0Rows.map Grid.ofRows
private theorem box14299_11_gram10_run0_eq : (box14299_11_gram8_right.bind (run row14299Orientation.signs 22 0xa076a783607272a6a895a783a731a231a5909840a830a895a394a194a09470839843a5439143904380434031)) = box14299_11_gram10_run0 := by decide +kernel

private theorem box14299_11_gram10_run : box14299_11_gram8_right.bind (run row14299Orientation.signs 22 0xa076a783607272a6a895a783a731a231a5909840a830a895a394a194a09470839843a5439143904380434031) = box14299_11_gram10_run0 :=
  box14299_11_gram10_run0_eq

def box14299_11_gram10 : Tree 12 := .close 22 0xa076a783607272a6a895a783a731a231a5909840a830a895a394a194a09470839843a5439143904380434031
private theorem box14299_11_gram10_checked : box14299_11_gram10.checkToFrom row14299Orientation.signs (fun _ => false) box14299_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box14299_11_gram10_run (by decide +kernel)

def box14299_11_gram8 : Tree 12 := .split 3 0x84b0b093b073 3 4 (77724454086017) box14299_11_gram9 box14299_11_gram10
private theorem box14299_11_gram8_checked : box14299_11_gram8.checkToFrom row14299Orientation.signs (fun _ => false) box14299_11_gram7_left = true :=
  Tree.checkToFrom_split_eq box14299_11_gram8_run box14299_11_gram8_left_eq box14299_11_gram8_right_eq box14299_11_gram9_checked box14299_11_gram10_checked

private def box14299_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_11_gram7_right.bind (run row14299Orientation.signs 1 0x87b3))).map Grid.toRows)
private def box14299_11_gram11_run0 : Option (Grid 12) := box14299_11_gram11_run0Rows.map Grid.ofRows
private theorem box14299_11_gram11_run0_eq : (box14299_11_gram7_right.bind (run row14299Orientation.signs 1 0x87b3)) = box14299_11_gram11_run0 := by decide +kernel

private theorem box14299_11_gram11_run : box14299_11_gram7_right.bind (run row14299Orientation.signs 1 0x87b3) = box14299_11_gram11_run0 :=
  box14299_11_gram11_run0_eq

def box14299_11_gram11 : Tree 12 := .close 1 0x87b3
private theorem box14299_11_gram11_checked : box14299_11_gram11.checkToFrom row14299Orientation.signs (fun _ => false) box14299_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box14299_11_gram11_run (by decide +kernel)

def box14299_11_gram7 : Tree 12 := .split 10 0xa895a54343a1a73153985394a194984091434031 3 11 (-62587411084886) box14299_11_gram8 box14299_11_gram11
private theorem box14299_11_gram7_checked : box14299_11_gram7.checkToFrom row14299Orientation.signs (fun _ => false) box14299_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box14299_11_gram7_run box14299_11_gram7_left_eq box14299_11_gram7_right_eq box14299_11_gram8_checked box14299_11_gram11_checked

private def box14299_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_11_gram6_right.bind (run row14299Orientation.signs 32 0xa052a581a871a841a731a2312180327082507230713072a6a276a394a194a094518450848193a7837083a8439843914390438043a2314031a830843072304310a394a194a094708391739143804340314310))).map Grid.toRows)
private def box14299_11_gram12_run0 : Option (Grid 12) := box14299_11_gram12_run0Rows.map Grid.ofRows
private theorem box14299_11_gram12_run0_eq : (box14299_11_gram6_right.bind (run row14299Orientation.signs 32 0xa052a581a871a841a731a2312180327082507230713072a6a276a394a194a094518450848193a7837083a8439843914390438043a2314031a830843072304310a394a194a094708391739143804340314310)) = box14299_11_gram12_run0 := by decide +kernel

private def box14299_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_11_gram12_run0.bind (run row14299Orientation.signs 9 0xa052a581a871a841a731a231218032708250))).map Grid.toRows)
private def box14299_11_gram12_run32 : Option (Grid 12) := box14299_11_gram12_run32Rows.map Grid.ofRows
private theorem box14299_11_gram12_run32_eq : (box14299_11_gram12_run0.bind (run row14299Orientation.signs 9 0xa052a581a871a841a731a231218032708250)) = box14299_11_gram12_run32 := by decide +kernel

private theorem box14299_11_gram12_run : box14299_11_gram6_right.bind (run row14299Orientation.signs 41 0xa052a581a871a841a731a2312180327082507230713072a6a276a394a194a094518450848193a7837083a8439843914390438043a2314031a830843072304310a394a194a094708391739143804340314310) = box14299_11_gram12_run32 :=
  run_from_eq row14299Orientation.signs 32 9 0xa052a581a871a841a731a2312180327082507230713072a6a276a394a194a094518450848193a7837083a8439843914390438043a2314031a830843072304310a394a194a094708391739143804340314310 box14299_11_gram12_run0_eq (box14299_11_gram12_run32_eq)

def box14299_11_gram12 : Tree 12 := .close 41 0xa052a581a871a841a731a2312180327082507230713072a6a276a394a194a094518450848193a7837083a8439843914390438043a2314031a830843072304310a394a194a094708391739143804340314310
private theorem box14299_11_gram12_checked : box14299_11_gram12.checkToFrom row14299Orientation.signs (fun _ => false) box14299_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box14299_11_gram12_run (by decide +kernel)

def box14299_11_gram6 : Tree 12 := .split 19 0x97834031431043a1403198404310a194917397834031984043104031431040314310403143a1 3 4 (96668594882113) box14299_11_gram7 box14299_11_gram12
private theorem box14299_11_gram6_checked : box14299_11_gram6.checkToFrom row14299Orientation.signs (fun _ => false) box14299_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box14299_11_gram6_run box14299_11_gram6_left_eq box14299_11_gram6_right_eq box14299_11_gram7_checked box14299_11_gram12_checked

def box14299_11_gram0 : Tree 12 := .split 13 0x213032102130321021303210213032102130321021303210a093 3 11 (-98586660685314) box14299_11_gram1 box14299_11_gram6
private theorem box14299_11_gram0_checked : box14299_11_gram0.checkToFrom row14299Orientation.signs (fun _ => false) box14299_11_start = true :=
  Tree.checkToFrom_split_eq box14299_11_gram0_run box14299_11_gram0_left_eq box14299_11_gram0_right_eq box14299_11_gram1_checked box14299_11_gram6_checked

def box14299_11 : CoherenceTree 12 := .box box14299_11_gram0

theorem box14299_11_checked : box14299_11.withAngles row14299Pattern row14299Orientation.signs row14299Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14299Pattern) (s := row14299Orientation.signs) (cuts := row14299Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box14299_11_gram0)
    box14299_11_start_eq box14299_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
