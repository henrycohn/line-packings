module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

/-! # Gram checks for row 17503 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_4_gram805_run : box17503_4_gram804_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram804_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram804_left

private def box17503_4_gram805_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram804_left 0 0 1 8 (171556306646228) false).map Grid.toRows)
private def box17503_4_gram805_left : Option (Grid 11) := box17503_4_gram805_leftRows.map Grid.ofRows
private theorem box17503_4_gram805_left_eq : splitChild? row17503Orientation.signs box17503_4_gram804_left 0 0 1 8 (171556306646228) false = box17503_4_gram805_left := by decide +kernel

private def box17503_4_gram805_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram804_left 0 0 1 8 (171556306646228) true).map Grid.toRows)
private def box17503_4_gram805_right : Option (Grid 11) := box17503_4_gram805_rightRows.map Grid.ofRows
private theorem box17503_4_gram805_right_eq : splitChild? row17503Orientation.signs box17503_4_gram804_left 0 0 1 8 (171556306646228) true = box17503_4_gram805_right := by decide +kernel

private def box17503_4_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram805_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_4_gram806_run0 : Option (Grid 11) := box17503_4_gram806_run0Rows.map Grid.ofRows
private theorem box17503_4_gram806_run0_eq : (box17503_4_gram805_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_4_gram806_run0 := by decide +kernel

private theorem box17503_4_gram806_run : box17503_4_gram805_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_4_gram806_run0 :=
  box17503_4_gram806_run0_eq

private def box17503_4_gram806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram806_run0 0 0 1 10 (132287420100097) false).map Grid.toRows)
private def box17503_4_gram806_left : Option (Grid 11) := box17503_4_gram806_leftRows.map Grid.ofRows
private theorem box17503_4_gram806_left_eq : splitChild? row17503Orientation.signs box17503_4_gram806_run0 0 0 1 10 (132287420100097) false = box17503_4_gram806_left := by decide +kernel

private def box17503_4_gram806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram806_run0 0 0 1 10 (132287420100097) true).map Grid.toRows)
private def box17503_4_gram806_right : Option (Grid 11) := box17503_4_gram806_rightRows.map Grid.ofRows
private theorem box17503_4_gram806_right_eq : splitChild? row17503Orientation.signs box17503_4_gram806_run0 0 0 1 10 (132287420100097) true = box17503_4_gram806_right := by decide +kernel

private theorem box17503_4_gram807_run : box17503_4_gram806_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram806_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram806_left

private def box17503_4_gram807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram806_left 0 0 8 10 (-81023708771913) false).map Grid.toRows)
private def box17503_4_gram807_left : Option (Grid 11) := box17503_4_gram807_leftRows.map Grid.ofRows
private theorem box17503_4_gram807_left_eq : splitChild? row17503Orientation.signs box17503_4_gram806_left 0 0 8 10 (-81023708771913) false = box17503_4_gram807_left := by decide +kernel

private def box17503_4_gram807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram806_left 0 0 8 10 (-81023708771913) true).map Grid.toRows)
private def box17503_4_gram807_right : Option (Grid 11) := box17503_4_gram807_rightRows.map Grid.ofRows
private theorem box17503_4_gram807_right_eq : splitChild? row17503Orientation.signs box17503_4_gram806_left 0 0 8 10 (-81023708771913) true = box17503_4_gram807_right := by decide +kernel

private def box17503_4_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram807_left.bind (run row17503Orientation.signs 8 0x53a874a1a371745175a154a1a25175a891a851a884a1))).map Grid.toRows)
private def box17503_4_gram808_run0 : Option (Grid 11) := box17503_4_gram808_run0Rows.map Grid.ofRows
private theorem box17503_4_gram808_run0_eq : (box17503_4_gram807_left.bind (run row17503Orientation.signs 8 0x53a874a1a371745175a154a1a25175a891a851a884a1)) = box17503_4_gram808_run0 := by decide +kernel

private def box17503_4_gram808_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram808_run0.bind (run row17503Orientation.signs 3 0x53a874a1a371))).map Grid.toRows)
private def box17503_4_gram808_run8 : Option (Grid 11) := box17503_4_gram808_run8Rows.map Grid.ofRows
private theorem box17503_4_gram808_run8_eq : (box17503_4_gram808_run0.bind (run row17503Orientation.signs 3 0x53a874a1a371)) = box17503_4_gram808_run8 := by decide +kernel

private theorem box17503_4_gram808_run : box17503_4_gram807_left.bind (run row17503Orientation.signs 11 0x53a874a1a371745175a154a1a25175a891a851a884a1) = box17503_4_gram808_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x53a874a1a371745175a154a1a25175a891a851a884a1 box17503_4_gram808_run0_eq (box17503_4_gram808_run8_eq)

private def box17503_4_gram808_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram808_run8 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram808_left : Option (Grid 11) := box17503_4_gram808_leftRows.map Grid.ofRows
private theorem box17503_4_gram808_left_eq : splitChild? row17503Orientation.signs box17503_4_gram808_run8 0 0 1 8 (159150930339178) false = box17503_4_gram808_left := by decide +kernel

private def box17503_4_gram808_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram808_run8 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram808_right : Option (Grid 11) := box17503_4_gram808_rightRows.map Grid.ofRows
private theorem box17503_4_gram808_right_eq : splitChild? row17503Orientation.signs box17503_4_gram808_run8 0 0 1 8 (159150930339178) true = box17503_4_gram808_right := by decide +kernel

private def box17503_4_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram808_left.bind (run row17503Orientation.signs 8 0x21a772969276a285928597a4954354a193814381725182a0215053a891a851a850a8a9859184954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram809_run0 : Option (Grid 11) := box17503_4_gram809_run0Rows.map Grid.ofRows
private theorem box17503_4_gram809_run0_eq : (box17503_4_gram808_left.bind (run row17503Orientation.signs 8 0x21a772969276a285928597a4954354a193814381725182a0215053a891a851a850a8a9859184954384a1a38193814381a0818031)) = box17503_4_gram809_run0 := by decide +kernel

private def box17503_4_gram809_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram809_run0.bind (run row17503Orientation.signs 8 0x21a772969276a285928597a4954354a193814381725182a0215053a891a851a850a8a985))).map Grid.toRows)
private def box17503_4_gram809_run8 : Option (Grid 11) := box17503_4_gram809_run8Rows.map Grid.ofRows
private theorem box17503_4_gram809_run8_eq : (box17503_4_gram809_run0.bind (run row17503Orientation.signs 8 0x21a772969276a285928597a4954354a193814381725182a0215053a891a851a850a8a985)) = box17503_4_gram809_run8 := by decide +kernel

private def box17503_4_gram809_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram809_run8.bind (run row17503Orientation.signs 8 0x21a772969276a285928597a4954354a193814381))).map Grid.toRows)
private def box17503_4_gram809_run16 : Option (Grid 11) := box17503_4_gram809_run16Rows.map Grid.ofRows
private theorem box17503_4_gram809_run16_eq : (box17503_4_gram809_run8.bind (run row17503Orientation.signs 8 0x21a772969276a285928597a4954354a193814381)) = box17503_4_gram809_run16 := by decide +kernel

private def box17503_4_gram809_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram809_run16.bind (run row17503Orientation.signs 2 0x21a77296))).map Grid.toRows)
private def box17503_4_gram809_run24 : Option (Grid 11) := box17503_4_gram809_run24Rows.map Grid.ofRows
private theorem box17503_4_gram809_run24_eq : (box17503_4_gram809_run16.bind (run row17503Orientation.signs 2 0x21a77296)) = box17503_4_gram809_run24 := by decide +kernel

private theorem box17503_4_gram809_run : box17503_4_gram808_left.bind (run row17503Orientation.signs 26 0x21a772969276a285928597a4954354a193814381725182a0215053a891a851a850a8a9859184954384a1a38193814381a0818031) = box17503_4_gram809_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x21a772969276a285928597a4954354a193814381725182a0215053a891a851a850a8a9859184954384a1a38193814381a0818031 box17503_4_gram809_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x21a772969276a285928597a4954354a193814381725182a0215053a891a851a850a8a985 box17503_4_gram809_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x21a772969276a285928597a4954354a193814381 box17503_4_gram809_run16_eq (box17503_4_gram809_run24_eq)))

def box17503_4_gram809 : Tree 11 := .close 26 0x21a772969276a285928597a4954354a193814381725182a0215053a891a851a850a8a9859184954384a1a38193814381a0818031
private theorem box17503_4_gram809_checked : box17503_4_gram809.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram808_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram809_run (by decide +kernel)

private def box17503_4_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram808_right.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a985a285928597a491a4a94395439381725182a0215091a851a850a8a9859543a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram810_run0 : Option (Grid 11) := box17503_4_gram810_run0Rows.map Grid.ofRows
private theorem box17503_4_gram810_run0_eq : (box17503_4_gram808_right.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a985a285928597a491a4a94395439381725182a0215091a851a850a8a9859543a38193814381a0818031)) = box17503_4_gram810_run0 := by decide +kernel

private def box17503_4_gram810_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram810_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a985a285928597a491a4a94395439381725182a0215091a851a8))).map Grid.toRows)
private def box17503_4_gram810_run8 : Option (Grid 11) := box17503_4_gram810_run8Rows.map Grid.ofRows
private theorem box17503_4_gram810_run8_eq : (box17503_4_gram810_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a985a285928597a491a4a94395439381725182a0215091a851a8)) = box17503_4_gram810_run8 := by decide +kernel

private def box17503_4_gram810_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram810_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a985a285928597a491a4))).map Grid.toRows)
private def box17503_4_gram810_run16 : Option (Grid 11) := box17503_4_gram810_run16Rows.map Grid.ofRows
private theorem box17503_4_gram810_run16_eq : (box17503_4_gram810_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a985a285928597a491a4)) = box17503_4_gram810_run16 := by decide +kernel

private def box17503_4_gram810_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram810_run16.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_4_gram810_run24 : Option (Grid 11) := box17503_4_gram810_run24Rows.map Grid.ofRows
private theorem box17503_4_gram810_run24_eq : (box17503_4_gram810_run16.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_4_gram810_run24 := by decide +kernel

private theorem box17503_4_gram810_run : box17503_4_gram808_right.bind (run row17503Orientation.signs 26 0x321032a921a993a89276a985a285928597a491a4a94395439381725182a0215091a851a850a8a9859543a38193814381a0818031) = box17503_4_gram810_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x321032a921a993a89276a985a285928597a491a4a94395439381725182a0215091a851a850a8a9859543a38193814381a0818031 box17503_4_gram810_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a921a993a89276a985a285928597a491a4a94395439381725182a0215091a851a8 box17503_4_gram810_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a921a993a89276a985a285928597a491a4 box17503_4_gram810_run16_eq (box17503_4_gram810_run24_eq)))

def box17503_4_gram810 : Tree 11 := .close 26 0x321032a921a993a89276a985a285928597a491a4a94395439381725182a0215091a851a850a8a9859543a38193814381a0818031
private theorem box17503_4_gram810_checked : box17503_4_gram810.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram808_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram810_run (by decide +kernel)

def box17503_4_gram808 : Tree 11 := .split 11 0x53a874a1a371745175a154a1a25175a891a851a884a1 1 8 (159150930339178) box17503_4_gram809 box17503_4_gram810
private theorem box17503_4_gram808_checked : box17503_4_gram808.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram807_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram808_run box17503_4_gram808_left_eq box17503_4_gram808_right_eq box17503_4_gram809_checked box17503_4_gram810_checked

private def box17503_4_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram807_right.bind (run row17503Orientation.signs 8 0xa28582a0a28571a4745182a087a575a154a1a081a25175a851a8a083a381))).map Grid.toRows)
private def box17503_4_gram811_run0 : Option (Grid 11) := box17503_4_gram811_run0Rows.map Grid.ofRows
private theorem box17503_4_gram811_run0_eq : (box17503_4_gram807_right.bind (run row17503Orientation.signs 8 0xa28582a0a28571a4745182a087a575a154a1a081a25175a851a8a083a381)) = box17503_4_gram811_run0 := by decide +kernel

private def box17503_4_gram811_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram811_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28571a4745182a087a5))).map Grid.toRows)
private def box17503_4_gram811_run8 : Option (Grid 11) := box17503_4_gram811_run8Rows.map Grid.ofRows
private theorem box17503_4_gram811_run8_eq : (box17503_4_gram811_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28571a4745182a087a5)) = box17503_4_gram811_run8 := by decide +kernel

private theorem box17503_4_gram811_run : box17503_4_gram807_right.bind (run row17503Orientation.signs 15 0xa28582a0a28571a4745182a087a575a154a1a081a25175a851a8a083a381) = box17503_4_gram811_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28571a4745182a087a575a154a1a081a25175a851a8a083a381 box17503_4_gram811_run0_eq (box17503_4_gram811_run8_eq)

private def box17503_4_gram811_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram811_run8 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram811_left : Option (Grid 11) := box17503_4_gram811_leftRows.map Grid.ofRows
private theorem box17503_4_gram811_left_eq : splitChild? row17503Orientation.signs box17503_4_gram811_run8 0 0 1 8 (159150930339178) false = box17503_4_gram811_left := by decide +kernel

private def box17503_4_gram811_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram811_run8 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram811_right : Option (Grid 11) := box17503_4_gram811_rightRows.map Grid.ofRows
private theorem box17503_4_gram811_right_eq : splitChild? row17503Orientation.signs box17503_4_gram811_run8 0 0 1 8 (159150930339178) true = box17503_4_gram811_right := by decide +kernel

private def box17503_4_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram811_left.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725182a021a053a851a89184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_4_gram812_run0 : Option (Grid 11) := box17503_4_gram812_run0Rows.map Grid.ofRows
private theorem box17503_4_gram812_run0_eq : (box17503_4_gram811_left.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725182a021a053a851a89184918387a184a1a3819381a0818031)) = box17503_4_gram812_run0 := by decide +kernel

private def box17503_4_gram812_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram812_run0.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725182a021a053a851a8))).map Grid.toRows)
private def box17503_4_gram812_run8 : Option (Grid 11) := box17503_4_gram812_run8Rows.map Grid.ofRows
private theorem box17503_4_gram812_run8_eq : (box17503_4_gram812_run0.bind (run row17503Orientation.signs 8 0x92769285954354a1978193814381725182a021a053a851a8)) = box17503_4_gram812_run8 := by decide +kernel

private def box17503_4_gram812_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram812_run8.bind (run row17503Orientation.signs 4 0x92769285954354a1))).map Grid.toRows)
private def box17503_4_gram812_run16 : Option (Grid 11) := box17503_4_gram812_run16Rows.map Grid.ofRows
private theorem box17503_4_gram812_run16_eq : (box17503_4_gram812_run8.bind (run row17503Orientation.signs 4 0x92769285954354a1)) = box17503_4_gram812_run16 := by decide +kernel

private theorem box17503_4_gram812_run : box17503_4_gram811_left.bind (run row17503Orientation.signs 20 0x92769285954354a1978193814381725182a021a053a851a89184918387a184a1a3819381a0818031) = box17503_4_gram812_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x92769285954354a1978193814381725182a021a053a851a89184918387a184a1a3819381a0818031 box17503_4_gram812_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x92769285954354a1978193814381725182a021a053a851a8 box17503_4_gram812_run8_eq (box17503_4_gram812_run16_eq))

def box17503_4_gram812 : Tree 11 := .close 20 0x92769285954354a1978193814381725182a021a053a851a89184918387a184a1a3819381a0818031
private theorem box17503_4_gram812_checked : box17503_4_gram812.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram811_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram812_run (by decide +kernel)

private def box17503_4_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram811_right.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a891a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_4_gram813_run0 : Option (Grid 11) := box17503_4_gram813_run0Rows.map Grid.ofRows
private theorem box17503_4_gram813_run0_eq : (box17503_4_gram811_right.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a891a851a850a8918484a1a381a0818031)) = box17503_4_gram813_run0 := by decide +kernel

private def box17503_4_gram813_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram813_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a8))).map Grid.toRows)
private def box17503_4_gram813_run8 : Option (Grid 11) := box17503_4_gram813_run8Rows.map Grid.ofRows
private theorem box17503_4_gram813_run8_eq : (box17503_4_gram813_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a8)) = box17503_4_gram813_run8 := by decide +kernel

private def box17503_4_gram813_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram813_run8.bind (run row17503Orientation.signs 2 0x80949052))).map Grid.toRows)
private def box17503_4_gram813_run16 : Option (Grid 11) := box17503_4_gram813_run16Rows.map Grid.ofRows
private theorem box17503_4_gram813_run16_eq : (box17503_4_gram813_run8.bind (run row17503Orientation.signs 2 0x80949052)) = box17503_4_gram813_run16 := by decide +kernel

private theorem box17503_4_gram813_run : box17503_4_gram811_right.bind (run row17503Orientation.signs 18 0x809490529285954354a193814381408182a053a891a851a850a8918484a1a381a0818031) = box17503_4_gram813_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x809490529285954354a193814381408182a053a891a851a850a8918484a1a381a0818031 box17503_4_gram813_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x809490529285954354a193814381408182a053a8 box17503_4_gram813_run8_eq (box17503_4_gram813_run16_eq))

def box17503_4_gram813 : Tree 11 := .close 18 0x809490529285954354a193814381408182a053a891a851a850a8918484a1a381a0818031
private theorem box17503_4_gram813_checked : box17503_4_gram813.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram811_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram813_run (by decide +kernel)

def box17503_4_gram811 : Tree 11 := .split 15 0xa28582a0a28571a4745182a087a575a154a1a081a25175a851a8a083a381 1 8 (159150930339178) box17503_4_gram812 box17503_4_gram813
private theorem box17503_4_gram811_checked : box17503_4_gram811.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram807_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram811_run box17503_4_gram811_left_eq box17503_4_gram811_right_eq box17503_4_gram812_checked box17503_4_gram813_checked

def box17503_4_gram807 : Tree 11 := .split 0 0x0 8 10 (-81023708771913) box17503_4_gram808 box17503_4_gram811
private theorem box17503_4_gram807_checked : box17503_4_gram807.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram806_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram807_run box17503_4_gram807_left_eq box17503_4_gram807_right_eq box17503_4_gram808_checked box17503_4_gram811_checked

private def box17503_4_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram806_right.bind (run row17503Orientation.signs 3 0x91a451a4a371))).map Grid.toRows)
private def box17503_4_gram814_run0 : Option (Grid 11) := box17503_4_gram814_run0Rows.map Grid.ofRows
private theorem box17503_4_gram814_run0_eq : (box17503_4_gram806_right.bind (run row17503Orientation.signs 3 0x91a451a4a371)) = box17503_4_gram814_run0 := by decide +kernel

private theorem box17503_4_gram814_run : box17503_4_gram806_right.bind (run row17503Orientation.signs 3 0x91a451a4a371) = box17503_4_gram814_run0 :=
  box17503_4_gram814_run0_eq

private def box17503_4_gram814_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram814_run0 0 0 8 10 (-81023708771913) false).map Grid.toRows)
private def box17503_4_gram814_left : Option (Grid 11) := box17503_4_gram814_leftRows.map Grid.ofRows
private theorem box17503_4_gram814_left_eq : splitChild? row17503Orientation.signs box17503_4_gram814_run0 0 0 8 10 (-81023708771913) false = box17503_4_gram814_left := by decide +kernel

private def box17503_4_gram814_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram814_run0 0 0 8 10 (-81023708771913) true).map Grid.toRows)
private def box17503_4_gram814_right : Option (Grid 11) := box17503_4_gram814_rightRows.map Grid.ofRows
private theorem box17503_4_gram814_right_eq : splitChild? row17503Orientation.signs box17503_4_gram814_run0 0 0 8 10 (-81023708771913) true = box17503_4_gram814_right := by decide +kernel

private def box17503_4_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram814_left.bind (run row17503Orientation.signs 6 0x54a1a25153a891a851a884a1))).map Grid.toRows)
private def box17503_4_gram815_run0 : Option (Grid 11) := box17503_4_gram815_run0Rows.map Grid.ofRows
private theorem box17503_4_gram815_run0_eq : (box17503_4_gram814_left.bind (run row17503Orientation.signs 6 0x54a1a25153a891a851a884a1)) = box17503_4_gram815_run0 := by decide +kernel

private theorem box17503_4_gram815_run : box17503_4_gram814_left.bind (run row17503Orientation.signs 6 0x54a1a25153a891a851a884a1) = box17503_4_gram815_run0 :=
  box17503_4_gram815_run0_eq

private def box17503_4_gram815_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram815_run0 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram815_left : Option (Grid 11) := box17503_4_gram815_leftRows.map Grid.ofRows
private theorem box17503_4_gram815_left_eq : splitChild? row17503Orientation.signs box17503_4_gram815_run0 0 0 1 8 (159150930339178) false = box17503_4_gram815_left := by decide +kernel

private def box17503_4_gram815_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram815_run0 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram815_right : Option (Grid 11) := box17503_4_gram815_rightRows.map Grid.ofRows
private theorem box17503_4_gram815_right_eq : splitChild? row17503Orientation.signs box17503_4_gram815_run0 0 0 1 8 (159150930339178) true = box17503_4_gram815_right := by decide +kernel

private def box17503_4_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram815_left.bind (run row17503Orientation.signs 8 0x953292a19381a25121a05120a210321021a9a985a285928591a4a94395439381438182a0215053a891a851a850a8a985954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram816_run0 : Option (Grid 11) := box17503_4_gram816_run0Rows.map Grid.ofRows
private theorem box17503_4_gram816_run0_eq : (box17503_4_gram815_left.bind (run row17503Orientation.signs 8 0x953292a19381a25121a05120a210321021a9a985a285928591a4a94395439381438182a0215053a891a851a850a8a985954384a1a38193814381a0818031)) = box17503_4_gram816_run0 := by decide +kernel

private def box17503_4_gram816_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram816_run0.bind (run row17503Orientation.signs 8 0x953292a19381a25121a05120a210321021a9a985a285928591a4a94395439381438182a0215053a891a851a850a8))).map Grid.toRows)
private def box17503_4_gram816_run8 : Option (Grid 11) := box17503_4_gram816_run8Rows.map Grid.ofRows
private theorem box17503_4_gram816_run8_eq : (box17503_4_gram816_run0.bind (run row17503Orientation.signs 8 0x953292a19381a25121a05120a210321021a9a985a285928591a4a94395439381438182a0215053a891a851a850a8)) = box17503_4_gram816_run8 := by decide +kernel

private def box17503_4_gram816_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram816_run8.bind (run row17503Orientation.signs 8 0x953292a19381a25121a05120a210321021a9a985a285928591a4a9439543))).map Grid.toRows)
private def box17503_4_gram816_run16 : Option (Grid 11) := box17503_4_gram816_run16Rows.map Grid.ofRows
private theorem box17503_4_gram816_run16_eq : (box17503_4_gram816_run8.bind (run row17503Orientation.signs 8 0x953292a19381a25121a05120a210321021a9a985a285928591a4a9439543)) = box17503_4_gram816_run16 := by decide +kernel

private def box17503_4_gram816_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram816_run16.bind (run row17503Orientation.signs 7 0x953292a19381a25121a05120a210))).map Grid.toRows)
private def box17503_4_gram816_run24 : Option (Grid 11) := box17503_4_gram816_run24Rows.map Grid.ofRows
private theorem box17503_4_gram816_run24_eq : (box17503_4_gram816_run16.bind (run row17503Orientation.signs 7 0x953292a19381a25121a05120a210)) = box17503_4_gram816_run24 := by decide +kernel

private theorem box17503_4_gram816_run : box17503_4_gram815_left.bind (run row17503Orientation.signs 31 0x953292a19381a25121a05120a210321021a9a985a285928591a4a94395439381438182a0215053a891a851a850a8a985954384a1a38193814381a0818031) = box17503_4_gram816_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x953292a19381a25121a05120a210321021a9a985a285928591a4a94395439381438182a0215053a891a851a850a8a985954384a1a38193814381a0818031 box17503_4_gram816_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x953292a19381a25121a05120a210321021a9a985a285928591a4a94395439381438182a0215053a891a851a850a8 box17503_4_gram816_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x953292a19381a25121a05120a210321021a9a985a285928591a4a9439543 box17503_4_gram816_run16_eq (box17503_4_gram816_run24_eq)))

def box17503_4_gram816 : Tree 11 := .close 31 0x953292a19381a25121a05120a210321021a9a985a285928591a4a94395439381438182a0215053a891a851a850a8a985954384a1a38193814381a0818031
private theorem box17503_4_gram816_checked : box17503_4_gram816.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram815_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram816_run (by decide +kernel)

private def box17503_4_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram815_right.bind (run row17503Orientation.signs 8 0x931091a4905292a19381a251a941903195a891a8a98591a4a9439543504393814381408191a851a8a985954384a1a381938143818431))).map Grid.toRows)
private def box17503_4_gram817_run0 : Option (Grid 11) := box17503_4_gram817_run0Rows.map Grid.ofRows
private theorem box17503_4_gram817_run0_eq : (box17503_4_gram815_right.bind (run row17503Orientation.signs 8 0x931091a4905292a19381a251a941903195a891a8a98591a4a9439543504393814381408191a851a8a985954384a1a381938143818431)) = box17503_4_gram817_run0 := by decide +kernel

private def box17503_4_gram817_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram817_run0.bind (run row17503Orientation.signs 8 0x931091a4905292a19381a251a941903195a891a8a98591a4a9439543504393814381408191a8))).map Grid.toRows)
private def box17503_4_gram817_run8 : Option (Grid 11) := box17503_4_gram817_run8Rows.map Grid.ofRows
private theorem box17503_4_gram817_run8_eq : (box17503_4_gram817_run0.bind (run row17503Orientation.signs 8 0x931091a4905292a19381a251a941903195a891a8a98591a4a9439543504393814381408191a8)) = box17503_4_gram817_run8 := by decide +kernel

private def box17503_4_gram817_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram817_run8.bind (run row17503Orientation.signs 8 0x931091a4905292a19381a251a941903195a891a8a985))).map Grid.toRows)
private def box17503_4_gram817_run16 : Option (Grid 11) := box17503_4_gram817_run16Rows.map Grid.ofRows
private theorem box17503_4_gram817_run16_eq : (box17503_4_gram817_run8.bind (run row17503Orientation.signs 8 0x931091a4905292a19381a251a941903195a891a8a985)) = box17503_4_gram817_run16 := by decide +kernel

private def box17503_4_gram817_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram817_run16.bind (run row17503Orientation.signs 3 0x931091a49052))).map Grid.toRows)
private def box17503_4_gram817_run24 : Option (Grid 11) := box17503_4_gram817_run24Rows.map Grid.ofRows
private theorem box17503_4_gram817_run24_eq : (box17503_4_gram817_run16.bind (run row17503Orientation.signs 3 0x931091a49052)) = box17503_4_gram817_run24 := by decide +kernel

private theorem box17503_4_gram817_run : box17503_4_gram815_right.bind (run row17503Orientation.signs 27 0x931091a4905292a19381a251a941903195a891a8a98591a4a9439543504393814381408191a851a8a985954384a1a381938143818431) = box17503_4_gram817_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x931091a4905292a19381a251a941903195a891a8a98591a4a9439543504393814381408191a851a8a985954384a1a381938143818431 box17503_4_gram817_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x931091a4905292a19381a251a941903195a891a8a98591a4a9439543504393814381408191a8 box17503_4_gram817_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x931091a4905292a19381a251a941903195a891a8a985 box17503_4_gram817_run16_eq (box17503_4_gram817_run24_eq)))

def box17503_4_gram817 : Tree 11 := .close 27 0x931091a4905292a19381a251a941903195a891a8a98591a4a9439543504393814381408191a851a8a985954384a1a381938143818431
private theorem box17503_4_gram817_checked : box17503_4_gram817.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram815_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram817_run (by decide +kernel)

def box17503_4_gram815 : Tree 11 := .split 6 0x54a1a25153a891a851a884a1 1 8 (159150930339178) box17503_4_gram816 box17503_4_gram817
private theorem box17503_4_gram815_checked : box17503_4_gram815.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram814_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram815_run box17503_4_gram815_left_eq box17503_4_gram815_right_eq box17503_4_gram816_checked box17503_4_gram817_checked

private def box17503_4_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram814_right.bind (run row17503Orientation.signs 6 0x54a1a25153a891a851a884a1))).map Grid.toRows)
private def box17503_4_gram818_run0 : Option (Grid 11) := box17503_4_gram818_run0Rows.map Grid.ofRows
private theorem box17503_4_gram818_run0_eq : (box17503_4_gram814_right.bind (run row17503Orientation.signs 6 0x54a1a25153a891a851a884a1)) = box17503_4_gram818_run0 := by decide +kernel

private theorem box17503_4_gram818_run : box17503_4_gram814_right.bind (run row17503Orientation.signs 6 0x54a1a25153a891a851a884a1) = box17503_4_gram818_run0 :=
  box17503_4_gram818_run0_eq

private def box17503_4_gram818_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram818_run0 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram818_left : Option (Grid 11) := box17503_4_gram818_leftRows.map Grid.ofRows
private theorem box17503_4_gram818_left_eq : splitChild? row17503Orientation.signs box17503_4_gram818_run0 0 0 1 8 (159150930339178) false = box17503_4_gram818_left := by decide +kernel

private def box17503_4_gram818_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram818_run0 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram818_right : Option (Grid 11) := box17503_4_gram818_rightRows.map Grid.ofRows
private theorem box17503_4_gram818_right_eq : splitChild? row17503Orientation.signs box17503_4_gram818_run0 0 0 1 8 (159150930339178) true = box17503_4_gram818_right := by decide +kernel

private def box17503_4_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram818_left.bind (run row17503Orientation.signs 8 0x953292a1a25121305120321032a921a995a893a8a985a285928591a4a943438182a0215095a893a853a851a850a8a985a943954384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram819_run0 : Option (Grid 11) := box17503_4_gram819_run0Rows.map Grid.ofRows
private theorem box17503_4_gram819_run0_eq : (box17503_4_gram818_left.bind (run row17503Orientation.signs 8 0x953292a1a25121305120321032a921a995a893a8a985a285928591a4a943438182a0215095a893a853a851a850a8a985a943954384a1a981a38193814381a0818031)) = box17503_4_gram819_run0 := by decide +kernel

private def box17503_4_gram819_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram819_run0.bind (run row17503Orientation.signs 8 0x953292a1a25121305120321032a921a995a893a8a985a285928591a4a943438182a0215095a893a853a851a850a8a985a943))).map Grid.toRows)
private def box17503_4_gram819_run8 : Option (Grid 11) := box17503_4_gram819_run8Rows.map Grid.ofRows
private theorem box17503_4_gram819_run8_eq : (box17503_4_gram819_run0.bind (run row17503Orientation.signs 8 0x953292a1a25121305120321032a921a995a893a8a985a285928591a4a943438182a0215095a893a853a851a850a8a985a943)) = box17503_4_gram819_run8 := by decide +kernel

private def box17503_4_gram819_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram819_run8.bind (run row17503Orientation.signs 8 0x953292a1a25121305120321032a921a995a893a8a985a285928591a4a943438182a0))).map Grid.toRows)
private def box17503_4_gram819_run16 : Option (Grid 11) := box17503_4_gram819_run16Rows.map Grid.ofRows
private theorem box17503_4_gram819_run16_eq : (box17503_4_gram819_run8.bind (run row17503Orientation.signs 8 0x953292a1a25121305120321032a921a995a893a8a985a285928591a4a943438182a0)) = box17503_4_gram819_run16 := by decide +kernel

private def box17503_4_gram819_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram819_run16.bind (run row17503Orientation.signs 8 0x953292a1a25121305120321032a921a995a8))).map Grid.toRows)
private def box17503_4_gram819_run24 : Option (Grid 11) := box17503_4_gram819_run24Rows.map Grid.ofRows
private theorem box17503_4_gram819_run24_eq : (box17503_4_gram819_run16.bind (run row17503Orientation.signs 8 0x953292a1a25121305120321032a921a995a8)) = box17503_4_gram819_run24 := by decide +kernel

private def box17503_4_gram819_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram819_run24.bind (run row17503Orientation.signs 1 0x9532))).map Grid.toRows)
private def box17503_4_gram819_run32 : Option (Grid 11) := box17503_4_gram819_run32Rows.map Grid.ofRows
private theorem box17503_4_gram819_run32_eq : (box17503_4_gram819_run24.bind (run row17503Orientation.signs 1 0x9532)) = box17503_4_gram819_run32 := by decide +kernel

private theorem box17503_4_gram819_run : box17503_4_gram818_left.bind (run row17503Orientation.signs 33 0x953292a1a25121305120321032a921a995a893a8a985a285928591a4a943438182a0215095a893a853a851a850a8a985a943954384a1a981a38193814381a0818031) = box17503_4_gram819_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x953292a1a25121305120321032a921a995a893a8a985a285928591a4a943438182a0215095a893a853a851a850a8a985a943954384a1a981a38193814381a0818031 box17503_4_gram819_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x953292a1a25121305120321032a921a995a893a8a985a285928591a4a943438182a0215095a893a853a851a850a8a985a943 box17503_4_gram819_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x953292a1a25121305120321032a921a995a893a8a985a285928591a4a943438182a0 box17503_4_gram819_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x953292a1a25121305120321032a921a995a8 box17503_4_gram819_run24_eq (box17503_4_gram819_run32_eq))))

def box17503_4_gram819 : Tree 11 := .close 33 0x953292a1a25121305120321032a921a995a893a8a985a285928591a4a943438182a0215095a893a853a851a850a8a985a943954384a1a981a38193814381a0818031
private theorem box17503_4_gram819_checked : box17503_4_gram819.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram818_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram819_run (by decide +kernel)

private def box17503_4_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram818_right.bind (run row17503Orientation.signs 8 0x9052953292a190a19381908121a0a210321021a995a891a8a285928591a4a943438182a0215093a850a8a985a943954384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram820_run0 : Option (Grid 11) := box17503_4_gram820_run0Rows.map Grid.ofRows
private theorem box17503_4_gram820_run0_eq : (box17503_4_gram818_right.bind (run row17503Orientation.signs 8 0x9052953292a190a19381908121a0a210321021a995a891a8a285928591a4a943438182a0215093a850a8a985a943954384a1a981a38193814381a0818031)) = box17503_4_gram820_run0 := by decide +kernel

private def box17503_4_gram820_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram820_run0.bind (run row17503Orientation.signs 8 0x9052953292a190a19381908121a0a210321021a995a891a8a285928591a4a943438182a0215093a850a8a985a943))).map Grid.toRows)
private def box17503_4_gram820_run8 : Option (Grid 11) := box17503_4_gram820_run8Rows.map Grid.ofRows
private theorem box17503_4_gram820_run8_eq : (box17503_4_gram820_run0.bind (run row17503Orientation.signs 8 0x9052953292a190a19381908121a0a210321021a995a891a8a285928591a4a943438182a0215093a850a8a985a943)) = box17503_4_gram820_run8 := by decide +kernel

private def box17503_4_gram820_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram820_run8.bind (run row17503Orientation.signs 8 0x9052953292a190a19381908121a0a210321021a995a891a8a285928591a4))).map Grid.toRows)
private def box17503_4_gram820_run16 : Option (Grid 11) := box17503_4_gram820_run16Rows.map Grid.ofRows
private theorem box17503_4_gram820_run16_eq : (box17503_4_gram820_run8.bind (run row17503Orientation.signs 8 0x9052953292a190a19381908121a0a210321021a995a891a8a285928591a4)) = box17503_4_gram820_run16 := by decide +kernel

private def box17503_4_gram820_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram820_run16.bind (run row17503Orientation.signs 7 0x9052953292a190a19381908121a0))).map Grid.toRows)
private def box17503_4_gram820_run24 : Option (Grid 11) := box17503_4_gram820_run24Rows.map Grid.ofRows
private theorem box17503_4_gram820_run24_eq : (box17503_4_gram820_run16.bind (run row17503Orientation.signs 7 0x9052953292a190a19381908121a0)) = box17503_4_gram820_run24 := by decide +kernel

private theorem box17503_4_gram820_run : box17503_4_gram818_right.bind (run row17503Orientation.signs 31 0x9052953292a190a19381908121a0a210321021a995a891a8a285928591a4a943438182a0215093a850a8a985a943954384a1a981a38193814381a0818031) = box17503_4_gram820_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x9052953292a190a19381908121a0a210321021a995a891a8a285928591a4a943438182a0215093a850a8a985a943954384a1a981a38193814381a0818031 box17503_4_gram820_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x9052953292a190a19381908121a0a210321021a995a891a8a285928591a4a943438182a0215093a850a8a985a943 box17503_4_gram820_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x9052953292a190a19381908121a0a210321021a995a891a8a285928591a4 box17503_4_gram820_run16_eq (box17503_4_gram820_run24_eq)))

def box17503_4_gram820 : Tree 11 := .close 31 0x9052953292a190a19381908121a0a210321021a995a891a8a285928591a4a943438182a0215093a850a8a985a943954384a1a981a38193814381a0818031
private theorem box17503_4_gram820_checked : box17503_4_gram820.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram818_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram820_run (by decide +kernel)

def box17503_4_gram818 : Tree 11 := .split 6 0x54a1a25153a891a851a884a1 1 8 (159150930339178) box17503_4_gram819 box17503_4_gram820
private theorem box17503_4_gram818_checked : box17503_4_gram818.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram814_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram818_run box17503_4_gram818_left_eq box17503_4_gram818_right_eq box17503_4_gram819_checked box17503_4_gram820_checked

def box17503_4_gram814 : Tree 11 := .split 3 0x91a451a4a371 8 10 (-81023708771913) box17503_4_gram815 box17503_4_gram818
private theorem box17503_4_gram814_checked : box17503_4_gram814.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram806_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram814_run box17503_4_gram814_left_eq box17503_4_gram814_right_eq box17503_4_gram815_checked box17503_4_gram818_checked

def box17503_4_gram806 : Tree 11 := .split 1 0x8031 1 10 (132287420100097) box17503_4_gram807 box17503_4_gram814
private theorem box17503_4_gram806_checked : box17503_4_gram806.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram805_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram806_run box17503_4_gram806_left_eq box17503_4_gram806_right_eq box17503_4_gram807_checked box17503_4_gram814_checked

private def box17503_4_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram805_right.bind (run row17503Orientation.signs 2 0x84318031))).map Grid.toRows)
private def box17503_4_gram821_run0 : Option (Grid 11) := box17503_4_gram821_run0Rows.map Grid.ofRows
private theorem box17503_4_gram821_run0_eq : (box17503_4_gram805_right.bind (run row17503Orientation.signs 2 0x84318031)) = box17503_4_gram821_run0 := by decide +kernel

private theorem box17503_4_gram821_run : box17503_4_gram805_right.bind (run row17503Orientation.signs 2 0x84318031) = box17503_4_gram821_run0 :=
  box17503_4_gram821_run0_eq

private def box17503_4_gram821_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram821_run0 0 0 1 10 (132287420100097) false).map Grid.toRows)
private def box17503_4_gram821_left : Option (Grid 11) := box17503_4_gram821_leftRows.map Grid.ofRows
private theorem box17503_4_gram821_left_eq : splitChild? row17503Orientation.signs box17503_4_gram821_run0 0 0 1 10 (132287420100097) false = box17503_4_gram821_left := by decide +kernel

private def box17503_4_gram821_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram821_run0 0 0 1 10 (132287420100097) true).map Grid.toRows)
private def box17503_4_gram821_right : Option (Grid 11) := box17503_4_gram821_rightRows.map Grid.ofRows
private theorem box17503_4_gram821_right_eq : splitChild? row17503Orientation.signs box17503_4_gram821_run0 0 0 1 10 (132287420100097) true = box17503_4_gram821_right := by decide +kernel

private def box17503_4_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram821_left.bind (run row17503Orientation.signs 2 0x84a1a371))).map Grid.toRows)
private def box17503_4_gram822_run0 : Option (Grid 11) := box17503_4_gram822_run0Rows.map Grid.ofRows
private theorem box17503_4_gram822_run0_eq : (box17503_4_gram821_left.bind (run row17503Orientation.signs 2 0x84a1a371)) = box17503_4_gram822_run0 := by decide +kernel

private theorem box17503_4_gram822_run : box17503_4_gram821_left.bind (run row17503Orientation.signs 2 0x84a1a371) = box17503_4_gram822_run0 :=
  box17503_4_gram822_run0_eq

private def box17503_4_gram822_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram822_run0 0 0 8 10 (-81023708771913) false).map Grid.toRows)
private def box17503_4_gram822_left : Option (Grid 11) := box17503_4_gram822_leftRows.map Grid.ofRows
private theorem box17503_4_gram822_left_eq : splitChild? row17503Orientation.signs box17503_4_gram822_run0 0 0 8 10 (-81023708771913) false = box17503_4_gram822_left := by decide +kernel

private def box17503_4_gram822_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram822_run0 0 0 8 10 (-81023708771913) true).map Grid.toRows)
private def box17503_4_gram822_right : Option (Grid 11) := box17503_4_gram822_rightRows.map Grid.ofRows
private theorem box17503_4_gram822_right_eq : splitChild? row17503Orientation.signs box17503_4_gram822_run0 0 0 8 10 (-81023708771913) true = box17503_4_gram822_right := by decide +kernel

private def box17503_4_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram822_left.bind (run row17503Orientation.signs 8 0x319091309310905295a893a85098905292a1a391a941903195a891a4a94191a8a98595a8954354a193814381a251a941503153a891a851a8))).map Grid.toRows)
private def box17503_4_gram823_run0 : Option (Grid 11) := box17503_4_gram823_run0Rows.map Grid.ofRows
private theorem box17503_4_gram823_run0_eq : (box17503_4_gram822_left.bind (run row17503Orientation.signs 8 0x319091309310905295a893a85098905292a1a391a941903195a891a4a94191a8a98595a8954354a193814381a251a941503153a891a851a8)) = box17503_4_gram823_run0 := by decide +kernel

private def box17503_4_gram823_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram823_run0.bind (run row17503Orientation.signs 8 0x319091309310905295a893a85098905292a1a391a941903195a891a4a94191a8a98595a8954354a1))).map Grid.toRows)
private def box17503_4_gram823_run8 : Option (Grid 11) := box17503_4_gram823_run8Rows.map Grid.ofRows
private theorem box17503_4_gram823_run8_eq : (box17503_4_gram823_run0.bind (run row17503Orientation.signs 8 0x319091309310905295a893a85098905292a1a391a941903195a891a4a94191a8a98595a8954354a1)) = box17503_4_gram823_run8 := by decide +kernel

private def box17503_4_gram823_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram823_run8.bind (run row17503Orientation.signs 8 0x319091309310905295a893a85098905292a1a391a9419031))).map Grid.toRows)
private def box17503_4_gram823_run16 : Option (Grid 11) := box17503_4_gram823_run16Rows.map Grid.ofRows
private theorem box17503_4_gram823_run16_eq : (box17503_4_gram823_run8.bind (run row17503Orientation.signs 8 0x319091309310905295a893a85098905292a1a391a9419031)) = box17503_4_gram823_run16 := by decide +kernel

private def box17503_4_gram823_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram823_run16.bind (run row17503Orientation.signs 4 0x3190913093109052))).map Grid.toRows)
private def box17503_4_gram823_run24 : Option (Grid 11) := box17503_4_gram823_run24Rows.map Grid.ofRows
private theorem box17503_4_gram823_run24_eq : (box17503_4_gram823_run16.bind (run row17503Orientation.signs 4 0x3190913093109052)) = box17503_4_gram823_run24 := by decide +kernel

private theorem box17503_4_gram823_run : box17503_4_gram822_left.bind (run row17503Orientation.signs 28 0x319091309310905295a893a85098905292a1a391a941903195a891a4a94191a8a98595a8954354a193814381a251a941503153a891a851a8) = box17503_4_gram823_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x319091309310905295a893a85098905292a1a391a941903195a891a4a94191a8a98595a8954354a193814381a251a941503153a891a851a8 box17503_4_gram823_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x319091309310905295a893a85098905292a1a391a941903195a891a4a94191a8a98595a8954354a1 box17503_4_gram823_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x319091309310905295a893a85098905292a1a391a9419031 box17503_4_gram823_run16_eq (box17503_4_gram823_run24_eq)))

def box17503_4_gram823 : Tree 11 := .close 28 0x319091309310905295a893a85098905292a1a391a941903195a891a4a94191a8a98595a8954354a193814381a251a941503153a891a851a8
private theorem box17503_4_gram823_checked : box17503_4_gram823.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram822_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram823_run (by decide +kernel)

private def box17503_4_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram822_right.bind (run row17503Orientation.signs 5 0x54a1a94153a891a851a8))).map Grid.toRows)
private def box17503_4_gram824_run0 : Option (Grid 11) := box17503_4_gram824_run0Rows.map Grid.ofRows
private theorem box17503_4_gram824_run0_eq : (box17503_4_gram822_right.bind (run row17503Orientation.signs 5 0x54a1a94153a891a851a8)) = box17503_4_gram824_run0 := by decide +kernel

private theorem box17503_4_gram824_run : box17503_4_gram822_right.bind (run row17503Orientation.signs 5 0x54a1a94153a891a851a8) = box17503_4_gram824_run0 :=
  box17503_4_gram824_run0_eq

private def box17503_4_gram824_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram824_run0 0 0 1 8 (183961682953278) false).map Grid.toRows)
private def box17503_4_gram824_left : Option (Grid 11) := box17503_4_gram824_leftRows.map Grid.ofRows
private theorem box17503_4_gram824_left_eq : splitChild? row17503Orientation.signs box17503_4_gram824_run0 0 0 1 8 (183961682953278) false = box17503_4_gram824_left := by decide +kernel

private def box17503_4_gram824_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram824_run0 0 0 1 8 (183961682953278) true).map Grid.toRows)
private def box17503_4_gram824_right : Option (Grid 11) := box17503_4_gram824_rightRows.map Grid.ofRows
private theorem box17503_4_gram824_right_eq : splitChild? row17503Orientation.signs box17503_4_gram824_run0 0 0 1 8 (183961682953278) true = box17503_4_gram824_right := by decide +kernel

private def box17503_4_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram824_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a28591a4a94397a1725182a021a093a8a98591a4a943954375a14381a25151a8a985954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram825_run0 : Option (Grid 11) := box17503_4_gram825_run0Rows.map Grid.ofRows
private theorem box17503_4_gram825_run0_eq : (box17503_4_gram824_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a28591a4a94397a1725182a021a093a8a98591a4a943954375a14381a25151a8a985954384a1a38193814381a0818031)) = box17503_4_gram825_run0 := by decide +kernel

private def box17503_4_gram825_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram825_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a28591a4a94397a1725182a021a093a8a98591a4a943954375a14381a25151a8))).map Grid.toRows)
private def box17503_4_gram825_run8 : Option (Grid 11) := box17503_4_gram825_run8Rows.map Grid.ofRows
private theorem box17503_4_gram825_run8_eq : (box17503_4_gram825_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a28591a4a94397a1725182a021a093a8a98591a4a943954375a14381a25151a8)) = box17503_4_gram825_run8 := by decide +kernel

private def box17503_4_gram825_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram825_run8.bind (run row17503Orientation.signs 8 0x321032a921a99276a28591a4a94397a1725182a021a093a8))).map Grid.toRows)
private def box17503_4_gram825_run16 : Option (Grid 11) := box17503_4_gram825_run16Rows.map Grid.ofRows
private theorem box17503_4_gram825_run16_eq : (box17503_4_gram825_run8.bind (run row17503Orientation.signs 8 0x321032a921a99276a28591a4a94397a1725182a021a093a8)) = box17503_4_gram825_run16 := by decide +kernel

private def box17503_4_gram825_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram825_run16.bind (run row17503Orientation.signs 4 0x321032a921a99276))).map Grid.toRows)
private def box17503_4_gram825_run24 : Option (Grid 11) := box17503_4_gram825_run24Rows.map Grid.ofRows
private theorem box17503_4_gram825_run24_eq : (box17503_4_gram825_run16.bind (run row17503Orientation.signs 4 0x321032a921a99276)) = box17503_4_gram825_run24 := by decide +kernel

private theorem box17503_4_gram825_run : box17503_4_gram824_left.bind (run row17503Orientation.signs 28 0x321032a921a99276a28591a4a94397a1725182a021a093a8a98591a4a943954375a14381a25151a8a985954384a1a38193814381a0818031) = box17503_4_gram825_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x321032a921a99276a28591a4a94397a1725182a021a093a8a98591a4a943954375a14381a25151a8a985954384a1a38193814381a0818031 box17503_4_gram825_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x321032a921a99276a28591a4a94397a1725182a021a093a8a98591a4a943954375a14381a25151a8 box17503_4_gram825_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a99276a28591a4a94397a1725182a021a093a8 box17503_4_gram825_run16_eq (box17503_4_gram825_run24_eq)))

def box17503_4_gram825 : Tree 11 := .close 28 0x321032a921a99276a28591a4a94397a1725182a021a093a8a98591a4a943954375a14381a25151a8a985954384a1a38193814381a0818031
private theorem box17503_4_gram825_checked : box17503_4_gram825.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram824_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram825_run (by decide +kernel)

private def box17503_4_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram824_right.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391a251a941903195a891a4a94191a8a98591a495a851a850a8a985a9439543504340a1a38193814381a0818431))).map Grid.toRows)
private def box17503_4_gram826_run0 : Option (Grid 11) := box17503_4_gram826_run0Rows.map Grid.ofRows
private theorem box17503_4_gram826_run0_eq : (box17503_4_gram824_right.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391a251a941903195a891a4a94191a8a98591a495a851a850a8a985a9439543504340a1a38193814381a0818431)) = box17503_4_gram826_run0 := by decide +kernel

private def box17503_4_gram826_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram826_run0.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391a251a941903195a891a4a94191a8a98591a495a851a850a8a985a943))).map Grid.toRows)
private def box17503_4_gram826_run8 : Option (Grid 11) := box17503_4_gram826_run8Rows.map Grid.ofRows
private theorem box17503_4_gram826_run8_eq : (box17503_4_gram826_run0.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391a251a941903195a891a4a94191a8a98591a495a851a850a8a985a943)) = box17503_4_gram826_run8 := by decide +kernel

private def box17503_4_gram826_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram826_run8.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391a251a941903195a891a4a941))).map Grid.toRows)
private def box17503_4_gram826_run16 : Option (Grid 11) := box17503_4_gram826_run16Rows.map Grid.ofRows
private theorem box17503_4_gram826_run16_eq : (box17503_4_gram826_run8.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391a251a941903195a891a4a941)) = box17503_4_gram826_run16 := by decide +kernel

private def box17503_4_gram826_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram826_run16.bind (run row17503Orientation.signs 3 0x931093a89052))).map Grid.toRows)
private def box17503_4_gram826_run24 : Option (Grid 11) := box17503_4_gram826_run24Rows.map Grid.ofRows
private theorem box17503_4_gram826_run24_eq : (box17503_4_gram826_run16.bind (run row17503Orientation.signs 3 0x931093a89052)) = box17503_4_gram826_run24 := by decide +kernel

private theorem box17503_4_gram826_run : box17503_4_gram824_right.bind (run row17503Orientation.signs 27 0x931093a8905292a1a391a251a941903195a891a4a94191a8a98591a495a851a850a8a985a9439543504340a1a38193814381a0818431) = box17503_4_gram826_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x931093a8905292a1a391a251a941903195a891a4a94191a8a98591a495a851a850a8a985a9439543504340a1a38193814381a0818431 box17503_4_gram826_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x931093a8905292a1a391a251a941903195a891a4a94191a8a98591a495a851a850a8a985a943 box17503_4_gram826_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x931093a8905292a1a391a251a941903195a891a4a941 box17503_4_gram826_run16_eq (box17503_4_gram826_run24_eq)))

def box17503_4_gram826 : Tree 11 := .close 27 0x931093a8905292a1a391a251a941903195a891a4a94191a8a98591a495a851a850a8a985a9439543504340a1a38193814381a0818431
private theorem box17503_4_gram826_checked : box17503_4_gram826.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram824_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram826_run (by decide +kernel)

def box17503_4_gram824 : Tree 11 := .split 5 0x54a1a94153a891a851a8 1 8 (183961682953278) box17503_4_gram825 box17503_4_gram826
private theorem box17503_4_gram824_checked : box17503_4_gram824.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram822_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram824_run box17503_4_gram824_left_eq box17503_4_gram824_right_eq box17503_4_gram825_checked box17503_4_gram826_checked

def box17503_4_gram822 : Tree 11 := .split 2 0x84a1a371 8 10 (-81023708771913) box17503_4_gram823 box17503_4_gram824
private theorem box17503_4_gram822_checked : box17503_4_gram822.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram821_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram822_run box17503_4_gram822_left_eq box17503_4_gram822_right_eq box17503_4_gram823_checked box17503_4_gram824_checked

private def box17503_4_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram821_right.bind (run row17503Orientation.signs 8 0x954354a193814381a94153a891a851a891a451a484a1a081a371))).map Grid.toRows)
private def box17503_4_gram827_run0 : Option (Grid 11) := box17503_4_gram827_run0Rows.map Grid.ofRows
private theorem box17503_4_gram827_run0_eq : (box17503_4_gram821_right.bind (run row17503Orientation.signs 8 0x954354a193814381a94153a891a851a891a451a484a1a081a371)) = box17503_4_gram827_run0 := by decide +kernel

private def box17503_4_gram827_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram827_run0.bind (run row17503Orientation.signs 5 0x954354a193814381a941))).map Grid.toRows)
private def box17503_4_gram827_run8 : Option (Grid 11) := box17503_4_gram827_run8Rows.map Grid.ofRows
private theorem box17503_4_gram827_run8_eq : (box17503_4_gram827_run0.bind (run row17503Orientation.signs 5 0x954354a193814381a941)) = box17503_4_gram827_run8 := by decide +kernel

private theorem box17503_4_gram827_run : box17503_4_gram821_right.bind (run row17503Orientation.signs 13 0x954354a193814381a94153a891a851a891a451a484a1a081a371) = box17503_4_gram827_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x954354a193814381a94153a891a851a891a451a484a1a081a371 box17503_4_gram827_run0_eq (box17503_4_gram827_run8_eq)

private def box17503_4_gram827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram827_run8 0 0 8 10 (-81023708771913) false).map Grid.toRows)
private def box17503_4_gram827_left : Option (Grid 11) := box17503_4_gram827_leftRows.map Grid.ofRows
private theorem box17503_4_gram827_left_eq : splitChild? row17503Orientation.signs box17503_4_gram827_run8 0 0 8 10 (-81023708771913) false = box17503_4_gram827_left := by decide +kernel

private def box17503_4_gram827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram827_run8 0 0 8 10 (-81023708771913) true).map Grid.toRows)
private def box17503_4_gram827_right : Option (Grid 11) := box17503_4_gram827_rightRows.map Grid.ofRows
private theorem box17503_4_gram827_right_eq : splitChild? row17503Orientation.signs box17503_4_gram827_run8 0 0 8 10 (-81023708771913) true = box17503_4_gram827_right := by decide +kernel

private def box17503_4_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram827_left.bind (run row17503Orientation.signs 8 0x1093905292a19381a251903181a995a851a8a19891a4a94191a8a98595a850a850a1a081))).map Grid.toRows)
private def box17503_4_gram828_run0 : Option (Grid 11) := box17503_4_gram828_run0Rows.map Grid.ofRows
private theorem box17503_4_gram828_run0_eq : (box17503_4_gram827_left.bind (run row17503Orientation.signs 8 0x1093905292a19381a251903181a995a851a8a19891a4a94191a8a98595a850a850a1a081)) = box17503_4_gram828_run0 := by decide +kernel

private def box17503_4_gram828_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram828_run0.bind (run row17503Orientation.signs 8 0x1093905292a19381a251903181a995a851a8a198))).map Grid.toRows)
private def box17503_4_gram828_run8 : Option (Grid 11) := box17503_4_gram828_run8Rows.map Grid.ofRows
private theorem box17503_4_gram828_run8_eq : (box17503_4_gram828_run0.bind (run row17503Orientation.signs 8 0x1093905292a19381a251903181a995a851a8a198)) = box17503_4_gram828_run8 := by decide +kernel

private def box17503_4_gram828_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram828_run8.bind (run row17503Orientation.signs 2 0x10939052))).map Grid.toRows)
private def box17503_4_gram828_run16 : Option (Grid 11) := box17503_4_gram828_run16Rows.map Grid.ofRows
private theorem box17503_4_gram828_run16_eq : (box17503_4_gram828_run8.bind (run row17503Orientation.signs 2 0x10939052)) = box17503_4_gram828_run16 := by decide +kernel

private theorem box17503_4_gram828_run : box17503_4_gram827_left.bind (run row17503Orientation.signs 18 0x1093905292a19381a251903181a995a851a8a19891a4a94191a8a98595a850a850a1a081) = box17503_4_gram828_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x1093905292a19381a251903181a995a851a8a19891a4a94191a8a98595a850a850a1a081 box17503_4_gram828_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x1093905292a19381a251903181a995a851a8a198 box17503_4_gram828_run8_eq (box17503_4_gram828_run16_eq))

def box17503_4_gram828 : Tree 11 := .close 18 0x1093905292a19381a251903181a995a851a8a19891a4a94191a8a98595a850a850a1a081
private theorem box17503_4_gram828_checked : box17503_4_gram828.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram827_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram828_run (by decide +kernel)

private def box17503_4_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram827_right.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391a941903195a891a4a94191a850a8a985a251503195a851a8))).map Grid.toRows)
private def box17503_4_gram829_run0 : Option (Grid 11) := box17503_4_gram829_run0Rows.map Grid.ofRows
private theorem box17503_4_gram829_run0_eq : (box17503_4_gram827_right.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391a941903195a891a4a94191a850a8a985a251503195a851a8)) = box17503_4_gram829_run0 := by decide +kernel

private def box17503_4_gram829_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram829_run0.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391a941903195a891a4))).map Grid.toRows)
private def box17503_4_gram829_run8 : Option (Grid 11) := box17503_4_gram829_run8Rows.map Grid.ofRows
private theorem box17503_4_gram829_run8_eq : (box17503_4_gram829_run0.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391a941903195a891a4)) = box17503_4_gram829_run8 := by decide +kernel

private def box17503_4_gram829_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram829_run8.bind (run row17503Orientation.signs 1 0x9310))).map Grid.toRows)
private def box17503_4_gram829_run16 : Option (Grid 11) := box17503_4_gram829_run16Rows.map Grid.ofRows
private theorem box17503_4_gram829_run16_eq : (box17503_4_gram829_run8.bind (run row17503Orientation.signs 1 0x9310)) = box17503_4_gram829_run16 := by decide +kernel

private theorem box17503_4_gram829_run : box17503_4_gram827_right.bind (run row17503Orientation.signs 17 0x931093a8905292a1a391a941903195a891a4a94191a850a8a985a251503195a851a8) = box17503_4_gram829_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x931093a8905292a1a391a941903195a891a4a94191a850a8a985a251503195a851a8 box17503_4_gram829_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x931093a8905292a1a391a941903195a891a4 box17503_4_gram829_run8_eq (box17503_4_gram829_run16_eq))

def box17503_4_gram829 : Tree 11 := .close 17 0x931093a8905292a1a391a941903195a891a4a94191a850a8a985a251503195a851a8
private theorem box17503_4_gram829_checked : box17503_4_gram829.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram827_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram829_run (by decide +kernel)

def box17503_4_gram827 : Tree 11 := .split 13 0x954354a193814381a94153a891a851a891a451a484a1a081a371 8 10 (-81023708771913) box17503_4_gram828 box17503_4_gram829
private theorem box17503_4_gram827_checked : box17503_4_gram827.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram821_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram827_run box17503_4_gram827_left_eq box17503_4_gram827_right_eq box17503_4_gram828_checked box17503_4_gram829_checked

def box17503_4_gram821 : Tree 11 := .split 2 0x84318031 1 10 (132287420100097) box17503_4_gram822 box17503_4_gram827
private theorem box17503_4_gram821_checked : box17503_4_gram821.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram805_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram821_run box17503_4_gram821_left_eq box17503_4_gram821_right_eq box17503_4_gram822_checked box17503_4_gram827_checked

def box17503_4_gram805 : Tree 11 := .split 0 0x0 1 8 (171556306646228) box17503_4_gram806 box17503_4_gram821
theorem box17503_4_gram805_checked : box17503_4_gram805.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram804_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram805_run box17503_4_gram805_left_eq box17503_4_gram805_right_eq box17503_4_gram806_checked box17503_4_gram821_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
