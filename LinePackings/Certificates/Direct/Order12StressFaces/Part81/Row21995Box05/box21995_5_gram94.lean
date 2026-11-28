module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box05.Bounds

/-! # Gram checks for row 21995 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_5_gram94_run : box21995_5_gram93_left.bind (run row21995Orientation.signs 0 0x0) = box21995_5_gram93_left :=
  run_from_zero row21995Orientation.signs 0 box21995_5_gram93_left

private def box21995_5_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram93_left 0 0 0 5 (184471777903999) false).map Grid.toRows)
private def box21995_5_gram94_left : Option (Grid 12) := box21995_5_gram94_leftRows.map Grid.ofRows
private theorem box21995_5_gram94_left_eq : splitChild? row21995Orientation.signs box21995_5_gram93_left 0 0 0 5 (184471777903999) false = box21995_5_gram94_left := by decide +kernel

private def box21995_5_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram93_left 0 0 0 5 (184471777903999) true).map Grid.toRows)
private def box21995_5_gram94_right : Option (Grid 12) := box21995_5_gram94_rightRows.map Grid.ofRows
private theorem box21995_5_gram94_right_eq : splitChild? row21995Orientation.signs box21995_5_gram93_left 0 0 0 5 (184471777903999) true = box21995_5_gram94_right := by decide +kernel

private def box21995_5_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram94_left.bind (run row21995Orientation.signs 24 0x213032107385215375322130321073852153705375322130321073857532b690b3902130321073857032b05121505310))).map Grid.toRows)
private def box21995_5_gram95_run0 : Option (Grid 12) := box21995_5_gram95_run0Rows.map Grid.ofRows
private theorem box21995_5_gram95_run0_eq : (box21995_5_gram94_left.bind (run row21995Orientation.signs 24 0x213032107385215375322130321073852153705375322130321073857532b690b3902130321073857032b05121505310)) = box21995_5_gram95_run0 := by decide +kernel

private theorem box21995_5_gram95_run : box21995_5_gram94_left.bind (run row21995Orientation.signs 24 0x213032107385215375322130321073852153705375322130321073857532b690b3902130321073857032b05121505310) = box21995_5_gram95_run0 :=
  box21995_5_gram95_run0_eq

private def box21995_5_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram95_run0 0 0 1 11 (124182835430299) false).map Grid.toRows)
private def box21995_5_gram95_left : Option (Grid 12) := box21995_5_gram95_leftRows.map Grid.ofRows
private theorem box21995_5_gram95_left_eq : splitChild? row21995Orientation.signs box21995_5_gram95_run0 0 0 1 11 (124182835430299) false = box21995_5_gram95_left := by decide +kernel

private def box21995_5_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram95_run0 0 0 1 11 (124182835430299) true).map Grid.toRows)
private def box21995_5_gram95_right : Option (Grid 12) := box21995_5_gram95_rightRows.map Grid.ofRows
private theorem box21995_5_gram95_right_eq : splitChild? row21995Orientation.signs box21995_5_gram95_run0 0 0 1 11 (124182835430299) true = box21995_5_gram95_right := by decide +kernel

private def box21995_5_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram95_left.bind (run row21995Orientation.signs 3 0xb460b690b051))).map Grid.toRows)
private def box21995_5_gram96_run0 : Option (Grid 12) := box21995_5_gram96_run0Rows.map Grid.ofRows
private theorem box21995_5_gram96_run0_eq : (box21995_5_gram95_left.bind (run row21995Orientation.signs 3 0xb460b690b051)) = box21995_5_gram96_run0 := by decide +kernel

private theorem box21995_5_gram96_run : box21995_5_gram95_left.bind (run row21995Orientation.signs 3 0xb460b690b051) = box21995_5_gram96_run0 :=
  box21995_5_gram96_run0_eq

private def box21995_5_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram96_run0 0 0 0 5 (173705417565943) false).map Grid.toRows)
private def box21995_5_gram96_left : Option (Grid 12) := box21995_5_gram96_leftRows.map Grid.ofRows
private theorem box21995_5_gram96_left_eq : splitChild? row21995Orientation.signs box21995_5_gram96_run0 0 0 0 5 (173705417565943) false = box21995_5_gram96_left := by decide +kernel

private def box21995_5_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram96_run0 0 0 0 5 (173705417565943) true).map Grid.toRows)
private def box21995_5_gram96_right : Option (Grid 12) := box21995_5_gram96_rightRows.map Grid.ofRows
private theorem box21995_5_gram96_right_eq : splitChild? row21995Orientation.signs box21995_5_gram96_run0 0 0 0 5 (173705417565943) true = box21995_5_gram96_right := by decide +kernel

private def box21995_5_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram96_left.bind (run row21995Orientation.signs 29 0x98719741946074ba7194917460b2b732713297819471b25191b021307120321074ba97b8738598b37153b7327532b351b251b051325021505310))).map Grid.toRows)
private def box21995_5_gram97_run0 : Option (Grid 12) := box21995_5_gram97_run0Rows.map Grid.ofRows
private theorem box21995_5_gram97_run0_eq : (box21995_5_gram96_left.bind (run row21995Orientation.signs 29 0x98719741946074ba7194917460b2b732713297819471b25191b021307120321074ba97b8738598b37153b7327532b351b251b051325021505310)) = box21995_5_gram97_run0 := by decide +kernel

private theorem box21995_5_gram97_run : box21995_5_gram96_left.bind (run row21995Orientation.signs 29 0x98719741946074ba7194917460b2b732713297819471b25191b021307120321074ba97b8738598b37153b7327532b351b251b051325021505310) = box21995_5_gram97_run0 :=
  box21995_5_gram97_run0_eq

def box21995_5_gram97 : Tree 12 := .close 29 0x98719741946074ba7194917460b2b732713297819471b25191b021307120321074ba97b8738598b37153b7327532b351b251b051325021505310
private theorem box21995_5_gram97_checked : box21995_5_gram97.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram96_left = true :=
  Tree.checkToFrom_close_eq box21995_5_gram97_run (by decide +kernel)

private def box21995_5_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram96_right.bind (run row21995Orientation.signs 32 0x97819871974174ba71949174713297819471b74174ba97b873857194b732753271327491978191b0b460321074ba97b8738598b3b253b73275327132b351b251b051325021505310))).map Grid.toRows)
private def box21995_5_gram98_run0 : Option (Grid 12) := box21995_5_gram98_run0Rows.map Grid.ofRows
private theorem box21995_5_gram98_run0_eq : (box21995_5_gram96_right.bind (run row21995Orientation.signs 32 0x97819871974174ba71949174713297819471b74174ba97b873857194b732753271327491978191b0b460321074ba97b8738598b3b253b73275327132b351b251b051325021505310)) = box21995_5_gram98_run0 := by decide +kernel

private def box21995_5_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram98_run0.bind (run row21995Orientation.signs 4 0x97819871974174ba))).map Grid.toRows)
private def box21995_5_gram98_run32 : Option (Grid 12) := box21995_5_gram98_run32Rows.map Grid.ofRows
private theorem box21995_5_gram98_run32_eq : (box21995_5_gram98_run0.bind (run row21995Orientation.signs 4 0x97819871974174ba)) = box21995_5_gram98_run32 := by decide +kernel

private theorem box21995_5_gram98_run : box21995_5_gram96_right.bind (run row21995Orientation.signs 36 0x97819871974174ba71949174713297819471b74174ba97b873857194b732753271327491978191b0b460321074ba97b8738598b3b253b73275327132b351b251b051325021505310) = box21995_5_gram98_run32 :=
  run_from_eq row21995Orientation.signs 32 4 0x97819871974174ba71949174713297819471b74174ba97b873857194b732753271327491978191b0b460321074ba97b8738598b3b253b73275327132b351b251b051325021505310 box21995_5_gram98_run0_eq (box21995_5_gram98_run32_eq)

def box21995_5_gram98 : Tree 12 := .close 36 0x97819871974174ba71949174713297819471b74174ba97b873857194b732753271327491978191b0b460321074ba97b8738598b3b253b73275327132b351b251b051325021505310
private theorem box21995_5_gram98_checked : box21995_5_gram98.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram96_right = true :=
  Tree.checkToFrom_close_eq box21995_5_gram98_run (by decide +kernel)

def box21995_5_gram96 : Tree 12 := .split 3 0xb460b690b051 0 5 (173705417565943) box21995_5_gram97 box21995_5_gram98
private theorem box21995_5_gram96_checked : box21995_5_gram96.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram95_left = true :=
  Tree.checkToFrom_split_eq box21995_5_gram96_run box21995_5_gram96_left_eq box21995_5_gram96_right_eq box21995_5_gram97_checked box21995_5_gram98_checked

private def box21995_5_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram95_right.bind (run row21995Orientation.signs 32 0x907490646072407276427691749197819871947170519741423174ba429643757194619492839781947154718271b75174ba719497b19781b75174ba71949781b75174ba7194b7327532978174ba73857194b7327532b46074ba7385b253b732753254b17491978191b0b690b390b460b31097b87385b2537153b732753298b1b351b251b05171203210))).map Grid.toRows)
private def box21995_5_gram99_run0 : Option (Grid 12) := box21995_5_gram99_run0Rows.map Grid.ofRows
private theorem box21995_5_gram99_run0_eq : (box21995_5_gram95_right.bind (run row21995Orientation.signs 32 0x907490646072407276427691749197819871947170519741423174ba429643757194619492839781947154718271b75174ba719497b19781b75174ba71949781b75174ba7194b7327532978174ba73857194b7327532b46074ba7385b253b732753254b17491978191b0b690b390b460b31097b87385b2537153b732753298b1b351b251b05171203210)) = box21995_5_gram99_run0 := by decide +kernel

private def box21995_5_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram99_run0.bind (run row21995Orientation.signs 32 0x907490646072407276427691749197819871947170519741423174ba429643757194619492839781947154718271b75174ba719497b19781b75174ba71949781b75174ba7194b7327532))).map Grid.toRows)
private def box21995_5_gram99_run32 : Option (Grid 12) := box21995_5_gram99_run32Rows.map Grid.ofRows
private theorem box21995_5_gram99_run32_eq : (box21995_5_gram99_run0.bind (run row21995Orientation.signs 32 0x907490646072407276427691749197819871947170519741423174ba429643757194619492839781947154718271b75174ba719497b19781b75174ba71949781b75174ba7194b7327532)) = box21995_5_gram99_run32 := by decide +kernel

private def box21995_5_gram99_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram99_run32.bind (run row21995Orientation.signs 5 0x90749064607240727642))).map Grid.toRows)
private def box21995_5_gram99_run64 : Option (Grid 12) := box21995_5_gram99_run64Rows.map Grid.ofRows
private theorem box21995_5_gram99_run64_eq : (box21995_5_gram99_run32.bind (run row21995Orientation.signs 5 0x90749064607240727642)) = box21995_5_gram99_run64 := by decide +kernel

private theorem box21995_5_gram99_run : box21995_5_gram95_right.bind (run row21995Orientation.signs 69 0x907490646072407276427691749197819871947170519741423174ba429643757194619492839781947154718271b75174ba719497b19781b75174ba71949781b75174ba7194b7327532978174ba73857194b7327532b46074ba7385b253b732753254b17491978191b0b690b390b460b31097b87385b2537153b732753298b1b351b251b05171203210) = box21995_5_gram99_run64 :=
  run_from_eq row21995Orientation.signs 32 37 0x907490646072407276427691749197819871947170519741423174ba429643757194619492839781947154718271b75174ba719497b19781b75174ba71949781b75174ba7194b7327532978174ba73857194b7327532b46074ba7385b253b732753254b17491978191b0b690b390b460b31097b87385b2537153b732753298b1b351b251b05171203210 box21995_5_gram99_run0_eq (run_from_eq row21995Orientation.signs 32 5 0x907490646072407276427691749197819871947170519741423174ba429643757194619492839781947154718271b75174ba719497b19781b75174ba71949781b75174ba7194b7327532 box21995_5_gram99_run32_eq (box21995_5_gram99_run64_eq))

def box21995_5_gram99 : Tree 12 := .close 69 0x907490646072407276427691749197819871947170519741423174ba429643757194619492839781947154718271b75174ba719497b19781b75174ba71949781b75174ba7194b7327532978174ba73857194b7327532b46074ba7385b253b732753254b17491978191b0b690b390b460b31097b87385b2537153b732753298b1b351b251b05171203210
private theorem box21995_5_gram99_checked : box21995_5_gram99.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram95_right = true :=
  Tree.checkToFrom_close_eq box21995_5_gram99_run (by decide +kernel)

def box21995_5_gram95 : Tree 12 := .split 24 0x213032107385215375322130321073852153705375322130321073857532b690b3902130321073857032b05121505310 1 11 (124182835430299) box21995_5_gram96 box21995_5_gram99
private theorem box21995_5_gram95_checked : box21995_5_gram95.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram94_left = true :=
  Tree.checkToFrom_split_eq box21995_5_gram95_run box21995_5_gram95_left_eq box21995_5_gram95_right_eq box21995_5_gram96_checked box21995_5_gram99_checked

private def box21995_5_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram94_right.bind (run row21995Orientation.signs 1 0x5310))).map Grid.toRows)
private def box21995_5_gram100_run0 : Option (Grid 12) := box21995_5_gram100_run0Rows.map Grid.ofRows
private theorem box21995_5_gram100_run0_eq : (box21995_5_gram94_right.bind (run row21995Orientation.signs 1 0x5310)) = box21995_5_gram100_run0 := by decide +kernel

private theorem box21995_5_gram100_run : box21995_5_gram94_right.bind (run row21995Orientation.signs 1 0x5310) = box21995_5_gram100_run0 :=
  box21995_5_gram100_run0_eq

private def box21995_5_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram100_run0 0 0 1 11 (124182835430299) false).map Grid.toRows)
private def box21995_5_gram100_left : Option (Grid 12) := box21995_5_gram100_leftRows.map Grid.ofRows
private theorem box21995_5_gram100_left_eq : splitChild? row21995Orientation.signs box21995_5_gram100_run0 0 0 1 11 (124182835430299) false = box21995_5_gram100_left := by decide +kernel

private def box21995_5_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram100_run0 0 0 1 11 (124182835430299) true).map Grid.toRows)
private def box21995_5_gram100_right : Option (Grid 12) := box21995_5_gram100_rightRows.map Grid.ofRows
private theorem box21995_5_gram100_right_eq : splitChild? row21995Orientation.signs box21995_5_gram100_run0 0 0 1 11 (124182835430299) true = box21995_5_gram100_right := by decide +kernel

private def box21995_5_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram100_left.bind (run row21995Orientation.signs 2 0x98b3b351))).map Grid.toRows)
private def box21995_5_gram101_run0 : Option (Grid 12) := box21995_5_gram101_run0Rows.map Grid.ofRows
private theorem box21995_5_gram101_run0_eq : (box21995_5_gram100_left.bind (run row21995Orientation.signs 2 0x98b3b351)) = box21995_5_gram101_run0 := by decide +kernel

private theorem box21995_5_gram101_run : box21995_5_gram100_left.bind (run row21995Orientation.signs 2 0x98b3b351) = box21995_5_gram101_run0 :=
  box21995_5_gram101_run0_eq

private def box21995_5_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram101_run0 0 0 0 5 (195238138242054) false).map Grid.toRows)
private def box21995_5_gram101_left : Option (Grid 12) := box21995_5_gram101_leftRows.map Grid.ofRows
private theorem box21995_5_gram101_left_eq : splitChild? row21995Orientation.signs box21995_5_gram101_run0 0 0 0 5 (195238138242054) false = box21995_5_gram101_left := by decide +kernel

private def box21995_5_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram101_run0 0 0 0 5 (195238138242054) true).map Grid.toRows)
private def box21995_5_gram101_right : Option (Grid 12) := box21995_5_gram101_rightRows.map Grid.ofRows
private theorem box21995_5_gram101_right_eq : splitChild? row21995Orientation.signs box21995_5_gram101_run0 0 0 0 5 (195238138242054) true = box21995_5_gram101_right := by decide +kernel

private def box21995_5_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram101_left.bind (run row21995Orientation.signs 16 0x7385753273857532b46073857532b69071203210738570537032b05121505310))).map Grid.toRows)
private def box21995_5_gram102_run0 : Option (Grid 12) := box21995_5_gram102_run0Rows.map Grid.ofRows
private theorem box21995_5_gram102_run0_eq : (box21995_5_gram101_left.bind (run row21995Orientation.signs 16 0x7385753273857532b46073857532b69071203210738570537032b05121505310)) = box21995_5_gram102_run0 := by decide +kernel

private theorem box21995_5_gram102_run : box21995_5_gram101_left.bind (run row21995Orientation.signs 16 0x7385753273857532b46073857532b69071203210738570537032b05121505310) = box21995_5_gram102_run0 :=
  box21995_5_gram102_run0_eq

private def box21995_5_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram102_run0 0 0 1 11 (118338430919598) false).map Grid.toRows)
private def box21995_5_gram102_left : Option (Grid 12) := box21995_5_gram102_leftRows.map Grid.ofRows
private theorem box21995_5_gram102_left_eq : splitChild? row21995Orientation.signs box21995_5_gram102_run0 0 0 1 11 (118338430919598) false = box21995_5_gram102_left := by decide +kernel

private def box21995_5_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram102_run0 0 0 1 11 (118338430919598) true).map Grid.toRows)
private def box21995_5_gram102_right : Option (Grid 12) := box21995_5_gram102_rightRows.map Grid.ofRows
private theorem box21995_5_gram102_right_eq : splitChild? row21995Orientation.signs box21995_5_gram102_run0 0 0 1 11 (118338430919598) true = box21995_5_gram102_right := by decide +kernel

private def box21995_5_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram102_left.bind (run row21995Orientation.signs 17 0x7491437574ba97b87385b732753254b1b46098b3b25391b0b690b720b310b251b051))).map Grid.toRows)
private def box21995_5_gram103_run0 : Option (Grid 12) := box21995_5_gram103_run0Rows.map Grid.ofRows
private theorem box21995_5_gram103_run0_eq : (box21995_5_gram102_left.bind (run row21995Orientation.signs 17 0x7491437574ba97b87385b732753254b1b46098b3b25391b0b690b720b310b251b051)) = box21995_5_gram103_run0 := by decide +kernel

private theorem box21995_5_gram103_run : box21995_5_gram102_left.bind (run row21995Orientation.signs 17 0x7491437574ba97b87385b732753254b1b46098b3b25391b0b690b720b310b251b051) = box21995_5_gram103_run0 :=
  box21995_5_gram103_run0_eq

private def box21995_5_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram103_run0 0 0 0 5 (189854958073026) false).map Grid.toRows)
private def box21995_5_gram103_left : Option (Grid 12) := box21995_5_gram103_leftRows.map Grid.ofRows
private theorem box21995_5_gram103_left_eq : splitChild? row21995Orientation.signs box21995_5_gram103_run0 0 0 0 5 (189854958073026) false = box21995_5_gram103_left := by decide +kernel

private def box21995_5_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram103_run0 0 0 0 5 (189854958073026) true).map Grid.toRows)
private def box21995_5_gram103_right : Option (Grid 12) := box21995_5_gram103_rightRows.map Grid.ofRows
private theorem box21995_5_gram103_right_eq : splitChild? row21995Orientation.signs box21995_5_gram103_run0 0 0 0 5 (189854958073026) true = box21995_5_gram103_right := by decide +kernel

private def box21995_5_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram103_left.bind (run row21995Orientation.signs 32 0x7164745361b24372765276427532713242b15471435154314231b690b4607120321074ba73854375719485b365b260b2b73275327132b351b251b0515431325021505310))).map Grid.toRows)
private def box21995_5_gram104_run0 : Option (Grid 12) := box21995_5_gram104_run0Rows.map Grid.ofRows
private theorem box21995_5_gram104_run0_eq : (box21995_5_gram103_left.bind (run row21995Orientation.signs 32 0x7164745361b24372765276427532713242b15471435154314231b690b4607120321074ba73854375719485b365b260b2b73275327132b351b251b0515431325021505310)) = box21995_5_gram104_run0 := by decide +kernel

private def box21995_5_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram104_run0.bind (run row21995Orientation.signs 2 0x71647453))).map Grid.toRows)
private def box21995_5_gram104_run32 : Option (Grid 12) := box21995_5_gram104_run32Rows.map Grid.ofRows
private theorem box21995_5_gram104_run32_eq : (box21995_5_gram104_run0.bind (run row21995Orientation.signs 2 0x71647453)) = box21995_5_gram104_run32 := by decide +kernel

private theorem box21995_5_gram104_run : box21995_5_gram103_left.bind (run row21995Orientation.signs 34 0x7164745361b24372765276427532713242b15471435154314231b690b4607120321074ba73854375719485b365b260b2b73275327132b351b251b0515431325021505310) = box21995_5_gram104_run32 :=
  run_from_eq row21995Orientation.signs 32 2 0x7164745361b24372765276427532713242b15471435154314231b690b4607120321074ba73854375719485b365b260b2b73275327132b351b251b0515431325021505310 box21995_5_gram104_run0_eq (box21995_5_gram104_run32_eq)

def box21995_5_gram104 : Tree 12 := .close 34 0x7164745361b24372765276427532713242b15471435154314231b690b4607120321074ba73854375719485b365b260b2b73275327132b351b251b0515431325021505310
private theorem box21995_5_gram104_checked : box21995_5_gram104.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram103_left = true :=
  Tree.checkToFrom_close_eq box21995_5_gram104_run (by decide +kernel)

private def box21995_5_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram103_right.bind (run row21995Orientation.signs 30 0x91749164713274919781947191b061b0b690946074ba97b87385719498b385b390837453805360b2b7327132b3514351b251b0515431325021505310))).map Grid.toRows)
private def box21995_5_gram105_run0 : Option (Grid 12) := box21995_5_gram105_run0Rows.map Grid.ofRows
private theorem box21995_5_gram105_run0_eq : (box21995_5_gram103_right.bind (run row21995Orientation.signs 30 0x91749164713274919781947191b061b0b690946074ba97b87385719498b385b390837453805360b2b7327132b3514351b251b0515431325021505310)) = box21995_5_gram105_run0 := by decide +kernel

private theorem box21995_5_gram105_run : box21995_5_gram103_right.bind (run row21995Orientation.signs 30 0x91749164713274919781947191b061b0b690946074ba97b87385719498b385b390837453805360b2b7327132b3514351b251b0515431325021505310) = box21995_5_gram105_run0 :=
  box21995_5_gram105_run0_eq

def box21995_5_gram105 : Tree 12 := .close 30 0x91749164713274919781947191b061b0b690946074ba97b87385719498b385b390837453805360b2b7327132b3514351b251b0515431325021505310
private theorem box21995_5_gram105_checked : box21995_5_gram105.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram103_right = true :=
  Tree.checkToFrom_close_eq box21995_5_gram105_run (by decide +kernel)

def box21995_5_gram103 : Tree 12 := .split 17 0x7491437574ba97b87385b732753254b1b46098b3b25391b0b690b720b310b251b051 0 5 (189854958073026) box21995_5_gram104 box21995_5_gram105
private theorem box21995_5_gram103_checked : box21995_5_gram103.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram102_left = true :=
  Tree.checkToFrom_split_eq box21995_5_gram103_run box21995_5_gram103_left_eq box21995_5_gram103_right_eq box21995_5_gram104_checked box21995_5_gram105_checked

private def box21995_5_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram102_right.bind (run row21995Orientation.signs 32 0x9064908360727642803242b140b1769197819871b471947182717051974174bab4a7b7a471946184845386917491978154714371b75161b0b460946074ba84754375719460b2b732753254b1749197815471b460946074ba84a7719498b380b38693b253715360b2b7327491978163b091b0b690b460b31074ba97b8738598b3b2537153b732753254b1b351b251b051))).map Grid.toRows)
private def box21995_5_gram106_run0 : Option (Grid 12) := box21995_5_gram106_run0Rows.map Grid.ofRows
private theorem box21995_5_gram106_run0_eq : (box21995_5_gram102_right.bind (run row21995Orientation.signs 32 0x9064908360727642803242b140b1769197819871b471947182717051974174bab4a7b7a471946184845386917491978154714371b75161b0b460946074ba84754375719460b2b732753254b1749197815471b460946074ba84a7719498b380b38693b253715360b2b7327491978163b091b0b690b460b31074ba97b8738598b3b2537153b732753254b1b351b251b051)) = box21995_5_gram106_run0 := by decide +kernel

private def box21995_5_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram106_run0.bind (run row21995Orientation.signs 32 0x9064908360727642803242b140b1769197819871b471947182717051974174bab4a7b7a471946184845386917491978154714371b75161b0b460946074ba84754375719460b2b732753254b174919781))).map Grid.toRows)
private def box21995_5_gram106_run32 : Option (Grid 12) := box21995_5_gram106_run32Rows.map Grid.ofRows
private theorem box21995_5_gram106_run32_eq : (box21995_5_gram106_run0.bind (run row21995Orientation.signs 32 0x9064908360727642803242b140b1769197819871b471947182717051974174bab4a7b7a471946184845386917491978154714371b75161b0b460946074ba84754375719460b2b732753254b174919781)) = box21995_5_gram106_run32 := by decide +kernel

private def box21995_5_gram106_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram106_run32.bind (run row21995Orientation.signs 8 0x9064908360727642803242b140b17691))).map Grid.toRows)
private def box21995_5_gram106_run64 : Option (Grid 12) := box21995_5_gram106_run64Rows.map Grid.ofRows
private theorem box21995_5_gram106_run64_eq : (box21995_5_gram106_run32.bind (run row21995Orientation.signs 8 0x9064908360727642803242b140b17691)) = box21995_5_gram106_run64 := by decide +kernel

private theorem box21995_5_gram106_run : box21995_5_gram102_right.bind (run row21995Orientation.signs 72 0x9064908360727642803242b140b1769197819871b471947182717051974174bab4a7b7a471946184845386917491978154714371b75161b0b460946074ba84754375719460b2b732753254b1749197815471b460946074ba84a7719498b380b38693b253715360b2b7327491978163b091b0b690b460b31074ba97b8738598b3b2537153b732753254b1b351b251b051) = box21995_5_gram106_run64 :=
  run_from_eq row21995Orientation.signs 32 40 0x9064908360727642803242b140b1769197819871b471947182717051974174bab4a7b7a471946184845386917491978154714371b75161b0b460946074ba84754375719460b2b732753254b1749197815471b460946074ba84a7719498b380b38693b253715360b2b7327491978163b091b0b690b460b31074ba97b8738598b3b2537153b732753254b1b351b251b051 box21995_5_gram106_run0_eq (run_from_eq row21995Orientation.signs 32 8 0x9064908360727642803242b140b1769197819871b471947182717051974174bab4a7b7a471946184845386917491978154714371b75161b0b460946074ba84754375719460b2b732753254b174919781 box21995_5_gram106_run32_eq (box21995_5_gram106_run64_eq))

def box21995_5_gram106 : Tree 12 := .close 72 0x9064908360727642803242b140b1769197819871b471947182717051974174bab4a7b7a471946184845386917491978154714371b75161b0b460946074ba84754375719460b2b732753254b1749197815471b460946074ba84a7719498b380b38693b253715360b2b7327491978163b091b0b690b460b31074ba97b8738598b3b2537153b732753254b1b351b251b051
private theorem box21995_5_gram106_checked : box21995_5_gram106.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram102_right = true :=
  Tree.checkToFrom_close_eq box21995_5_gram106_run (by decide +kernel)

def box21995_5_gram102 : Tree 12 := .split 16 0x7385753273857532b46073857532b69071203210738570537032b05121505310 1 11 (118338430919598) box21995_5_gram103 box21995_5_gram106
private theorem box21995_5_gram102_checked : box21995_5_gram102.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram101_left = true :=
  Tree.checkToFrom_split_eq box21995_5_gram102_run box21995_5_gram102_left_eq box21995_5_gram102_right_eq box21995_5_gram103_checked box21995_5_gram106_checked

private def box21995_5_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram101_right.bind (run row21995Orientation.signs 13 0x321021537132b69032107385908321538053b051325021505310))).map Grid.toRows)
private def box21995_5_gram107_run0 : Option (Grid 12) := box21995_5_gram107_run0Rows.map Grid.ofRows
private theorem box21995_5_gram107_run0_eq : (box21995_5_gram101_right.bind (run row21995Orientation.signs 13 0x321021537132b69032107385908321538053b051325021505310)) = box21995_5_gram107_run0 := by decide +kernel

private theorem box21995_5_gram107_run : box21995_5_gram101_right.bind (run row21995Orientation.signs 13 0x321021537132b69032107385908321538053b051325021505310) = box21995_5_gram107_run0 :=
  box21995_5_gram107_run0_eq

private def box21995_5_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram107_run0 0 0 1 11 (118338430919598) false).map Grid.toRows)
private def box21995_5_gram107_left : Option (Grid 12) := box21995_5_gram107_leftRows.map Grid.ofRows
private theorem box21995_5_gram107_left_eq : splitChild? row21995Orientation.signs box21995_5_gram107_run0 0 0 1 11 (118338430919598) false = box21995_5_gram107_left := by decide +kernel

private def box21995_5_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram107_run0 0 0 1 11 (118338430919598) true).map Grid.toRows)
private def box21995_5_gram107_right : Option (Grid 12) := box21995_5_gram107_rightRows.map Grid.ofRows
private theorem box21995_5_gram107_right_eq : splitChild? row21995Orientation.signs box21995_5_gram107_run0 0 0 1 11 (118338430919598) true = box21995_5_gram107_right := by decide +kernel

private def box21995_5_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram107_left.bind (run row21995Orientation.signs 8 0xb46060b2b690b720b253b351b251b051))).map Grid.toRows)
private def box21995_5_gram108_run0 : Option (Grid 12) := box21995_5_gram108_run0Rows.map Grid.ofRows
private theorem box21995_5_gram108_run0_eq : (box21995_5_gram107_left.bind (run row21995Orientation.signs 8 0xb46060b2b690b720b253b351b251b051)) = box21995_5_gram108_run0 := by decide +kernel

private theorem box21995_5_gram108_run : box21995_5_gram107_left.bind (run row21995Orientation.signs 8 0xb46060b2b690b720b253b351b251b051) = box21995_5_gram108_run0 :=
  box21995_5_gram108_run0_eq

private def box21995_5_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram108_run0 0 0 0 5 (200621318411082) false).map Grid.toRows)
private def box21995_5_gram108_left : Option (Grid 12) := box21995_5_gram108_leftRows.map Grid.ofRows
private theorem box21995_5_gram108_left_eq : splitChild? row21995Orientation.signs box21995_5_gram108_run0 0 0 0 5 (200621318411082) false = box21995_5_gram108_left := by decide +kernel

private def box21995_5_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram108_run0 0 0 0 5 (200621318411082) true).map Grid.toRows)
private def box21995_5_gram108_right : Option (Grid 12) := box21995_5_gram108_rightRows.map Grid.ofRows
private theorem box21995_5_gram108_right_eq : splitChild? row21995Orientation.signs box21995_5_gram108_run0 0 0 0 5 (200621318411082) true = box21995_5_gram108_right := by decide +kernel

private def box21995_5_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram108_left.bind (run row21995Orientation.signs 32 0xb1a7a187b7a4a1947194a164a8b261b271327491b74191b0a690b490b4609460712074baa0b997b8738598b385b382b390838053a0b260b2b73271327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_5_gram109_run0 : Option (Grid 12) := box21995_5_gram109_run0Rows.map Grid.ofRows
private theorem box21995_5_gram109_run0_eq : (box21995_5_gram108_left.bind (run row21995Orientation.signs 32 0xb1a7a187b7a4a1947194a164a8b261b271327491b74191b0a690b490b4609460712074baa0b997b8738598b385b382b390838053a0b260b2b73271327032b351b251b051325021505310)) = box21995_5_gram109_run0 := by decide +kernel

private def box21995_5_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram109_run0.bind (run row21995Orientation.signs 5 0xb1a7a187b7a4a1947194))).map Grid.toRows)
private def box21995_5_gram109_run32 : Option (Grid 12) := box21995_5_gram109_run32Rows.map Grid.ofRows
private theorem box21995_5_gram109_run32_eq : (box21995_5_gram109_run0.bind (run row21995Orientation.signs 5 0xb1a7a187b7a4a1947194)) = box21995_5_gram109_run32 := by decide +kernel

private theorem box21995_5_gram109_run : box21995_5_gram108_left.bind (run row21995Orientation.signs 37 0xb1a7a187b7a4a1947194a164a8b261b271327491b74191b0a690b490b4609460712074baa0b997b8738598b385b382b390838053a0b260b2b73271327032b351b251b051325021505310) = box21995_5_gram109_run32 :=
  run_from_eq row21995Orientation.signs 32 5 0xb1a7a187b7a4a1947194a164a8b261b271327491b74191b0a690b490b4609460712074baa0b997b8738598b385b382b390838053a0b260b2b73271327032b351b251b051325021505310 box21995_5_gram109_run0_eq (box21995_5_gram109_run32_eq)

def box21995_5_gram109 : Tree 12 := .close 37 0xb1a7a187b7a4a1947194a164a8b261b271327491b74191b0a690b490b4609460712074baa0b997b8738598b385b382b390838053a0b260b2b73271327032b351b251b051325021505310
private theorem box21995_5_gram109_checked : box21995_5_gram109.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram108_left = true :=
  Tree.checkToFrom_close_eq box21995_5_gram109_run (by decide +kernel)

private def box21995_5_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram108_right.bind (run row21995Orientation.signs 30 0xb1a7a187a1947194a164a8b2b732713291b061b0a6909460b720321074baa0b997b8738585b390838053a0b260b2b732b351b251b051325021505310))).map Grid.toRows)
private def box21995_5_gram110_run0 : Option (Grid 12) := box21995_5_gram110_run0Rows.map Grid.ofRows
private theorem box21995_5_gram110_run0_eq : (box21995_5_gram108_right.bind (run row21995Orientation.signs 30 0xb1a7a187a1947194a164a8b2b732713291b061b0a6909460b720321074baa0b997b8738585b390838053a0b260b2b732b351b251b051325021505310)) = box21995_5_gram110_run0 := by decide +kernel

private theorem box21995_5_gram110_run : box21995_5_gram108_right.bind (run row21995Orientation.signs 30 0xb1a7a187a1947194a164a8b2b732713291b061b0a6909460b720321074baa0b997b8738585b390838053a0b260b2b732b351b251b051325021505310) = box21995_5_gram110_run0 :=
  box21995_5_gram110_run0_eq

def box21995_5_gram110 : Tree 12 := .close 30 0xb1a7a187a1947194a164a8b2b732713291b061b0a6909460b720321074baa0b997b8738585b390838053a0b260b2b732b351b251b051325021505310
private theorem box21995_5_gram110_checked : box21995_5_gram110.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram108_right = true :=
  Tree.checkToFrom_close_eq box21995_5_gram110_run (by decide +kernel)

def box21995_5_gram108 : Tree 12 := .split 8 0xb46060b2b690b720b253b351b251b051 0 5 (200621318411082) box21995_5_gram109 box21995_5_gram110
private theorem box21995_5_gram108_checked : box21995_5_gram108.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram107_left = true :=
  Tree.checkToFrom_split_eq box21995_5_gram108_run box21995_5_gram108_left_eq box21995_5_gram108_right_eq box21995_5_gram109_checked box21995_5_gram110_checked

private def box21995_5_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram107_right.bind (run row21995Orientation.signs 32 0x9741946074ba97b8b7a47194749140919781b741b460946074ba719460b274914091b690b460946074ba97b860b2b73291b0b690b460b72098b3b253b351b251b051))).map Grid.toRows)
private def box21995_5_gram111_run0 : Option (Grid 12) := box21995_5_gram111_run0Rows.map Grid.ofRows
private theorem box21995_5_gram111_run0_eq : (box21995_5_gram107_right.bind (run row21995Orientation.signs 32 0x9741946074ba97b8b7a47194749140919781b741b460946074ba719460b274914091b690b460946074ba97b860b2b73291b0b690b460b72098b3b253b351b251b051)) = box21995_5_gram111_run0 := by decide +kernel

private def box21995_5_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram111_run0.bind (run row21995Orientation.signs 1 0x9741))).map Grid.toRows)
private def box21995_5_gram111_run32 : Option (Grid 12) := box21995_5_gram111_run32Rows.map Grid.ofRows
private theorem box21995_5_gram111_run32_eq : (box21995_5_gram111_run0.bind (run row21995Orientation.signs 1 0x9741)) = box21995_5_gram111_run32 := by decide +kernel

private theorem box21995_5_gram111_run : box21995_5_gram107_right.bind (run row21995Orientation.signs 33 0x9741946074ba97b8b7a47194749140919781b741b460946074ba719460b274914091b690b460946074ba97b860b2b73291b0b690b460b72098b3b253b351b251b051) = box21995_5_gram111_run32 :=
  run_from_eq row21995Orientation.signs 32 1 0x9741946074ba97b8b7a47194749140919781b741b460946074ba719460b274914091b690b460946074ba97b860b2b73291b0b690b460b72098b3b253b351b251b051 box21995_5_gram111_run0_eq (box21995_5_gram111_run32_eq)

def box21995_5_gram111 : Tree 12 := .close 33 0x9741946074ba97b8b7a47194749140919781b741b460946074ba719460b274914091b690b460946074ba97b860b2b73291b0b690b460b72098b3b253b351b251b051
private theorem box21995_5_gram111_checked : box21995_5_gram111.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram107_right = true :=
  Tree.checkToFrom_close_eq box21995_5_gram111_run (by decide +kernel)

def box21995_5_gram107 : Tree 12 := .split 13 0x321021537132b69032107385908321538053b051325021505310 1 11 (118338430919598) box21995_5_gram108 box21995_5_gram111
private theorem box21995_5_gram107_checked : box21995_5_gram107.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram101_right = true :=
  Tree.checkToFrom_split_eq box21995_5_gram107_run box21995_5_gram107_left_eq box21995_5_gram107_right_eq box21995_5_gram108_checked box21995_5_gram111_checked

def box21995_5_gram101 : Tree 12 := .split 2 0x98b3b351 0 5 (195238138242054) box21995_5_gram102 box21995_5_gram107
private theorem box21995_5_gram101_checked : box21995_5_gram101.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram100_left = true :=
  Tree.checkToFrom_split_eq box21995_5_gram101_run box21995_5_gram101_left_eq box21995_5_gram101_right_eq box21995_5_gram102_checked box21995_5_gram107_checked

private def box21995_5_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram100_right.bind (run row21995Orientation.signs 3 0xb69098b1b051))).map Grid.toRows)
private def box21995_5_gram112_run0 : Option (Grid 12) := box21995_5_gram112_run0Rows.map Grid.ofRows
private theorem box21995_5_gram112_run0_eq : (box21995_5_gram100_right.bind (run row21995Orientation.signs 3 0xb69098b1b051)) = box21995_5_gram112_run0 := by decide +kernel

private theorem box21995_5_gram112_run : box21995_5_gram100_right.bind (run row21995Orientation.signs 3 0xb69098b1b051) = box21995_5_gram112_run0 :=
  box21995_5_gram112_run0_eq

private def box21995_5_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram112_run0 0 0 0 5 (195238138242054) false).map Grid.toRows)
private def box21995_5_gram112_left : Option (Grid 12) := box21995_5_gram112_leftRows.map Grid.ofRows
private theorem box21995_5_gram112_left_eq : splitChild? row21995Orientation.signs box21995_5_gram112_run0 0 0 0 5 (195238138242054) false = box21995_5_gram112_left := by decide +kernel

private def box21995_5_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram112_run0 0 0 0 5 (195238138242054) true).map Grid.toRows)
private def box21995_5_gram112_right : Option (Grid 12) := box21995_5_gram112_rightRows.map Grid.ofRows
private theorem box21995_5_gram112_right_eq : splitChild? row21995Orientation.signs box21995_5_gram112_run0 0 0 0 5 (195238138242054) true = box21995_5_gram112_right := by decide +kernel

private def box21995_5_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram112_left.bind (run row21995Orientation.signs 32 0x40baa0977094978194719741b460946074ba719460b2b7327491b690b460946074ba97b8738560b2b732753291b0b690b490b72071203210738598b3b25370537032b351b051325021505310))).map Grid.toRows)
private def box21995_5_gram113_run0 : Option (Grid 12) := box21995_5_gram113_run0Rows.map Grid.ofRows
private theorem box21995_5_gram113_run0_eq : (box21995_5_gram112_left.bind (run row21995Orientation.signs 32 0x40baa0977094978194719741b460946074ba719460b2b7327491b690b460946074ba97b8738560b2b732753291b0b690b490b72071203210738598b3b25370537032b351b051325021505310)) = box21995_5_gram113_run0 := by decide +kernel

private def box21995_5_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram113_run0.bind (run row21995Orientation.signs 6 0x40baa0977094978194719741))).map Grid.toRows)
private def box21995_5_gram113_run32 : Option (Grid 12) := box21995_5_gram113_run32Rows.map Grid.ofRows
private theorem box21995_5_gram113_run32_eq : (box21995_5_gram113_run0.bind (run row21995Orientation.signs 6 0x40baa0977094978194719741)) = box21995_5_gram113_run32 := by decide +kernel

private theorem box21995_5_gram113_run : box21995_5_gram112_left.bind (run row21995Orientation.signs 38 0x40baa0977094978194719741b460946074ba719460b2b7327491b690b460946074ba97b8738560b2b732753291b0b690b490b72071203210738598b3b25370537032b351b051325021505310) = box21995_5_gram113_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0x40baa0977094978194719741b460946074ba719460b2b7327491b690b460946074ba97b8738560b2b732753291b0b690b490b72071203210738598b3b25370537032b351b051325021505310 box21995_5_gram113_run0_eq (box21995_5_gram113_run32_eq)

def box21995_5_gram113 : Tree 12 := .close 38 0x40baa0977094978194719741b460946074ba719460b2b7327491b690b460946074ba97b8738560b2b732753291b0b690b490b72071203210738598b3b25370537032b351b051325021505310
private theorem box21995_5_gram113_checked : box21995_5_gram113.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram112_left = true :=
  Tree.checkToFrom_close_eq box21995_5_gram113_run (by decide +kernel)

private def box21995_5_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram112_right.bind (run row21995Orientation.signs 32 0xa19797a4a19491749754713254b17491978194715471b4609460321074ba7194215360b2b73254b174914091b690b4609460321074ba97b8b253215360b2b7327132b25191b0b690b460b72095103210738598b39083b2532153805370537032b351b251b051325021505310))).map Grid.toRows)
private def box21995_5_gram114_run0 : Option (Grid 12) := box21995_5_gram114_run0Rows.map Grid.ofRows
private theorem box21995_5_gram114_run0_eq : (box21995_5_gram112_right.bind (run row21995Orientation.signs 32 0xa19797a4a19491749754713254b17491978194715471b4609460321074ba7194215360b2b73254b174914091b690b4609460321074ba97b8b253215360b2b7327132b25191b0b690b460b72095103210738598b39083b2532153805370537032b351b251b051325021505310)) = box21995_5_gram114_run0 := by decide +kernel

private def box21995_5_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram114_run0.bind (run row21995Orientation.signs 22 0xa19797a4a19491749754713254b17491978194715471b4609460321074ba7194215360b2b73254b174914091))).map Grid.toRows)
private def box21995_5_gram114_run32 : Option (Grid 12) := box21995_5_gram114_run32Rows.map Grid.ofRows
private theorem box21995_5_gram114_run32_eq : (box21995_5_gram114_run0.bind (run row21995Orientation.signs 22 0xa19797a4a19491749754713254b17491978194715471b4609460321074ba7194215360b2b73254b174914091)) = box21995_5_gram114_run32 := by decide +kernel

private theorem box21995_5_gram114_run : box21995_5_gram112_right.bind (run row21995Orientation.signs 54 0xa19797a4a19491749754713254b17491978194715471b4609460321074ba7194215360b2b73254b174914091b690b4609460321074ba97b8b253215360b2b7327132b25191b0b690b460b72095103210738598b39083b2532153805370537032b351b251b051325021505310) = box21995_5_gram114_run32 :=
  run_from_eq row21995Orientation.signs 32 22 0xa19797a4a19491749754713254b17491978194715471b4609460321074ba7194215360b2b73254b174914091b690b4609460321074ba97b8b253215360b2b7327132b25191b0b690b460b72095103210738598b39083b2532153805370537032b351b251b051325021505310 box21995_5_gram114_run0_eq (box21995_5_gram114_run32_eq)

def box21995_5_gram114 : Tree 12 := .close 54 0xa19797a4a19491749754713254b17491978194715471b4609460321074ba7194215360b2b73254b174914091b690b4609460321074ba97b8b253215360b2b7327132b25191b0b690b460b72095103210738598b39083b2532153805370537032b351b251b051325021505310
private theorem box21995_5_gram114_checked : box21995_5_gram114.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram112_right = true :=
  Tree.checkToFrom_close_eq box21995_5_gram114_run (by decide +kernel)

def box21995_5_gram112 : Tree 12 := .split 3 0xb69098b1b051 0 5 (195238138242054) box21995_5_gram113 box21995_5_gram114
private theorem box21995_5_gram112_checked : box21995_5_gram112.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram100_right = true :=
  Tree.checkToFrom_split_eq box21995_5_gram112_run box21995_5_gram112_left_eq box21995_5_gram112_right_eq box21995_5_gram113_checked box21995_5_gram114_checked

def box21995_5_gram100 : Tree 12 := .split 1 0x5310 1 11 (124182835430299) box21995_5_gram101 box21995_5_gram112
private theorem box21995_5_gram100_checked : box21995_5_gram100.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram94_right = true :=
  Tree.checkToFrom_split_eq box21995_5_gram100_run box21995_5_gram100_left_eq box21995_5_gram100_right_eq box21995_5_gram101_checked box21995_5_gram112_checked

def box21995_5_gram94 : Tree 12 := .split 0 0x0 0 5 (184471777903999) box21995_5_gram95 box21995_5_gram100
theorem box21995_5_gram94_checked : box21995_5_gram94.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram93_left = true :=
  Tree.checkToFrom_split_eq box21995_5_gram94_run box21995_5_gram94_left_eq box21995_5_gram94_right_eq box21995_5_gram95_checked box21995_5_gram100_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
