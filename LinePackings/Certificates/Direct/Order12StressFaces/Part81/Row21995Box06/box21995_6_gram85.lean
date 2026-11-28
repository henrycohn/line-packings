module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box06.Bounds

/-! # Gram checks for row 21995 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_6_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram69_right.bind (run row21995Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box21995_6_gram85_run0 : Option (Grid 12) := box21995_6_gram85_run0Rows.map Grid.ofRows
private theorem box21995_6_gram85_run0_eq : (box21995_6_gram69_right.bind (run row21995Orientation.signs 1 0x98b1)) = box21995_6_gram85_run0 := by decide +kernel

private theorem box21995_6_gram85_run : box21995_6_gram69_right.bind (run row21995Orientation.signs 1 0x98b1) = box21995_6_gram85_run0 :=
  box21995_6_gram85_run0_eq

private def box21995_6_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram85_run0 0 0 0 5 (195613790125226) false).map Grid.toRows)
private def box21995_6_gram85_left : Option (Grid 12) := box21995_6_gram85_leftRows.map Grid.ofRows
private theorem box21995_6_gram85_left_eq : splitChild? row21995Orientation.signs box21995_6_gram85_run0 0 0 0 5 (195613790125226) false = box21995_6_gram85_left := by decide +kernel

private def box21995_6_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram85_run0 0 0 0 5 (195613790125226) true).map Grid.toRows)
private def box21995_6_gram85_right : Option (Grid 12) := box21995_6_gram85_rightRows.map Grid.ofRows
private theorem box21995_6_gram85_right_eq : splitChild? row21995Orientation.signs box21995_6_gram85_run0 0 0 0 5 (195613790125226) true = box21995_6_gram85_right := by decide +kernel

private def box21995_6_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram85_left.bind (run row21995Orientation.signs 6 0x712032107053703221505310))).map Grid.toRows)
private def box21995_6_gram86_run0 : Option (Grid 12) := box21995_6_gram86_run0Rows.map Grid.ofRows
private theorem box21995_6_gram86_run0_eq : (box21995_6_gram85_left.bind (run row21995Orientation.signs 6 0x712032107053703221505310)) = box21995_6_gram86_run0 := by decide +kernel

private theorem box21995_6_gram86_run : box21995_6_gram85_left.bind (run row21995Orientation.signs 6 0x712032107053703221505310) = box21995_6_gram86_run0 :=
  box21995_6_gram86_run0_eq

private def box21995_6_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram86_run0 0 0 1 11 (107396839211476) false).map Grid.toRows)
private def box21995_6_gram86_left : Option (Grid 12) := box21995_6_gram86_leftRows.map Grid.ofRows
private theorem box21995_6_gram86_left_eq : splitChild? row21995Orientation.signs box21995_6_gram86_run0 0 0 1 11 (107396839211476) false = box21995_6_gram86_left := by decide +kernel

private def box21995_6_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram86_run0 0 0 1 11 (107396839211476) true).map Grid.toRows)
private def box21995_6_gram86_right : Option (Grid 12) := box21995_6_gram86_rightRows.map Grid.ofRows
private theorem box21995_6_gram86_right_eq : splitChild? row21995Orientation.signs box21995_6_gram86_run0 0 0 1 11 (107396839211476) true = box21995_6_gram86_right := by decide +kernel

private def box21995_6_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram86_left.bind (run row21995Orientation.signs 7 0xb46073857532b690738585b1b051))).map Grid.toRows)
private def box21995_6_gram87_run0 : Option (Grid 12) := box21995_6_gram87_run0Rows.map Grid.ofRows
private theorem box21995_6_gram87_run0_eq : (box21995_6_gram86_left.bind (run row21995Orientation.signs 7 0xb46073857532b690738585b1b051)) = box21995_6_gram87_run0 := by decide +kernel

private theorem box21995_6_gram87_run : box21995_6_gram86_left.bind (run row21995Orientation.signs 7 0xb46073857532b690738585b1b051) = box21995_6_gram87_run0 :=
  box21995_6_gram87_run0_eq

private def box21995_6_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram87_run0 0 0 0 5 (190233717944317) false).map Grid.toRows)
private def box21995_6_gram87_left : Option (Grid 12) := box21995_6_gram87_leftRows.map Grid.ofRows
private theorem box21995_6_gram87_left_eq : splitChild? row21995Orientation.signs box21995_6_gram87_run0 0 0 0 5 (190233717944317) false = box21995_6_gram87_left := by decide +kernel

private def box21995_6_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram87_run0 0 0 0 5 (190233717944317) true).map Grid.toRows)
private def box21995_6_gram87_right : Option (Grid 12) := box21995_6_gram87_rightRows.map Grid.ofRows
private theorem box21995_6_gram87_right_eq : splitChild? row21995Orientation.signs box21995_6_gram87_run0 0 0 0 5 (190233717944317) true = box21995_6_gram87_right := by decide +kernel

private def box21995_6_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram87_left.bind (run row21995Orientation.signs 32 0x74b1b781b471b4517451b7415431b46074ba71ba4375a16461b2b7327532713254b1a6b0b690b460b720321074baa087738580b380537053a8b2a0b260b2b732753282b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_6_gram88_run0 : Option (Grid 12) := box21995_6_gram88_run0Rows.map Grid.ofRows
private theorem box21995_6_gram88_run0_eq : (box21995_6_gram87_left.bind (run row21995Orientation.signs 32 0x74b1b781b471b4517451b7415431b46074ba71ba4375a16461b2b7327532713254b1a6b0b690b460b720321074baa087738580b380537053a8b2a0b260b2b732753282b1b351b251b051325021505310)) = box21995_6_gram88_run0 := by decide +kernel

private def box21995_6_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram88_run0.bind (run row21995Orientation.signs 8 0x74b1b781b471b4517451b7415431b460))).map Grid.toRows)
private def box21995_6_gram88_run32 : Option (Grid 12) := box21995_6_gram88_run32Rows.map Grid.ofRows
private theorem box21995_6_gram88_run32_eq : (box21995_6_gram88_run0.bind (run row21995Orientation.signs 8 0x74b1b781b471b4517451b7415431b460)) = box21995_6_gram88_run32 := by decide +kernel

private theorem box21995_6_gram88_run : box21995_6_gram87_left.bind (run row21995Orientation.signs 40 0x74b1b781b471b4517451b7415431b46074ba71ba4375a16461b2b7327532713254b1a6b0b690b460b720321074baa087738580b380537053a8b2a0b260b2b732753282b1b351b251b051325021505310) = box21995_6_gram88_run32 :=
  run_from_eq row21995Orientation.signs 32 8 0x74b1b781b471b4517451b7415431b46074ba71ba4375a16461b2b7327532713254b1a6b0b690b460b720321074baa087738580b380537053a8b2a0b260b2b732753282b1b351b251b051325021505310 box21995_6_gram88_run0_eq (box21995_6_gram88_run32_eq)

def box21995_6_gram88 : Tree 12 := .close 40 0x74b1b781b471b4517451b7415431b46074ba71ba4375a16461b2b7327532713254b1a6b0b690b460b720321074baa087738580b380537053a8b2a0b260b2b732753282b1b351b251b051325021505310
private theorem box21995_6_gram88_checked : box21995_6_gram88.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram87_left = true :=
  Tree.checkToFrom_close_eq box21995_6_gram88_run (by decide +kernel)

private def box21995_6_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram87_right.bind (run row21995Orientation.signs 32 0x74ba74534372547174514351b7415431b46074ba738543757194b7327532713254b142b1749191b0b690b4609460321074ba97b8738598b39083805360b2b7327532b351b251b051325021505310))).map Grid.toRows)
private def box21995_6_gram89_run0 : Option (Grid 12) := box21995_6_gram89_run0Rows.map Grid.ofRows
private theorem box21995_6_gram89_run0_eq : (box21995_6_gram87_right.bind (run row21995Orientation.signs 32 0x74ba74534372547174514351b7415431b46074ba738543757194b7327532713254b142b1749191b0b690b4609460321074ba97b8738598b39083805360b2b7327532b351b251b051325021505310)) = box21995_6_gram89_run0 := by decide +kernel

private def box21995_6_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram89_run0.bind (run row21995Orientation.signs 7 0x74ba74534372547174514351b741))).map Grid.toRows)
private def box21995_6_gram89_run32 : Option (Grid 12) := box21995_6_gram89_run32Rows.map Grid.ofRows
private theorem box21995_6_gram89_run32_eq : (box21995_6_gram89_run0.bind (run row21995Orientation.signs 7 0x74ba74534372547174514351b741)) = box21995_6_gram89_run32 := by decide +kernel

private theorem box21995_6_gram89_run : box21995_6_gram87_right.bind (run row21995Orientation.signs 39 0x74ba74534372547174514351b7415431b46074ba738543757194b7327532713254b142b1749191b0b690b4609460321074ba97b8738598b39083805360b2b7327532b351b251b051325021505310) = box21995_6_gram89_run32 :=
  run_from_eq row21995Orientation.signs 32 7 0x74ba74534372547174514351b7415431b46074ba738543757194b7327532713254b142b1749191b0b690b4609460321074ba97b8738598b39083805360b2b7327532b351b251b051325021505310 box21995_6_gram89_run0_eq (box21995_6_gram89_run32_eq)

def box21995_6_gram89 : Tree 12 := .close 39 0x74ba74534372547174514351b7415431b46074ba738543757194b7327532713254b142b1749191b0b690b4609460321074ba97b8738598b39083805360b2b7327532b351b251b051325021505310
private theorem box21995_6_gram89_checked : box21995_6_gram89.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram87_right = true :=
  Tree.checkToFrom_close_eq box21995_6_gram89_run (by decide +kernel)

def box21995_6_gram87 : Tree 12 := .split 7 0xb46073857532b690738585b1b051 0 5 (190233717944317) box21995_6_gram88 box21995_6_gram89
private theorem box21995_6_gram87_checked : box21995_6_gram87.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram86_left = true :=
  Tree.checkToFrom_split_eq box21995_6_gram87_run box21995_6_gram87_left_eq box21995_6_gram87_right_eq box21995_6_gram88_checked box21995_6_gram89_checked

private def box21995_6_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram86_right.bind (run row21995Orientation.signs 19 0x73857153753273857532b46097b8738598b3b732753291b0b690b720b310738585b1b251b051))).map Grid.toRows)
private def box21995_6_gram90_run0 : Option (Grid 12) := box21995_6_gram90_run0Rows.map Grid.ofRows
private theorem box21995_6_gram90_run0_eq : (box21995_6_gram86_right.bind (run row21995Orientation.signs 19 0x73857153753273857532b46097b8738598b3b732753291b0b690b720b310738585b1b251b051)) = box21995_6_gram90_run0 := by decide +kernel

private theorem box21995_6_gram90_run : box21995_6_gram86_right.bind (run row21995Orientation.signs 19 0x73857153753273857532b46097b8738598b3b732753291b0b690b720b310738585b1b251b051) = box21995_6_gram90_run0 :=
  box21995_6_gram90_run0_eq

private def box21995_6_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram90_run0 0 0 0 5 (190233717944317) false).map Grid.toRows)
private def box21995_6_gram90_left : Option (Grid 12) := box21995_6_gram90_leftRows.map Grid.ofRows
private theorem box21995_6_gram90_left_eq : splitChild? row21995Orientation.signs box21995_6_gram90_run0 0 0 0 5 (190233717944317) false = box21995_6_gram90_left := by decide +kernel

private def box21995_6_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram90_run0 0 0 0 5 (190233717944317) true).map Grid.toRows)
private def box21995_6_gram90_right : Option (Grid 12) := box21995_6_gram90_rightRows.map Grid.ofRows
private theorem box21995_6_gram90_right_eq : splitChild? row21995Orientation.signs box21995_6_gram90_run0 0 0 0 5 (190233717944317) true = box21995_6_gram90_right := by decide +kernel

private def box21995_6_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram90_left.bind (run row21995Orientation.signs 32 0xb481b4718471b45184517451543143b0b460b74074ba847543757194705384b28472753254b142b17491b741b690b4609460b720712074ba97b8738598b382b360b2b7327532713274919781b351b251b051325021505310))).map Grid.toRows)
private def box21995_6_gram91_run0 : Option (Grid 12) := box21995_6_gram91_run0Rows.map Grid.ofRows
private theorem box21995_6_gram91_run0_eq : (box21995_6_gram90_left.bind (run row21995Orientation.signs 32 0xb481b4718471b45184517451543143b0b460b74074ba847543757194705384b28472753254b142b17491b741b690b4609460b720712074ba97b8738598b382b360b2b7327532713274919781b351b251b051325021505310)) = box21995_6_gram91_run0 := by decide +kernel

private def box21995_6_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram91_run0.bind (run row21995Orientation.signs 12 0xb481b4718471b45184517451543143b0b460b74074ba8475))).map Grid.toRows)
private def box21995_6_gram91_run32 : Option (Grid 12) := box21995_6_gram91_run32Rows.map Grid.ofRows
private theorem box21995_6_gram91_run32_eq : (box21995_6_gram91_run0.bind (run row21995Orientation.signs 12 0xb481b4718471b45184517451543143b0b460b74074ba8475)) = box21995_6_gram91_run32 := by decide +kernel

private theorem box21995_6_gram91_run : box21995_6_gram90_left.bind (run row21995Orientation.signs 44 0xb481b4718471b45184517451543143b0b460b74074ba847543757194705384b28472753254b142b17491b741b690b4609460b720712074ba97b8738598b382b360b2b7327532713274919781b351b251b051325021505310) = box21995_6_gram91_run32 :=
  run_from_eq row21995Orientation.signs 32 12 0xb481b4718471b45184517451543143b0b460b74074ba847543757194705384b28472753254b142b17491b741b690b4609460b720712074ba97b8738598b382b360b2b7327532713274919781b351b251b051325021505310 box21995_6_gram91_run0_eq (box21995_6_gram91_run32_eq)

def box21995_6_gram91 : Tree 12 := .close 44 0xb481b4718471b45184517451543143b0b460b74074ba847543757194705384b28472753254b142b17491b741b690b4609460b720712074ba97b8738598b382b360b2b7327532713274919781b351b251b051325021505310
private theorem box21995_6_gram91_checked : box21995_6_gram91.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram90_left = true :=
  Tree.checkToFrom_close_eq box21995_6_gram91_run (by decide +kernel)

private def box21995_6_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram90_right.bind (run row21995Orientation.signs 32 0x41a7a19797a4a1947194917491649754745361b243727532713274b1b78197819471547143514231b690946074ba97b873854375719460b2b732753254b142b1749191b0b690b4609460b72071209510321074ba97b8738598b385b39083805360b2b7327532b351b251b051325021505310))).map Grid.toRows)
private def box21995_6_gram92_run0 : Option (Grid 12) := box21995_6_gram92_run0Rows.map Grid.ofRows
private theorem box21995_6_gram92_run0_eq : (box21995_6_gram90_right.bind (run row21995Orientation.signs 32 0x41a7a19797a4a1947194917491649754745361b243727532713274b1b78197819471547143514231b690946074ba97b873854375719460b2b732753254b142b1749191b0b690b4609460b72071209510321074ba97b8738598b385b39083805360b2b7327532b351b251b051325021505310)) = box21995_6_gram92_run0 := by decide +kernel

private def box21995_6_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram92_run0.bind (run row21995Orientation.signs 25 0x41a7a19797a4a1947194917491649754745361b243727532713274b1b78197819471547143514231b690946074ba97b87385))).map Grid.toRows)
private def box21995_6_gram92_run32 : Option (Grid 12) := box21995_6_gram92_run32Rows.map Grid.ofRows
private theorem box21995_6_gram92_run32_eq : (box21995_6_gram92_run0.bind (run row21995Orientation.signs 25 0x41a7a19797a4a1947194917491649754745361b243727532713274b1b78197819471547143514231b690946074ba97b87385)) = box21995_6_gram92_run32 := by decide +kernel

private theorem box21995_6_gram92_run : box21995_6_gram90_right.bind (run row21995Orientation.signs 57 0x41a7a19797a4a1947194917491649754745361b243727532713274b1b78197819471547143514231b690946074ba97b873854375719460b2b732753254b142b1749191b0b690b4609460b72071209510321074ba97b8738598b385b39083805360b2b7327532b351b251b051325021505310) = box21995_6_gram92_run32 :=
  run_from_eq row21995Orientation.signs 32 25 0x41a7a19797a4a1947194917491649754745361b243727532713274b1b78197819471547143514231b690946074ba97b873854375719460b2b732753254b142b1749191b0b690b4609460b72071209510321074ba97b8738598b385b39083805360b2b7327532b351b251b051325021505310 box21995_6_gram92_run0_eq (box21995_6_gram92_run32_eq)

def box21995_6_gram92 : Tree 12 := .close 57 0x41a7a19797a4a1947194917491649754745361b243727532713274b1b78197819471547143514231b690946074ba97b873854375719460b2b732753254b142b1749191b0b690b4609460b72071209510321074ba97b8738598b385b39083805360b2b7327532b351b251b051325021505310
private theorem box21995_6_gram92_checked : box21995_6_gram92.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram90_right = true :=
  Tree.checkToFrom_close_eq box21995_6_gram92_run (by decide +kernel)

def box21995_6_gram90 : Tree 12 := .split 19 0x73857153753273857532b46097b8738598b3b732753291b0b690b720b310738585b1b251b051 0 5 (190233717944317) box21995_6_gram91 box21995_6_gram92
private theorem box21995_6_gram90_checked : box21995_6_gram90.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram86_right = true :=
  Tree.checkToFrom_split_eq box21995_6_gram90_run box21995_6_gram90_left_eq box21995_6_gram90_right_eq box21995_6_gram91_checked box21995_6_gram92_checked

def box21995_6_gram86 : Tree 12 := .split 6 0x712032107053703221505310 1 11 (107396839211476) box21995_6_gram87 box21995_6_gram90
private theorem box21995_6_gram86_checked : box21995_6_gram86.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram85_left = true :=
  Tree.checkToFrom_split_eq box21995_6_gram86_run box21995_6_gram86_left_eq box21995_6_gram86_right_eq box21995_6_gram87_checked box21995_6_gram90_checked

private def box21995_6_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram85_right.bind (run row21995Orientation.signs 4 0x9083805321505310))).map Grid.toRows)
private def box21995_6_gram93_run0 : Option (Grid 12) := box21995_6_gram93_run0Rows.map Grid.ofRows
private theorem box21995_6_gram93_run0_eq : (box21995_6_gram85_right.bind (run row21995Orientation.signs 4 0x9083805321505310)) = box21995_6_gram93_run0 := by decide +kernel

private theorem box21995_6_gram93_run : box21995_6_gram85_right.bind (run row21995Orientation.signs 4 0x9083805321505310) = box21995_6_gram93_run0 :=
  box21995_6_gram93_run0_eq

private def box21995_6_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram93_run0 0 0 1 11 (107396839211476) false).map Grid.toRows)
private def box21995_6_gram93_left : Option (Grid 12) := box21995_6_gram93_leftRows.map Grid.ofRows
private theorem box21995_6_gram93_left_eq : splitChild? row21995Orientation.signs box21995_6_gram93_run0 0 0 1 11 (107396839211476) false = box21995_6_gram93_left := by decide +kernel

private def box21995_6_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram93_run0 0 0 1 11 (107396839211476) true).map Grid.toRows)
private def box21995_6_gram93_right : Option (Grid 12) := box21995_6_gram93_rightRows.map Grid.ofRows
private theorem box21995_6_gram93_right_eq : splitChild? row21995Orientation.signs box21995_6_gram93_run0 0 0 1 11 (107396839211476) true = box21995_6_gram93_right := by decide +kernel

private def box21995_6_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram93_left.bind (run row21995Orientation.signs 10 0xb460a3b8a8b2b6907385825385b1b351b251b051))).map Grid.toRows)
private def box21995_6_gram94_run0 : Option (Grid 12) := box21995_6_gram94_run0Rows.map Grid.ofRows
private theorem box21995_6_gram94_run0_eq : (box21995_6_gram93_left.bind (run row21995Orientation.signs 10 0xb460a3b8a8b2b6907385825385b1b351b251b051)) = box21995_6_gram94_run0 := by decide +kernel

private theorem box21995_6_gram94_run : box21995_6_gram93_left.bind (run row21995Orientation.signs 10 0xb460a3b8a8b2b6907385825385b1b351b251b051) = box21995_6_gram94_run0 :=
  box21995_6_gram94_run0_eq

private def box21995_6_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram94_run0 0 0 0 5 (200993862306134) false).map Grid.toRows)
private def box21995_6_gram94_left : Option (Grid 12) := box21995_6_gram94_leftRows.map Grid.ofRows
private theorem box21995_6_gram94_left_eq : splitChild? row21995Orientation.signs box21995_6_gram94_run0 0 0 0 5 (200993862306134) false = box21995_6_gram94_left := by decide +kernel

private def box21995_6_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram94_run0 0 0 0 5 (200993862306134) true).map Grid.toRows)
private def box21995_6_gram94_right : Option (Grid 12) := box21995_6_gram94_rightRows.map Grid.ofRows
private theorem box21995_6_gram94_right_eq : splitChild? row21995Orientation.signs box21995_6_gram94_run0 0 0 0 5 (200993862306134) true = box21995_6_gram94_right := by decide +kernel

private def box21995_6_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram94_left.bind (run row21995Orientation.signs 32 0xb1a7a18771a4a194a164b732713274b1b781a690b460946074baa18773857194a0b361b297627652b73275327132a8917491409192b091b0b690b460946074ba97b8a3b87385a164908365b261b2b732753240b1b690a690b460b72071203210a087738598b380b3908380537053a8b2a0b260b27032b351b251b05121505310))).map Grid.toRows)
private def box21995_6_gram95_run0 : Option (Grid 12) := box21995_6_gram95_run0Rows.map Grid.ofRows
private theorem box21995_6_gram95_run0_eq : (box21995_6_gram94_left.bind (run row21995Orientation.signs 32 0xb1a7a18771a4a194a164b732713274b1b781a690b460946074baa18773857194a0b361b297627652b73275327132a8917491409192b091b0b690b460946074ba97b8a3b87385a164908365b261b2b732753240b1b690a690b460b72071203210a087738598b380b3908380537053a8b2a0b260b27032b351b251b05121505310)) = box21995_6_gram95_run0 := by decide +kernel

private def box21995_6_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram95_run0.bind (run row21995Orientation.signs 32 0xb1a7a18771a4a194a164b732713274b1b781a690b460946074baa18773857194a0b361b297627652b73275327132a8917491409192b091b0b690b460946074ba))).map Grid.toRows)
private def box21995_6_gram95_run32 : Option (Grid 12) := box21995_6_gram95_run32Rows.map Grid.ofRows
private theorem box21995_6_gram95_run32_eq : (box21995_6_gram95_run0.bind (run row21995Orientation.signs 32 0xb1a7a18771a4a194a164b732713274b1b781a690b460946074baa18773857194a0b361b297627652b73275327132a8917491409192b091b0b690b460946074ba)) = box21995_6_gram95_run32 := by decide +kernel

private theorem box21995_6_gram95_run : box21995_6_gram94_left.bind (run row21995Orientation.signs 64 0xb1a7a18771a4a194a164b732713274b1b781a690b460946074baa18773857194a0b361b297627652b73275327132a8917491409192b091b0b690b460946074ba97b8a3b87385a164908365b261b2b732753240b1b690a690b460b72071203210a087738598b380b3908380537053a8b2a0b260b27032b351b251b05121505310) = box21995_6_gram95_run32 :=
  run_from_eq row21995Orientation.signs 32 32 0xb1a7a18771a4a194a164b732713274b1b781a690b460946074baa18773857194a0b361b297627652b73275327132a8917491409192b091b0b690b460946074ba97b8a3b87385a164908365b261b2b732753240b1b690a690b460b72071203210a087738598b380b3908380537053a8b2a0b260b27032b351b251b05121505310 box21995_6_gram95_run0_eq (box21995_6_gram95_run32_eq)

def box21995_6_gram95 : Tree 12 := .close 64 0xb1a7a18771a4a194a164b732713274b1b781a690b460946074baa18773857194a0b361b297627652b73275327132a8917491409192b091b0b690b460946074ba97b8a3b87385a164908365b261b2b732753240b1b690a690b460b72071203210a087738598b380b3908380537053a8b2a0b260b27032b351b251b05121505310
private theorem box21995_6_gram95_checked : box21995_6_gram95.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram94_left = true :=
  Tree.checkToFrom_close_eq box21995_6_gram95_run (by decide +kernel)

private def box21995_6_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram94_right.bind (run row21995Orientation.signs 32 0xa18771a4a1947132a8917491978191b0946074ba71baa1b57385a164a5b397839083815361b260b2b73275327132409191b0b690a690b49094603210a3b8738598b385b3a0b39083b2538053a8b2a0b240b1b351b251b05121505310))).map Grid.toRows)
private def box21995_6_gram96_run0 : Option (Grid 12) := box21995_6_gram96_run0Rows.map Grid.ofRows
private theorem box21995_6_gram96_run0_eq : (box21995_6_gram94_right.bind (run row21995Orientation.signs 32 0xa18771a4a1947132a8917491978191b0946074ba71baa1b57385a164a5b397839083815361b260b2b73275327132409191b0b690a690b49094603210a3b8738598b385b3a0b39083b2538053a8b2a0b240b1b351b251b05121505310)) = box21995_6_gram96_run0 := by decide +kernel

private def box21995_6_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram96_run0.bind (run row21995Orientation.signs 14 0xa18771a4a1947132a8917491978191b0946074ba71baa1b57385a164))).map Grid.toRows)
private def box21995_6_gram96_run32 : Option (Grid 12) := box21995_6_gram96_run32Rows.map Grid.ofRows
private theorem box21995_6_gram96_run32_eq : (box21995_6_gram96_run0.bind (run row21995Orientation.signs 14 0xa18771a4a1947132a8917491978191b0946074ba71baa1b57385a164)) = box21995_6_gram96_run32 := by decide +kernel

private theorem box21995_6_gram96_run : box21995_6_gram94_right.bind (run row21995Orientation.signs 46 0xa18771a4a1947132a8917491978191b0946074ba71baa1b57385a164a5b397839083815361b260b2b73275327132409191b0b690a690b49094603210a3b8738598b385b3a0b39083b2538053a8b2a0b240b1b351b251b05121505310) = box21995_6_gram96_run32 :=
  run_from_eq row21995Orientation.signs 32 14 0xa18771a4a1947132a8917491978191b0946074ba71baa1b57385a164a5b397839083815361b260b2b73275327132409191b0b690a690b49094603210a3b8738598b385b3a0b39083b2538053a8b2a0b240b1b351b251b05121505310 box21995_6_gram96_run0_eq (box21995_6_gram96_run32_eq)

def box21995_6_gram96 : Tree 12 := .close 46 0xa18771a4a1947132a8917491978191b0946074ba71baa1b57385a164a5b397839083815361b260b2b73275327132409191b0b690a690b49094603210a3b8738598b385b3a0b39083b2538053a8b2a0b240b1b351b251b05121505310
private theorem box21995_6_gram96_checked : box21995_6_gram96.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram94_right = true :=
  Tree.checkToFrom_close_eq box21995_6_gram96_run (by decide +kernel)

def box21995_6_gram94 : Tree 12 := .split 10 0xb460a3b8a8b2b6907385825385b1b351b251b051 0 5 (200993862306134) box21995_6_gram95 box21995_6_gram96
private theorem box21995_6_gram94_checked : box21995_6_gram94.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram93_left = true :=
  Tree.checkToFrom_split_eq box21995_6_gram94_run box21995_6_gram94_left_eq box21995_6_gram94_right_eq box21995_6_gram95_checked box21995_6_gram96_checked

private def box21995_6_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram93_right.bind (run row21995Orientation.signs 6 0xb460b720b6907385b251b051))).map Grid.toRows)
private def box21995_6_gram97_run0 : Option (Grid 12) := box21995_6_gram97_run0Rows.map Grid.ofRows
private theorem box21995_6_gram97_run0_eq : (box21995_6_gram93_right.bind (run row21995Orientation.signs 6 0xb460b720b6907385b251b051)) = box21995_6_gram97_run0 := by decide +kernel

private theorem box21995_6_gram97_run : box21995_6_gram93_right.bind (run row21995Orientation.signs 6 0xb460b720b6907385b251b051) = box21995_6_gram97_run0 :=
  box21995_6_gram97_run0_eq

private def box21995_6_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram97_run0 0 0 0 5 (200993862306134) false).map Grid.toRows)
private def box21995_6_gram97_left : Option (Grid 12) := box21995_6_gram97_leftRows.map Grid.ofRows
private theorem box21995_6_gram97_left_eq : splitChild? row21995Orientation.signs box21995_6_gram97_run0 0 0 0 5 (200993862306134) false = box21995_6_gram97_left := by decide +kernel

private def box21995_6_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram97_run0 0 0 0 5 (200993862306134) true).map Grid.toRows)
private def box21995_6_gram97_right : Option (Grid 12) := box21995_6_gram97_rightRows.map Grid.ofRows
private theorem box21995_6_gram97_right_eq : splitChild? row21995Orientation.signs box21995_6_gram97_run0 0 0 0 5 (200993862306134) true = box21995_6_gram97_right := by decide +kernel

private def box21995_6_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram97_left.bind (run row21995Orientation.signs 32 0x974074ba97b8975497b3745354714351b741b460951074ba7194b73254b17491409191b0b690b490b4609460b7207120321074ba97b8738598b385b39083805360b2b73271327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_6_gram98_run0 : Option (Grid 12) := box21995_6_gram98_run0Rows.map Grid.ofRows
private theorem box21995_6_gram98_run0_eq : (box21995_6_gram97_left.bind (run row21995Orientation.signs 32 0x974074ba97b8975497b3745354714351b741b460951074ba7194b73254b17491409191b0b690b490b4609460b7207120321074ba97b8738598b385b39083805360b2b73271327032b351b251b051325021505310)) = box21995_6_gram98_run0 := by decide +kernel

private def box21995_6_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram98_run0.bind (run row21995Orientation.signs 10 0x974074ba97b8975497b3745354714351b741b460))).map Grid.toRows)
private def box21995_6_gram98_run32 : Option (Grid 12) := box21995_6_gram98_run32Rows.map Grid.ofRows
private theorem box21995_6_gram98_run32_eq : (box21995_6_gram98_run0.bind (run row21995Orientation.signs 10 0x974074ba97b8975497b3745354714351b741b460)) = box21995_6_gram98_run32 := by decide +kernel

private theorem box21995_6_gram98_run : box21995_6_gram97_left.bind (run row21995Orientation.signs 42 0x974074ba97b8975497b3745354714351b741b460951074ba7194b73254b17491409191b0b690b490b4609460b7207120321074ba97b8738598b385b39083805360b2b73271327032b351b251b051325021505310) = box21995_6_gram98_run32 :=
  run_from_eq row21995Orientation.signs 32 10 0x974074ba97b8975497b3745354714351b741b460951074ba7194b73254b17491409191b0b690b490b4609460b7207120321074ba97b8738598b385b39083805360b2b73271327032b351b251b051325021505310 box21995_6_gram98_run0_eq (box21995_6_gram98_run32_eq)

def box21995_6_gram98 : Tree 12 := .close 42 0x974074ba97b8975497b3745354714351b741b460951074ba7194b73254b17491409191b0b690b490b4609460b7207120321074ba97b8738598b385b39083805360b2b73271327032b351b251b051325021505310
private theorem box21995_6_gram98_checked : box21995_6_gram98.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram97_left = true :=
  Tree.checkToFrom_close_eq box21995_6_gram98_run (by decide +kernel)

private def box21995_6_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram97_right.bind (run row21995Orientation.signs 32 0x732171baa1877385a1947194a16497838153a8b261b2b73275327132749191b0b690a6909460b720321074baa0b997b8738598b385b382b39083b2538053a0b260b2b73271327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_6_gram99_run0 : Option (Grid 12) := box21995_6_gram99_run0Rows.map Grid.ofRows
private theorem box21995_6_gram99_run0_eq : (box21995_6_gram97_right.bind (run row21995Orientation.signs 32 0x732171baa1877385a1947194a16497838153a8b261b2b73275327132749191b0b690a6909460b720321074baa0b997b8738598b385b382b39083b2538053a0b260b2b73271327032b351b251b051325021505310)) = box21995_6_gram99_run0 := by decide +kernel

private def box21995_6_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram99_run0.bind (run row21995Orientation.signs 10 0x732171baa1877385a1947194a16497838153a8b2))).map Grid.toRows)
private def box21995_6_gram99_run32 : Option (Grid 12) := box21995_6_gram99_run32Rows.map Grid.ofRows
private theorem box21995_6_gram99_run32_eq : (box21995_6_gram99_run0.bind (run row21995Orientation.signs 10 0x732171baa1877385a1947194a16497838153a8b2)) = box21995_6_gram99_run32 := by decide +kernel

private theorem box21995_6_gram99_run : box21995_6_gram97_right.bind (run row21995Orientation.signs 42 0x732171baa1877385a1947194a16497838153a8b261b2b73275327132749191b0b690a6909460b720321074baa0b997b8738598b385b382b39083b2538053a0b260b2b73271327032b351b251b051325021505310) = box21995_6_gram99_run32 :=
  run_from_eq row21995Orientation.signs 32 10 0x732171baa1877385a1947194a16497838153a8b261b2b73275327132749191b0b690a6909460b720321074baa0b997b8738598b385b382b39083b2538053a0b260b2b73271327032b351b251b051325021505310 box21995_6_gram99_run0_eq (box21995_6_gram99_run32_eq)

def box21995_6_gram99 : Tree 12 := .close 42 0x732171baa1877385a1947194a16497838153a8b261b2b73275327132749191b0b690a6909460b720321074baa0b997b8738598b385b382b39083b2538053a0b260b2b73271327032b351b251b051325021505310
private theorem box21995_6_gram99_checked : box21995_6_gram99.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram97_right = true :=
  Tree.checkToFrom_close_eq box21995_6_gram99_run (by decide +kernel)

def box21995_6_gram97 : Tree 12 := .split 6 0xb460b720b6907385b251b051 0 5 (200993862306134) box21995_6_gram98 box21995_6_gram99
private theorem box21995_6_gram97_checked : box21995_6_gram97.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram93_right = true :=
  Tree.checkToFrom_split_eq box21995_6_gram97_run box21995_6_gram97_left_eq box21995_6_gram97_right_eq box21995_6_gram98_checked box21995_6_gram99_checked

def box21995_6_gram93 : Tree 12 := .split 4 0x9083805321505310 1 11 (107396839211476) box21995_6_gram94 box21995_6_gram97
private theorem box21995_6_gram93_checked : box21995_6_gram93.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram85_right = true :=
  Tree.checkToFrom_split_eq box21995_6_gram93_run box21995_6_gram93_left_eq box21995_6_gram93_right_eq box21995_6_gram94_checked box21995_6_gram97_checked

def box21995_6_gram85 : Tree 12 := .split 1 0x98b1 0 5 (195613790125226) box21995_6_gram86 box21995_6_gram93
theorem box21995_6_gram85_checked : box21995_6_gram85.checkToFrom row21995Orientation.signs (fun _ => false) box21995_6_gram69_right = true :=
  Tree.checkToFrom_split_eq box21995_6_gram85_run box21995_6_gram85_left_eq box21995_6_gram85_right_eq box21995_6_gram86_checked box21995_6_gram93_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
