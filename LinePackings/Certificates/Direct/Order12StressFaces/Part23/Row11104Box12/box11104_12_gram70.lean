module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box12.Bounds

/-! # Gram checks for row 11104 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11104_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram34_right.bind (run row11104Orientation.signs 4 0x9243324093644031))).map Grid.toRows)
private def box11104_12_gram70_run0 : Option (Grid 12) := box11104_12_gram70_run0Rows.map Grid.ofRows
private theorem box11104_12_gram70_run0_eq : (box11104_12_gram34_right.bind (run row11104Orientation.signs 4 0x9243324093644031)) = box11104_12_gram70_run0 := by decide +kernel

private theorem box11104_12_gram70_run : box11104_12_gram34_right.bind (run row11104Orientation.signs 4 0x9243324093644031) = box11104_12_gram70_run0 :=
  box11104_12_gram70_run0_eq

private def box11104_12_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram70_run0 0 0 3 6 (90443563525372) false).map Grid.toRows)
private def box11104_12_gram70_left : Option (Grid 12) := box11104_12_gram70_leftRows.map Grid.ofRows
private theorem box11104_12_gram70_left_eq : splitChild? row11104Orientation.signs box11104_12_gram70_run0 0 0 3 6 (90443563525372) false = box11104_12_gram70_left := by decide +kernel

private def box11104_12_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram70_run0 0 0 3 6 (90443563525372) true).map Grid.toRows)
private def box11104_12_gram70_right : Option (Grid 12) := box11104_12_gram70_rightRows.map Grid.ofRows
private theorem box11104_12_gram70_right_eq : splitChild? row11104Orientation.signs box11104_12_gram70_run0 0 0 3 6 (90443563525372) true = box11104_12_gram70_right := by decide +kernel

private def box11104_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram70_left.bind (run row11104Orientation.signs 7 0x42633240926472634263a2545463))).map Grid.toRows)
private def box11104_12_gram71_run0 : Option (Grid 12) := box11104_12_gram71_run0Rows.map Grid.ofRows
private theorem box11104_12_gram71_run0_eq : (box11104_12_gram70_left.bind (run row11104Orientation.signs 7 0x42633240926472634263a2545463)) = box11104_12_gram71_run0 := by decide +kernel

private theorem box11104_12_gram71_run : box11104_12_gram70_left.bind (run row11104Orientation.signs 7 0x42633240926472634263a2545463) = box11104_12_gram71_run0 :=
  box11104_12_gram71_run0_eq

private def box11104_12_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram71_run0 0 0 3 4 (85113871713007) false).map Grid.toRows)
private def box11104_12_gram71_left : Option (Grid 12) := box11104_12_gram71_leftRows.map Grid.ofRows
private theorem box11104_12_gram71_left_eq : splitChild? row11104Orientation.signs box11104_12_gram71_run0 0 0 3 4 (85113871713007) false = box11104_12_gram71_left := by decide +kernel

private def box11104_12_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram71_run0 0 0 3 4 (85113871713007) true).map Grid.toRows)
private def box11104_12_gram71_right : Option (Grid 12) := box11104_12_gram71_rightRows.map Grid.ofRows
private theorem box11104_12_gram71_right_eq : splitChild? row11104Orientation.signs box11104_12_gram71_run0 0 0 3 4 (85113871713007) true = box11104_12_gram71_right := by decide +kernel

private def box11104_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram71_left.bind (run row11104Orientation.signs 32 0x74b2b4a274a2a732b480b2a4b273a253a3428490b4803240b3a9b0a9b097a097b07372637063a253a2438043a3729062a342a0426042a73284904263a2538043a372936290626042a7327261a3418490a34032407430b098a197a0979264726342637063a25391432143a043904390626042a341a3403240b398a197a09793649264746342639143936290627432603240313240))).map Grid.toRows)
private def box11104_12_gram72_run0 : Option (Grid 12) := box11104_12_gram72_run0Rows.map Grid.ofRows
private theorem box11104_12_gram72_run0_eq : (box11104_12_gram71_left.bind (run row11104Orientation.signs 32 0x74b2b4a274a2a732b480b2a4b273a253a3428490b4803240b3a9b0a9b097a097b07372637063a253a2438043a3729062a342a0426042a73284904263a2538043a372936290626042a7327261a3418490a34032407430b098a197a0979264726342637063a25391432143a043904390626042a341a3403240b398a197a09793649264746342639143936290627432603240313240)) = box11104_12_gram72_run0 := by decide +kernel

private def box11104_12_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram72_run0.bind (run row11104Orientation.signs 32 0x74b2b4a274a2a732b480b2a4b273a253a3428490b4803240b3a9b0a9b097a097b07372637063a253a2438043a3729062a342a0426042a73284904263a2538043a372936290626042a7327261a3418490a3403240))).map Grid.toRows)
private def box11104_12_gram72_run32 : Option (Grid 12) := box11104_12_gram72_run32Rows.map Grid.ofRows
private theorem box11104_12_gram72_run32_eq : (box11104_12_gram72_run0.bind (run row11104Orientation.signs 32 0x74b2b4a274a2a732b480b2a4b273a253a3428490b4803240b3a9b0a9b097a097b07372637063a253a2438043a3729062a342a0426042a73284904263a2538043a372936290626042a7327261a3418490a3403240)) = box11104_12_gram72_run32 := by decide +kernel

private def box11104_12_gram72_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram72_run32.bind (run row11104Orientation.signs 10 0x74b2b4a274a2a732b480b2a4b273a253a3428490))).map Grid.toRows)
private def box11104_12_gram72_run64 : Option (Grid 12) := box11104_12_gram72_run64Rows.map Grid.ofRows
private theorem box11104_12_gram72_run64_eq : (box11104_12_gram72_run32.bind (run row11104Orientation.signs 10 0x74b2b4a274a2a732b480b2a4b273a253a3428490)) = box11104_12_gram72_run64 := by decide +kernel

private theorem box11104_12_gram72_run : box11104_12_gram71_left.bind (run row11104Orientation.signs 74 0x74b2b4a274a2a732b480b2a4b273a253a3428490b4803240b3a9b0a9b097a097b07372637063a253a2438043a3729062a342a0426042a73284904263a2538043a372936290626042a7327261a3418490a34032407430b098a197a0979264726342637063a25391432143a043904390626042a341a3403240b398a197a09793649264746342639143936290627432603240313240) = box11104_12_gram72_run64 :=
  run_from_eq row11104Orientation.signs 32 42 0x74b2b4a274a2a732b480b2a4b273a253a3428490b4803240b3a9b0a9b097a097b07372637063a253a2438043a3729062a342a0426042a73284904263a2538043a372936290626042a7327261a3418490a34032407430b098a197a0979264726342637063a25391432143a043904390626042a341a3403240b398a197a09793649264746342639143936290627432603240313240 box11104_12_gram72_run0_eq (run_from_eq row11104Orientation.signs 32 10 0x74b2b4a274a2a732b480b2a4b273a253a3428490b4803240b3a9b0a9b097a097b07372637063a253a2438043a3729062a342a0426042a73284904263a2538043a372936290626042a7327261a3418490a3403240 box11104_12_gram72_run32_eq (box11104_12_gram72_run64_eq))

def box11104_12_gram72 : Tree 12 := .close 74 0x74b2b4a274a2a732b480b2a4b273a253a3428490b4803240b3a9b0a9b097a097b07372637063a253a2438043a3729062a342a0426042a73284904263a2538043a372936290626042a7327261a3418490a34032407430b098a197a0979264726342637063a25391432143a043904390626042a341a3403240b398a197a09793649264746342639143936290627432603240313240
private theorem box11104_12_gram72_checked : box11104_12_gram72.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram71_left = true :=
  Tree.checkToFrom_close_eq box11104_12_gram72_run (by decide +kernel)

private def box11104_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram71_right.bind (run row11104Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11104_12_gram73_run0 : Option (Grid 12) := box11104_12_gram73_run0Rows.map Grid.ofRows
private theorem box11104_12_gram73_run0_eq : (box11104_12_gram71_right.bind (run row11104Orientation.signs 3 0x432032644031)) = box11104_12_gram73_run0 := by decide +kernel

private theorem box11104_12_gram73_run : box11104_12_gram71_right.bind (run row11104Orientation.signs 3 0x432032644031) = box11104_12_gram73_run0 :=
  box11104_12_gram73_run0_eq

def box11104_12_gram73 : Tree 12 := .close 3 0x432032644031
private theorem box11104_12_gram73_checked : box11104_12_gram73.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram71_right = true :=
  Tree.checkToFrom_close_eq box11104_12_gram73_run (by decide +kernel)

def box11104_12_gram71 : Tree 12 := .split 7 0x42633240926472634263a2545463 3 4 (85113871713007) box11104_12_gram72 box11104_12_gram73
private theorem box11104_12_gram71_checked : box11104_12_gram71.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram70_left = true :=
  Tree.checkToFrom_split_eq box11104_12_gram71_run box11104_12_gram71_left_eq box11104_12_gram71_right_eq box11104_12_gram72_checked box11104_12_gram73_checked

private def box11104_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram70_right.bind (run row11104Orientation.signs 2 0x43203264))).map Grid.toRows)
private def box11104_12_gram74_run0 : Option (Grid 12) := box11104_12_gram74_run0Rows.map Grid.ofRows
private theorem box11104_12_gram74_run0_eq : (box11104_12_gram70_right.bind (run row11104Orientation.signs 2 0x43203264)) = box11104_12_gram74_run0 := by decide +kernel

private theorem box11104_12_gram74_run : box11104_12_gram70_right.bind (run row11104Orientation.signs 2 0x43203264) = box11104_12_gram74_run0 :=
  box11104_12_gram74_run0_eq

def box11104_12_gram74 : Tree 12 := .close 2 0x43203264
private theorem box11104_12_gram74_checked : box11104_12_gram74.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram70_right = true :=
  Tree.checkToFrom_close_eq box11104_12_gram74_run (by decide +kernel)

def box11104_12_gram70 : Tree 12 := .split 4 0x9243324093644031 3 6 (90443563525372) box11104_12_gram71 box11104_12_gram74
theorem box11104_12_gram70_checked : box11104_12_gram70.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram34_right = true :=
  Tree.checkToFrom_split_eq box11104_12_gram70_run box11104_12_gram70_left_eq box11104_12_gram70_right_eq box11104_12_gram71_checked box11104_12_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
