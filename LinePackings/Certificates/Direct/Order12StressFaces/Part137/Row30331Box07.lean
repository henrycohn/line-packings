module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30331Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30331Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30331 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30331_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30331Pattern row30331Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box30331_7_start : Option (Grid 12) := box30331_7_startRows.map Grid.ofRows
private theorem box30331_7_start_eq : (some (angleStart row30331Pattern row30331Cuts (208221114021707, 208590549928640))) = box30331_7_start := by decide +kernel

private def box30331_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_7_start.bind (run row30331Orientation.signs 12 0x9041a8949184408192a6a9b481b481b9a9b8a1b474938753))).map Grid.toRows)
private def box30331_7_gram0_run0 : Option (Grid 12) := box30331_7_gram0_run0Rows.map Grid.ofRows
private theorem box30331_7_gram0_run0_eq : (box30331_7_start.bind (run row30331Orientation.signs 12 0x9041a8949184408192a6a9b481b481b9a9b8a1b474938753)) = box30331_7_gram0_run0 := by decide +kernel

private theorem box30331_7_gram0_run : box30331_7_start.bind (run row30331Orientation.signs 12 0x9041a8949184408192a6a9b481b481b9a9b8a1b474938753) = box30331_7_gram0_run0 :=
  box30331_7_gram0_run0_eq

private def box30331_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_7_gram0_run0 0 0 4 7 (-80735492289545) false).map Grid.toRows)
private def box30331_7_gram0_left : Option (Grid 12) := box30331_7_gram0_leftRows.map Grid.ofRows
private theorem box30331_7_gram0_left_eq : splitChild? row30331Orientation.signs box30331_7_gram0_run0 0 0 4 7 (-80735492289545) false = box30331_7_gram0_left := by decide +kernel

private def box30331_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_7_gram0_run0 0 0 4 7 (-80735492289545) true).map Grid.toRows)
private def box30331_7_gram0_right : Option (Grid 12) := box30331_7_gram0_rightRows.map Grid.ofRows
private theorem box30331_7_gram0_right_eq : splitChild? row30331Orientation.signs box30331_7_gram0_run0 0 0 4 7 (-80735492289545) true = box30331_7_gram0_right := by decide +kernel

private def box30331_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_7_gram0_left.bind (run row30331Orientation.signs 1 0x71b4))).map Grid.toRows)
private def box30331_7_gram1_run0 : Option (Grid 12) := box30331_7_gram1_run0Rows.map Grid.ofRows
private theorem box30331_7_gram1_run0_eq : (box30331_7_gram0_left.bind (run row30331Orientation.signs 1 0x71b4)) = box30331_7_gram1_run0 := by decide +kernel

private theorem box30331_7_gram1_run : box30331_7_gram0_left.bind (run row30331Orientation.signs 1 0x71b4) = box30331_7_gram1_run0 :=
  box30331_7_gram1_run0_eq

private def box30331_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_7_gram1_run0 0 0 4 7 (-107809157692089) false).map Grid.toRows)
private def box30331_7_gram1_left : Option (Grid 12) := box30331_7_gram1_leftRows.map Grid.ofRows
private theorem box30331_7_gram1_left_eq : splitChild? row30331Orientation.signs box30331_7_gram1_run0 0 0 4 7 (-107809157692089) false = box30331_7_gram1_left := by decide +kernel

private def box30331_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_7_gram1_run0 0 0 4 7 (-107809157692089) true).map Grid.toRows)
private def box30331_7_gram1_right : Option (Grid 12) := box30331_7_gram1_rightRows.map Grid.ofRows
private theorem box30331_7_gram1_right_eq : splitChild? row30331Orientation.signs box30331_7_gram1_run0 0 0 4 7 (-107809157692089) true = box30331_7_gram1_right := by decide +kernel

private def box30331_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_7_gram1_left.bind (run row30331Orientation.signs 32 0xb054b08354734053506243b140b1b34154313190b098809760979087907680767093b0839052605265a885b7a58795879276b17587b495b4749371935083547387539743804393b843b876a885b754b753b7439787b471b47694b374))).map Grid.toRows)
private def box30331_7_gram2_run0 : Option (Grid 12) := box30331_7_gram2_run0Rows.map Grid.ofRows
private theorem box30331_7_gram2_run0_eq : (box30331_7_gram1_left.bind (run row30331Orientation.signs 32 0xb054b08354734053506243b140b1b34154313190b098809760979087907680767093b0839052605265a885b7a58795879276b17587b495b4749371935083547387539743804393b843b876a885b754b753b7439787b471b47694b374)) = box30331_7_gram2_run0 := by decide +kernel

private def box30331_7_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_7_gram2_run0.bind (run row30331Orientation.signs 14 0xb054b08354734053506243b140b1b34154313190b098809760979087))).map Grid.toRows)
private def box30331_7_gram2_run32 : Option (Grid 12) := box30331_7_gram2_run32Rows.map Grid.ofRows
private theorem box30331_7_gram2_run32_eq : (box30331_7_gram2_run0.bind (run row30331Orientation.signs 14 0xb054b08354734053506243b140b1b34154313190b098809760979087)) = box30331_7_gram2_run32 := by decide +kernel

private theorem box30331_7_gram2_run : box30331_7_gram1_left.bind (run row30331Orientation.signs 46 0xb054b08354734053506243b140b1b34154313190b098809760979087907680767093b0839052605265a885b7a58795879276b17587b495b4749371935083547387539743804393b843b876a885b754b753b7439787b471b47694b374) = box30331_7_gram2_run32 :=
  run_from_eq row30331Orientation.signs 32 14 0xb054b08354734053506243b140b1b34154313190b098809760979087907680767093b0839052605265a885b7a58795879276b17587b495b4749371935083547387539743804393b843b876a885b754b753b7439787b471b47694b374 box30331_7_gram2_run0_eq (box30331_7_gram2_run32_eq)

def box30331_7_gram2 : Tree 12 := .close 46 0xb054b08354734053506243b140b1b34154313190b098809760979087907680767093b0839052605265a885b7a58795879276b17587b495b4749371935083547387539743804393b843b876a885b754b753b7439787b471b47694b374
private theorem box30331_7_gram2_checked : box30331_7_gram2.checkToFrom row30331Orientation.signs (fun _ => false) box30331_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box30331_7_gram2_run (by decide +kernel)

private def box30331_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_7_gram1_right.bind (run row30331Orientation.signs 32 0xa29692a4a29692a442512197a29692a4a29692a442512197a29692a4a29692a4a2969274429792744251219742858297a8947154827354b7329792a6a9b497b487b4ba74))).map Grid.toRows)
private def box30331_7_gram3_run0 : Option (Grid 12) := box30331_7_gram3_run0Rows.map Grid.ofRows
private theorem box30331_7_gram3_run0_eq : (box30331_7_gram1_right.bind (run row30331Orientation.signs 32 0xa29692a4a29692a442512197a29692a4a29692a442512197a29692a4a29692a4a2969274429792744251219742858297a8947154827354b7329792a6a9b497b487b4ba74)) = box30331_7_gram3_run0 := by decide +kernel

private def box30331_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_7_gram3_run0.bind (run row30331Orientation.signs 2 0xa29692a4))).map Grid.toRows)
private def box30331_7_gram3_run32 : Option (Grid 12) := box30331_7_gram3_run32Rows.map Grid.ofRows
private theorem box30331_7_gram3_run32_eq : (box30331_7_gram3_run0.bind (run row30331Orientation.signs 2 0xa29692a4)) = box30331_7_gram3_run32 := by decide +kernel

private theorem box30331_7_gram3_run : box30331_7_gram1_right.bind (run row30331Orientation.signs 34 0xa29692a4a29692a442512197a29692a4a29692a442512197a29692a4a29692a4a2969274429792744251219742858297a8947154827354b7329792a6a9b497b487b4ba74) = box30331_7_gram3_run32 :=
  run_from_eq row30331Orientation.signs 32 2 0xa29692a4a29692a442512197a29692a4a29692a442512197a29692a4a29692a4a2969274429792744251219742858297a8947154827354b7329792a6a9b497b487b4ba74 box30331_7_gram3_run0_eq (box30331_7_gram3_run32_eq)

private def box30331_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_7_gram3_run32 0 0 4 7 (-94272324990817) false).map Grid.toRows)
private def box30331_7_gram3_left : Option (Grid 12) := box30331_7_gram3_leftRows.map Grid.ofRows
private theorem box30331_7_gram3_left_eq : splitChild? row30331Orientation.signs box30331_7_gram3_run32 0 0 4 7 (-94272324990817) false = box30331_7_gram3_left := by decide +kernel

private def box30331_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_7_gram3_run32 0 0 4 7 (-94272324990817) true).map Grid.toRows)
private def box30331_7_gram3_right : Option (Grid 12) := box30331_7_gram3_rightRows.map Grid.ofRows
private theorem box30331_7_gram3_right_eq : splitChild? row30331Orientation.signs box30331_7_gram3_run32 0 0 4 7 (-94272324990817) true = box30331_7_gram3_right := by decide +kernel

private def box30331_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_7_gram3_left.bind (run row30331Orientation.signs 27 0x54a242515431312021ba43b8b2a854b753b782a742a73297a587b38792a6a296b175a9b4a8b497b487b4a1b471b4b2a492a4ba747154))).map Grid.toRows)
private def box30331_7_gram4_run0 : Option (Grid 12) := box30331_7_gram4_run0Rows.map Grid.ofRows
private theorem box30331_7_gram4_run0_eq : (box30331_7_gram3_left.bind (run row30331Orientation.signs 27 0x54a242515431312021ba43b8b2a854b753b782a742a73297a587b38792a6a296b175a9b4a8b497b487b4a1b471b4b2a492a4ba747154)) = box30331_7_gram4_run0 := by decide +kernel

private theorem box30331_7_gram4_run : box30331_7_gram3_left.bind (run row30331Orientation.signs 27 0x54a242515431312021ba43b8b2a854b753b782a742a73297a587b38792a6a296b175a9b4a8b497b487b4a1b471b4b2a492a4ba747154) = box30331_7_gram4_run0 :=
  box30331_7_gram4_run0_eq

def box30331_7_gram4 : Tree 12 := .close 27 0x54a242515431312021ba43b8b2a854b753b782a742a73297a587b38792a6a296b175a9b4a8b497b487b4a1b471b4b2a492a4ba747154
private theorem box30331_7_gram4_checked : box30331_7_gram4.checkToFrom row30331Orientation.signs (fun _ => false) box30331_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box30331_7_gram4_run (by decide +kernel)

private def box30331_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_7_gram3_right.bind (run row30331Orientation.signs 16 0x54313120321043b854b753b731972197b38792a6a9b497b487b471b4ba747154))).map Grid.toRows)
private def box30331_7_gram5_run0 : Option (Grid 12) := box30331_7_gram5_run0Rows.map Grid.ofRows
private theorem box30331_7_gram5_run0_eq : (box30331_7_gram3_right.bind (run row30331Orientation.signs 16 0x54313120321043b854b753b731972197b38792a6a9b497b487b471b4ba747154)) = box30331_7_gram5_run0 := by decide +kernel

private theorem box30331_7_gram5_run : box30331_7_gram3_right.bind (run row30331Orientation.signs 16 0x54313120321043b854b753b731972197b38792a6a9b497b487b471b4ba747154) = box30331_7_gram5_run0 :=
  box30331_7_gram5_run0_eq

def box30331_7_gram5 : Tree 12 := .close 16 0x54313120321043b854b753b731972197b38792a6a9b497b487b471b4ba747154
private theorem box30331_7_gram5_checked : box30331_7_gram5.checkToFrom row30331Orientation.signs (fun _ => false) box30331_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box30331_7_gram5_run (by decide +kernel)

def box30331_7_gram3 : Tree 12 := .split 34 0xa29692a4a29692a442512197a29692a4a29692a442512197a29692a4a29692a4a2969274429792744251219742858297a8947154827354b7329792a6a9b497b487b4ba74 4 7 (-94272324990817) box30331_7_gram4 box30331_7_gram5
private theorem box30331_7_gram3_checked : box30331_7_gram3.checkToFrom row30331Orientation.signs (fun _ => false) box30331_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box30331_7_gram3_run box30331_7_gram3_left_eq box30331_7_gram3_right_eq box30331_7_gram4_checked box30331_7_gram5_checked

def box30331_7_gram1 : Tree 12 := .split 1 0x71b4 4 7 (-107809157692089) box30331_7_gram2 box30331_7_gram3
private theorem box30331_7_gram1_checked : box30331_7_gram1.checkToFrom row30331Orientation.signs (fun _ => false) box30331_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box30331_7_gram1_run box30331_7_gram1_left_eq box30331_7_gram1_right_eq box30331_7_gram2_checked box30331_7_gram3_checked

private def box30331_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_7_gram0_right.bind (run row30331Orientation.signs 3 0x954154b771a4))).map Grid.toRows)
private def box30331_7_gram6_run0 : Option (Grid 12) := box30331_7_gram6_run0Rows.map Grid.ofRows
private theorem box30331_7_gram6_run0_eq : (box30331_7_gram0_right.bind (run row30331Orientation.signs 3 0x954154b771a4)) = box30331_7_gram6_run0 := by decide +kernel

private theorem box30331_7_gram6_run : box30331_7_gram0_right.bind (run row30331Orientation.signs 3 0x954154b771a4) = box30331_7_gram6_run0 :=
  box30331_7_gram6_run0_eq

private def box30331_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_7_gram6_run0 0 0 4 7 (-53661826887002) false).map Grid.toRows)
private def box30331_7_gram6_left : Option (Grid 12) := box30331_7_gram6_leftRows.map Grid.ofRows
private theorem box30331_7_gram6_left_eq : splitChild? row30331Orientation.signs box30331_7_gram6_run0 0 0 4 7 (-53661826887002) false = box30331_7_gram6_left := by decide +kernel

private def box30331_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_7_gram6_run0 0 0 4 7 (-53661826887002) true).map Grid.toRows)
private def box30331_7_gram6_right : Option (Grid 12) := box30331_7_gram6_rightRows.map Grid.ofRows
private theorem box30331_7_gram6_right_eq : splitChild? row30331Orientation.signs box30331_7_gram6_run0 0 0 4 7 (-53661826887002) true = box30331_7_gram6_right := by decide +kernel

private def box30331_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_7_gram6_left.bind (run row30331Orientation.signs 24 0x21303297319721977195729371939532923121303120321093b853b7329731972197b38792a6a9b497b487b471b4ba74))).map Grid.toRows)
private def box30331_7_gram7_run0 : Option (Grid 12) := box30331_7_gram7_run0Rows.map Grid.ofRows
private theorem box30331_7_gram7_run0_eq : (box30331_7_gram6_left.bind (run row30331Orientation.signs 24 0x21303297319721977195729371939532923121303120321093b853b7329731972197b38792a6a9b497b487b471b4ba74)) = box30331_7_gram7_run0 := by decide +kernel

private theorem box30331_7_gram7_run : box30331_7_gram6_left.bind (run row30331Orientation.signs 24 0x21303297319721977195729371939532923121303120321093b853b7329731972197b38792a6a9b497b487b471b4ba74) = box30331_7_gram7_run0 :=
  box30331_7_gram7_run0_eq

def box30331_7_gram7 : Tree 12 := .close 24 0x21303297319721977195729371939532923121303120321093b853b7329731972197b38792a6a9b497b487b471b4ba74
private theorem box30331_7_gram7_checked : box30331_7_gram7.checkToFrom row30331Orientation.signs (fun _ => false) box30331_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box30331_7_gram7_run (by decide +kernel)

private def box30331_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_7_gram6_right.bind (run row30331Orientation.signs 15 0x932121303120321093b8b397329731972197b38797b487b471b471a48794))).map Grid.toRows)
private def box30331_7_gram8_run0 : Option (Grid 12) := box30331_7_gram8_run0Rows.map Grid.ofRows
private theorem box30331_7_gram8_run0_eq : (box30331_7_gram6_right.bind (run row30331Orientation.signs 15 0x932121303120321093b8b397329731972197b38797b487b471b471a48794)) = box30331_7_gram8_run0 := by decide +kernel

private theorem box30331_7_gram8_run : box30331_7_gram6_right.bind (run row30331Orientation.signs 15 0x932121303120321093b8b397329731972197b38797b487b471b471a48794) = box30331_7_gram8_run0 :=
  box30331_7_gram8_run0_eq

def box30331_7_gram8 : Tree 12 := .close 15 0x932121303120321093b8b397329731972197b38797b487b471b471a48794
private theorem box30331_7_gram8_checked : box30331_7_gram8.checkToFrom row30331Orientation.signs (fun _ => false) box30331_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box30331_7_gram8_run (by decide +kernel)

def box30331_7_gram6 : Tree 12 := .split 3 0x954154b771a4 4 7 (-53661826887002) box30331_7_gram7 box30331_7_gram8
private theorem box30331_7_gram6_checked : box30331_7_gram6.checkToFrom row30331Orientation.signs (fun _ => false) box30331_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box30331_7_gram6_run box30331_7_gram6_left_eq box30331_7_gram6_right_eq box30331_7_gram7_checked box30331_7_gram8_checked

def box30331_7_gram0 : Tree 12 := .split 12 0x9041a8949184408192a6a9b481b481b9a9b8a1b474938753 4 7 (-80735492289545) box30331_7_gram1 box30331_7_gram6
private theorem box30331_7_gram0_checked : box30331_7_gram0.checkToFrom row30331Orientation.signs (fun _ => false) box30331_7_start = true :=
  Tree.checkToFrom_split_eq box30331_7_gram0_run box30331_7_gram0_left_eq box30331_7_gram0_right_eq box30331_7_gram1_checked box30331_7_gram6_checked

def box30331_7 : CoherenceTree 12 := .box box30331_7_gram0

theorem box30331_7_checked : box30331_7.withAngles row30331Pattern row30331Orientation.signs row30331Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30331Pattern) (s := row30331Orientation.signs) (cuts := row30331Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box30331_7_gram0)
    box30331_7_start_eq box30331_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
