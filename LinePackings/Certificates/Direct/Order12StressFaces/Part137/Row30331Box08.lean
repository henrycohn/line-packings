module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30331Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30331Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30331 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30331_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30331Pattern row30331Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box30331_8_start : Option (Grid 12) := box30331_8_startRows.map Grid.ofRows
private theorem box30331_8_start_eq : (some (angleStart row30331Pattern row30331Cuts (208590549928640, 208959985835573))) = box30331_8_start := by decide +kernel

private def box30331_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_8_start.bind (run row30331Orientation.signs 13 0x9041a8949184408192a6a9b481b481b9a9b8a1b4749371938753))).map Grid.toRows)
private def box30331_8_gram0_run0 : Option (Grid 12) := box30331_8_gram0_run0Rows.map Grid.ofRows
private theorem box30331_8_gram0_run0_eq : (box30331_8_start.bind (run row30331Orientation.signs 13 0x9041a8949184408192a6a9b481b481b9a9b8a1b4749371938753)) = box30331_8_gram0_run0 := by decide +kernel

private theorem box30331_8_gram0_run : box30331_8_start.bind (run row30331Orientation.signs 13 0x9041a8949184408192a6a9b481b481b9a9b8a1b4749371938753) = box30331_8_gram0_run0 :=
  box30331_8_gram0_run0_eq

private def box30331_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_8_gram0_run0 0 0 4 7 (-80599657819585) false).map Grid.toRows)
private def box30331_8_gram0_left : Option (Grid 12) := box30331_8_gram0_leftRows.map Grid.ofRows
private theorem box30331_8_gram0_left_eq : splitChild? row30331Orientation.signs box30331_8_gram0_run0 0 0 4 7 (-80599657819585) false = box30331_8_gram0_left := by decide +kernel

private def box30331_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_8_gram0_run0 0 0 4 7 (-80599657819585) true).map Grid.toRows)
private def box30331_8_gram0_right : Option (Grid 12) := box30331_8_gram0_rightRows.map Grid.ofRows
private theorem box30331_8_gram0_right_eq : splitChild? row30331Orientation.signs box30331_8_gram0_run0 0 0 4 7 (-80599657819585) true = box30331_8_gram0_right := by decide +kernel

private theorem box30331_8_gram1_run : box30331_8_gram0_left.bind (run row30331Orientation.signs 0 0x0) = box30331_8_gram0_left :=
  run_from_zero row30331Orientation.signs 0 box30331_8_gram0_left

private def box30331_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_8_gram0_left 0 0 4 7 (-107058340678213) false).map Grid.toRows)
private def box30331_8_gram1_left : Option (Grid 12) := box30331_8_gram1_leftRows.map Grid.ofRows
private theorem box30331_8_gram1_left_eq : splitChild? row30331Orientation.signs box30331_8_gram0_left 0 0 4 7 (-107058340678213) false = box30331_8_gram1_left := by decide +kernel

private def box30331_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_8_gram0_left 0 0 4 7 (-107058340678213) true).map Grid.toRows)
private def box30331_8_gram1_right : Option (Grid 12) := box30331_8_gram1_rightRows.map Grid.ofRows
private theorem box30331_8_gram1_right_eq : splitChild? row30331Orientation.signs box30331_8_gram0_left 0 0 4 7 (-107058340678213) true = box30331_8_gram1_right := by decide +kernel

private def box30331_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_8_gram1_left.bind (run row30331Orientation.signs 32 0x10b5b175b07571937093b0835083b1435062b3413190609790879076807670939052605276a865a885b7a58795879276b17587b495b4749371935083547387539743804393b843b876a854b753b7439787b471b47694b374))).map Grid.toRows)
private def box30331_8_gram2_run0 : Option (Grid 12) := box30331_8_gram2_run0Rows.map Grid.ofRows
private theorem box30331_8_gram2_run0_eq : (box30331_8_gram1_left.bind (run row30331Orientation.signs 32 0x10b5b175b07571937093b0835083b1435062b3413190609790879076807670939052605276a865a885b7a58795879276b17587b495b4749371935083547387539743804393b843b876a854b753b7439787b471b47694b374)) = box30331_8_gram2_run0 := by decide +kernel

private def box30331_8_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_8_gram2_run0.bind (run row30331Orientation.signs 12 0x10b5b175b07571937093b0835083b1435062b34131906097))).map Grid.toRows)
private def box30331_8_gram2_run32 : Option (Grid 12) := box30331_8_gram2_run32Rows.map Grid.ofRows
private theorem box30331_8_gram2_run32_eq : (box30331_8_gram2_run0.bind (run row30331Orientation.signs 12 0x10b5b175b07571937093b0835083b1435062b34131906097)) = box30331_8_gram2_run32 := by decide +kernel

private theorem box30331_8_gram2_run : box30331_8_gram1_left.bind (run row30331Orientation.signs 44 0x10b5b175b07571937093b0835083b1435062b3413190609790879076807670939052605276a865a885b7a58795879276b17587b495b4749371935083547387539743804393b843b876a854b753b7439787b471b47694b374) = box30331_8_gram2_run32 :=
  run_from_eq row30331Orientation.signs 32 12 0x10b5b175b07571937093b0835083b1435062b3413190609790879076807670939052605276a865a885b7a58795879276b17587b495b4749371935083547387539743804393b843b876a854b753b7439787b471b47694b374 box30331_8_gram2_run0_eq (box30331_8_gram2_run32_eq)

def box30331_8_gram2 : Tree 12 := .close 44 0x10b5b175b07571937093b0835083b1435062b3413190609790879076807670939052605276a865a885b7a58795879276b17587b495b4749371935083547387539743804393b843b876a854b753b7439787b471b47694b374
private theorem box30331_8_gram2_checked : box30331_8_gram2.checkToFrom row30331Orientation.signs (fun _ => false) box30331_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box30331_8_gram2_run (by decide +kernel)

private def box30331_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_8_gram1_right.bind (run row30331Orientation.signs 18 0x4297429692744251219742858297a894827364a985b754b7329792a6a9b497b487b4ba74))).map Grid.toRows)
private def box30331_8_gram3_run0 : Option (Grid 12) := box30331_8_gram3_run0Rows.map Grid.ofRows
private theorem box30331_8_gram3_run0_eq : (box30331_8_gram1_right.bind (run row30331Orientation.signs 18 0x4297429692744251219742858297a894827364a985b754b7329792a6a9b497b487b4ba74)) = box30331_8_gram3_run0 := by decide +kernel

private theorem box30331_8_gram3_run : box30331_8_gram1_right.bind (run row30331Orientation.signs 18 0x4297429692744251219742858297a894827364a985b754b7329792a6a9b497b487b4ba74) = box30331_8_gram3_run0 :=
  box30331_8_gram3_run0_eq

private def box30331_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_8_gram3_run0 0 0 4 7 (-93828999248899) false).map Grid.toRows)
private def box30331_8_gram3_left : Option (Grid 12) := box30331_8_gram3_leftRows.map Grid.ofRows
private theorem box30331_8_gram3_left_eq : splitChild? row30331Orientation.signs box30331_8_gram3_run0 0 0 4 7 (-93828999248899) false = box30331_8_gram3_left := by decide +kernel

private def box30331_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_8_gram3_run0 0 0 4 7 (-93828999248899) true).map Grid.toRows)
private def box30331_8_gram3_right : Option (Grid 12) := box30331_8_gram3_rightRows.map Grid.ofRows
private theorem box30331_8_gram3_right_eq : splitChild? row30331Orientation.signs box30331_8_gram3_run0 0 0 4 7 (-93828999248899) true = box30331_8_gram3_right := by decide +kernel

private def box30331_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_8_gram3_left.bind (run row30331Orientation.signs 21 0x42a7a29672b5b2a5b29595a492a4a574b274425154b742972197a587958792a6a296a9b487b4ba749274))).map Grid.toRows)
private def box30331_8_gram4_run0 : Option (Grid 12) := box30331_8_gram4_run0Rows.map Grid.ofRows
private theorem box30331_8_gram4_run0_eq : (box30331_8_gram3_left.bind (run row30331Orientation.signs 21 0x42a7a29672b5b2a5b29595a492a4a574b274425154b742972197a587958792a6a296a9b487b4ba749274)) = box30331_8_gram4_run0 := by decide +kernel

private theorem box30331_8_gram4_run : box30331_8_gram3_left.bind (run row30331Orientation.signs 21 0x42a7a29672b5b2a5b29595a492a4a574b274425154b742972197a587958792a6a296a9b487b4ba749274) = box30331_8_gram4_run0 :=
  box30331_8_gram4_run0_eq

def box30331_8_gram4 : Tree 12 := .close 21 0x42a7a29672b5b2a5b29595a492a4a574b274425154b742972197a587958792a6a296a9b487b4ba749274
private theorem box30331_8_gram4_checked : box30331_8_gram4.checkToFrom row30331Orientation.signs (fun _ => false) box30331_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box30331_8_gram4_run (by decide +kernel)

private def box30331_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_8_gram3_right.bind (run row30331Orientation.signs 17 0x5431312043b854b753b7329731972197b38792a6a296a9b497b487b471b4ba747154))).map Grid.toRows)
private def box30331_8_gram5_run0 : Option (Grid 12) := box30331_8_gram5_run0Rows.map Grid.ofRows
private theorem box30331_8_gram5_run0_eq : (box30331_8_gram3_right.bind (run row30331Orientation.signs 17 0x5431312043b854b753b7329731972197b38792a6a296a9b497b487b471b4ba747154)) = box30331_8_gram5_run0 := by decide +kernel

private theorem box30331_8_gram5_run : box30331_8_gram3_right.bind (run row30331Orientation.signs 17 0x5431312043b854b753b7329731972197b38792a6a296a9b497b487b471b4ba747154) = box30331_8_gram5_run0 :=
  box30331_8_gram5_run0_eq

def box30331_8_gram5 : Tree 12 := .close 17 0x5431312043b854b753b7329731972197b38792a6a296a9b497b487b471b4ba747154
private theorem box30331_8_gram5_checked : box30331_8_gram5.checkToFrom row30331Orientation.signs (fun _ => false) box30331_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box30331_8_gram5_run (by decide +kernel)

def box30331_8_gram3 : Tree 12 := .split 18 0x4297429692744251219742858297a894827364a985b754b7329792a6a9b497b487b4ba74 4 7 (-93828999248899) box30331_8_gram4 box30331_8_gram5
private theorem box30331_8_gram3_checked : box30331_8_gram3.checkToFrom row30331Orientation.signs (fun _ => false) box30331_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box30331_8_gram3_run box30331_8_gram3_left_eq box30331_8_gram3_right_eq box30331_8_gram4_checked box30331_8_gram5_checked

def box30331_8_gram1 : Tree 12 := .split 0 0x0 4 7 (-107058340678213) box30331_8_gram2 box30331_8_gram3
private theorem box30331_8_gram1_checked : box30331_8_gram1.checkToFrom row30331Orientation.signs (fun _ => false) box30331_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box30331_8_gram1_run box30331_8_gram1_left_eq box30331_8_gram1_right_eq box30331_8_gram2_checked box30331_8_gram3_checked

private def box30331_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_8_gram0_right.bind (run row30331Orientation.signs 1 0x54b7))).map Grid.toRows)
private def box30331_8_gram6_run0 : Option (Grid 12) := box30331_8_gram6_run0Rows.map Grid.ofRows
private theorem box30331_8_gram6_run0_eq : (box30331_8_gram0_right.bind (run row30331Orientation.signs 1 0x54b7)) = box30331_8_gram6_run0 := by decide +kernel

private theorem box30331_8_gram6_run : box30331_8_gram0_right.bind (run row30331Orientation.signs 1 0x54b7) = box30331_8_gram6_run0 :=
  box30331_8_gram6_run0_eq

private def box30331_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_8_gram6_run0 0 0 4 7 (-54140974960957) false).map Grid.toRows)
private def box30331_8_gram6_left : Option (Grid 12) := box30331_8_gram6_leftRows.map Grid.ofRows
private theorem box30331_8_gram6_left_eq : splitChild? row30331Orientation.signs box30331_8_gram6_run0 0 0 4 7 (-54140974960957) false = box30331_8_gram6_left := by decide +kernel

private def box30331_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_8_gram6_run0 0 0 4 7 (-54140974960957) true).map Grid.toRows)
private def box30331_8_gram6_right : Option (Grid 12) := box30331_8_gram6_rightRows.map Grid.ofRows
private theorem box30331_8_gram6_right_eq : splitChild? row30331Orientation.signs box30331_8_gram6_run0 0 0 4 7 (-54140974960957) true = box30331_8_gram6_right := by decide +kernel

private def box30331_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_8_gram6_left.bind (run row30331Orientation.signs 32 0xb175b1747154719374a242515431213031204297329731972197a29671939273423121303120321093b843b854b753b7329731972197b38792a6a9b497b487b471b471a4ba74))).map Grid.toRows)
private def box30331_8_gram7_run0 : Option (Grid 12) := box30331_8_gram7_run0Rows.map Grid.ofRows
private theorem box30331_8_gram7_run0_eq : (box30331_8_gram6_left.bind (run row30331Orientation.signs 32 0xb175b1747154719374a242515431213031204297329731972197a29671939273423121303120321093b843b854b753b7329731972197b38792a6a9b497b487b471b471a4ba74)) = box30331_8_gram7_run0 := by decide +kernel

private def box30331_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_8_gram7_run0.bind (run row30331Orientation.signs 3 0xb175b1747154))).map Grid.toRows)
private def box30331_8_gram7_run32 : Option (Grid 12) := box30331_8_gram7_run32Rows.map Grid.ofRows
private theorem box30331_8_gram7_run32_eq : (box30331_8_gram7_run0.bind (run row30331Orientation.signs 3 0xb175b1747154)) = box30331_8_gram7_run32 := by decide +kernel

private theorem box30331_8_gram7_run : box30331_8_gram6_left.bind (run row30331Orientation.signs 35 0xb175b1747154719374a242515431213031204297329731972197a29671939273423121303120321093b843b854b753b7329731972197b38792a6a9b497b487b471b471a4ba74) = box30331_8_gram7_run32 :=
  run_from_eq row30331Orientation.signs 32 3 0xb175b1747154719374a242515431213031204297329731972197a29671939273423121303120321093b843b854b753b7329731972197b38792a6a9b497b487b471b471a4ba74 box30331_8_gram7_run0_eq (box30331_8_gram7_run32_eq)

def box30331_8_gram7 : Tree 12 := .close 35 0xb175b1747154719374a242515431213031204297329731972197a29671939273423121303120321093b843b854b753b7329731972197b38792a6a9b497b487b471b471a4ba74
private theorem box30331_8_gram7_checked : box30331_8_gram7.checkToFrom row30331Orientation.signs (fun _ => false) box30331_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box30331_8_gram7_run (by decide +kernel)

private def box30331_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_8_gram6_right.bind (run row30331Orientation.signs 20 0x42b8429882b4b2747293827342712130321042973297319721978275427597b487b471b471a48794))).map Grid.toRows)
private def box30331_8_gram8_run0 : Option (Grid 12) := box30331_8_gram8_run0Rows.map Grid.ofRows
private theorem box30331_8_gram8_run0_eq : (box30331_8_gram6_right.bind (run row30331Orientation.signs 20 0x42b8429882b4b2747293827342712130321042973297319721978275427597b487b471b471a48794)) = box30331_8_gram8_run0 := by decide +kernel

private theorem box30331_8_gram8_run : box30331_8_gram6_right.bind (run row30331Orientation.signs 20 0x42b8429882b4b2747293827342712130321042973297319721978275427597b487b471b471a48794) = box30331_8_gram8_run0 :=
  box30331_8_gram8_run0_eq

def box30331_8_gram8 : Tree 12 := .close 20 0x42b8429882b4b2747293827342712130321042973297319721978275427597b487b471b471a48794
private theorem box30331_8_gram8_checked : box30331_8_gram8.checkToFrom row30331Orientation.signs (fun _ => false) box30331_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box30331_8_gram8_run (by decide +kernel)

def box30331_8_gram6 : Tree 12 := .split 1 0x54b7 4 7 (-54140974960957) box30331_8_gram7 box30331_8_gram8
private theorem box30331_8_gram6_checked : box30331_8_gram6.checkToFrom row30331Orientation.signs (fun _ => false) box30331_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box30331_8_gram6_run box30331_8_gram6_left_eq box30331_8_gram6_right_eq box30331_8_gram7_checked box30331_8_gram8_checked

def box30331_8_gram0 : Tree 12 := .split 13 0x9041a8949184408192a6a9b481b481b9a9b8a1b4749371938753 4 7 (-80599657819585) box30331_8_gram1 box30331_8_gram6
private theorem box30331_8_gram0_checked : box30331_8_gram0.checkToFrom row30331Orientation.signs (fun _ => false) box30331_8_start = true :=
  Tree.checkToFrom_split_eq box30331_8_gram0_run box30331_8_gram0_left_eq box30331_8_gram0_right_eq box30331_8_gram1_checked box30331_8_gram6_checked

def box30331_8 : CoherenceTree 12 := .box box30331_8_gram0

theorem box30331_8_checked : box30331_8.withAngles row30331Pattern row30331Orientation.signs row30331Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30331Pattern) (s := row30331Orientation.signs) (cuts := row30331Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box30331_8_gram0)
    box30331_8_start_eq box30331_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
