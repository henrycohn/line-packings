module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30331Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30331Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30331 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30331_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30331Pattern row30331Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box30331_10_start : Option (Grid 12) := box30331_10_startRows.map Grid.ofRows
private theorem box30331_10_start_eq : (some (angleStart row30331Pattern row30331Cuts (209329421742506, 209698857649439))) = box30331_10_start := by decide +kernel

private def box30331_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_10_start.bind (run row30331Orientation.signs 10 0xa894918464a992a6a9b481b481b9a9b8a1b46372))).map Grid.toRows)
private def box30331_10_gram0_run0 : Option (Grid 12) := box30331_10_gram0_run0Rows.map Grid.ofRows
private theorem box30331_10_gram0_run0_eq : (box30331_10_start.bind (run row30331Orientation.signs 10 0xa894918464a992a6a9b481b481b9a9b8a1b46372)) = box30331_10_gram0_run0 := by decide +kernel

private theorem box30331_10_gram0_run : box30331_10_start.bind (run row30331Orientation.signs 10 0xa894918464a992a6a9b481b481b9a9b8a1b46372) = box30331_10_gram0_run0 :=
  box30331_10_gram0_run0_eq

private def box30331_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_10_gram0_run0 0 0 4 7 (-80320130954011) false).map Grid.toRows)
private def box30331_10_gram0_left : Option (Grid 12) := box30331_10_gram0_leftRows.map Grid.ofRows
private theorem box30331_10_gram0_left_eq : splitChild? row30331Orientation.signs box30331_10_gram0_run0 0 0 4 7 (-80320130954011) false = box30331_10_gram0_left := by decide +kernel

private def box30331_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_10_gram0_run0 0 0 4 7 (-80320130954011) true).map Grid.toRows)
private def box30331_10_gram0_right : Option (Grid 12) := box30331_10_gram0_rightRows.map Grid.ofRows
private theorem box30331_10_gram0_right_eq : splitChild? row30331Orientation.signs box30331_10_gram0_run0 0 0 4 7 (-80320130954011) true = box30331_10_gram0_right := by decide +kernel

private def box30331_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_10_gram0_left.bind (run row30331Orientation.signs 2 0x74937193))).map Grid.toRows)
private def box30331_10_gram1_run0 : Option (Grid 12) := box30331_10_gram1_run0Rows.map Grid.ofRows
private theorem box30331_10_gram1_run0_eq : (box30331_10_gram0_left.bind (run row30331Orientation.signs 2 0x74937193)) = box30331_10_gram1_run0 := by decide +kernel

private theorem box30331_10_gram1_run : box30331_10_gram0_left.bind (run row30331Orientation.signs 2 0x74937193) = box30331_10_gram1_run0 :=
  box30331_10_gram1_run0_eq

private def box30331_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_10_gram1_run0 0 0 4 7 (-105455374741136) false).map Grid.toRows)
private def box30331_10_gram1_left : Option (Grid 12) := box30331_10_gram1_leftRows.map Grid.ofRows
private theorem box30331_10_gram1_left_eq : splitChild? row30331Orientation.signs box30331_10_gram1_run0 0 0 4 7 (-105455374741136) false = box30331_10_gram1_left := by decide +kernel

private def box30331_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_10_gram1_run0 0 0 4 7 (-105455374741136) true).map Grid.toRows)
private def box30331_10_gram1_right : Option (Grid 12) := box30331_10_gram1_rightRows.map Grid.ofRows
private theorem box30331_10_gram1_right_eq : splitChild? row30331Orientation.signs box30331_10_gram1_run0 0 0 4 7 (-105455374741136) true = box30331_10_gram1_right := by decide +kernel

private def box30331_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_10_gram1_left.bind (run row30331Orientation.signs 32 0x709890a6a09660526097a0879087709350838043905240b1a05165a885b7a58795879276b17587b495b4a17490b374937193b08350838573547387539743b043804393b843b876a854b753b7439787b476a471a4b374))).map Grid.toRows)
private def box30331_10_gram2_run0 : Option (Grid 12) := box30331_10_gram2_run0Rows.map Grid.ofRows
private theorem box30331_10_gram2_run0_eq : (box30331_10_gram1_left.bind (run row30331Orientation.signs 32 0x709890a6a09660526097a0879087709350838043905240b1a05165a885b7a58795879276b17587b495b4a17490b374937193b08350838573547387539743b043804393b843b876a854b753b7439787b476a471a4b374)) = box30331_10_gram2_run0 := by decide +kernel

private def box30331_10_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_10_gram2_run0.bind (run row30331Orientation.signs 11 0x709890a6a09660526097a08790877093508380439052))).map Grid.toRows)
private def box30331_10_gram2_run32 : Option (Grid 12) := box30331_10_gram2_run32Rows.map Grid.ofRows
private theorem box30331_10_gram2_run32_eq : (box30331_10_gram2_run0.bind (run row30331Orientation.signs 11 0x709890a6a09660526097a08790877093508380439052)) = box30331_10_gram2_run32 := by decide +kernel

private theorem box30331_10_gram2_run : box30331_10_gram1_left.bind (run row30331Orientation.signs 43 0x709890a6a09660526097a0879087709350838043905240b1a05165a885b7a58795879276b17587b495b4a17490b374937193b08350838573547387539743b043804393b843b876a854b753b7439787b476a471a4b374) = box30331_10_gram2_run32 :=
  run_from_eq row30331Orientation.signs 32 11 0x709890a6a09660526097a0879087709350838043905240b1a05165a885b7a58795879276b17587b495b4a17490b374937193b08350838573547387539743b043804393b843b876a854b753b7439787b476a471a4b374 box30331_10_gram2_run0_eq (box30331_10_gram2_run32_eq)

def box30331_10_gram2 : Tree 12 := .close 43 0x709890a6a09660526097a0879087709350838043905240b1a05165a885b7a58795879276b17587b495b4a17490b374937193b08350838573547387539743b043804393b843b876a854b753b7439787b476a471a4b374
private theorem box30331_10_gram2_checked : box30331_10_gram2.checkToFrom row30331Orientation.signs (fun _ => false) box30331_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box30331_10_gram2_run (by decide +kernel)

private def box30331_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_10_gram1_right.bind (run row30331Orientation.signs 4 0x827397b487b476a4))).map Grid.toRows)
private def box30331_10_gram3_run0 : Option (Grid 12) := box30331_10_gram3_run0Rows.map Grid.ofRows
private theorem box30331_10_gram3_run0_eq : (box30331_10_gram1_right.bind (run row30331Orientation.signs 4 0x827397b487b476a4)) = box30331_10_gram3_run0 := by decide +kernel

private theorem box30331_10_gram3_run : box30331_10_gram1_right.bind (run row30331Orientation.signs 4 0x827397b487b476a4) = box30331_10_gram3_run0 :=
  box30331_10_gram3_run0_eq

private def box30331_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_10_gram3_run0 0 0 4 7 (-92887752847574) false).map Grid.toRows)
private def box30331_10_gram3_left : Option (Grid 12) := box30331_10_gram3_leftRows.map Grid.ofRows
private theorem box30331_10_gram3_left_eq : splitChild? row30331Orientation.signs box30331_10_gram3_run0 0 0 4 7 (-92887752847574) false = box30331_10_gram3_left := by decide +kernel

private def box30331_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_10_gram3_run0 0 0 4 7 (-92887752847574) true).map Grid.toRows)
private def box30331_10_gram3_right : Option (Grid 12) := box30331_10_gram3_rightRows.map Grid.ofRows
private theorem box30331_10_gram3_right_eq : splitChild? row30331Orientation.signs box30331_10_gram3_run0 0 0 4 7 (-92887752847574) true = box30331_10_gram3_right := by decide +kernel

private def box30331_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_10_gram3_left.bind (run row30331Orientation.signs 32 0x5241543121303120321021ba42a732973197a296927672b5b2a5a1b471b492a4b27476a8a587a2964276b2954285b17595a4a89492747154425186a964a993b876a854b74397829721979587b38792a6a9b497b487b471b48794ba74))).map Grid.toRows)
private def box30331_10_gram4_run0 : Option (Grid 12) := box30331_10_gram4_run0Rows.map Grid.ofRows
private theorem box30331_10_gram4_run0_eq : (box30331_10_gram3_left.bind (run row30331Orientation.signs 32 0x5241543121303120321021ba42a732973197a296927672b5b2a5a1b471b492a4b27476a8a587a2964276b2954285b17595a4a89492747154425186a964a993b876a854b74397829721979587b38792a6a9b497b487b471b48794ba74)) = box30331_10_gram4_run0 := by decide +kernel

private def box30331_10_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_10_gram4_run0.bind (run row30331Orientation.signs 14 0x5241543121303120321021ba42a732973197a296927672b5b2a5a1b4))).map Grid.toRows)
private def box30331_10_gram4_run32 : Option (Grid 12) := box30331_10_gram4_run32Rows.map Grid.ofRows
private theorem box30331_10_gram4_run32_eq : (box30331_10_gram4_run0.bind (run row30331Orientation.signs 14 0x5241543121303120321021ba42a732973197a296927672b5b2a5a1b4)) = box30331_10_gram4_run32 := by decide +kernel

private theorem box30331_10_gram4_run : box30331_10_gram3_left.bind (run row30331Orientation.signs 46 0x5241543121303120321021ba42a732973197a296927672b5b2a5a1b471b492a4b27476a8a587a2964276b2954285b17595a4a89492747154425186a964a993b876a854b74397829721979587b38792a6a9b497b487b471b48794ba74) = box30331_10_gram4_run32 :=
  run_from_eq row30331Orientation.signs 32 14 0x5241543121303120321021ba42a732973197a296927672b5b2a5a1b471b492a4b27476a8a587a2964276b2954285b17595a4a89492747154425186a964a993b876a854b74397829721979587b38792a6a9b497b487b471b48794ba74 box30331_10_gram4_run0_eq (box30331_10_gram4_run32_eq)

def box30331_10_gram4 : Tree 12 := .close 46 0x5241543121303120321021ba42a732973197a296927672b5b2a5a1b471b492a4b27476a8a587a2964276b2954285b17595a4a89492747154425186a964a993b876a854b74397829721979587b38792a6a9b497b487b471b48794ba74
private theorem box30331_10_gram4_checked : box30331_10_gram4.checkToFrom row30331Orientation.signs (fun _ => false) box30331_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box30331_10_gram4_run (by decide +kernel)

private def box30331_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_10_gram3_right.bind (run row30331Orientation.signs 23 0x432121303120321042a7329731972197a29692747154425193b843b854b72197b38792a6a9b497b487b48794ba74))).map Grid.toRows)
private def box30331_10_gram5_run0 : Option (Grid 12) := box30331_10_gram5_run0Rows.map Grid.ofRows
private theorem box30331_10_gram5_run0_eq : (box30331_10_gram3_right.bind (run row30331Orientation.signs 23 0x432121303120321042a7329731972197a29692747154425193b843b854b72197b38792a6a9b497b487b48794ba74)) = box30331_10_gram5_run0 := by decide +kernel

private theorem box30331_10_gram5_run : box30331_10_gram3_right.bind (run row30331Orientation.signs 23 0x432121303120321042a7329731972197a29692747154425193b843b854b72197b38792a6a9b497b487b48794ba74) = box30331_10_gram5_run0 :=
  box30331_10_gram5_run0_eq

def box30331_10_gram5 : Tree 12 := .close 23 0x432121303120321042a7329731972197a29692747154425193b843b854b72197b38792a6a9b497b487b48794ba74
private theorem box30331_10_gram5_checked : box30331_10_gram5.checkToFrom row30331Orientation.signs (fun _ => false) box30331_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box30331_10_gram5_run (by decide +kernel)

def box30331_10_gram3 : Tree 12 := .split 4 0x827397b487b476a4 4 7 (-92887752847574) box30331_10_gram4 box30331_10_gram5
private theorem box30331_10_gram3_checked : box30331_10_gram3.checkToFrom row30331Orientation.signs (fun _ => false) box30331_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box30331_10_gram3_run box30331_10_gram3_left_eq box30331_10_gram3_right_eq box30331_10_gram4_checked box30331_10_gram5_checked

def box30331_10_gram1 : Tree 12 := .split 2 0x74937193 4 7 (-105455374741136) box30331_10_gram2 box30331_10_gram3
private theorem box30331_10_gram1_checked : box30331_10_gram1.checkToFrom row30331Orientation.signs (fun _ => false) box30331_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box30331_10_gram1_run box30331_10_gram1_left_eq box30331_10_gram1_right_eq box30331_10_gram2_checked box30331_10_gram3_checked

private theorem box30331_10_gram6_run : box30331_10_gram0_right.bind (run row30331Orientation.signs 0 0x0) = box30331_10_gram0_right :=
  run_from_zero row30331Orientation.signs 0 box30331_10_gram0_right

private def box30331_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_10_gram0_right 0 0 4 7 (-55098251453807) false).map Grid.toRows)
private def box30331_10_gram6_left : Option (Grid 12) := box30331_10_gram6_leftRows.map Grid.ofRows
private theorem box30331_10_gram6_left_eq : splitChild? row30331Orientation.signs box30331_10_gram0_right 0 0 4 7 (-55098251453807) false = box30331_10_gram6_left := by decide +kernel

private def box30331_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_10_gram0_right 0 0 4 7 (-55098251453807) true).map Grid.toRows)
private def box30331_10_gram6_right : Option (Grid 12) := box30331_10_gram6_rightRows.map Grid.ofRows
private theorem box30331_10_gram6_right_eq : splitChild? row30331Orientation.signs box30331_10_gram0_right 0 0 4 7 (-55098251453807) true = box30331_10_gram6_right := by decide +kernel

private def box30331_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_10_gram6_left.bind (run row30331Orientation.signs 9 0x427571b493b8719854b7b38797b487b48794))).map Grid.toRows)
private def box30331_10_gram7_run0 : Option (Grid 12) := box30331_10_gram7_run0Rows.map Grid.ofRows
private theorem box30331_10_gram7_run0_eq : (box30331_10_gram6_left.bind (run row30331Orientation.signs 9 0x427571b493b8719854b7b38797b487b48794)) = box30331_10_gram7_run0 := by decide +kernel

private theorem box30331_10_gram7_run : box30331_10_gram6_left.bind (run row30331Orientation.signs 9 0x427571b493b8719854b7b38797b487b48794) = box30331_10_gram7_run0 :=
  box30331_10_gram7_run0_eq

private def box30331_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_10_gram7_run0 0 0 4 7 (-67709191203909) false).map Grid.toRows)
private def box30331_10_gram7_left : Option (Grid 12) := box30331_10_gram7_leftRows.map Grid.ofRows
private theorem box30331_10_gram7_left_eq : splitChild? row30331Orientation.signs box30331_10_gram7_run0 0 0 4 7 (-67709191203909) false = box30331_10_gram7_left := by decide +kernel

private def box30331_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30331Orientation.signs box30331_10_gram7_run0 0 0 4 7 (-67709191203909) true).map Grid.toRows)
private def box30331_10_gram7_right : Option (Grid 12) := box30331_10_gram7_rightRows.map Grid.ofRows
private theorem box30331_10_gram7_right_eq : splitChild? row30331Orientation.signs box30331_10_gram7_run0 0 0 4 7 (-67709191203909) true = box30331_10_gram7_right := by decide +kernel

private def box30331_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_10_gram7_left.bind (run row30331Orientation.signs 14 0x5431312043b854b753b7329731972197b38792a6a9b497b487b4ba74))).map Grid.toRows)
private def box30331_10_gram8_run0 : Option (Grid 12) := box30331_10_gram8_run0Rows.map Grid.ofRows
private theorem box30331_10_gram8_run0_eq : (box30331_10_gram7_left.bind (run row30331Orientation.signs 14 0x5431312043b854b753b7329731972197b38792a6a9b497b487b4ba74)) = box30331_10_gram8_run0 := by decide +kernel

private theorem box30331_10_gram8_run : box30331_10_gram7_left.bind (run row30331Orientation.signs 14 0x5431312043b854b753b7329731972197b38792a6a9b497b487b4ba74) = box30331_10_gram8_run0 :=
  box30331_10_gram8_run0_eq

def box30331_10_gram8 : Tree 12 := .close 14 0x5431312043b854b753b7329731972197b38792a6a9b497b487b4ba74
private theorem box30331_10_gram8_checked : box30331_10_gram8.checkToFrom row30331Orientation.signs (fun _ => false) box30331_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box30331_10_gram8_run (by decide +kernel)

private def box30331_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_10_gram7_right.bind (run row30331Orientation.signs 16 0x432121303120321043b84297329731972197b38792a6a9b497b487b471b4ba74))).map Grid.toRows)
private def box30331_10_gram9_run0 : Option (Grid 12) := box30331_10_gram9_run0Rows.map Grid.ofRows
private theorem box30331_10_gram9_run0_eq : (box30331_10_gram7_right.bind (run row30331Orientation.signs 16 0x432121303120321043b84297329731972197b38792a6a9b497b487b471b4ba74)) = box30331_10_gram9_run0 := by decide +kernel

private theorem box30331_10_gram9_run : box30331_10_gram7_right.bind (run row30331Orientation.signs 16 0x432121303120321043b84297329731972197b38792a6a9b497b487b471b4ba74) = box30331_10_gram9_run0 :=
  box30331_10_gram9_run0_eq

def box30331_10_gram9 : Tree 12 := .close 16 0x432121303120321043b84297329731972197b38792a6a9b497b487b471b4ba74
private theorem box30331_10_gram9_checked : box30331_10_gram9.checkToFrom row30331Orientation.signs (fun _ => false) box30331_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box30331_10_gram9_run (by decide +kernel)

def box30331_10_gram7 : Tree 12 := .split 9 0x427571b493b8719854b7b38797b487b48794 4 7 (-67709191203909) box30331_10_gram8 box30331_10_gram9
private theorem box30331_10_gram7_checked : box30331_10_gram7.checkToFrom row30331Orientation.signs (fun _ => false) box30331_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box30331_10_gram7_run box30331_10_gram7_left_eq box30331_10_gram7_right_eq box30331_10_gram8_checked box30331_10_gram9_checked

private def box30331_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_10_gram6_right.bind (run row30331Orientation.signs 32 0x109771b5b175b1747193708380a29372a0729072a042973240313120321082b993b843b892b842b8b29832973197219792a6a2967285a9b482b471937093927382739062b352603242513120321093b86385ba75b27492736582a072b3522130321082974297329731972197a5867285a574927382738253b2434251321093b843b885b754b753b7b39731972197b38797b487b471b471a48794))).map Grid.toRows)
private def box30331_10_gram10_run0 : Option (Grid 12) := box30331_10_gram10_run0Rows.map Grid.ofRows
private theorem box30331_10_gram10_run0_eq : (box30331_10_gram6_right.bind (run row30331Orientation.signs 32 0x109771b5b175b1747193708380a29372a0729072a042973240313120321082b993b843b892b842b8b29832973197219792a6a2967285a9b482b471937093927382739062b352603242513120321093b86385ba75b27492736582a072b3522130321082974297329731972197a5867285a574927382738253b2434251321093b843b885b754b753b7b39731972197b38797b487b471b471a48794)) = box30331_10_gram10_run0 := by decide +kernel

private def box30331_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_10_gram10_run0.bind (run row30331Orientation.signs 32 0x109771b5b175b1747193708380a29372a0729072a042973240313120321082b993b843b892b842b8b29832973197219792a6a2967285a9b482b471937093927382739062b352603242513120321093b86385ba75b27492736582))).map Grid.toRows)
private def box30331_10_gram10_run32 : Option (Grid 12) := box30331_10_gram10_run32Rows.map Grid.ofRows
private theorem box30331_10_gram10_run32_eq : (box30331_10_gram10_run0.bind (run row30331Orientation.signs 32 0x109771b5b175b1747193708380a29372a0729072a042973240313120321082b993b843b892b842b8b29832973197219792a6a2967285a9b482b471937093927382739062b352603242513120321093b86385ba75b27492736582)) = box30331_10_gram10_run32 := by decide +kernel

private def box30331_10_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30331_10_gram10_run32.bind (run row30331Orientation.signs 13 0x109771b5b175b1747193708380a29372a0729072a04297324031))).map Grid.toRows)
private def box30331_10_gram10_run64 : Option (Grid 12) := box30331_10_gram10_run64Rows.map Grid.ofRows
private theorem box30331_10_gram10_run64_eq : (box30331_10_gram10_run32.bind (run row30331Orientation.signs 13 0x109771b5b175b1747193708380a29372a0729072a04297324031)) = box30331_10_gram10_run64 := by decide +kernel

private theorem box30331_10_gram10_run : box30331_10_gram6_right.bind (run row30331Orientation.signs 77 0x109771b5b175b1747193708380a29372a0729072a042973240313120321082b993b843b892b842b8b29832973197219792a6a2967285a9b482b471937093927382739062b352603242513120321093b86385ba75b27492736582a072b3522130321082974297329731972197a5867285a574927382738253b2434251321093b843b885b754b753b7b39731972197b38797b487b471b471a48794) = box30331_10_gram10_run64 :=
  run_from_eq row30331Orientation.signs 32 45 0x109771b5b175b1747193708380a29372a0729072a042973240313120321082b993b843b892b842b8b29832973197219792a6a2967285a9b482b471937093927382739062b352603242513120321093b86385ba75b27492736582a072b3522130321082974297329731972197a5867285a574927382738253b2434251321093b843b885b754b753b7b39731972197b38797b487b471b471a48794 box30331_10_gram10_run0_eq (run_from_eq row30331Orientation.signs 32 13 0x109771b5b175b1747193708380a29372a0729072a042973240313120321082b993b843b892b842b8b29832973197219792a6a2967285a9b482b471937093927382739062b352603242513120321093b86385ba75b27492736582 box30331_10_gram10_run32_eq (box30331_10_gram10_run64_eq))

def box30331_10_gram10 : Tree 12 := .close 77 0x109771b5b175b1747193708380a29372a0729072a042973240313120321082b993b843b892b842b8b29832973197219792a6a2967285a9b482b471937093927382739062b352603242513120321093b86385ba75b27492736582a072b3522130321082974297329731972197a5867285a574927382738253b2434251321093b843b885b754b753b7b39731972197b38797b487b471b471a48794
private theorem box30331_10_gram10_checked : box30331_10_gram10.checkToFrom row30331Orientation.signs (fun _ => false) box30331_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box30331_10_gram10_run (by decide +kernel)

def box30331_10_gram6 : Tree 12 := .split 0 0x0 4 7 (-55098251453807) box30331_10_gram7 box30331_10_gram10
private theorem box30331_10_gram6_checked : box30331_10_gram6.checkToFrom row30331Orientation.signs (fun _ => false) box30331_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box30331_10_gram6_run box30331_10_gram6_left_eq box30331_10_gram6_right_eq box30331_10_gram7_checked box30331_10_gram10_checked

def box30331_10_gram0 : Tree 12 := .split 10 0xa894918464a992a6a9b481b481b9a9b8a1b46372 4 7 (-80320130954011) box30331_10_gram1 box30331_10_gram6
private theorem box30331_10_gram0_checked : box30331_10_gram0.checkToFrom row30331Orientation.signs (fun _ => false) box30331_10_start = true :=
  Tree.checkToFrom_split_eq box30331_10_gram0_run box30331_10_gram0_left_eq box30331_10_gram0_right_eq box30331_10_gram1_checked box30331_10_gram6_checked

def box30331_10 : CoherenceTree 12 := .box box30331_10_gram0

theorem box30331_10_checked : box30331_10.withAngles row30331Pattern row30331Orientation.signs row30331Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30331Pattern) (s := row30331Orientation.signs) (cuts := row30331Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box30331_10_gram0)
    box30331_10_start_eq box30331_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
