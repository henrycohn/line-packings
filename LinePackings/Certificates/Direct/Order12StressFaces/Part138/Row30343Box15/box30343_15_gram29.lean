module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box15.Bounds

/-! # Gram checks for row 30343 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30343_15_gram29_run : box30343_15_gram28_left.bind (run row30343Orientation.signs 0 0x0) = box30343_15_gram28_left :=
  run_from_zero row30343Orientation.signs 0 box30343_15_gram28_left

private def box30343_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram28_left 0 0 4 7 (-73375090687405) false).map Grid.toRows)
private def box30343_15_gram29_left : Option (Grid 12) := box30343_15_gram29_leftRows.map Grid.ofRows
private theorem box30343_15_gram29_left_eq : splitChild? row30343Orientation.signs box30343_15_gram28_left 0 0 4 7 (-73375090687405) false = box30343_15_gram29_left := by decide +kernel

private def box30343_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram28_left 0 0 4 7 (-73375090687405) true).map Grid.toRows)
private def box30343_15_gram29_right : Option (Grid 12) := box30343_15_gram29_rightRows.map Grid.ofRows
private theorem box30343_15_gram29_right_eq : splitChild? row30343Orientation.signs box30343_15_gram28_left 0 0 4 7 (-73375090687405) true = box30343_15_gram29_right := by decide +kernel

private def box30343_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram29_left.bind (run row30343Orientation.signs 24 0x74ba3197a9b497b481b49184ba74b17474ba43b8ba7474baba74a04174ba439775b481b471b481a4ba74b374b174a174))).map Grid.toRows)
private def box30343_15_gram30_run0 : Option (Grid 12) := box30343_15_gram30_run0Rows.map Grid.ofRows
private theorem box30343_15_gram30_run0_eq : (box30343_15_gram29_left.bind (run row30343Orientation.signs 24 0x74ba3197a9b497b481b49184ba74b17474ba43b8ba7474baba74a04174ba439775b481b471b481a4ba74b374b174a174)) = box30343_15_gram30_run0 := by decide +kernel

private theorem box30343_15_gram30_run : box30343_15_gram29_left.bind (run row30343Orientation.signs 24 0x74ba3197a9b497b481b49184ba74b17474ba43b8ba7474baba74a04174ba439775b481b471b481a4ba74b374b174a174) = box30343_15_gram30_run0 :=
  box30343_15_gram30_run0_eq

private def box30343_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram30_run0 0 0 1 7 (-71779964309992) false).map Grid.toRows)
private def box30343_15_gram30_left : Option (Grid 12) := box30343_15_gram30_leftRows.map Grid.ofRows
private theorem box30343_15_gram30_left_eq : splitChild? row30343Orientation.signs box30343_15_gram30_run0 0 0 1 7 (-71779964309992) false = box30343_15_gram30_left := by decide +kernel

private def box30343_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram30_run0 0 0 1 7 (-71779964309992) true).map Grid.toRows)
private def box30343_15_gram30_right : Option (Grid 12) := box30343_15_gram30_rightRows.map Grid.ofRows
private theorem box30343_15_gram30_right_eq : splitChild? row30343Orientation.signs box30343_15_gram30_run0 0 0 1 7 (-71779964309992) true = box30343_15_gram30_right := by decide +kernel

private def box30343_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram30_left.bind (run row30343Orientation.signs 11 0x54b1a8949184b17474baa9b481b4ba74b17490414031))).map Grid.toRows)
private def box30343_15_gram31_run0 : Option (Grid 12) := box30343_15_gram31_run0Rows.map Grid.ofRows
private theorem box30343_15_gram31_run0_eq : (box30343_15_gram30_left.bind (run row30343Orientation.signs 11 0x54b1a8949184b17474baa9b481b4ba74b17490414031)) = box30343_15_gram31_run0 := by decide +kernel

private theorem box30343_15_gram31_run : box30343_15_gram30_left.bind (run row30343Orientation.signs 11 0x54b1a8949184b17474baa9b481b4ba74b17490414031) = box30343_15_gram31_run0 :=
  box30343_15_gram31_run0_eq

private def box30343_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram31_run0 0 0 4 7 (-86103531408041) false).map Grid.toRows)
private def box30343_15_gram31_left : Option (Grid 12) := box30343_15_gram31_leftRows.map Grid.ofRows
private theorem box30343_15_gram31_left_eq : splitChild? row30343Orientation.signs box30343_15_gram31_run0 0 0 4 7 (-86103531408041) false = box30343_15_gram31_left := by decide +kernel

private def box30343_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram31_run0 0 0 4 7 (-86103531408041) true).map Grid.toRows)
private def box30343_15_gram31_right : Option (Grid 12) := box30343_15_gram31_rightRows.map Grid.ofRows
private theorem box30343_15_gram31_right_eq : splitChild? row30343Orientation.signs box30343_15_gram31_run0 0 0 4 7 (-86103531408041) true = box30343_15_gram31_right := by decide +kernel

private def box30343_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram31_left.bind (run row30343Orientation.signs 32 0x10bab0a8809790a6a096a9b497b460b4a894b694ba74b174a174b04370436052a0b1b0917091a081504190318031403174ba64a993b843b865a83197b387a9b4a8b497b487b4a5b481b4ba74b174a174))).map Grid.toRows)
private def box30343_15_gram32_run0 : Option (Grid 12) := box30343_15_gram32_run0Rows.map Grid.ofRows
private theorem box30343_15_gram32_run0_eq : (box30343_15_gram31_left.bind (run row30343Orientation.signs 32 0x10bab0a8809790a6a096a9b497b460b4a894b694ba74b174a174b04370436052a0b1b0917091a081504190318031403174ba64a993b843b865a83197b387a9b4a8b497b487b4a5b481b4ba74b174a174)) = box30343_15_gram32_run0 := by decide +kernel

private def box30343_15_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram32_run0.bind (run row30343Orientation.signs 8 0x10bab0a8809790a6a096a9b497b460b4))).map Grid.toRows)
private def box30343_15_gram32_run32 : Option (Grid 12) := box30343_15_gram32_run32Rows.map Grid.ofRows
private theorem box30343_15_gram32_run32_eq : (box30343_15_gram32_run0.bind (run row30343Orientation.signs 8 0x10bab0a8809790a6a096a9b497b460b4)) = box30343_15_gram32_run32 := by decide +kernel

private theorem box30343_15_gram32_run : box30343_15_gram31_left.bind (run row30343Orientation.signs 40 0x10bab0a8809790a6a096a9b497b460b4a894b694ba74b174a174b04370436052a0b1b0917091a081504190318031403174ba64a993b843b865a83197b387a9b4a8b497b487b4a5b481b4ba74b174a174) = box30343_15_gram32_run32 :=
  run_from_eq row30343Orientation.signs 32 8 0x10bab0a8809790a6a096a9b497b460b4a894b694ba74b174a174b04370436052a0b1b0917091a081504190318031403174ba64a993b843b865a83197b387a9b4a8b497b487b4a5b481b4ba74b174a174 box30343_15_gram32_run0_eq (box30343_15_gram32_run32_eq)

def box30343_15_gram32 : Tree 12 := .close 40 0x10bab0a8809790a6a096a9b497b460b4a894b694ba74b174a174b04370436052a0b1b0917091a081504190318031403174ba64a993b843b865a83197b387a9b4a8b497b487b4a5b481b4ba74b174a174
private theorem box30343_15_gram32_checked : box30343_15_gram32.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram31_left = true :=
  Tree.checkToFrom_close_eq box30343_15_gram32_run (by decide +kernel)

private def box30343_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram31_right.bind (run row30343Orientation.signs 32 0x431040a9319790a6a09660b4b69491846052a0b1b09150419031403164a993b843b865a831b73197b3879387a9b4a8b497b487b4a5b481b4ba74b174a174b074))).map Grid.toRows)
private def box30343_15_gram33_run0 : Option (Grid 12) := box30343_15_gram33_run0Rows.map Grid.ofRows
private theorem box30343_15_gram33_run0_eq : (box30343_15_gram31_right.bind (run row30343Orientation.signs 32 0x431040a9319790a6a09660b4b69491846052a0b1b09150419031403164a993b843b865a831b73197b3879387a9b4a8b497b487b4a5b481b4ba74b174a174b074)) = box30343_15_gram33_run0 := by decide +kernel

private theorem box30343_15_gram33_run : box30343_15_gram31_right.bind (run row30343Orientation.signs 32 0x431040a9319790a6a09660b4b69491846052a0b1b09150419031403164a993b843b865a831b73197b3879387a9b4a8b497b487b4a5b481b4ba74b174a174b074) = box30343_15_gram33_run0 :=
  box30343_15_gram33_run0_eq

def box30343_15_gram33 : Tree 12 := .close 32 0x431040a9319790a6a09660b4b69491846052a0b1b09150419031403164a993b843b865a831b73197b3879387a9b4a8b497b487b4a5b481b4ba74b174a174b074
private theorem box30343_15_gram33_checked : box30343_15_gram33.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram31_right = true :=
  Tree.checkToFrom_close_eq box30343_15_gram33_run (by decide +kernel)

def box30343_15_gram31 : Tree 12 := .split 11 0x54b1a8949184b17474baa9b481b4ba74b17490414031 4 7 (-86103531408041) box30343_15_gram32 box30343_15_gram33
private theorem box30343_15_gram31_checked : box30343_15_gram31.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram30_left = true :=
  Tree.checkToFrom_split_eq box30343_15_gram31_run box30343_15_gram31_left_eq box30343_15_gram31_right_eq box30343_15_gram32_checked box30343_15_gram33_checked

private def box30343_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram30_right.bind (run row30343Orientation.signs 32 0x72547293429375834253539275b174b154b154717251425192312130321021a993b843b853b731b731979587b38792a6a296a9b497b487b495b485b49184ba74b174a17475b174b154b192312130321093b831b731972197b38792a6a9b497b487b475b481b491a49184ba74b174a17474b154717251))).map Grid.toRows)
private def box30343_15_gram34_run0 : Option (Grid 12) := box30343_15_gram34_run0Rows.map Grid.ofRows
private theorem box30343_15_gram34_run0_eq : (box30343_15_gram30_right.bind (run row30343Orientation.signs 32 0x72547293429375834253539275b174b154b154717251425192312130321021a993b843b853b731b731979587b38792a6a296a9b497b487b495b485b49184ba74b174a17475b174b154b192312130321093b831b731972197b38792a6a9b497b487b475b481b491a49184ba74b174a17474b154717251)) = box30343_15_gram34_run0 := by decide +kernel

private def box30343_15_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram34_run0.bind (run row30343Orientation.signs 27 0x72547293429375834253539275b174b154b154717251425192312130321021a993b843b853b731b731979587b38792a6a296a9b497b4))).map Grid.toRows)
private def box30343_15_gram34_run32 : Option (Grid 12) := box30343_15_gram34_run32Rows.map Grid.ofRows
private theorem box30343_15_gram34_run32_eq : (box30343_15_gram34_run0.bind (run row30343Orientation.signs 27 0x72547293429375834253539275b174b154b154717251425192312130321021a993b843b853b731b731979587b38792a6a296a9b497b4)) = box30343_15_gram34_run32 := by decide +kernel

private theorem box30343_15_gram34_run : box30343_15_gram30_right.bind (run row30343Orientation.signs 59 0x72547293429375834253539275b174b154b154717251425192312130321021a993b843b853b731b731979587b38792a6a296a9b497b487b495b485b49184ba74b174a17475b174b154b192312130321093b831b731972197b38792a6a9b497b487b475b481b491a49184ba74b174a17474b154717251) = box30343_15_gram34_run32 :=
  run_from_eq row30343Orientation.signs 32 27 0x72547293429375834253539275b174b154b154717251425192312130321021a993b843b853b731b731979587b38792a6a296a9b497b487b495b485b49184ba74b174a17475b174b154b192312130321093b831b731972197b38792a6a9b497b487b475b481b491a49184ba74b174a17474b154717251 box30343_15_gram34_run0_eq (box30343_15_gram34_run32_eq)

def box30343_15_gram34 : Tree 12 := .close 59 0x72547293429375834253539275b174b154b154717251425192312130321021a993b843b853b731b731979587b38792a6a296a9b497b487b495b485b49184ba74b174a17475b174b154b192312130321093b831b731972197b38792a6a9b497b487b475b481b491a49184ba74b174a17474b154717251
private theorem box30343_15_gram34_checked : box30343_15_gram34.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram30_right = true :=
  Tree.checkToFrom_close_eq box30343_15_gram34_run (by decide +kernel)

def box30343_15_gram30 : Tree 12 := .split 24 0x74ba3197a9b497b481b49184ba74b17474ba43b8ba7474baba74a04174ba439775b481b471b481a4ba74b374b174a174 1 7 (-71779964309992) box30343_15_gram31 box30343_15_gram34
private theorem box30343_15_gram30_checked : box30343_15_gram30.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram29_left = true :=
  Tree.checkToFrom_split_eq box30343_15_gram30_run box30343_15_gram30_left_eq box30343_15_gram30_right_eq box30343_15_gram31_checked box30343_15_gram34_checked

private theorem box30343_15_gram35_run : box30343_15_gram29_right.bind (run row30343Orientation.signs 0 0x0) = box30343_15_gram29_right :=
  run_from_zero row30343Orientation.signs 0 box30343_15_gram29_right

private def box30343_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram29_right 0 0 1 7 (-67225853731759) false).map Grid.toRows)
private def box30343_15_gram35_left : Option (Grid 12) := box30343_15_gram35_leftRows.map Grid.ofRows
private theorem box30343_15_gram35_left_eq : splitChild? row30343Orientation.signs box30343_15_gram29_right 0 0 1 7 (-67225853731759) false = box30343_15_gram35_left := by decide +kernel

private def box30343_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram29_right 0 0 1 7 (-67225853731759) true).map Grid.toRows)
private def box30343_15_gram35_right : Option (Grid 12) := box30343_15_gram35_rightRows.map Grid.ofRows
private theorem box30343_15_gram35_right_eq : splitChild? row30343Orientation.signs box30343_15_gram29_right 0 0 1 7 (-67225853731759) true = box30343_15_gram35_right := by decide +kernel

private theorem box30343_15_gram36_run : box30343_15_gram35_left.bind (run row30343Orientation.signs 0 0x0) = box30343_15_gram35_left :=
  run_from_zero row30343Orientation.signs 0 box30343_15_gram35_left

private def box30343_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram35_left 0 0 4 7 (-51625731320504) false).map Grid.toRows)
private def box30343_15_gram36_left : Option (Grid 12) := box30343_15_gram36_leftRows.map Grid.ofRows
private theorem box30343_15_gram36_left_eq : splitChild? row30343Orientation.signs box30343_15_gram35_left 0 0 4 7 (-51625731320504) false = box30343_15_gram36_left := by decide +kernel

private def box30343_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram35_left 0 0 4 7 (-51625731320504) true).map Grid.toRows)
private def box30343_15_gram36_right : Option (Grid 12) := box30343_15_gram36_rightRows.map Grid.ofRows
private theorem box30343_15_gram36_right_eq : splitChild? row30343Orientation.signs box30343_15_gram35_left 0 0 4 7 (-51625731320504) true = box30343_15_gram36_right := by decide +kernel

private def box30343_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram36_left.bind (run row30343Orientation.signs 22 0x90414031b6a8319775b4a894917454b1b041a041403164a993b843b881973197b387a9b497b487b4ba74b174))).map Grid.toRows)
private def box30343_15_gram37_run0 : Option (Grid 12) := box30343_15_gram37_run0Rows.map Grid.ofRows
private theorem box30343_15_gram37_run0_eq : (box30343_15_gram36_left.bind (run row30343Orientation.signs 22 0x90414031b6a8319775b4a894917454b1b041a041403164a993b843b881973197b387a9b497b487b4ba74b174)) = box30343_15_gram37_run0 := by decide +kernel

private theorem box30343_15_gram37_run : box30343_15_gram36_left.bind (run row30343Orientation.signs 22 0x90414031b6a8319775b4a894917454b1b041a041403164a993b843b881973197b387a9b497b487b4ba74b174) = box30343_15_gram37_run0 :=
  box30343_15_gram37_run0_eq

private def box30343_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram37_run0 0 0 1 7 (-79019597767820) false).map Grid.toRows)
private def box30343_15_gram37_left : Option (Grid 12) := box30343_15_gram37_leftRows.map Grid.ofRows
private theorem box30343_15_gram37_left_eq : splitChild? row30343Orientation.signs box30343_15_gram37_run0 0 0 1 7 (-79019597767820) false = box30343_15_gram37_left := by decide +kernel

private def box30343_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram37_run0 0 0 1 7 (-79019597767820) true).map Grid.toRows)
private def box30343_15_gram37_right : Option (Grid 12) := box30343_15_gram37_rightRows.map Grid.ofRows
private theorem box30343_15_gram37_right_eq : splitChild? row30343Orientation.signs box30343_15_gram37_run0 0 0 1 7 (-79019597767820) true = box30343_15_gram37_right := by decide +kernel

private def box30343_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram37_left.bind (run row30343Orientation.signs 18 0xa09660b46052a0b1b05150419031403165a83197a5b4b043547175b4b174a17454719071))).map Grid.toRows)
private def box30343_15_gram38_run0 : Option (Grid 12) := box30343_15_gram38_run0Rows.map Grid.ofRows
private theorem box30343_15_gram38_run0_eq : (box30343_15_gram37_left.bind (run row30343Orientation.signs 18 0xa09660b46052a0b1b05150419031403165a83197a5b4b043547175b4b174a17454719071)) = box30343_15_gram38_run0 := by decide +kernel

private theorem box30343_15_gram38_run : box30343_15_gram37_left.bind (run row30343Orientation.signs 18 0xa09660b46052a0b1b05150419031403165a83197a5b4b043547175b4b174a17454719071) = box30343_15_gram38_run0 :=
  box30343_15_gram38_run0_eq

def box30343_15_gram38 : Tree 12 := .close 18 0xa09660b46052a0b1b05150419031403165a83197a5b4b043547175b4b174a17454719071
private theorem box30343_15_gram38_checked : box30343_15_gram38.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram37_left = true :=
  Tree.checkToFrom_close_eq box30343_15_gram38_run (by decide +kernel)

private def box30343_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram37_right.bind (run row30343Orientation.signs 28 0xa09660b4b0746052a0b15091b051504165a8a5b495b4547175b4b0439571547190314031319775b49184547175b481b4b174a17454719071))).map Grid.toRows)
private def box30343_15_gram39_run0 : Option (Grid 12) := box30343_15_gram39_run0Rows.map Grid.ofRows
private theorem box30343_15_gram39_run0_eq : (box30343_15_gram37_right.bind (run row30343Orientation.signs 28 0xa09660b4b0746052a0b15091b051504165a8a5b495b4547175b4b0439571547190314031319775b49184547175b481b4b174a17454719071)) = box30343_15_gram39_run0 := by decide +kernel

private theorem box30343_15_gram39_run : box30343_15_gram37_right.bind (run row30343Orientation.signs 28 0xa09660b4b0746052a0b15091b051504165a8a5b495b4547175b4b0439571547190314031319775b49184547175b481b4b174a17454719071) = box30343_15_gram39_run0 :=
  box30343_15_gram39_run0_eq

def box30343_15_gram39 : Tree 12 := .close 28 0xa09660b4b0746052a0b15091b051504165a8a5b495b4547175b4b0439571547190314031319775b49184547175b481b4b174a17454719071
private theorem box30343_15_gram39_checked : box30343_15_gram39.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram37_right = true :=
  Tree.checkToFrom_close_eq box30343_15_gram39_run (by decide +kernel)

def box30343_15_gram37 : Tree 12 := .split 22 0x90414031b6a8319775b4a894917454b1b041a041403164a993b843b881973197b387a9b497b487b4ba74b174 1 7 (-79019597767820) box30343_15_gram38 box30343_15_gram39
private theorem box30343_15_gram37_checked : box30343_15_gram37.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram36_left = true :=
  Tree.checkToFrom_split_eq box30343_15_gram37_run box30343_15_gram37_left_eq box30343_15_gram37_right_eq box30343_15_gram38_checked box30343_15_gram39_checked

private def box30343_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram36_right.bind (run row30343Orientation.signs 32 0x6052652060a850a8a086a085a0b4b08480734073704360524071b051705150314031531065a853974385a5b495b485b475b47583504354715310539785b475b4b0435043a0815471a0414031531053b7319795b475b481b491748073504354715041403193b843b853b7b397539781973197b387a8b497b487b475b4ba74b174a1749174b073547140717041))).map Grid.toRows)
private def box30343_15_gram40_run0 : Option (Grid 12) := box30343_15_gram40_run0Rows.map Grid.ofRows
private theorem box30343_15_gram40_run0_eq : (box30343_15_gram36_right.bind (run row30343Orientation.signs 32 0x6052652060a850a8a086a085a0b4b08480734073704360524071b051705150314031531065a853974385a5b495b485b475b47583504354715310539785b475b4b0435043a0815471a0414031531053b7319795b475b481b491748073504354715041403193b843b853b7b397539781973197b387a8b497b487b475b4ba74b174a1749174b073547140717041)) = box30343_15_gram40_run0 := by decide +kernel

private def box30343_15_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram40_run0.bind (run row30343Orientation.signs 32 0x6052652060a850a8a086a085a0b4b08480734073704360524071b051705150314031531065a853974385a5b495b485b475b47583504354715310539785b475b4b0435043a0815471a0414031))).map Grid.toRows)
private def box30343_15_gram40_run32 : Option (Grid 12) := box30343_15_gram40_run32Rows.map Grid.ofRows
private theorem box30343_15_gram40_run32_eq : (box30343_15_gram40_run0.bind (run row30343Orientation.signs 32 0x6052652060a850a8a086a085a0b4b08480734073704360524071b051705150314031531065a853974385a5b495b485b475b47583504354715310539785b475b4b0435043a0815471a0414031)) = box30343_15_gram40_run32 := by decide +kernel

private def box30343_15_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram40_run32.bind (run row30343Orientation.signs 6 0x6052652060a850a8a086a085))).map Grid.toRows)
private def box30343_15_gram40_run64 : Option (Grid 12) := box30343_15_gram40_run64Rows.map Grid.ofRows
private theorem box30343_15_gram40_run64_eq : (box30343_15_gram40_run32.bind (run row30343Orientation.signs 6 0x6052652060a850a8a086a085)) = box30343_15_gram40_run64 := by decide +kernel

private theorem box30343_15_gram40_run : box30343_15_gram36_right.bind (run row30343Orientation.signs 70 0x6052652060a850a8a086a085a0b4b08480734073704360524071b051705150314031531065a853974385a5b495b485b475b47583504354715310539785b475b4b0435043a0815471a0414031531053b7319795b475b481b491748073504354715041403193b843b853b7b397539781973197b387a8b497b487b475b4ba74b174a1749174b073547140717041) = box30343_15_gram40_run64 :=
  run_from_eq row30343Orientation.signs 32 38 0x6052652060a850a8a086a085a0b4b08480734073704360524071b051705150314031531065a853974385a5b495b485b475b47583504354715310539785b475b4b0435043a0815471a0414031531053b7319795b475b481b491748073504354715041403193b843b853b7b397539781973197b387a8b497b487b475b4ba74b174a1749174b073547140717041 box30343_15_gram40_run0_eq (run_from_eq row30343Orientation.signs 32 6 0x6052652060a850a8a086a085a0b4b08480734073704360524071b051705150314031531065a853974385a5b495b485b475b47583504354715310539785b475b4b0435043a0815471a0414031 box30343_15_gram40_run32_eq (box30343_15_gram40_run64_eq))

def box30343_15_gram40 : Tree 12 := .close 70 0x6052652060a850a8a086a085a0b4b08480734073704360524071b051705150314031531065a853974385a5b495b485b475b47583504354715310539785b475b4b0435043a0815471a0414031531053b7319795b475b481b491748073504354715041403193b843b853b7b397539781973197b387a8b497b487b475b4ba74b174a1749174b073547140717041
private theorem box30343_15_gram40_checked : box30343_15_gram40.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram36_right = true :=
  Tree.checkToFrom_close_eq box30343_15_gram40_run (by decide +kernel)

def box30343_15_gram36 : Tree 12 := .split 0 0x0 4 7 (-51625731320504) box30343_15_gram37 box30343_15_gram40
private theorem box30343_15_gram36_checked : box30343_15_gram36.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram35_left = true :=
  Tree.checkToFrom_split_eq box30343_15_gram36_run box30343_15_gram36_left_eq box30343_15_gram36_right_eq box30343_15_gram37_checked box30343_15_gram40_checked

private def box30343_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram35_right.bind (run row30343Orientation.signs 2 0x54b1b174))).map Grid.toRows)
private def box30343_15_gram41_run0 : Option (Grid 12) := box30343_15_gram41_run0Rows.map Grid.ofRows
private theorem box30343_15_gram41_run0_eq : (box30343_15_gram35_right.bind (run row30343Orientation.signs 2 0x54b1b174)) = box30343_15_gram41_run0 := by decide +kernel

private theorem box30343_15_gram41_run : box30343_15_gram35_right.bind (run row30343Orientation.signs 2 0x54b1b174) = box30343_15_gram41_run0 :=
  box30343_15_gram41_run0_eq

private def box30343_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram41_run0 0 0 4 7 (-51625731320504) false).map Grid.toRows)
private def box30343_15_gram41_left : Option (Grid 12) := box30343_15_gram41_leftRows.map Grid.ofRows
private theorem box30343_15_gram41_left_eq : splitChild? row30343Orientation.signs box30343_15_gram41_run0 0 0 4 7 (-51625731320504) false = box30343_15_gram41_left := by decide +kernel

private def box30343_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram41_run0 0 0 4 7 (-51625731320504) true).map Grid.toRows)
private def box30343_15_gram41_right : Option (Grid 12) := box30343_15_gram41_rightRows.map Grid.ofRows
private theorem box30343_15_gram41_right_eq : splitChild? row30343Orientation.signs box30343_15_gram41_run0 0 0 4 7 (-51625731320504) true = box30343_15_gram41_right := by decide +kernel

private def box30343_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram41_left.bind (run row30343Orientation.signs 29 0xb694213064a8319775b4a8949184908454b15471b0418031403164a993b843b83197b38792a6a9b497b487b475b481b481a461a4ba74b174a174))).map Grid.toRows)
private def box30343_15_gram42_run0 : Option (Grid 12) := box30343_15_gram42_run0Rows.map Grid.ofRows
private theorem box30343_15_gram42_run0_eq : (box30343_15_gram41_left.bind (run row30343Orientation.signs 29 0xb694213064a8319775b4a8949184908454b15471b0418031403164a993b843b83197b38792a6a9b497b487b475b481b481a461a4ba74b174a174)) = box30343_15_gram42_run0 := by decide +kernel

private theorem box30343_15_gram42_run : box30343_15_gram41_left.bind (run row30343Orientation.signs 29 0xb694213064a8319775b4a8949184908454b15471b0418031403164a993b843b83197b38792a6a9b497b487b475b481b481a461a4ba74b174a174) = box30343_15_gram42_run0 :=
  box30343_15_gram42_run0_eq

private def box30343_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram42_run0 0 0 1 7 (-55432109695698) false).map Grid.toRows)
private def box30343_15_gram42_left : Option (Grid 12) := box30343_15_gram42_leftRows.map Grid.ofRows
private theorem box30343_15_gram42_left_eq : splitChild? row30343Orientation.signs box30343_15_gram42_run0 0 0 1 7 (-55432109695698) false = box30343_15_gram42_left := by decide +kernel

private def box30343_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram42_run0 0 0 1 7 (-55432109695698) true).map Grid.toRows)
private def box30343_15_gram42_right : Option (Grid 12) := box30343_15_gram42_rightRows.map Grid.ofRows
private theorem box30343_15_gram42_right_eq : splitChild? row30343Orientation.signs box30343_15_gram42_run0 0 0 1 7 (-55432109695698) true = box30343_15_gram42_right := by decide +kernel

private def box30343_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram42_left.bind (run row30343Orientation.signs 9 0x2197b043725150414031319795b475b45471))).map Grid.toRows)
private def box30343_15_gram43_run0 : Option (Grid 12) := box30343_15_gram43_run0Rows.map Grid.ofRows
private theorem box30343_15_gram43_run0_eq : (box30343_15_gram42_left.bind (run row30343Orientation.signs 9 0x2197b043725150414031319795b475b45471)) = box30343_15_gram43_run0 := by decide +kernel

private theorem box30343_15_gram43_run : box30343_15_gram42_left.bind (run row30343Orientation.signs 9 0x2197b043725150414031319795b475b45471) = box30343_15_gram43_run0 :=
  box30343_15_gram43_run0_eq

private def box30343_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram43_run0 0 0 4 7 (-62500411003955) false).map Grid.toRows)
private def box30343_15_gram43_left : Option (Grid 12) := box30343_15_gram43_leftRows.map Grid.ofRows
private theorem box30343_15_gram43_left_eq : splitChild? row30343Orientation.signs box30343_15_gram43_run0 0 0 4 7 (-62500411003955) false = box30343_15_gram43_left := by decide +kernel

private def box30343_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram43_run0 0 0 4 7 (-62500411003955) true).map Grid.toRows)
private def box30343_15_gram43_right : Option (Grid 12) := box30343_15_gram43_rightRows.map Grid.ofRows
private theorem box30343_15_gram43_right_eq : splitChild? row30343Orientation.signs box30343_15_gram43_run0 0 0 4 7 (-62500411003955) true = box30343_15_gram43_right := by decide +kernel

private def box30343_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram43_left.bind (run row30343Orientation.signs 24 0x9062605260b150419231903140312130321061a993b843b8b6a865a861a831972197b38792a6a9b497b487b4a5b4ba74))).map Grid.toRows)
private def box30343_15_gram44_run0 : Option (Grid 12) := box30343_15_gram44_run0Rows.map Grid.ofRows
private theorem box30343_15_gram44_run0_eq : (box30343_15_gram43_left.bind (run row30343Orientation.signs 24 0x9062605260b150419231903140312130321061a993b843b8b6a865a861a831972197b38792a6a9b497b487b4a5b4ba74)) = box30343_15_gram44_run0 := by decide +kernel

private theorem box30343_15_gram44_run : box30343_15_gram43_left.bind (run row30343Orientation.signs 24 0x9062605260b150419231903140312130321061a993b843b8b6a865a861a831972197b38792a6a9b497b487b4a5b4ba74) = box30343_15_gram44_run0 :=
  box30343_15_gram44_run0_eq

def box30343_15_gram44 : Tree 12 := .close 24 0x9062605260b150419231903140312130321061a993b843b8b6a865a861a831972197b38792a6a9b497b487b4a5b4ba74
private theorem box30343_15_gram44_checked : box30343_15_gram44.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram43_left = true :=
  Tree.checkToFrom_close_eq box30343_15_gram44_run (by decide +kernel)

private def box30343_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram43_right.bind (run row30343Orientation.signs 32 0x504350929062506254b160b19571b0519231b0319031403121305310321061a993b843b8b6a865a861a853b731b731972197b38792a6a9b497b487b4a5b475b481b4ba74b174a17491747251))).map Grid.toRows)
private def box30343_15_gram45_run0 : Option (Grid 12) := box30343_15_gram45_run0Rows.map Grid.ofRows
private theorem box30343_15_gram45_run0_eq : (box30343_15_gram43_right.bind (run row30343Orientation.signs 32 0x504350929062506254b160b19571b0519231b0319031403121305310321061a993b843b8b6a865a861a853b731b731972197b38792a6a9b497b487b4a5b475b481b4ba74b174a17491747251)) = box30343_15_gram45_run0 := by decide +kernel

private def box30343_15_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram45_run0.bind (run row30343Orientation.signs 6 0x504350929062506254b160b1))).map Grid.toRows)
private def box30343_15_gram45_run32 : Option (Grid 12) := box30343_15_gram45_run32Rows.map Grid.ofRows
private theorem box30343_15_gram45_run32_eq : (box30343_15_gram45_run0.bind (run row30343Orientation.signs 6 0x504350929062506254b160b1)) = box30343_15_gram45_run32 := by decide +kernel

private theorem box30343_15_gram45_run : box30343_15_gram43_right.bind (run row30343Orientation.signs 38 0x504350929062506254b160b19571b0519231b0319031403121305310321061a993b843b8b6a865a861a853b731b731972197b38792a6a9b497b487b4a5b475b481b4ba74b174a17491747251) = box30343_15_gram45_run32 :=
  run_from_eq row30343Orientation.signs 32 6 0x504350929062506254b160b19571b0519231b0319031403121305310321061a993b843b8b6a865a861a853b731b731972197b38792a6a9b497b487b4a5b475b481b4ba74b174a17491747251 box30343_15_gram45_run0_eq (box30343_15_gram45_run32_eq)

def box30343_15_gram45 : Tree 12 := .close 38 0x504350929062506254b160b19571b0519231b0319031403121305310321061a993b843b8b6a865a861a853b731b731972197b38792a6a9b497b487b4a5b475b481b4ba74b174a17491747251
private theorem box30343_15_gram45_checked : box30343_15_gram45.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram43_right = true :=
  Tree.checkToFrom_close_eq box30343_15_gram45_run (by decide +kernel)

def box30343_15_gram43 : Tree 12 := .split 9 0x2197b043725150414031319795b475b45471 4 7 (-62500411003955) box30343_15_gram44 box30343_15_gram45
private theorem box30343_15_gram43_checked : box30343_15_gram43.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram42_left = true :=
  Tree.checkToFrom_split_eq box30343_15_gram43_run box30343_15_gram43_left_eq box30343_15_gram43_right_eq box30343_15_gram44_checked box30343_15_gram45_checked

private def box30343_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram42_right.bind (run row30343Orientation.signs 32 0x93529532957192717251724072305310321053b73197429695b475b49184219370937083905275b154714251504192314031213032103197219795b475b481b4b174957154717251))).map Grid.toRows)
private def box30343_15_gram46_run0 : Option (Grid 12) := box30343_15_gram46_run0Rows.map Grid.ofRows
private theorem box30343_15_gram46_run0_eq : (box30343_15_gram42_right.bind (run row30343Orientation.signs 32 0x93529532957192717251724072305310321053b73197429695b475b49184219370937083905275b154714251504192314031213032103197219795b475b481b4b174957154717251)) = box30343_15_gram46_run0 := by decide +kernel

private def box30343_15_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram46_run0.bind (run row30343Orientation.signs 4 0x9352953295719271))).map Grid.toRows)
private def box30343_15_gram46_run32 : Option (Grid 12) := box30343_15_gram46_run32Rows.map Grid.ofRows
private theorem box30343_15_gram46_run32_eq : (box30343_15_gram46_run0.bind (run row30343Orientation.signs 4 0x9352953295719271)) = box30343_15_gram46_run32 := by decide +kernel

private theorem box30343_15_gram46_run : box30343_15_gram42_right.bind (run row30343Orientation.signs 36 0x93529532957192717251724072305310321053b73197429695b475b49184219370937083905275b154714251504192314031213032103197219795b475b481b4b174957154717251) = box30343_15_gram46_run32 :=
  run_from_eq row30343Orientation.signs 32 4 0x93529532957192717251724072305310321053b73197429695b475b49184219370937083905275b154714251504192314031213032103197219795b475b481b4b174957154717251 box30343_15_gram46_run0_eq (box30343_15_gram46_run32_eq)

def box30343_15_gram46 : Tree 12 := .close 36 0x93529532957192717251724072305310321053b73197429695b475b49184219370937083905275b154714251504192314031213032103197219795b475b481b4b174957154717251
private theorem box30343_15_gram46_checked : box30343_15_gram46.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram42_right = true :=
  Tree.checkToFrom_close_eq box30343_15_gram46_run (by decide +kernel)

def box30343_15_gram42 : Tree 12 := .split 29 0xb694213064a8319775b4a8949184908454b15471b0418031403164a993b843b83197b38792a6a9b497b487b475b481b481a461a4ba74b174a174 1 7 (-55432109695698) box30343_15_gram43 box30343_15_gram46
private theorem box30343_15_gram42_checked : box30343_15_gram42.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram41_left = true :=
  Tree.checkToFrom_split_eq box30343_15_gram42_run box30343_15_gram42_left_eq box30343_15_gram42_right_eq box30343_15_gram43_checked box30343_15_gram46_checked

private def box30343_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram41_right.bind (run row30343Orientation.signs 32 0x65a875b4b04370435471403132954385a5b495b485b475b454715310319793b875b4b3545043547153105397438595b485b475b4b054504354715310539795b475b4547175b4504354715310539795b475b450435471b05175b453b450439571547153b775b45471a04170414031319775b49084917480735471403193b843b8b39753973197b387a8b497b487b475b4ba74b174a174))).map Grid.toRows)
private def box30343_15_gram47_run0 : Option (Grid 12) := box30343_15_gram47_run0Rows.map Grid.ofRows
private theorem box30343_15_gram47_run0_eq : (box30343_15_gram41_right.bind (run row30343Orientation.signs 32 0x65a875b4b04370435471403132954385a5b495b485b475b454715310319793b875b4b3545043547153105397438595b485b475b4b054504354715310539795b475b4547175b4504354715310539795b475b450435471b05175b453b450439571547153b775b45471a04170414031319775b49084917480735471403193b843b8b39753973197b387a8b497b487b475b4ba74b174a174)) = box30343_15_gram47_run0 := by decide +kernel

private def box30343_15_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram47_run0.bind (run row30343Orientation.signs 32 0x65a875b4b04370435471403132954385a5b495b485b475b454715310319793b875b4b3545043547153105397438595b485b475b4b054504354715310539795b475b4547175b4504354715310539795b475b450435471))).map Grid.toRows)
private def box30343_15_gram47_run32 : Option (Grid 12) := box30343_15_gram47_run32Rows.map Grid.ofRows
private theorem box30343_15_gram47_run32_eq : (box30343_15_gram47_run0.bind (run row30343Orientation.signs 32 0x65a875b4b04370435471403132954385a5b495b485b475b454715310319793b875b4b3545043547153105397438595b485b475b4b054504354715310539795b475b4547175b4504354715310539795b475b450435471)) = box30343_15_gram47_run32 := by decide +kernel

private def box30343_15_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram47_run32.bind (run row30343Orientation.signs 11 0x65a875b4b04370435471403132954385a5b495b485b4))).map Grid.toRows)
private def box30343_15_gram47_run64 : Option (Grid 12) := box30343_15_gram47_run64Rows.map Grid.ofRows
private theorem box30343_15_gram47_run64_eq : (box30343_15_gram47_run32.bind (run row30343Orientation.signs 11 0x65a875b4b04370435471403132954385a5b495b485b4)) = box30343_15_gram47_run64 := by decide +kernel

private theorem box30343_15_gram47_run : box30343_15_gram41_right.bind (run row30343Orientation.signs 75 0x65a875b4b04370435471403132954385a5b495b485b475b454715310319793b875b4b3545043547153105397438595b485b475b4b054504354715310539795b475b4547175b4504354715310539795b475b450435471b05175b453b450439571547153b775b45471a04170414031319775b49084917480735471403193b843b8b39753973197b387a8b497b487b475b4ba74b174a174) = box30343_15_gram47_run64 :=
  run_from_eq row30343Orientation.signs 32 43 0x65a875b4b04370435471403132954385a5b495b485b475b454715310319793b875b4b3545043547153105397438595b485b475b4b054504354715310539795b475b4547175b4504354715310539795b475b450435471b05175b453b450439571547153b775b45471a04170414031319775b49084917480735471403193b843b8b39753973197b387a8b497b487b475b4ba74b174a174 box30343_15_gram47_run0_eq (run_from_eq row30343Orientation.signs 32 11 0x65a875b4b04370435471403132954385a5b495b485b475b454715310319793b875b4b3545043547153105397438595b485b475b4b054504354715310539795b475b4547175b4504354715310539795b475b450435471 box30343_15_gram47_run32_eq (box30343_15_gram47_run64_eq))

private def box30343_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram47_run64 0 0 1 7 (-55432109695698) false).map Grid.toRows)
private def box30343_15_gram47_left : Option (Grid 12) := box30343_15_gram47_leftRows.map Grid.ofRows
private theorem box30343_15_gram47_left_eq : splitChild? row30343Orientation.signs box30343_15_gram47_run64 0 0 1 7 (-55432109695698) false = box30343_15_gram47_left := by decide +kernel

private def box30343_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram47_run64 0 0 1 7 (-55432109695698) true).map Grid.toRows)
private def box30343_15_gram47_right : Option (Grid 12) := box30343_15_gram47_rightRows.map Grid.ofRows
private theorem box30343_15_gram47_right_eq : splitChild? row30343Orientation.signs box30343_15_gram47_run64 0 0 1 7 (-55432109695698) true = box30343_15_gram47_right := by decide +kernel

private def box30343_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram47_left.bind (run row30343Orientation.signs 25 0x90626052923121306520321065a860a821b5b2953295a085a5b495b485b4a0b4b0845084907380736052a0b1547140717051))).map Grid.toRows)
private def box30343_15_gram48_run0 : Option (Grid 12) := box30343_15_gram48_run0Rows.map Grid.ofRows
private theorem box30343_15_gram48_run0_eq : (box30343_15_gram47_left.bind (run row30343Orientation.signs 25 0x90626052923121306520321065a860a821b5b2953295a085a5b495b485b4a0b4b0845084907380736052a0b1547140717051)) = box30343_15_gram48_run0 := by decide +kernel

private theorem box30343_15_gram48_run : box30343_15_gram47_left.bind (run row30343Orientation.signs 25 0x90626052923121306520321065a860a821b5b2953295a085a5b495b485b4a0b4b0845084907380736052a0b1547140717051) = box30343_15_gram48_run0 :=
  box30343_15_gram48_run0_eq

def box30343_15_gram48 : Tree 12 := .close 25 0x90626052923121306520321065a860a821b5b2953295a085a5b495b485b4a0b4b0845084907380736052a0b1547140717051
private theorem box30343_15_gram48_checked : box30343_15_gram48.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram47_left = true :=
  Tree.checkToFrom_close_eq box30343_15_gram48_run (by decide +kernel)

private def box30343_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram47_right.bind (run row30343Orientation.signs 32 0x908480544093907380739062605292715071725170512130652065a860a8319721b5b29532954385a0854085a5b495b485b475b4a0b480b4b084b1749174b0547093807390526052a0b15471927150714071725170512130))).map Grid.toRows)
private def box30343_15_gram49_run0 : Option (Grid 12) := box30343_15_gram49_run0Rows.map Grid.ofRows
private theorem box30343_15_gram49_run0_eq : (box30343_15_gram47_right.bind (run row30343Orientation.signs 32 0x908480544093907380739062605292715071725170512130652065a860a8319721b5b29532954385a0854085a5b495b485b475b4a0b480b4b084b1749174b0547093807390526052a0b15471927150714071725170512130)) = box30343_15_gram49_run0 := by decide +kernel

private def box30343_15_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_gram49_run0.bind (run row30343Orientation.signs 12 0x908480544093907380739062605292715071725170512130))).map Grid.toRows)
private def box30343_15_gram49_run32 : Option (Grid 12) := box30343_15_gram49_run32Rows.map Grid.ofRows
private theorem box30343_15_gram49_run32_eq : (box30343_15_gram49_run0.bind (run row30343Orientation.signs 12 0x908480544093907380739062605292715071725170512130)) = box30343_15_gram49_run32 := by decide +kernel

private theorem box30343_15_gram49_run : box30343_15_gram47_right.bind (run row30343Orientation.signs 44 0x908480544093907380739062605292715071725170512130652065a860a8319721b5b29532954385a0854085a5b495b485b475b4a0b480b4b084b1749174b0547093807390526052a0b15471927150714071725170512130) = box30343_15_gram49_run32 :=
  run_from_eq row30343Orientation.signs 32 12 0x908480544093907380739062605292715071725170512130652065a860a8319721b5b29532954385a0854085a5b495b485b475b4a0b480b4b084b1749174b0547093807390526052a0b15471927150714071725170512130 box30343_15_gram49_run0_eq (box30343_15_gram49_run32_eq)

def box30343_15_gram49 : Tree 12 := .close 44 0x908480544093907380739062605292715071725170512130652065a860a8319721b5b29532954385a0854085a5b495b485b475b4a0b480b4b084b1749174b0547093807390526052a0b15471927150714071725170512130
private theorem box30343_15_gram49_checked : box30343_15_gram49.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram47_right = true :=
  Tree.checkToFrom_close_eq box30343_15_gram49_run (by decide +kernel)

def box30343_15_gram47 : Tree 12 := .split 75 0x65a875b4b04370435471403132954385a5b495b485b475b454715310319793b875b4b3545043547153105397438595b485b475b4b054504354715310539795b475b4547175b4504354715310539795b475b450435471b05175b453b450439571547153b775b45471a04170414031319775b49084917480735471403193b843b8b39753973197b387a8b497b487b475b4ba74b174a174 1 7 (-55432109695698) box30343_15_gram48 box30343_15_gram49
private theorem box30343_15_gram47_checked : box30343_15_gram47.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram41_right = true :=
  Tree.checkToFrom_split_eq box30343_15_gram47_run box30343_15_gram47_left_eq box30343_15_gram47_right_eq box30343_15_gram48_checked box30343_15_gram49_checked

def box30343_15_gram41 : Tree 12 := .split 2 0x54b1b174 4 7 (-51625731320504) box30343_15_gram42 box30343_15_gram47
private theorem box30343_15_gram41_checked : box30343_15_gram41.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram35_right = true :=
  Tree.checkToFrom_split_eq box30343_15_gram41_run box30343_15_gram41_left_eq box30343_15_gram41_right_eq box30343_15_gram42_checked box30343_15_gram47_checked

def box30343_15_gram35 : Tree 12 := .split 0 0x0 1 7 (-67225853731759) box30343_15_gram36 box30343_15_gram41
private theorem box30343_15_gram35_checked : box30343_15_gram35.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram29_right = true :=
  Tree.checkToFrom_split_eq box30343_15_gram35_run box30343_15_gram35_left_eq box30343_15_gram35_right_eq box30343_15_gram36_checked box30343_15_gram41_checked

def box30343_15_gram29 : Tree 12 := .split 0 0x0 4 7 (-73375090687405) box30343_15_gram30 box30343_15_gram35
theorem box30343_15_gram29_checked : box30343_15_gram29.checkToFrom row30343Orientation.signs (fun _ => false) box30343_15_gram28_left = true :=
  Tree.checkToFrom_split_eq box30343_15_gram29_run box30343_15_gram29_left_eq box30343_15_gram29_right_eq box30343_15_gram30_checked box30343_15_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
