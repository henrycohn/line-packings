module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.Bounds

/-! # Gram checks for row 27679 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_11_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram175_right.bind (run row27679Orientation.signs 5 0x98318193984391437341))).map Grid.toRows)
private def box27679_11_gram191_run0 : Option (Grid 12) := box27679_11_gram191_run0Rows.map Grid.ofRows
private theorem box27679_11_gram191_run0_eq : (box27679_11_gram175_right.bind (run row27679Orientation.signs 5 0x98318193984391437341)) = box27679_11_gram191_run0 := by decide +kernel

private theorem box27679_11_gram191_run : box27679_11_gram175_right.bind (run row27679Orientation.signs 5 0x98318193984391437341) = box27679_11_gram191_run0 :=
  box27679_11_gram191_run0_eq

private def box27679_11_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram191_run0 0 0 1 7 (-89054781483540) false).map Grid.toRows)
private def box27679_11_gram191_left : Option (Grid 12) := box27679_11_gram191_leftRows.map Grid.ofRows
private theorem box27679_11_gram191_left_eq : splitChild? row27679Orientation.signs box27679_11_gram191_run0 0 0 1 7 (-89054781483540) false = box27679_11_gram191_left := by decide +kernel

private def box27679_11_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram191_run0 0 0 1 7 (-89054781483540) true).map Grid.toRows)
private def box27679_11_gram191_right : Option (Grid 12) := box27679_11_gram191_rightRows.map Grid.ofRows
private theorem box27679_11_gram191_right_eq : splitChild? row27679Orientation.signs box27679_11_gram191_run0 0 0 1 7 (-89054781483540) true = box27679_11_gram191_right := by decide +kernel

private theorem box27679_11_gram192_run : box27679_11_gram191_left.bind (run row27679Orientation.signs 0 0x0) = box27679_11_gram191_left :=
  run_from_zero row27679Orientation.signs 0 box27679_11_gram191_left

private def box27679_11_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram191_left 0 0 3 4 (160864103431216) false).map Grid.toRows)
private def box27679_11_gram192_left : Option (Grid 12) := box27679_11_gram192_leftRows.map Grid.ofRows
private theorem box27679_11_gram192_left_eq : splitChild? row27679Orientation.signs box27679_11_gram191_left 0 0 3 4 (160864103431216) false = box27679_11_gram192_left := by decide +kernel

private def box27679_11_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram191_left 0 0 3 4 (160864103431216) true).map Grid.toRows)
private def box27679_11_gram192_right : Option (Grid 12) := box27679_11_gram192_rightRows.map Grid.ofRows
private theorem box27679_11_gram192_right_eq : splitChild? row27679Orientation.signs box27679_11_gram191_left 0 0 3 4 (160864103431216) true = box27679_11_gram192_right := by decide +kernel

private def box27679_11_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram192_left.bind (run row27679Orientation.signs 11 0xa8979741327081939843914390438043734170414031))).map Grid.toRows)
private def box27679_11_gram193_run0 : Option (Grid 12) := box27679_11_gram193_run0Rows.map Grid.ofRows
private theorem box27679_11_gram193_run0_eq : (box27679_11_gram192_left.bind (run row27679Orientation.signs 11 0xa8979741327081939843914390438043734170414031)) = box27679_11_gram193_run0 := by decide +kernel

private theorem box27679_11_gram193_run : box27679_11_gram192_left.bind (run row27679Orientation.signs 11 0xa8979741327081939843914390438043734170414031) = box27679_11_gram193_run0 :=
  box27679_11_gram193_run0_eq

private def box27679_11_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram193_run0 0 0 1 7 (-93594696560572) false).map Grid.toRows)
private def box27679_11_gram193_left : Option (Grid 12) := box27679_11_gram193_leftRows.map Grid.ofRows
private theorem box27679_11_gram193_left_eq : splitChild? row27679Orientation.signs box27679_11_gram193_run0 0 0 1 7 (-93594696560572) false = box27679_11_gram193_left := by decide +kernel

private def box27679_11_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram193_run0 0 0 1 7 (-93594696560572) true).map Grid.toRows)
private def box27679_11_gram193_right : Option (Grid 12) := box27679_11_gram193_rightRows.map Grid.ofRows
private theorem box27679_11_gram193_right_eq : splitChild? row27679Orientation.signs box27679_11_gram193_run0 0 0 1 7 (-93594696560572) true = box27679_11_gram193_right := by decide +kernel

private def box27679_11_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram193_left.bind (run row27679Orientation.signs 32 0xa9b1b190a140a910a0b9a4b8b1a7b7a5a965b584b08475a3a673a173a073a15276327532a87195718571a4715471a3715371a9b0b49085a76397a387a2875296a175a965b08475a35273a073a6537532a8719571a371a05153415041a821b790b490a38775965296a165b08475a3a6735273a173763295715471a371b490a89763976197a387a165b08475a3a6738273a17321737632a13298718471b49092703270a897a39763976197a387b0848173217380737632987184718271974173417041))).map Grid.toRows)
private def box27679_11_gram194_run0 : Option (Grid 12) := box27679_11_gram194_run0Rows.map Grid.ofRows
private theorem box27679_11_gram194_run0_eq : (box27679_11_gram193_left.bind (run row27679Orientation.signs 32 0xa9b1b190a140a910a0b9a4b8b1a7b7a5a965b584b08475a3a673a173a073a15276327532a87195718571a4715471a3715371a9b0b49085a76397a387a2875296a175a965b08475a35273a073a6537532a8719571a371a05153415041a821b790b490a38775965296a165b08475a3a6735273a173763295715471a371b490a89763976197a387a165b08475a3a6738273a17321737632a13298718471b49092703270a897a39763976197a387b0848173217380737632987184718271974173417041)) = box27679_11_gram194_run0 := by decide +kernel

private def box27679_11_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram194_run0.bind (run row27679Orientation.signs 32 0xa9b1b190a140a910a0b9a4b8b1a7b7a5a965b584b08475a3a673a173a073a15276327532a87195718571a4715471a3715371a9b0b49085a76397a387a2875296a175a965b08475a35273a073a6537532a8719571a371a05153415041a821b790b490a38775965296a165b08475a3a6735273a173763295715471a371b490a8976397))).map Grid.toRows)
private def box27679_11_gram194_run32 : Option (Grid 12) := box27679_11_gram194_run32Rows.map Grid.ofRows
private theorem box27679_11_gram194_run32_eq : (box27679_11_gram194_run0.bind (run row27679Orientation.signs 32 0xa9b1b190a140a910a0b9a4b8b1a7b7a5a965b584b08475a3a673a173a073a15276327532a87195718571a4715471a3715371a9b0b49085a76397a387a2875296a175a965b08475a35273a073a6537532a8719571a371a05153415041a821b790b490a38775965296a165b08475a3a6735273a173763295715471a371b490a8976397)) = box27679_11_gram194_run32 := by decide +kernel

private def box27679_11_gram194_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram194_run32.bind (run row27679Orientation.signs 32 0xa9b1b190a140a910a0b9a4b8b1a7b7a5a965b584b08475a3a673a173a073a15276327532a87195718571a4715471a3715371a9b0b49085a76397a387a2875296a175))).map Grid.toRows)
private def box27679_11_gram194_run64 : Option (Grid 12) := box27679_11_gram194_run64Rows.map Grid.ofRows
private theorem box27679_11_gram194_run64_eq : (box27679_11_gram194_run32.bind (run row27679Orientation.signs 32 0xa9b1b190a140a910a0b9a4b8b1a7b7a5a965b584b08475a3a673a173a073a15276327532a87195718571a4715471a3715371a9b0b49085a76397a387a2875296a175)) = box27679_11_gram194_run64 := by decide +kernel

private def box27679_11_gram194_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram194_run64.bind (run row27679Orientation.signs 1 0xa9b1))).map Grid.toRows)
private def box27679_11_gram194_run96 : Option (Grid 12) := box27679_11_gram194_run96Rows.map Grid.ofRows
private theorem box27679_11_gram194_run96_eq : (box27679_11_gram194_run64.bind (run row27679Orientation.signs 1 0xa9b1)) = box27679_11_gram194_run96 := by decide +kernel

private theorem box27679_11_gram194_run : box27679_11_gram193_left.bind (run row27679Orientation.signs 97 0xa9b1b190a140a910a0b9a4b8b1a7b7a5a965b584b08475a3a673a173a073a15276327532a87195718571a4715471a3715371a9b0b49085a76397a387a2875296a175a965b08475a35273a073a6537532a8719571a371a05153415041a821b790b490a38775965296a165b08475a3a6735273a173763295715471a371b490a89763976197a387a165b08475a3a6738273a17321737632a13298718471b49092703270a897a39763976197a387b0848173217380737632987184718271974173417041) = box27679_11_gram194_run96 :=
  run_from_eq row27679Orientation.signs 32 65 0xa9b1b190a140a910a0b9a4b8b1a7b7a5a965b584b08475a3a673a173a073a15276327532a87195718571a4715471a3715371a9b0b49085a76397a387a2875296a175a965b08475a35273a073a6537532a8719571a371a05153415041a821b790b490a38775965296a165b08475a3a6735273a173763295715471a371b490a89763976197a387a165b08475a3a6738273a17321737632a13298718471b49092703270a897a39763976197a387b0848173217380737632987184718271974173417041 box27679_11_gram194_run0_eq (run_from_eq row27679Orientation.signs 32 33 0xa9b1b190a140a910a0b9a4b8b1a7b7a5a965b584b08475a3a673a173a073a15276327532a87195718571a4715471a3715371a9b0b49085a76397a387a2875296a175a965b08475a35273a073a6537532a8719571a371a05153415041a821b790b490a38775965296a165b08475a3a6735273a173763295715471a371b490a8976397 box27679_11_gram194_run32_eq (run_from_eq row27679Orientation.signs 32 1 0xa9b1b190a140a910a0b9a4b8b1a7b7a5a965b584b08475a3a673a173a073a15276327532a87195718571a4715471a3715371a9b0b49085a76397a387a2875296a175 box27679_11_gram194_run64_eq (box27679_11_gram194_run96_eq)))

def box27679_11_gram194 : Tree 12 := .close 97 0xa9b1b190a140a910a0b9a4b8b1a7b7a5a965b584b08475a3a673a173a073a15276327532a87195718571a4715471a3715371a9b0b49085a76397a387a2875296a175a965b08475a35273a073a6537532a8719571a371a05153415041a821b790b490a38775965296a165b08475a3a6735273a173763295715471a371b490a89763976197a387a165b08475a3a6738273a17321737632a13298718471b49092703270a897a39763976197a387b0848173217380737632987184718271974173417041
private theorem box27679_11_gram194_checked : box27679_11_gram194.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram193_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram194_run (by decide +kernel)

private def box27679_11_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram193_right.bind (run row27679Orientation.signs 32 0xa8b4a871a4718471b49081a7a187a175b08475a37532a3715371a821b490a38775965296a165b08475a3a67352739571a371b490a8976197a165b08475a3a6738273a1737632a1329871847192703270a3976197a3878173217380737632974173417041))).map Grid.toRows)
private def box27679_11_gram195_run0 : Option (Grid 12) := box27679_11_gram195_run0Rows.map Grid.ofRows
private theorem box27679_11_gram195_run0_eq : (box27679_11_gram193_right.bind (run row27679Orientation.signs 32 0xa8b4a871a4718471b49081a7a187a175b08475a37532a3715371a821b490a38775965296a165b08475a3a67352739571a371b490a8976197a165b08475a3a6738273a1737632a1329871847192703270a3976197a3878173217380737632974173417041)) = box27679_11_gram195_run0 := by decide +kernel

private def box27679_11_gram195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram195_run0.bind (run row27679Orientation.signs 18 0xa8b4a871a4718471b49081a7a187a175b08475a37532a3715371a821b490a38775965296))).map Grid.toRows)
private def box27679_11_gram195_run32 : Option (Grid 12) := box27679_11_gram195_run32Rows.map Grid.ofRows
private theorem box27679_11_gram195_run32_eq : (box27679_11_gram195_run0.bind (run row27679Orientation.signs 18 0xa8b4a871a4718471b49081a7a187a175b08475a37532a3715371a821b490a38775965296)) = box27679_11_gram195_run32 := by decide +kernel

private theorem box27679_11_gram195_run : box27679_11_gram193_right.bind (run row27679Orientation.signs 50 0xa8b4a871a4718471b49081a7a187a175b08475a37532a3715371a821b490a38775965296a165b08475a3a67352739571a371b490a8976197a165b08475a3a6738273a1737632a1329871847192703270a3976197a3878173217380737632974173417041) = box27679_11_gram195_run32 :=
  run_from_eq row27679Orientation.signs 32 18 0xa8b4a871a4718471b49081a7a187a175b08475a37532a3715371a821b490a38775965296a165b08475a3a67352739571a371b490a8976197a165b08475a3a6738273a1737632a1329871847192703270a3976197a3878173217380737632974173417041 box27679_11_gram195_run0_eq (box27679_11_gram195_run32_eq)

def box27679_11_gram195 : Tree 12 := .close 50 0xa8b4a871a4718471b49081a7a187a175b08475a37532a3715371a821b490a38775965296a165b08475a3a67352739571a371b490a8976197a165b08475a3a6738273a1737632a1329871847192703270a3976197a3878173217380737632974173417041
private theorem box27679_11_gram195_checked : box27679_11_gram195.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram193_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram195_run (by decide +kernel)

def box27679_11_gram193 : Tree 12 := .split 11 0xa8979741327081939843914390438043734170414031 1 7 (-93594696560572) box27679_11_gram194 box27679_11_gram195
private theorem box27679_11_gram193_checked : box27679_11_gram193.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram192_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram193_run box27679_11_gram193_left_eq box27679_11_gram193_right_eq box27679_11_gram194_checked box27679_11_gram195_checked

private def box27679_11_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram192_right.bind (run row27679Orientation.signs 22 0xb084b490b084b490a1b8a8977632983132709740b184b084b193819384739843914390438043734170414031))).map Grid.toRows)
private def box27679_11_gram196_run0 : Option (Grid 12) := box27679_11_gram196_run0Rows.map Grid.ofRows
private theorem box27679_11_gram196_run0_eq : (box27679_11_gram192_right.bind (run row27679Orientation.signs 22 0xb084b490b084b490a1b8a8977632983132709740b184b084b193819384739843914390438043734170414031)) = box27679_11_gram196_run0 := by decide +kernel

private theorem box27679_11_gram196_run : box27679_11_gram192_right.bind (run row27679Orientation.signs 22 0xb084b490b084b490a1b8a8977632983132709740b184b084b193819384739843914390438043734170414031) = box27679_11_gram196_run0 :=
  box27679_11_gram196_run0_eq

private def box27679_11_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram196_run0 0 0 1 7 (-93594696560572) false).map Grid.toRows)
private def box27679_11_gram196_left : Option (Grid 12) := box27679_11_gram196_leftRows.map Grid.ofRows
private theorem box27679_11_gram196_left_eq : splitChild? row27679Orientation.signs box27679_11_gram196_run0 0 0 1 7 (-93594696560572) false = box27679_11_gram196_left := by decide +kernel

private def box27679_11_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram196_run0 0 0 1 7 (-93594696560572) true).map Grid.toRows)
private def box27679_11_gram196_right : Option (Grid 12) := box27679_11_gram196_rightRows.map Grid.ofRows
private theorem box27679_11_gram196_right_eq : splitChild? row27679Orientation.signs box27679_11_gram196_run0 0 0 1 7 (-93594696560572) true = box27679_11_gram196_right := by decide +kernel

private def box27679_11_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram196_left.bind (run row27679Orientation.signs 32 0x91baa1b9b1a9b1a7a175a96575a3a673763275329571a3715371a9b0b19075baa3b8b5a76397a0875296a175b584b0845273a07376327532b781a871957185715471a3715371b790b49075ba85a7b1a7a18775965296a165b084a873a6735273b5719571a371b790b490b19075ba639761977596a165b084a6737632b5719571a371b790b490b19075ba63976197a165b084a67375637632b571b790b490b19075ba63976197b084a1737563b5437632b7815471b790b49092703270a1b8a897a3976397a387b184b0848473974173417041b490))).map Grid.toRows)
private def box27679_11_gram197_run0 : Option (Grid 12) := box27679_11_gram197_run0Rows.map Grid.ofRows
private theorem box27679_11_gram197_run0_eq : (box27679_11_gram196_left.bind (run row27679Orientation.signs 32 0x91baa1b9b1a9b1a7a175a96575a3a673763275329571a3715371a9b0b19075baa3b8b5a76397a0875296a175b584b0845273a07376327532b781a871957185715471a3715371b790b49075ba85a7b1a7a18775965296a165b084a873a6735273b5719571a371b790b490b19075ba639761977596a165b084a6737632b5719571a371b790b490b19075ba63976197a165b084a67375637632b571b790b490b19075ba63976197b084a1737563b5437632b7815471b790b49092703270a1b8a897a3976397a387b184b0848473974173417041b490)) = box27679_11_gram197_run0 := by decide +kernel

private def box27679_11_gram197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram197_run0.bind (run row27679Orientation.signs 32 0x91baa1b9b1a9b1a7a175a96575a3a673763275329571a3715371a9b0b19075baa3b8b5a76397a0875296a175b584b0845273a07376327532b781a871957185715471a3715371b790b49075ba85a7b1a7a18775965296a165b084a873a6735273b5719571a371b790b490b19075ba639761977596a165b084a6737632b5719571a371b790b490b19075ba63976197a165b084a673))).map Grid.toRows)
private def box27679_11_gram197_run32 : Option (Grid 12) := box27679_11_gram197_run32Rows.map Grid.ofRows
private theorem box27679_11_gram197_run32_eq : (box27679_11_gram197_run0.bind (run row27679Orientation.signs 32 0x91baa1b9b1a9b1a7a175a96575a3a673763275329571a3715371a9b0b19075baa3b8b5a76397a0875296a175b584b0845273a07376327532b781a871957185715471a3715371b790b49075ba85a7b1a7a18775965296a165b084a873a6735273b5719571a371b790b490b19075ba639761977596a165b084a6737632b5719571a371b790b490b19075ba63976197a165b084a673)) = box27679_11_gram197_run32 := by decide +kernel

private def box27679_11_gram197_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram197_run32.bind (run row27679Orientation.signs 32 0x91baa1b9b1a9b1a7a175a96575a3a673763275329571a3715371a9b0b19075baa3b8b5a76397a0875296a175b584b0845273a07376327532b781a871957185715471a3715371b790b49075ba85a7b1a7a1877596))).map Grid.toRows)
private def box27679_11_gram197_run64 : Option (Grid 12) := box27679_11_gram197_run64Rows.map Grid.ofRows
private theorem box27679_11_gram197_run64_eq : (box27679_11_gram197_run32.bind (run row27679Orientation.signs 32 0x91baa1b9b1a9b1a7a175a96575a3a673763275329571a3715371a9b0b19075baa3b8b5a76397a0875296a175b584b0845273a07376327532b781a871957185715471a3715371b790b49075ba85a7b1a7a1877596)) = box27679_11_gram197_run64 := by decide +kernel

private def box27679_11_gram197_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram197_run64.bind (run row27679Orientation.signs 10 0x91baa1b9b1a9b1a7a175a96575a3a67376327532))).map Grid.toRows)
private def box27679_11_gram197_run96 : Option (Grid 12) := box27679_11_gram197_run96Rows.map Grid.ofRows
private theorem box27679_11_gram197_run96_eq : (box27679_11_gram197_run64.bind (run row27679Orientation.signs 10 0x91baa1b9b1a9b1a7a175a96575a3a67376327532)) = box27679_11_gram197_run96 := by decide +kernel

private theorem box27679_11_gram197_run : box27679_11_gram196_left.bind (run row27679Orientation.signs 106 0x91baa1b9b1a9b1a7a175a96575a3a673763275329571a3715371a9b0b19075baa3b8b5a76397a0875296a175b584b0845273a07376327532b781a871957185715471a3715371b790b49075ba85a7b1a7a18775965296a165b084a873a6735273b5719571a371b790b490b19075ba639761977596a165b084a6737632b5719571a371b790b490b19075ba63976197a165b084a67375637632b571b790b490b19075ba63976197b084a1737563b5437632b7815471b790b49092703270a1b8a897a3976397a387b184b0848473974173417041b490) = box27679_11_gram197_run96 :=
  run_from_eq row27679Orientation.signs 32 74 0x91baa1b9b1a9b1a7a175a96575a3a673763275329571a3715371a9b0b19075baa3b8b5a76397a0875296a175b584b0845273a07376327532b781a871957185715471a3715371b790b49075ba85a7b1a7a18775965296a165b084a873a6735273b5719571a371b790b490b19075ba639761977596a165b084a6737632b5719571a371b790b490b19075ba63976197a165b084a67375637632b571b790b490b19075ba63976197b084a1737563b5437632b7815471b790b49092703270a1b8a897a3976397a387b184b0848473974173417041b490 box27679_11_gram197_run0_eq (run_from_eq row27679Orientation.signs 32 42 0x91baa1b9b1a9b1a7a175a96575a3a673763275329571a3715371a9b0b19075baa3b8b5a76397a0875296a175b584b0845273a07376327532b781a871957185715471a3715371b790b49075ba85a7b1a7a18775965296a165b084a873a6735273b5719571a371b790b490b19075ba639761977596a165b084a6737632b5719571a371b790b490b19075ba63976197a165b084a673 box27679_11_gram197_run32_eq (run_from_eq row27679Orientation.signs 32 10 0x91baa1b9b1a9b1a7a175a96575a3a673763275329571a3715371a9b0b19075baa3b8b5a76397a0875296a175b584b0845273a07376327532b781a871957185715471a3715371b790b49075ba85a7b1a7a1877596 box27679_11_gram197_run64_eq (box27679_11_gram197_run96_eq)))

def box27679_11_gram197 : Tree 12 := .close 106 0x91baa1b9b1a9b1a7a175a96575a3a673763275329571a3715371a9b0b19075baa3b8b5a76397a0875296a175b584b0845273a07376327532b781a871957185715471a3715371b790b49075ba85a7b1a7a18775965296a165b084a873a6735273b5719571a371b790b490b19075ba639761977596a165b084a6737632b5719571a371b790b490b19075ba63976197a165b084a67375637632b571b790b490b19075ba63976197b084a1737563b5437632b7815471b790b49092703270a1b8a897a3976397a387b184b0848473974173417041b490
private theorem box27679_11_gram197_checked : box27679_11_gram197.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram196_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram197_run (by decide +kernel)

private def box27679_11_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram196_right.bind (run row27679Orientation.signs 32 0xa8b4a871a471b49084a781a7a165b084a673a4b8a3b8a187a871a471a371a821a165a673a371b4906197a187a165a6738273a173217376323270a897a3976197a3878471974173417041))).map Grid.toRows)
private def box27679_11_gram198_run0 : Option (Grid 12) := box27679_11_gram198_run0Rows.map Grid.ofRows
private theorem box27679_11_gram198_run0_eq : (box27679_11_gram196_right.bind (run row27679Orientation.signs 32 0xa8b4a871a471b49084a781a7a165b084a673a4b8a3b8a187a871a471a371a821a165a673a371b4906197a187a165a6738273a173217376323270a897a3976197a3878471974173417041)) = box27679_11_gram198_run0 := by decide +kernel

private def box27679_11_gram198_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram198_run0.bind (run row27679Orientation.signs 5 0xa8b4a871a471b49084a7))).map Grid.toRows)
private def box27679_11_gram198_run32 : Option (Grid 12) := box27679_11_gram198_run32Rows.map Grid.ofRows
private theorem box27679_11_gram198_run32_eq : (box27679_11_gram198_run0.bind (run row27679Orientation.signs 5 0xa8b4a871a471b49084a7)) = box27679_11_gram198_run32 := by decide +kernel

private theorem box27679_11_gram198_run : box27679_11_gram196_right.bind (run row27679Orientation.signs 37 0xa8b4a871a471b49084a781a7a165b084a673a4b8a3b8a187a871a471a371a821a165a673a371b4906197a187a165a6738273a173217376323270a897a3976197a3878471974173417041) = box27679_11_gram198_run32 :=
  run_from_eq row27679Orientation.signs 32 5 0xa8b4a871a471b49084a781a7a165b084a673a4b8a3b8a187a871a471a371a821a165a673a371b4906197a187a165a6738273a173217376323270a897a3976197a3878471974173417041 box27679_11_gram198_run0_eq (box27679_11_gram198_run32_eq)

def box27679_11_gram198 : Tree 12 := .close 37 0xa8b4a871a471b49084a781a7a165b084a673a4b8a3b8a187a871a471a371a821a165a673a371b4906197a187a165a6738273a173217376323270a897a3976197a3878471974173417041
private theorem box27679_11_gram198_checked : box27679_11_gram198.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram196_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram198_run (by decide +kernel)

def box27679_11_gram196 : Tree 12 := .split 22 0xb084b490b084b490a1b8a8977632983132709740b184b084b193819384739843914390438043734170414031 1 7 (-93594696560572) box27679_11_gram197 box27679_11_gram198
private theorem box27679_11_gram196_checked : box27679_11_gram196.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram192_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram196_run box27679_11_gram196_left_eq box27679_11_gram196_right_eq box27679_11_gram197_checked box27679_11_gram198_checked

def box27679_11_gram192 : Tree 12 := .split 0 0x0 3 4 (160864103431216) box27679_11_gram193 box27679_11_gram196
private theorem box27679_11_gram192_checked : box27679_11_gram192.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram191_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram192_run box27679_11_gram192_left_eq box27679_11_gram192_right_eq box27679_11_gram193_checked box27679_11_gram196_checked

private def box27679_11_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram191_right.bind (run row27679Orientation.signs 3 0xa89797417031))).map Grid.toRows)
private def box27679_11_gram199_run0 : Option (Grid 12) := box27679_11_gram199_run0Rows.map Grid.ofRows
private theorem box27679_11_gram199_run0_eq : (box27679_11_gram191_right.bind (run row27679Orientation.signs 3 0xa89797417031)) = box27679_11_gram199_run0 := by decide +kernel

private theorem box27679_11_gram199_run : box27679_11_gram191_right.bind (run row27679Orientation.signs 3 0xa89797417031) = box27679_11_gram199_run0 :=
  box27679_11_gram199_run0_eq

private def box27679_11_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram199_run0 0 0 3 4 (160864103431216) false).map Grid.toRows)
private def box27679_11_gram199_left : Option (Grid 12) := box27679_11_gram199_leftRows.map Grid.ofRows
private theorem box27679_11_gram199_left_eq : splitChild? row27679Orientation.signs box27679_11_gram199_run0 0 0 3 4 (160864103431216) false = box27679_11_gram199_left := by decide +kernel

private def box27679_11_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram199_run0 0 0 3 4 (160864103431216) true).map Grid.toRows)
private def box27679_11_gram199_right : Option (Grid 12) := box27679_11_gram199_rightRows.map Grid.ofRows
private theorem box27679_11_gram199_right_eq : splitChild? row27679Orientation.signs box27679_11_gram199_run0 0 0 3 4 (160864103431216) true = box27679_11_gram199_right := by decide +kernel

private def box27679_11_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram199_left.bind (run row27679Orientation.signs 27 0xa165a673a387a187a173a1b8a897a3976197b1847632847197419831b4903270a387b1938193b0839843914390438043734170414031))).map Grid.toRows)
private def box27679_11_gram200_run0 : Option (Grid 12) := box27679_11_gram200_run0Rows.map Grid.ofRows
private theorem box27679_11_gram200_run0_eq : (box27679_11_gram199_left.bind (run row27679Orientation.signs 27 0xa165a673a387a187a173a1b8a897a3976197b1847632847197419831b4903270a387b1938193b0839843914390438043734170414031)) = box27679_11_gram200_run0 := by decide +kernel

private theorem box27679_11_gram200_run : box27679_11_gram199_left.bind (run row27679Orientation.signs 27 0xa165a673a387a187a173a1b8a897a3976197b1847632847197419831b4903270a387b1938193b0839843914390438043734170414031) = box27679_11_gram200_run0 :=
  box27679_11_gram200_run0_eq

private def box27679_11_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram200_run0 0 0 1 7 (-84514866406509) false).map Grid.toRows)
private def box27679_11_gram200_left : Option (Grid 12) := box27679_11_gram200_leftRows.map Grid.ofRows
private theorem box27679_11_gram200_left_eq : splitChild? row27679Orientation.signs box27679_11_gram200_run0 0 0 1 7 (-84514866406509) false = box27679_11_gram200_left := by decide +kernel

private def box27679_11_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram200_run0 0 0 1 7 (-84514866406509) true).map Grid.toRows)
private def box27679_11_gram200_right : Option (Grid 12) := box27679_11_gram200_rightRows.map Grid.ofRows
private theorem box27679_11_gram200_right_eq : splitChild? row27679Orientation.signs box27679_11_gram200_run0 0 0 1 7 (-84514866406509) true = box27679_11_gram200_right := by decide +kernel

private def box27679_11_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram200_left.bind (run row27679Orientation.signs 32 0xb1a9a9b8b1a6b196b6a561a59875a675a175a9659765a8b4b58475a3a673a6537532a87195718571a47184715471a3715371b49085a781a7a387a18775965296a165b08475a3a67352739571a371a821b4906197a387a165b08475a3a673a2738273a17321737632a371b49092703270a8976197a387a165b084a67384738173807376329871a371974173417041))).map Grid.toRows)
private def box27679_11_gram201_run0 : Option (Grid 12) := box27679_11_gram201_run0Rows.map Grid.ofRows
private theorem box27679_11_gram201_run0_eq : (box27679_11_gram200_left.bind (run row27679Orientation.signs 32 0xb1a9a9b8b1a6b196b6a561a59875a675a175a9659765a8b4b58475a3a673a6537532a87195718571a47184715471a3715371b49085a781a7a387a18775965296a165b08475a3a67352739571a371a821b4906197a387a165b08475a3a673a2738273a17321737632a371b49092703270a8976197a387a165b084a67384738173807376329871a371974173417041)) = box27679_11_gram201_run0 := by decide +kernel

private def box27679_11_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram201_run0.bind (run row27679Orientation.signs 32 0xb1a9a9b8b1a6b196b6a561a59875a675a175a9659765a8b4b58475a3a673a6537532a87195718571a47184715471a3715371b49085a781a7a387a18775965296a165b08475a3a67352739571a371))).map Grid.toRows)
private def box27679_11_gram201_run32 : Option (Grid 12) := box27679_11_gram201_run32Rows.map Grid.ofRows
private theorem box27679_11_gram201_run32_eq : (box27679_11_gram201_run0.bind (run row27679Orientation.signs 32 0xb1a9a9b8b1a6b196b6a561a59875a675a175a9659765a8b4b58475a3a673a6537532a87195718571a47184715471a3715371b49085a781a7a387a18775965296a165b08475a3a67352739571a371)) = box27679_11_gram201_run32 := by decide +kernel

private def box27679_11_gram201_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram201_run32.bind (run row27679Orientation.signs 7 0xb1a9a9b8b1a6b196b6a561a59875))).map Grid.toRows)
private def box27679_11_gram201_run64 : Option (Grid 12) := box27679_11_gram201_run64Rows.map Grid.ofRows
private theorem box27679_11_gram201_run64_eq : (box27679_11_gram201_run32.bind (run row27679Orientation.signs 7 0xb1a9a9b8b1a6b196b6a561a59875)) = box27679_11_gram201_run64 := by decide +kernel

private theorem box27679_11_gram201_run : box27679_11_gram200_left.bind (run row27679Orientation.signs 71 0xb1a9a9b8b1a6b196b6a561a59875a675a175a9659765a8b4b58475a3a673a6537532a87195718571a47184715471a3715371b49085a781a7a387a18775965296a165b08475a3a67352739571a371a821b4906197a387a165b08475a3a673a2738273a17321737632a371b49092703270a8976197a387a165b084a67384738173807376329871a371974173417041) = box27679_11_gram201_run64 :=
  run_from_eq row27679Orientation.signs 32 39 0xb1a9a9b8b1a6b196b6a561a59875a675a175a9659765a8b4b58475a3a673a6537532a87195718571a47184715471a3715371b49085a781a7a387a18775965296a165b08475a3a67352739571a371a821b4906197a387a165b08475a3a673a2738273a17321737632a371b49092703270a8976197a387a165b084a67384738173807376329871a371974173417041 box27679_11_gram201_run0_eq (run_from_eq row27679Orientation.signs 32 7 0xb1a9a9b8b1a6b196b6a561a59875a675a175a9659765a8b4b58475a3a673a6537532a87195718571a47184715471a3715371b49085a781a7a387a18775965296a165b08475a3a67352739571a371 box27679_11_gram201_run32_eq (box27679_11_gram201_run64_eq))

def box27679_11_gram201 : Tree 12 := .close 71 0xb1a9a9b8b1a6b196b6a561a59875a675a175a9659765a8b4b58475a3a673a6537532a87195718571a47184715471a3715371b49085a781a7a387a18775965296a165b08475a3a67352739571a371a821b4906197a387a165b08475a3a673a2738273a17321737632a371b49092703270a8976197a387a165b084a67384738173807376329871a371974173417041
private theorem box27679_11_gram201_checked : box27679_11_gram201.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram200_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram201_run (by decide +kernel)

private def box27679_11_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram200_right.bind (run row27679Orientation.signs 22 0x1063637260727691976161a5a673a173a371a387a165a67376323270a897a3976197a3877632974173417041))).map Grid.toRows)
private def box27679_11_gram202_run0 : Option (Grid 12) := box27679_11_gram202_run0Rows.map Grid.ofRows
private theorem box27679_11_gram202_run0_eq : (box27679_11_gram200_right.bind (run row27679Orientation.signs 22 0x1063637260727691976161a5a673a173a371a387a165a67376323270a897a3976197a3877632974173417041)) = box27679_11_gram202_run0 := by decide +kernel

private theorem box27679_11_gram202_run : box27679_11_gram200_right.bind (run row27679Orientation.signs 22 0x1063637260727691976161a5a673a173a371a387a165a67376323270a897a3976197a3877632974173417041) = box27679_11_gram202_run0 :=
  box27679_11_gram202_run0_eq

def box27679_11_gram202 : Tree 12 := .close 22 0x1063637260727691976161a5a673a173a371a387a165a67376323270a897a3976197a3877632974173417041
private theorem box27679_11_gram202_checked : box27679_11_gram202.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram200_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram202_run (by decide +kernel)

def box27679_11_gram200 : Tree 12 := .split 27 0xa165a673a387a187a173a1b8a897a3976197b1847632847197419831b4903270a387b1938193b0839843914390438043734170414031 1 7 (-84514866406509) box27679_11_gram201 box27679_11_gram202
private theorem box27679_11_gram200_checked : box27679_11_gram200.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram199_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram200_run box27679_11_gram200_left_eq box27679_11_gram200_right_eq box27679_11_gram201_checked box27679_11_gram202_checked

private def box27679_11_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram199_right.bind (run row27679Orientation.signs 15 0xa1b8a897a397974198313270b184b1938193984391439043734170414031))).map Grid.toRows)
private def box27679_11_gram203_run0 : Option (Grid 12) := box27679_11_gram203_run0Rows.map Grid.ofRows
private theorem box27679_11_gram203_run0_eq : (box27679_11_gram199_right.bind (run row27679Orientation.signs 15 0xa1b8a897a397974198313270b184b1938193984391439043734170414031)) = box27679_11_gram203_run0 := by decide +kernel

private theorem box27679_11_gram203_run : box27679_11_gram199_right.bind (run row27679Orientation.signs 15 0xa1b8a897a397974198313270b184b1938193984391439043734170414031) = box27679_11_gram203_run0 :=
  box27679_11_gram203_run0_eq

private def box27679_11_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram203_run0 0 0 1 7 (-84514866406509) false).map Grid.toRows)
private def box27679_11_gram203_left : Option (Grid 12) := box27679_11_gram203_leftRows.map Grid.ofRows
private theorem box27679_11_gram203_left_eq : splitChild? row27679Orientation.signs box27679_11_gram203_run0 0 0 1 7 (-84514866406509) false = box27679_11_gram203_left := by decide +kernel

private def box27679_11_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram203_run0 0 0 1 7 (-84514866406509) true).map Grid.toRows)
private def box27679_11_gram203_right : Option (Grid 12) := box27679_11_gram203_rightRows.map Grid.ofRows
private theorem box27679_11_gram203_right_eq : splitChild? row27679Orientation.signs box27679_11_gram203_run0 0 0 1 7 (-84514866406509) true = box27679_11_gram203_right := by decide +kernel

private def box27679_11_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram203_left.bind (run row27679Orientation.signs 25 0x70627691609161a5a673a371a3b8a187a165a673a871a371a187a165a67376323270a89761976097a3877632974173417041))).map Grid.toRows)
private def box27679_11_gram204_run0 : Option (Grid 12) := box27679_11_gram204_run0Rows.map Grid.ofRows
private theorem box27679_11_gram204_run0_eq : (box27679_11_gram203_left.bind (run row27679Orientation.signs 25 0x70627691609161a5a673a371a3b8a187a165a673a871a371a187a165a67376323270a89761976097a3877632974173417041)) = box27679_11_gram204_run0 := by decide +kernel

private theorem box27679_11_gram204_run : box27679_11_gram203_left.bind (run row27679Orientation.signs 25 0x70627691609161a5a673a371a3b8a187a165a673a871a371a187a165a67376323270a89761976097a3877632974173417041) = box27679_11_gram204_run0 :=
  box27679_11_gram204_run0_eq

def box27679_11_gram204 : Tree 12 := .close 25 0x70627691609161a5a673a371a3b8a187a165a673a871a371a187a165a67376323270a89761976097a3877632974173417041
private theorem box27679_11_gram204_checked : box27679_11_gram204.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram203_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram204_run (by decide +kernel)

private def box27679_11_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram203_right.bind (run row27679Orientation.signs 26 0x90766072706276916091976161a5a673a371a341a187a165a67360737632a4713270a897a3976197a387a1877632974173417041))).map Grid.toRows)
private def box27679_11_gram205_run0 : Option (Grid 12) := box27679_11_gram205_run0Rows.map Grid.ofRows
private theorem box27679_11_gram205_run0_eq : (box27679_11_gram203_right.bind (run row27679Orientation.signs 26 0x90766072706276916091976161a5a673a371a341a187a165a67360737632a4713270a897a3976197a387a1877632974173417041)) = box27679_11_gram205_run0 := by decide +kernel

private theorem box27679_11_gram205_run : box27679_11_gram203_right.bind (run row27679Orientation.signs 26 0x90766072706276916091976161a5a673a371a341a187a165a67360737632a4713270a897a3976197a387a1877632974173417041) = box27679_11_gram205_run0 :=
  box27679_11_gram205_run0_eq

def box27679_11_gram205 : Tree 12 := .close 26 0x90766072706276916091976161a5a673a371a341a187a165a67360737632a4713270a897a3976197a387a1877632974173417041
private theorem box27679_11_gram205_checked : box27679_11_gram205.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram203_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram205_run (by decide +kernel)

def box27679_11_gram203 : Tree 12 := .split 15 0xa1b8a897a397974198313270b184b1938193984391439043734170414031 1 7 (-84514866406509) box27679_11_gram204 box27679_11_gram205
private theorem box27679_11_gram203_checked : box27679_11_gram203.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram199_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram203_run box27679_11_gram203_left_eq box27679_11_gram203_right_eq box27679_11_gram204_checked box27679_11_gram205_checked

def box27679_11_gram199 : Tree 12 := .split 3 0xa89797417031 3 4 (160864103431216) box27679_11_gram200 box27679_11_gram203
private theorem box27679_11_gram199_checked : box27679_11_gram199.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram191_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram199_run box27679_11_gram199_left_eq box27679_11_gram199_right_eq box27679_11_gram200_checked box27679_11_gram203_checked

def box27679_11_gram191 : Tree 12 := .split 5 0x98318193984391437341 1 7 (-89054781483540) box27679_11_gram192 box27679_11_gram199
theorem box27679_11_gram191_checked : box27679_11_gram191.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram175_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram191_run box27679_11_gram191_left_eq box27679_11_gram191_right_eq box27679_11_gram192_checked box27679_11_gram199_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
