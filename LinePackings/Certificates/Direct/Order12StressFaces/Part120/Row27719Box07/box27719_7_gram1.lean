module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box07.Bounds

/-! # Gram checks for row 27719 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27719_7_gram1_run : box27719_7_gram0_left.bind (run row27719Orientation.signs 0 0x0) = box27719_7_gram0_left :=
  run_from_zero row27719Orientation.signs 0 box27719_7_gram0_left

private def box27719_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram0_left 0 0 1 6 (116139792878994) false).map Grid.toRows)
private def box27719_7_gram1_left : Option (Grid 12) := box27719_7_gram1_leftRows.map Grid.ofRows
private theorem box27719_7_gram1_left_eq : splitChild? row27719Orientation.signs box27719_7_gram0_left 0 0 1 6 (116139792878994) false = box27719_7_gram1_left := by decide +kernel

private def box27719_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram0_left 0 0 1 6 (116139792878994) true).map Grid.toRows)
private def box27719_7_gram1_right : Option (Grid 12) := box27719_7_gram1_rightRows.map Grid.ofRows
private theorem box27719_7_gram1_right_eq : splitChild? row27719Orientation.signs box27719_7_gram0_left 0 0 1 6 (116139792878994) true = box27719_7_gram1_right := by decide +kernel

private def box27719_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram1_left.bind (run row27719Orientation.signs 5 0xa9836083a38680616310))).map Grid.toRows)
private def box27719_7_gram2_run0 : Option (Grid 12) := box27719_7_gram2_run0Rows.map Grid.ofRows
private theorem box27719_7_gram2_run0_eq : (box27719_7_gram1_left.bind (run row27719Orientation.signs 5 0xa9836083a38680616310)) = box27719_7_gram2_run0 := by decide +kernel

private theorem box27719_7_gram2_run : box27719_7_gram1_left.bind (run row27719Orientation.signs 5 0xa9836083a38680616310) = box27719_7_gram2_run0 :=
  box27719_7_gram2_run0_eq

private def box27719_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram2_run0 0 0 1 6 (70838004121503) false).map Grid.toRows)
private def box27719_7_gram2_left : Option (Grid 12) := box27719_7_gram2_leftRows.map Grid.ofRows
private theorem box27719_7_gram2_left_eq : splitChild? row27719Orientation.signs box27719_7_gram2_run0 0 0 1 6 (70838004121503) false = box27719_7_gram2_left := by decide +kernel

private def box27719_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram2_run0 0 0 1 6 (70838004121503) true).map Grid.toRows)
private def box27719_7_gram2_right : Option (Grid 12) := box27719_7_gram2_rightRows.map Grid.ofRows
private theorem box27719_7_gram2_right_eq : splitChild? row27719Orientation.signs box27719_7_gram2_run0 0 0 1 6 (70838004121503) true = box27719_7_gram2_right := by decide +kernel

private def box27719_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram2_left.bind (run row27719Orientation.signs 11 0x613063b9b3a8b3a5ba6596a36083a653ba6180616310))).map Grid.toRows)
private def box27719_7_gram3_run0 : Option (Grid 12) := box27719_7_gram3_run0Rows.map Grid.ofRows
private theorem box27719_7_gram3_run0_eq : (box27719_7_gram2_left.bind (run row27719Orientation.signs 11 0x613063b9b3a8b3a5ba6596a36083a653ba6180616310)) = box27719_7_gram3_run0 := by decide +kernel

private theorem box27719_7_gram3_run : box27719_7_gram2_left.bind (run row27719Orientation.signs 11 0x613063b9b3a8b3a5ba6596a36083a653ba6180616310) = box27719_7_gram3_run0 :=
  box27719_7_gram3_run0_eq

def box27719_7_gram3 : Tree 12 := .close 11 0x613063b9b3a8b3a5ba6596a36083a653ba6180616310
private theorem box27719_7_gram3_checked : box27719_7_gram3.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box27719_7_gram3_run (by decide +kernel)

private def box27719_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram2_right.bind (run row27719Orientation.signs 28 0x8630631063b9b3a8ba65b3656083a6539653631063b9b3a8b3a5ba656083a65386b1ba6196506310a386b165a1656083a653806150616310))).map Grid.toRows)
private def box27719_7_gram4_run0 : Option (Grid 12) := box27719_7_gram4_run0Rows.map Grid.ofRows
private theorem box27719_7_gram4_run0_eq : (box27719_7_gram2_right.bind (run row27719Orientation.signs 28 0x8630631063b9b3a8ba65b3656083a6539653631063b9b3a8b3a5ba656083a65386b1ba6196506310a386b165a1656083a653806150616310)) = box27719_7_gram4_run0 := by decide +kernel

private theorem box27719_7_gram4_run : box27719_7_gram2_right.bind (run row27719Orientation.signs 28 0x8630631063b9b3a8ba65b3656083a6539653631063b9b3a8b3a5ba656083a65386b1ba6196506310a386b165a1656083a653806150616310) = box27719_7_gram4_run0 :=
  box27719_7_gram4_run0_eq

def box27719_7_gram4 : Tree 12 := .close 28 0x8630631063b9b3a8ba65b3656083a6539653631063b9b3a8b3a5ba656083a65386b1ba6196506310a386b165a1656083a653806150616310
private theorem box27719_7_gram4_checked : box27719_7_gram4.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box27719_7_gram4_run (by decide +kernel)

def box27719_7_gram2 : Tree 12 := .split 5 0xa9836083a38680616310 1 6 (70838004121503) box27719_7_gram3 box27719_7_gram4
private theorem box27719_7_gram2_checked : box27719_7_gram2.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box27719_7_gram2_run box27719_7_gram2_left_eq box27719_7_gram2_right_eq box27719_7_gram3_checked box27719_7_gram4_checked

private def box27719_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram1_right.bind (run row27719Orientation.signs 32 0xb165b0658064608384b140b16381b261506121602130632061206410321021303210b0656083645154902160213063206120321084b9b265b1656083526354b163815261806150616021b49021602130632061203210b165b06582a350616021213061203210a3862130632032102160))).map Grid.toRows)
private def box27719_7_gram5_run0 : Option (Grid 12) := box27719_7_gram5_run0Rows.map Grid.ofRows
private theorem box27719_7_gram5_run0_eq : (box27719_7_gram1_right.bind (run row27719Orientation.signs 32 0xb165b0658064608384b140b16381b261506121602130632061206410321021303210b0656083645154902160213063206120321084b9b265b1656083526354b163815261806150616021b49021602130632061203210b165b06582a350616021213061203210a3862130632032102160)) = box27719_7_gram5_run0 := by decide +kernel

private def box27719_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram5_run0.bind (run row27719Orientation.signs 24 0xb165b0658064608384b140b16381b261506121602130632061206410321021303210b065608364515490216021306320))).map Grid.toRows)
private def box27719_7_gram5_run32 : Option (Grid 12) := box27719_7_gram5_run32Rows.map Grid.ofRows
private theorem box27719_7_gram5_run32_eq : (box27719_7_gram5_run0.bind (run row27719Orientation.signs 24 0xb165b0658064608384b140b16381b261506121602130632061206410321021303210b065608364515490216021306320)) = box27719_7_gram5_run32 := by decide +kernel

private theorem box27719_7_gram5_run : box27719_7_gram1_right.bind (run row27719Orientation.signs 56 0xb165b0658064608384b140b16381b261506121602130632061206410321021303210b0656083645154902160213063206120321084b9b265b1656083526354b163815261806150616021b49021602130632061203210b165b06582a350616021213061203210a3862130632032102160) = box27719_7_gram5_run32 :=
  run_from_eq row27719Orientation.signs 32 24 0xb165b0658064608384b140b16381b261506121602130632061206410321021303210b0656083645154902160213063206120321084b9b265b1656083526354b163815261806150616021b49021602130632061203210b165b06582a350616021213061203210a3862130632032102160 box27719_7_gram5_run0_eq (box27719_7_gram5_run32_eq)

private def box27719_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram5_run32 0 0 0 6 (81271701997073) false).map Grid.toRows)
private def box27719_7_gram5_left : Option (Grid 12) := box27719_7_gram5_leftRows.map Grid.ofRows
private theorem box27719_7_gram5_left_eq : splitChild? row27719Orientation.signs box27719_7_gram5_run32 0 0 0 6 (81271701997073) false = box27719_7_gram5_left := by decide +kernel

private def box27719_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram5_run32 0 0 0 6 (81271701997073) true).map Grid.toRows)
private def box27719_7_gram5_right : Option (Grid 12) := box27719_7_gram5_rightRows.map Grid.ofRows
private theorem box27719_7_gram5_right_eq : splitChild? row27719Orientation.signs box27719_7_gram5_run32 0 0 0 6 (81271701997073) true = box27719_7_gram5_right := by decide +kernel

private def box27719_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram5_left.bind (run row27719Orientation.signs 10 0xb18282b1b2618261823181602160213061203210))).map Grid.toRows)
private def box27719_7_gram6_run0 : Option (Grid 12) := box27719_7_gram6_run0Rows.map Grid.ofRows
private theorem box27719_7_gram6_run0_eq : (box27719_7_gram5_left.bind (run row27719Orientation.signs 10 0xb18282b1b2618261823181602160213061203210)) = box27719_7_gram6_run0 := by decide +kernel

private theorem box27719_7_gram6_run : box27719_7_gram5_left.bind (run row27719Orientation.signs 10 0xb18282b1b2618261823181602160213061203210) = box27719_7_gram6_run0 :=
  box27719_7_gram6_run0_eq

def box27719_7_gram6 : Tree 12 := .close 10 0xb18282b1b2618261823181602160213061203210
private theorem box27719_7_gram6_checked : box27719_7_gram6.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box27719_7_gram6_run (by decide +kernel)

private def box27719_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram5_right.bind (run row27719Orientation.signs 32 0x4031432121304310321042a7a486a263a47264b140b142314031b490846021306420632061204310321043b942a7a486a386b165b065b083a263a65384b164b140b15061b321b4908460435021306320612064103210a386b165b065b08364b154b140b1b2615061b321b49021602130612063103210))).map Grid.toRows)
private def box27719_7_gram7_run0 : Option (Grid 12) := box27719_7_gram7_run0Rows.map Grid.ofRows
private theorem box27719_7_gram7_run0_eq : (box27719_7_gram5_right.bind (run row27719Orientation.signs 32 0x4031432121304310321042a7a486a263a47264b140b142314031b490846021306420632061204310321043b942a7a486a386b165b065b083a263a65384b164b140b15061b321b4908460435021306320612064103210a386b165b065b08364b154b140b1b2615061b321b49021602130612063103210)) = box27719_7_gram7_run0 := by decide +kernel

private def box27719_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram7_run0.bind (run row27719Orientation.signs 27 0x4031432121304310321042a7a486a263a47264b140b142314031b490846021306420632061204310321043b942a7a486a386b165b065))).map Grid.toRows)
private def box27719_7_gram7_run32 : Option (Grid 12) := box27719_7_gram7_run32Rows.map Grid.ofRows
private theorem box27719_7_gram7_run32_eq : (box27719_7_gram7_run0.bind (run row27719Orientation.signs 27 0x4031432121304310321042a7a486a263a47264b140b142314031b490846021306420632061204310321043b942a7a486a386b165b065)) = box27719_7_gram7_run32 := by decide +kernel

private theorem box27719_7_gram7_run : box27719_7_gram5_right.bind (run row27719Orientation.signs 59 0x4031432121304310321042a7a486a263a47264b140b142314031b490846021306420632061204310321043b942a7a486a386b165b065b083a263a65384b164b140b15061b321b4908460435021306320612064103210a386b165b065b08364b154b140b1b2615061b321b49021602130612063103210) = box27719_7_gram7_run32 :=
  run_from_eq row27719Orientation.signs 32 27 0x4031432121304310321042a7a486a263a47264b140b142314031b490846021306420632061204310321043b942a7a486a386b165b065b083a263a65384b164b140b15061b321b4908460435021306320612064103210a386b165b065b08364b154b140b1b2615061b321b49021602130612063103210 box27719_7_gram7_run0_eq (box27719_7_gram7_run32_eq)

def box27719_7_gram7 : Tree 12 := .close 59 0x4031432121304310321042a7a486a263a47264b140b142314031b490846021306420632061204310321043b942a7a486a386b165b065b083a263a65384b164b140b15061b321b4908460435021306320612064103210a386b165b065b08364b154b140b1b2615061b321b49021602130612063103210
private theorem box27719_7_gram7_checked : box27719_7_gram7.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box27719_7_gram7_run (by decide +kernel)

def box27719_7_gram5 : Tree 12 := .split 56 0xb165b0658064608384b140b16381b261506121602130632061206410321021303210b0656083645154902160213063206120321084b9b265b1656083526354b163815261806150616021b49021602130632061203210b165b06582a350616021213061203210a3862130632032102160 0 6 (81271701997073) box27719_7_gram6 box27719_7_gram7
private theorem box27719_7_gram5_checked : box27719_7_gram5.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box27719_7_gram5_run box27719_7_gram5_left_eq box27719_7_gram5_right_eq box27719_7_gram6_checked box27719_7_gram7_checked

def box27719_7_gram1 : Tree 12 := .split 0 0x0 1 6 (116139792878994) box27719_7_gram2 box27719_7_gram5
theorem box27719_7_gram1_checked : box27719_7_gram1.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27719_7_gram1_run box27719_7_gram1_left_eq box27719_7_gram1_right_eq box27719_7_gram2_checked box27719_7_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
