module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box11.Bounds

/-! # Gram checks for row 27719 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27719_11_gram1_run : box27719_11_gram0_left.bind (run row27719Orientation.signs 0 0x0) = box27719_11_gram0_left :=
  run_from_zero row27719Orientation.signs 0 box27719_11_gram0_left

private def box27719_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram0_left 0 0 1 6 (118922601472234) false).map Grid.toRows)
private def box27719_11_gram1_left : Option (Grid 12) := box27719_11_gram1_leftRows.map Grid.ofRows
private theorem box27719_11_gram1_left_eq : splitChild? row27719Orientation.signs box27719_11_gram0_left 0 0 1 6 (118922601472234) false = box27719_11_gram1_left := by decide +kernel

private def box27719_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram0_left 0 0 1 6 (118922601472234) true).map Grid.toRows)
private def box27719_11_gram1_right : Option (Grid 12) := box27719_11_gram1_rightRows.map Grid.ofRows
private theorem box27719_11_gram1_right_eq : splitChild? row27719Orientation.signs box27719_11_gram0_left 0 0 1 6 (118922601472234) true = box27719_11_gram1_right := by decide +kernel

private def box27719_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram1_left.bind (run row27719Orientation.signs 10 0xa386608363106083631060836310608380616310))).map Grid.toRows)
private def box27719_11_gram2_run0 : Option (Grid 12) := box27719_11_gram2_run0Rows.map Grid.ofRows
private theorem box27719_11_gram2_run0_eq : (box27719_11_gram1_left.bind (run row27719Orientation.signs 10 0xa386608363106083631060836310608380616310)) = box27719_11_gram2_run0 := by decide +kernel

private theorem box27719_11_gram2_run : box27719_11_gram1_left.bind (run row27719Orientation.signs 10 0xa386608363106083631060836310608380616310) = box27719_11_gram2_run0 :=
  box27719_11_gram2_run0_eq

private def box27719_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram2_run0 0 0 1 6 (74273345197498) false).map Grid.toRows)
private def box27719_11_gram2_left : Option (Grid 12) := box27719_11_gram2_leftRows.map Grid.ofRows
private theorem box27719_11_gram2_left_eq : splitChild? row27719Orientation.signs box27719_11_gram2_run0 0 0 1 6 (74273345197498) false = box27719_11_gram2_left := by decide +kernel

private def box27719_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram2_run0 0 0 1 6 (74273345197498) true).map Grid.toRows)
private def box27719_11_gram2_right : Option (Grid 12) := box27719_11_gram2_rightRows.map Grid.ofRows
private theorem box27719_11_gram2_right_eq : splitChild? row27719Orientation.signs box27719_11_gram2_run0 0 0 1 6 (74273345197498) true = box27719_11_gram2_right := by decide +kernel

private def box27719_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram2_left.bind (run row27719Orientation.signs 12 0x613063b9b3a8b3a6b3a5ba6596a3a9836083a653ba616310))).map Grid.toRows)
private def box27719_11_gram3_run0 : Option (Grid 12) := box27719_11_gram3_run0Rows.map Grid.ofRows
private theorem box27719_11_gram3_run0_eq : (box27719_11_gram2_left.bind (run row27719Orientation.signs 12 0x613063b9b3a8b3a6b3a5ba6596a3a9836083a653ba616310)) = box27719_11_gram3_run0 := by decide +kernel

private theorem box27719_11_gram3_run : box27719_11_gram2_left.bind (run row27719Orientation.signs 12 0x613063b9b3a8b3a6b3a5ba6596a3a9836083a653ba616310) = box27719_11_gram3_run0 :=
  box27719_11_gram3_run0_eq

def box27719_11_gram3 : Tree 12 := .close 12 0x613063b9b3a8b3a6b3a5ba6596a3a9836083a653ba616310
private theorem box27719_11_gram3_checked : box27719_11_gram3.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box27719_11_gram3_run (by decide +kernel)

private def box27719_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram2_right.bind (run row27719Orientation.signs 32 0x603163b961b8b3a881b6a386ba65b365b165a65386b186306130631063b9b3a8a386ba65b36596a36083a653631063b9b3a8b3a5ba6596a3a9836083a65386b1ba616310a386b165a1656083a65380616310))).map Grid.toRows)
private def box27719_11_gram4_run0 : Option (Grid 12) := box27719_11_gram4_run0Rows.map Grid.ofRows
private theorem box27719_11_gram4_run0_eq : (box27719_11_gram2_right.bind (run row27719Orientation.signs 32 0x603163b961b8b3a881b6a386ba65b365b165a65386b186306130631063b9b3a8a386ba65b36596a36083a653631063b9b3a8b3a5ba6596a3a9836083a65386b1ba616310a386b165a1656083a65380616310)) = box27719_11_gram4_run0 := by decide +kernel

private def box27719_11_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram4_run0.bind (run row27719Orientation.signs 9 0x603163b961b8b3a881b6a386ba65b365b165))).map Grid.toRows)
private def box27719_11_gram4_run32 : Option (Grid 12) := box27719_11_gram4_run32Rows.map Grid.ofRows
private theorem box27719_11_gram4_run32_eq : (box27719_11_gram4_run0.bind (run row27719Orientation.signs 9 0x603163b961b8b3a881b6a386ba65b365b165)) = box27719_11_gram4_run32 := by decide +kernel

private theorem box27719_11_gram4_run : box27719_11_gram2_right.bind (run row27719Orientation.signs 41 0x603163b961b8b3a881b6a386ba65b365b165a65386b186306130631063b9b3a8a386ba65b36596a36083a653631063b9b3a8b3a5ba6596a3a9836083a65386b1ba616310a386b165a1656083a65380616310) = box27719_11_gram4_run32 :=
  run_from_eq row27719Orientation.signs 32 9 0x603163b961b8b3a881b6a386ba65b365b165a65386b186306130631063b9b3a8a386ba65b36596a36083a653631063b9b3a8b3a5ba6596a3a9836083a65386b1ba616310a386b165a1656083a65380616310 box27719_11_gram4_run0_eq (box27719_11_gram4_run32_eq)

def box27719_11_gram4 : Tree 12 := .close 41 0x603163b961b8b3a881b6a386ba65b365b165a65386b186306130631063b9b3a8a386ba65b36596a36083a653631063b9b3a8b3a5ba6596a3a9836083a65386b1ba616310a386b165a1656083a65380616310
private theorem box27719_11_gram4_checked : box27719_11_gram4.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box27719_11_gram4_run (by decide +kernel)

def box27719_11_gram2 : Tree 12 := .split 10 0xa386608363106083631060836310608380616310 1 6 (74273345197498) box27719_11_gram3 box27719_11_gram4
private theorem box27719_11_gram2_checked : box27719_11_gram2.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box27719_11_gram2_run box27719_11_gram2_left_eq box27719_11_gram2_right_eq box27719_11_gram3_checked box27719_11_gram4_checked

private def box27719_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram1_right.bind (run row27719Orientation.signs 32 0x21602130321064b16021b4902160213061203210b16560212160213061203210602121602130612032106021216021306120321064b960212160965021306120b2103210b0655061602121602130612032106021213061203210213032102160))).map Grid.toRows)
private def box27719_11_gram5_run0 : Option (Grid 12) := box27719_11_gram5_run0Rows.map Grid.ofRows
private theorem box27719_11_gram5_run0_eq : (box27719_11_gram1_right.bind (run row27719Orientation.signs 32 0x21602130321064b16021b4902160213061203210b16560212160213061203210602121602130612032106021216021306120321064b960212160965021306120b2103210b0655061602121602130612032106021213061203210213032102160)) = box27719_11_gram5_run0 := by decide +kernel

private def box27719_11_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram5_run0.bind (run row27719Orientation.signs 16 0x21602130321064b16021b4902160213061203210b16560212160213061203210))).map Grid.toRows)
private def box27719_11_gram5_run32 : Option (Grid 12) := box27719_11_gram5_run32Rows.map Grid.ofRows
private theorem box27719_11_gram5_run32_eq : (box27719_11_gram5_run0.bind (run row27719Orientation.signs 16 0x21602130321064b16021b4902160213061203210b16560212160213061203210)) = box27719_11_gram5_run32 := by decide +kernel

private theorem box27719_11_gram5_run : box27719_11_gram1_right.bind (run row27719Orientation.signs 48 0x21602130321064b16021b4902160213061203210b16560212160213061203210602121602130612032106021216021306120321064b960212160965021306120b2103210b0655061602121602130612032106021213061203210213032102160) = box27719_11_gram5_run32 :=
  run_from_eq row27719Orientation.signs 32 16 0x21602130321064b16021b4902160213061203210b16560212160213061203210602121602130612032106021216021306120321064b960212160965021306120b2103210b0655061602121602130612032106021213061203210213032102160 box27719_11_gram5_run0_eq (box27719_11_gram5_run32_eq)

private def box27719_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram5_run32 0 0 0 6 (84119617304949) false).map Grid.toRows)
private def box27719_11_gram5_left : Option (Grid 12) := box27719_11_gram5_leftRows.map Grid.ofRows
private theorem box27719_11_gram5_left_eq : splitChild? row27719Orientation.signs box27719_11_gram5_run32 0 0 0 6 (84119617304949) false = box27719_11_gram5_left := by decide +kernel

private def box27719_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram5_run32 0 0 0 6 (84119617304949) true).map Grid.toRows)
private def box27719_11_gram5_right : Option (Grid 12) := box27719_11_gram5_rightRows.map Grid.ofRows
private theorem box27719_11_gram5_right_eq : splitChild? row27719Orientation.signs box27719_11_gram5_run32 0 0 0 6 (84119617304949) true = box27719_11_gram5_right := by decide +kernel

private def box27719_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram5_left.bind (run row27719Orientation.signs 5 0xb64164b0b46061206410))).map Grid.toRows)
private def box27719_11_gram6_run0 : Option (Grid 12) := box27719_11_gram6_run0Rows.map Grid.ofRows
private theorem box27719_11_gram6_run0_eq : (box27719_11_gram5_left.bind (run row27719Orientation.signs 5 0xb64164b0b46061206410)) = box27719_11_gram6_run0 := by decide +kernel

private theorem box27719_11_gram6_run : box27719_11_gram5_left.bind (run row27719Orientation.signs 5 0xb64164b0b46061206410) = box27719_11_gram6_run0 :=
  box27719_11_gram6_run0_eq

def box27719_11_gram6 : Tree 12 := .close 5 0xb64164b0b46061206410
private theorem box27719_11_gram6_checked : box27719_11_gram6.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box27719_11_gram6_run (by decide +kernel)

private def box27719_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram5_right.bind (run row27719Orientation.signs 32 0xb460b420642042a7b065b0836083a463b263a26364b140b18061506150414031b321b49021306320612064104310321063b943b9a3b8b3a8ba65b165b065ba53a65354b140b1b2615061b0414031b32196502130632061204310321043b9a386b165b065b2615061b3212130632061203210b16540b1b2614350213061203210b165b06554b150612160213061203210))).map Grid.toRows)
private def box27719_11_gram7_run0 : Option (Grid 12) := box27719_11_gram7_run0Rows.map Grid.ofRows
private theorem box27719_11_gram7_run0_eq : (box27719_11_gram5_right.bind (run row27719Orientation.signs 32 0xb460b420642042a7b065b0836083a463b263a26364b140b18061506150414031b321b49021306320612064104310321063b943b9a3b8b3a8ba65b165b065ba53a65354b140b1b2615061b0414031b32196502130632061204310321043b9a386b165b065b2615061b3212130632061203210b16540b1b2614350213061203210b165b06554b150612160213061203210)) = box27719_11_gram7_run0 := by decide +kernel

private def box27719_11_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram7_run0.bind (run row27719Orientation.signs 32 0xb460b420642042a7b065b0836083a463b263a26364b140b18061506150414031b321b49021306320612064104310321063b943b9a3b8b3a8ba65b165b065ba53a65354b140b1b2615061b0414031b321))).map Grid.toRows)
private def box27719_11_gram7_run32 : Option (Grid 12) := box27719_11_gram7_run32Rows.map Grid.ofRows
private theorem box27719_11_gram7_run32_eq : (box27719_11_gram7_run0.bind (run row27719Orientation.signs 32 0xb460b420642042a7b065b0836083a463b263a26364b140b18061506150414031b321b49021306320612064104310321063b943b9a3b8b3a8ba65b165b065ba53a65354b140b1b2615061b0414031b321)) = box27719_11_gram7_run32 := by decide +kernel

private def box27719_11_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram7_run32.bind (run row27719Orientation.signs 8 0xb460b420642042a7b065b0836083a463))).map Grid.toRows)
private def box27719_11_gram7_run64 : Option (Grid 12) := box27719_11_gram7_run64Rows.map Grid.ofRows
private theorem box27719_11_gram7_run64_eq : (box27719_11_gram7_run32.bind (run row27719Orientation.signs 8 0xb460b420642042a7b065b0836083a463)) = box27719_11_gram7_run64 := by decide +kernel

private theorem box27719_11_gram7_run : box27719_11_gram5_right.bind (run row27719Orientation.signs 72 0xb460b420642042a7b065b0836083a463b263a26364b140b18061506150414031b321b49021306320612064104310321063b943b9a3b8b3a8ba65b165b065ba53a65354b140b1b2615061b0414031b32196502130632061204310321043b9a386b165b065b2615061b3212130632061203210b16540b1b2614350213061203210b165b06554b150612160213061203210) = box27719_11_gram7_run64 :=
  run_from_eq row27719Orientation.signs 32 40 0xb460b420642042a7b065b0836083a463b263a26364b140b18061506150414031b321b49021306320612064104310321063b943b9a3b8b3a8ba65b165b065ba53a65354b140b1b2615061b0414031b32196502130632061204310321043b9a386b165b065b2615061b3212130632061203210b16540b1b2614350213061203210b165b06554b150612160213061203210 box27719_11_gram7_run0_eq (run_from_eq row27719Orientation.signs 32 8 0xb460b420642042a7b065b0836083a463b263a26364b140b18061506150414031b321b49021306320612064104310321063b943b9a3b8b3a8ba65b165b065ba53a65354b140b1b2615061b0414031b321 box27719_11_gram7_run32_eq (box27719_11_gram7_run64_eq))

def box27719_11_gram7 : Tree 12 := .close 72 0xb460b420642042a7b065b0836083a463b263a26364b140b18061506150414031b321b49021306320612064104310321063b943b9a3b8b3a8ba65b165b065ba53a65354b140b1b2615061b0414031b32196502130632061204310321043b9a386b165b065b2615061b3212130632061203210b16540b1b2614350213061203210b165b06554b150612160213061203210
private theorem box27719_11_gram7_checked : box27719_11_gram7.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box27719_11_gram7_run (by decide +kernel)

def box27719_11_gram5 : Tree 12 := .split 48 0x21602130321064b16021b4902160213061203210b16560212160213061203210602121602130612032106021216021306120321064b960212160965021306120b2103210b0655061602121602130612032106021213061203210213032102160 0 6 (84119617304949) box27719_11_gram6 box27719_11_gram7
private theorem box27719_11_gram5_checked : box27719_11_gram5.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box27719_11_gram5_run box27719_11_gram5_left_eq box27719_11_gram5_right_eq box27719_11_gram6_checked box27719_11_gram7_checked

def box27719_11_gram1 : Tree 12 := .split 0 0x0 1 6 (118922601472234) box27719_11_gram2 box27719_11_gram5
theorem box27719_11_gram1_checked : box27719_11_gram1.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27719_11_gram1_run box27719_11_gram1_left_eq box27719_11_gram1_right_eq box27719_11_gram2_checked box27719_11_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
