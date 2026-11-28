module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27517 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27517_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27517Pattern row27517Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box27517_3_start : Option (Grid 12) := box27517_3_startRows.map Grid.ofRows
private theorem box27517_3_start_eq : (some (angleStart row27517Pattern row27517Cuts (205635062673177, 206004498580110))) = box27517_3_start := by decide +kernel

private def box27517_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_3_start.bind (run row27517Orientation.signs 15 0x5083805150838051a497b397b097a987a1b59185b165508498535481b261))).map Grid.toRows)
private def box27517_3_gram0_run0 : Option (Grid 12) := box27517_3_gram0_run0Rows.map Grid.ofRows
private theorem box27517_3_gram0_run0_eq : (box27517_3_start.bind (run row27517Orientation.signs 15 0x5083805150838051a497b397b097a987a1b59185b165508498535481b261)) = box27517_3_gram0_run0 := by decide +kernel

private theorem box27517_3_gram0_run : box27517_3_start.bind (run row27517Orientation.signs 15 0x5083805150838051a497b397b097a987a1b59185b165508498535481b261) = box27517_3_gram0_run0 :=
  box27517_3_gram0_run0_eq

private def box27517_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_3_gram0_run0 0 0 4 10 (111860919906819) false).map Grid.toRows)
private def box27517_3_gram0_left : Option (Grid 12) := box27517_3_gram0_leftRows.map Grid.ofRows
private theorem box27517_3_gram0_left_eq : splitChild? row27517Orientation.signs box27517_3_gram0_run0 0 0 4 10 (111860919906819) false = box27517_3_gram0_left := by decide +kernel

private def box27517_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_3_gram0_run0 0 0 4 10 (111860919906819) true).map Grid.toRows)
private def box27517_3_gram0_right : Option (Grid 12) := box27517_3_gram0_rightRows.map Grid.ofRows
private theorem box27517_3_gram0_right_eq : splitChild? row27517Orientation.signs box27517_3_gram0_run0 0 0 4 10 (111860919906819) true = box27517_3_gram0_right := by decide +kernel

private def box27517_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_3_gram0_left.bind (run row27517Orientation.signs 1 0x42a7))).map Grid.toRows)
private def box27517_3_gram1_run0 : Option (Grid 12) := box27517_3_gram1_run0Rows.map Grid.ofRows
private theorem box27517_3_gram1_run0_eq : (box27517_3_gram0_left.bind (run row27517Orientation.signs 1 0x42a7)) = box27517_3_gram1_run0 := by decide +kernel

private theorem box27517_3_gram1_run : box27517_3_gram0_left.bind (run row27517Orientation.signs 1 0x42a7) = box27517_3_gram1_run0 :=
  box27517_3_gram1_run0_eq

private def box27517_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_3_gram1_run0 0 0 4 11 (-100273028486178) false).map Grid.toRows)
private def box27517_3_gram1_left : Option (Grid 12) := box27517_3_gram1_leftRows.map Grid.ofRows
private theorem box27517_3_gram1_left_eq : splitChild? row27517Orientation.signs box27517_3_gram1_run0 0 0 4 11 (-100273028486178) false = box27517_3_gram1_left := by decide +kernel

private def box27517_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_3_gram1_run0 0 0 4 11 (-100273028486178) true).map Grid.toRows)
private def box27517_3_gram1_right : Option (Grid 12) := box27517_3_gram1_rightRows.map Grid.ofRows
private theorem box27517_3_gram1_right_eq : splitChild? row27517Orientation.signs box27517_3_gram1_run0 0 0 4 11 (-100273028486178) true = box27517_3_gram1_right := by decide +kernel

private def box27517_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_3_gram1_left.bind (run row27517Orientation.signs 15 0x60949681b09486724031b485438582a47642543143b942b6a1b5b184b041))).map Grid.toRows)
private def box27517_3_gram2_run0 : Option (Grid 12) := box27517_3_gram2_run0Rows.map Grid.ofRows
private theorem box27517_3_gram2_run0_eq : (box27517_3_gram1_left.bind (run row27517Orientation.signs 15 0x60949681b09486724031b485438582a47642543143b942b6a1b5b184b041)) = box27517_3_gram2_run0 := by decide +kernel

private theorem box27517_3_gram2_run : box27517_3_gram1_left.bind (run row27517Orientation.signs 15 0x60949681b09486724031b485438582a47642543143b942b6a1b5b184b041) = box27517_3_gram2_run0 :=
  box27517_3_gram2_run0_eq

private def box27517_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_3_gram2_run0 0 0 4 10 (67684499650069) false).map Grid.toRows)
private def box27517_3_gram2_left : Option (Grid 12) := box27517_3_gram2_leftRows.map Grid.ofRows
private theorem box27517_3_gram2_left_eq : splitChild? row27517Orientation.signs box27517_3_gram2_run0 0 0 4 10 (67684499650069) false = box27517_3_gram2_left := by decide +kernel

private def box27517_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_3_gram2_run0 0 0 4 10 (67684499650069) true).map Grid.toRows)
private def box27517_3_gram2_right : Option (Grid 12) := box27517_3_gram2_rightRows.map Grid.ofRows
private theorem box27517_3_gram2_right_eq : splitChild? row27517Orientation.signs box27517_3_gram2_run0 0 0 4 10 (67684499650069) true = box27517_3_gram2_right := by decide +kernel

private def box27517_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_3_gram2_left.bind (run row27517Orientation.signs 2 0x42a742a6))).map Grid.toRows)
private def box27517_3_gram3_run0 : Option (Grid 12) := box27517_3_gram3_run0Rows.map Grid.ofRows
private theorem box27517_3_gram3_run0_eq : (box27517_3_gram2_left.bind (run row27517Orientation.signs 2 0x42a742a6)) = box27517_3_gram3_run0 := by decide +kernel

private theorem box27517_3_gram3_run : box27517_3_gram2_left.bind (run row27517Orientation.signs 2 0x42a742a6) = box27517_3_gram3_run0 :=
  box27517_3_gram3_run0_eq

def box27517_3_gram3 : Tree 12 := .close 2 0x42a742a6
private theorem box27517_3_gram3_checked : box27517_3_gram3.checkToFrom row27517Orientation.signs (fun _ => false) box27517_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box27517_3_gram3_run (by decide +kernel)

private def box27517_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_3_gram2_right.bind (run row27517Orientation.signs 32 0xb210219891b721a792b6a1b5b1a5968596b471b485a465a482a481a471a4b0a49584a1849184b264b064985460a28672a6b176b165b1b4a1a4815481a051b21071a884a721a6a1b5b1a5a1b4a0b482a471a42160))).map Grid.toRows)
private def box27517_3_gram4_run0 : Option (Grid 12) := box27517_3_gram4_run0Rows.map Grid.ofRows
private theorem box27517_3_gram4_run0_eq : (box27517_3_gram2_right.bind (run row27517Orientation.signs 32 0xb210219891b721a792b6a1b5b1a5968596b471b485a465a482a481a471a4b0a49584a1849184b264b064985460a28672a6b176b165b1b4a1a4815481a051b21071a884a721a6a1b5b1a5a1b4a0b482a471a42160)) = box27517_3_gram4_run0 := by decide +kernel

private def box27517_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_3_gram4_run0.bind (run row27517Orientation.signs 10 0xb210219891b721a792b6a1b5b1a5968596b471b4))).map Grid.toRows)
private def box27517_3_gram4_run32 : Option (Grid 12) := box27517_3_gram4_run32Rows.map Grid.ofRows
private theorem box27517_3_gram4_run32_eq : (box27517_3_gram4_run0.bind (run row27517Orientation.signs 10 0xb210219891b721a792b6a1b5b1a5968596b471b4)) = box27517_3_gram4_run32 := by decide +kernel

private theorem box27517_3_gram4_run : box27517_3_gram2_right.bind (run row27517Orientation.signs 42 0xb210219891b721a792b6a1b5b1a5968596b471b485a465a482a481a471a4b0a49584a1849184b264b064985460a28672a6b176b165b1b4a1a4815481a051b21071a884a721a6a1b5b1a5a1b4a0b482a471a42160) = box27517_3_gram4_run32 :=
  run_from_eq row27517Orientation.signs 32 10 0xb210219891b721a792b6a1b5b1a5968596b471b485a465a482a481a471a4b0a49584a1849184b264b064985460a28672a6b176b165b1b4a1a4815481a051b21071a884a721a6a1b5b1a5a1b4a0b482a471a42160 box27517_3_gram4_run0_eq (box27517_3_gram4_run32_eq)

def box27517_3_gram4 : Tree 12 := .close 42 0xb210219891b721a792b6a1b5b1a5968596b471b485a465a482a481a471a4b0a49584a1849184b264b064985460a28672a6b176b165b1b4a1a4815481a051b21071a884a721a6a1b5b1a5a1b4a0b482a471a42160
private theorem box27517_3_gram4_checked : box27517_3_gram4.checkToFrom row27517Orientation.signs (fun _ => false) box27517_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box27517_3_gram4_run (by decide +kernel)

def box27517_3_gram2 : Tree 12 := .split 15 0x60949681b09486724031b485438582a47642543143b942b6a1b5b184b041 4 10 (67684499650069) box27517_3_gram3 box27517_3_gram4
private theorem box27517_3_gram2_checked : box27517_3_gram2.checkToFrom row27517Orientation.signs (fun _ => false) box27517_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box27517_3_gram2_run box27517_3_gram2_left_eq box27517_3_gram2_right_eq box27517_3_gram3_checked box27517_3_gram4_checked

private def box27517_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_3_gram1_right.bind (run row27517Orientation.signs 10 0xa470a062b097a084a0727062b0617640609496b4))).map Grid.toRows)
private def box27517_3_gram5_run0 : Option (Grid 12) := box27517_3_gram5_run0Rows.map Grid.ofRows
private theorem box27517_3_gram5_run0_eq : (box27517_3_gram1_right.bind (run row27517Orientation.signs 10 0xa470a062b097a084a0727062b0617640609496b4)) = box27517_3_gram5_run0 := by decide +kernel

private theorem box27517_3_gram5_run : box27517_3_gram1_right.bind (run row27517Orientation.signs 10 0xa470a062b097a084a0727062b0617640609496b4) = box27517_3_gram5_run0 :=
  box27517_3_gram5_run0_eq

private def box27517_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_3_gram5_run0 0 0 4 10 (70129134026143) false).map Grid.toRows)
private def box27517_3_gram5_left : Option (Grid 12) := box27517_3_gram5_leftRows.map Grid.ofRows
private theorem box27517_3_gram5_left_eq : splitChild? row27517Orientation.signs box27517_3_gram5_run0 0 0 4 10 (70129134026143) false = box27517_3_gram5_left := by decide +kernel

private def box27517_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_3_gram5_run0 0 0 4 10 (70129134026143) true).map Grid.toRows)
private def box27517_3_gram5_right : Option (Grid 12) := box27517_3_gram5_rightRows.map Grid.ofRows
private theorem box27517_3_gram5_right_eq : splitChild? row27517Orientation.signs box27517_3_gram5_run0 0 0 4 10 (70129134026143) true = box27517_3_gram5_right := by decide +kernel

private def box27517_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_3_gram5_left.bind (run row27517Orientation.signs 16 0x98a6a986987686a497648672a6427642a94042a742a6a0b582a4b0a450a4a074))).map Grid.toRows)
private def box27517_3_gram6_run0 : Option (Grid 12) := box27517_3_gram6_run0Rows.map Grid.ofRows
private theorem box27517_3_gram6_run0_eq : (box27517_3_gram5_left.bind (run row27517Orientation.signs 16 0x98a6a986987686a497648672a6427642a94042a742a6a0b582a4b0a450a4a074)) = box27517_3_gram6_run0 := by decide +kernel

private theorem box27517_3_gram6_run : box27517_3_gram5_left.bind (run row27517Orientation.signs 16 0x98a6a986987686a497648672a6427642a94042a742a6a0b582a4b0a450a4a074) = box27517_3_gram6_run0 :=
  box27517_3_gram6_run0_eq

def box27517_3_gram6 : Tree 12 := .close 16 0x98a6a986987686a497648672a6427642a94042a742a6a0b582a4b0a450a4a074
private theorem box27517_3_gram6_checked : box27517_3_gram6.checkToFrom row27517Orientation.signs (fun _ => false) box27517_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box27517_3_gram6_run (by decide +kernel)

private def box27517_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_3_gram5_right.bind (run row27517Orientation.signs 11 0x612021a6a1b5b1a56194a184918484a7a1b5b1a5a184))).map Grid.toRows)
private def box27517_3_gram7_run0 : Option (Grid 12) := box27517_3_gram7_run0Rows.map Grid.ofRows
private theorem box27517_3_gram7_run0_eq : (box27517_3_gram5_right.bind (run row27517Orientation.signs 11 0x612021a6a1b5b1a56194a184918484a7a1b5b1a5a184)) = box27517_3_gram7_run0 := by decide +kernel

private theorem box27517_3_gram7_run : box27517_3_gram5_right.bind (run row27517Orientation.signs 11 0x612021a6a1b5b1a56194a184918484a7a1b5b1a5a184) = box27517_3_gram7_run0 :=
  box27517_3_gram7_run0_eq

def box27517_3_gram7 : Tree 12 := .close 11 0x612021a6a1b5b1a56194a184918484a7a1b5b1a5a184
private theorem box27517_3_gram7_checked : box27517_3_gram7.checkToFrom row27517Orientation.signs (fun _ => false) box27517_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box27517_3_gram7_run (by decide +kernel)

def box27517_3_gram5 : Tree 12 := .split 10 0xa470a062b097a084a0727062b0617640609496b4 4 10 (70129134026143) box27517_3_gram6 box27517_3_gram7
private theorem box27517_3_gram5_checked : box27517_3_gram5.checkToFrom row27517Orientation.signs (fun _ => false) box27517_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box27517_3_gram5_run box27517_3_gram5_left_eq box27517_3_gram5_right_eq box27517_3_gram6_checked box27517_3_gram7_checked

def box27517_3_gram1 : Tree 12 := .split 1 0x42a7 4 11 (-100273028486178) box27517_3_gram2 box27517_3_gram5
private theorem box27517_3_gram1_checked : box27517_3_gram1.checkToFrom row27517Orientation.signs (fun _ => false) box27517_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27517_3_gram1_run box27517_3_gram1_left_eq box27517_3_gram1_right_eq box27517_3_gram2_checked box27517_3_gram5_checked

private def box27517_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_3_gram0_right.bind (run row27517Orientation.signs 32 0x64a884a7a48784a6a4868694968484a78695985465b196815481a45165a984a7a1b5b1a586a49184a1545481a451a94084a754a7a0625481a451a0518640759884a7a1b5b1a56094a0645481a45184a7a1b5b1a596a460945481a46184a7a1b5b1a596a4a164))).map Grid.toRows)
private def box27517_3_gram8_run0 : Option (Grid 12) := box27517_3_gram8_run0Rows.map Grid.ofRows
private theorem box27517_3_gram8_run0_eq : (box27517_3_gram0_right.bind (run row27517Orientation.signs 32 0x64a884a7a48784a6a4868694968484a78695985465b196815481a45165a984a7a1b5b1a586a49184a1545481a451a94084a754a7a0625481a451a0518640759884a7a1b5b1a56094a0645481a45184a7a1b5b1a596a460945481a46184a7a1b5b1a596a4a164)) = box27517_3_gram8_run0 := by decide +kernel

private def box27517_3_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_3_gram8_run0.bind (run row27517Orientation.signs 19 0x64a884a7a48784a6a4868694968484a78695985465b196815481a45165a984a7a1b5b1a586a4))).map Grid.toRows)
private def box27517_3_gram8_run32 : Option (Grid 12) := box27517_3_gram8_run32Rows.map Grid.ofRows
private theorem box27517_3_gram8_run32_eq : (box27517_3_gram8_run0.bind (run row27517Orientation.signs 19 0x64a884a7a48784a6a4868694968484a78695985465b196815481a45165a984a7a1b5b1a586a4)) = box27517_3_gram8_run32 := by decide +kernel

private theorem box27517_3_gram8_run : box27517_3_gram0_right.bind (run row27517Orientation.signs 51 0x64a884a7a48784a6a4868694968484a78695985465b196815481a45165a984a7a1b5b1a586a49184a1545481a451a94084a754a7a0625481a451a0518640759884a7a1b5b1a56094a0645481a45184a7a1b5b1a596a460945481a46184a7a1b5b1a596a4a164) = box27517_3_gram8_run32 :=
  run_from_eq row27517Orientation.signs 32 19 0x64a884a7a48784a6a4868694968484a78695985465b196815481a45165a984a7a1b5b1a586a49184a1545481a451a94084a754a7a0625481a451a0518640759884a7a1b5b1a56094a0645481a45184a7a1b5b1a596a460945481a46184a7a1b5b1a596a4a164 box27517_3_gram8_run0_eq (box27517_3_gram8_run32_eq)

def box27517_3_gram8 : Tree 12 := .close 51 0x64a884a7a48784a6a4868694968484a78695985465b196815481a45165a984a7a1b5b1a586a49184a1545481a451a94084a754a7a0625481a451a0518640759884a7a1b5b1a56094a0645481a45184a7a1b5b1a596a460945481a46184a7a1b5b1a596a4a164
private theorem box27517_3_gram8_checked : box27517_3_gram8.checkToFrom row27517Orientation.signs (fun _ => false) box27517_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box27517_3_gram8_run (by decide +kernel)

def box27517_3_gram0 : Tree 12 := .split 15 0x5083805150838051a497b397b097a987a1b59185b165508498535481b261 4 10 (111860919906819) box27517_3_gram1 box27517_3_gram8
private theorem box27517_3_gram0_checked : box27517_3_gram0.checkToFrom row27517Orientation.signs (fun _ => false) box27517_3_start = true :=
  Tree.checkToFrom_split_eq box27517_3_gram0_run box27517_3_gram0_left_eq box27517_3_gram0_right_eq box27517_3_gram1_checked box27517_3_gram8_checked

def box27517_3 : CoherenceTree 12 := .box box27517_3_gram0

theorem box27517_3_checked : box27517_3.withAngles row27517Pattern row27517Orientation.signs row27517Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27517Pattern) (s := row27517Orientation.signs) (cuts := row27517Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27517_3_gram0)
    box27517_3_start_eq box27517_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
