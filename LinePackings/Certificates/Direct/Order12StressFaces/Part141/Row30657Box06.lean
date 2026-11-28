module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30657 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30657_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30657Pattern row30657Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box30657_6_start : Option (Grid 12) := box30657_6_startRows.map Grid.ofRows
private theorem box30657_6_start_eq : (some (angleStart row30657Pattern row30657Cuts (206004498580110, 206373934487043))) = box30657_6_start := by decide +kernel

private def box30657_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_6_start.bind (run row30657Orientation.signs 14 0x8174b07284a7a28771a47082a4b782b782ba73a9a4b842b753967685))).map Grid.toRows)
private def box30657_6_gram0_run0 : Option (Grid 12) := box30657_6_gram0_run0Rows.map Grid.ofRows
private theorem box30657_6_gram0_run0_eq : (box30657_6_start.bind (run row30657Orientation.signs 14 0x8174b07284a7a28771a47082a4b782b782ba73a9a4b842b753967685)) = box30657_6_gram0_run0 := by decide +kernel

private theorem box30657_6_gram0_run : box30657_6_start.bind (run row30657Orientation.signs 14 0x8174b07284a7a28771a47082a4b782b782ba73a9a4b842b753967685) = box30657_6_gram0_run0 :=
  box30657_6_gram0_run0_eq

private def box30657_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_6_gram0_run0 0 0 6 7 (81495545430729) false).map Grid.toRows)
private def box30657_6_gram0_left : Option (Grid 12) := box30657_6_gram0_leftRows.map Grid.ofRows
private theorem box30657_6_gram0_left_eq : splitChild? row30657Orientation.signs box30657_6_gram0_run0 0 0 6 7 (81495545430729) false = box30657_6_gram0_left := by decide +kernel

private def box30657_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_6_gram0_run0 0 0 6 7 (81495545430729) true).map Grid.toRows)
private def box30657_6_gram0_right : Option (Grid 12) := box30657_6_gram0_rightRows.map Grid.ofRows
private theorem box30657_6_gram0_right_eq : splitChild? row30657Orientation.signs box30657_6_gram0_run0 0 0 6 7 (81495545430729) true = box30657_6_gram0_right := by decide +kernel

private def box30657_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_6_gram0_left.bind (run row30657Orientation.signs 12 0x63b973b8b37663b973b8b37663b973b8b37664b773866472))).map Grid.toRows)
private def box30657_6_gram1_run0 : Option (Grid 12) := box30657_6_gram1_run0Rows.map Grid.ofRows
private theorem box30657_6_gram1_run0_eq : (box30657_6_gram0_left.bind (run row30657Orientation.signs 12 0x63b973b8b37663b973b8b37663b973b8b37664b773866472)) = box30657_6_gram1_run0 := by decide +kernel

private theorem box30657_6_gram1_run : box30657_6_gram0_left.bind (run row30657Orientation.signs 12 0x63b973b8b37663b973b8b37663b973b8b37664b773866472) = box30657_6_gram1_run0 :=
  box30657_6_gram1_run0_eq

private def box30657_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_6_gram1_run0 0 0 6 7 (50779826758353) false).map Grid.toRows)
private def box30657_6_gram1_left : Option (Grid 12) := box30657_6_gram1_leftRows.map Grid.ofRows
private theorem box30657_6_gram1_left_eq : splitChild? row30657Orientation.signs box30657_6_gram1_run0 0 0 6 7 (50779826758353) false = box30657_6_gram1_left := by decide +kernel

private def box30657_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_6_gram1_run0 0 0 6 7 (50779826758353) true).map Grid.toRows)
private def box30657_6_gram1_right : Option (Grid 12) := box30657_6_gram1_rightRows.map Grid.ofRows
private theorem box30657_6_gram1_right_eq : splitChild? row30657Orientation.signs box30657_6_gram1_run0 0 0 6 7 (50779826758353) true = box30657_6_gram1_right := by decide +kernel

private def box30657_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_6_gram1_left.bind (run row30657Orientation.signs 3 0x769363b797b6))).map Grid.toRows)
private def box30657_6_gram2_run0 : Option (Grid 12) := box30657_6_gram2_run0Rows.map Grid.ofRows
private theorem box30657_6_gram2_run0_eq : (box30657_6_gram1_left.bind (run row30657Orientation.signs 3 0x769363b797b6)) = box30657_6_gram2_run0 := by decide +kernel

private theorem box30657_6_gram2_run : box30657_6_gram1_left.bind (run row30657Orientation.signs 3 0x769363b797b6) = box30657_6_gram2_run0 :=
  box30657_6_gram2_run0_eq

def box30657_6_gram2 : Tree 12 := .close 3 0x769363b797b6
private theorem box30657_6_gram2_checked : box30657_6_gram2.checkToFrom row30657Orientation.signs (fun _ => false) box30657_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box30657_6_gram2_run (by decide +kernel)

private def box30657_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_6_gram1_right.bind (run row30657Orientation.signs 32 0x907470b240b24051504150a9b296a095a06592a36083b073a073807360735073904370b240b2a07240515341504173b842b732b743a7b29695865486b376317571a492a3b073507370b2534185ba75ba63b953a9a3b873b898b732b743a7a9b695b6b5a6b296b58654864386b3769276a16597a392a3b073708263b9a3b873b8a6b786b782b732b797b6b376b276a6738073))).map Grid.toRows)
private def box30657_6_gram3_run0 : Option (Grid 12) := box30657_6_gram3_run0Rows.map Grid.ofRows
private theorem box30657_6_gram3_run0_eq : (box30657_6_gram1_right.bind (run row30657Orientation.signs 32 0x907470b240b24051504150a9b296a095a06592a36083b073a073807360735073904370b240b2a07240515341504173b842b732b743a7b29695865486b376317571a492a3b073507370b2534185ba75ba63b953a9a3b873b898b732b743a7a9b695b6b5a6b296b58654864386b3769276a16597a392a3b073708263b9a3b873b8a6b786b782b732b797b6b376b276a6738073)) = box30657_6_gram3_run0 := by decide +kernel

private def box30657_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_6_gram3_run0.bind (run row30657Orientation.signs 32 0x907470b240b24051504150a9b296a095a06592a36083b073a073807360735073904370b240b2a07240515341504173b842b732b743a7b29695865486b376317571a492a3b073507370b2534185ba75ba63b9))).map Grid.toRows)
private def box30657_6_gram3_run32 : Option (Grid 12) := box30657_6_gram3_run32Rows.map Grid.ofRows
private theorem box30657_6_gram3_run32_eq : (box30657_6_gram3_run0.bind (run row30657Orientation.signs 32 0x907470b240b24051504150a9b296a095a06592a36083b073a073807360735073904370b240b2a07240515341504173b842b732b743a7b29695865486b376317571a492a3b073507370b2534185ba75ba63b9)) = box30657_6_gram3_run32 := by decide +kernel

private def box30657_6_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_6_gram3_run32.bind (run row30657Orientation.signs 9 0x907470b240b24051504150a9b296a095a065))).map Grid.toRows)
private def box30657_6_gram3_run64 : Option (Grid 12) := box30657_6_gram3_run64Rows.map Grid.ofRows
private theorem box30657_6_gram3_run64_eq : (box30657_6_gram3_run32.bind (run row30657Orientation.signs 9 0x907470b240b24051504150a9b296a095a065)) = box30657_6_gram3_run64 := by decide +kernel

private theorem box30657_6_gram3_run : box30657_6_gram1_right.bind (run row30657Orientation.signs 73 0x907470b240b24051504150a9b296a095a06592a36083b073a073807360735073904370b240b2a07240515341504173b842b732b743a7b29695865486b376317571a492a3b073507370b2534185ba75ba63b953a9a3b873b898b732b743a7a9b695b6b5a6b296b58654864386b3769276a16597a392a3b073708263b9a3b873b8a6b786b782b732b797b6b376b276a6738073) = box30657_6_gram3_run64 :=
  run_from_eq row30657Orientation.signs 32 41 0x907470b240b24051504150a9b296a095a06592a36083b073a073807360735073904370b240b2a07240515341504173b842b732b743a7b29695865486b376317571a492a3b073507370b2534185ba75ba63b953a9a3b873b898b732b743a7a9b695b6b5a6b296b58654864386b3769276a16597a392a3b073708263b9a3b873b8a6b786b782b732b797b6b376b276a6738073 box30657_6_gram3_run0_eq (run_from_eq row30657Orientation.signs 32 9 0x907470b240b24051504150a9b296a095a06592a36083b073a073807360735073904370b240b2a07240515341504173b842b732b743a7b29695865486b376317571a492a3b073507370b2534185ba75ba63b9 box30657_6_gram3_run32_eq (box30657_6_gram3_run64_eq))

def box30657_6_gram3 : Tree 12 := .close 73 0x907470b240b24051504150a9b296a095a06592a36083b073a073807360735073904370b240b2a07240515341504173b842b732b743a7b29695865486b376317571a492a3b073507370b2534185ba75ba63b953a9a3b873b898b732b743a7a9b695b6b5a6b296b58654864386b3769276a16597a392a3b073708263b9a3b873b8a6b786b782b732b797b6b376b276a6738073
private theorem box30657_6_gram3_checked : box30657_6_gram3.checkToFrom row30657Orientation.signs (fun _ => false) box30657_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box30657_6_gram3_run (by decide +kernel)

def box30657_6_gram1 : Tree 12 := .split 12 0x63b973b8b37663b973b8b37663b973b8b37664b773866472 6 7 (50779826758353) box30657_6_gram2 box30657_6_gram3
private theorem box30657_6_gram1_checked : box30657_6_gram1.checkToFrom row30657Orientation.signs (fun _ => false) box30657_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box30657_6_gram1_run box30657_6_gram1_left_eq box30657_6_gram1_right_eq box30657_6_gram2_checked box30657_6_gram3_checked

private def box30657_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_6_gram0_right.bind (run row30657Orientation.signs 1 0x7586))).map Grid.toRows)
private def box30657_6_gram4_run0 : Option (Grid 12) := box30657_6_gram4_run0Rows.map Grid.ofRows
private theorem box30657_6_gram4_run0_eq : (box30657_6_gram0_right.bind (run row30657Orientation.signs 1 0x7586)) = box30657_6_gram4_run0 := by decide +kernel

private theorem box30657_6_gram4_run : box30657_6_gram0_right.bind (run row30657Orientation.signs 1 0x7586) = box30657_6_gram4_run0 :=
  box30657_6_gram4_run0_eq

private def box30657_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_6_gram4_run0 0 0 6 7 (112211264103105) false).map Grid.toRows)
private def box30657_6_gram4_left : Option (Grid 12) := box30657_6_gram4_leftRows.map Grid.ofRows
private theorem box30657_6_gram4_left_eq : splitChild? row30657Orientation.signs box30657_6_gram4_run0 0 0 6 7 (112211264103105) false = box30657_6_gram4_left := by decide +kernel

private def box30657_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_6_gram4_run0 0 0 6 7 (112211264103105) true).map Grid.toRows)
private def box30657_6_gram4_right : Option (Grid 12) := box30657_6_gram4_rightRows.map Grid.ofRows
private theorem box30657_6_gram4_right_eq : splitChild? row30657Orientation.signs box30657_6_gram4_run0 0 0 6 7 (112211264103105) true = box30657_6_gram4_right := by decide +kernel

private def box30657_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_6_gram4_left.bind (run row30657Orientation.signs 23 0xb073607370b2b07370b2b07370b2b07370b2a072b073b0727082b37680737386538686b782b7b38797b67386b276))).map Grid.toRows)
private def box30657_6_gram5_run0 : Option (Grid 12) := box30657_6_gram5_run0Rows.map Grid.ofRows
private theorem box30657_6_gram5_run0_eq : (box30657_6_gram4_left.bind (run row30657Orientation.signs 23 0xb073607370b2b07370b2b07370b2b07370b2a072b073b0727082b37680737386538686b782b7b38797b67386b276)) = box30657_6_gram5_run0 := by decide +kernel

private theorem box30657_6_gram5_run : box30657_6_gram4_left.bind (run row30657Orientation.signs 23 0xb073607370b2b07370b2b07370b2b07370b2a072b073b0727082b37680737386538686b782b7b38797b67386b276) = box30657_6_gram5_run0 :=
  box30657_6_gram5_run0_eq

private def box30657_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_6_gram5_run0 0 0 6 7 (96853404766917) false).map Grid.toRows)
private def box30657_6_gram5_left : Option (Grid 12) := box30657_6_gram5_leftRows.map Grid.ofRows
private theorem box30657_6_gram5_left_eq : splitChild? row30657Orientation.signs box30657_6_gram5_run0 0 0 6 7 (96853404766917) false = box30657_6_gram5_left := by decide +kernel

private def box30657_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_6_gram5_run0 0 0 6 7 (96853404766917) true).map Grid.toRows)
private def box30657_6_gram5_right : Option (Grid 12) := box30657_6_gram5_rightRows.map Grid.ofRows
private theorem box30657_6_gram5_right_eq : splitChild? row30657Orientation.signs box30657_6_gram5_run0 0 0 6 7 (96853404766917) true = box30657_6_gram5_right := by decide +kernel

private def box30657_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_6_gram5_left.bind (run row30657Orientation.signs 32 0xa0424051a041504150a9a9b695b6b5a65486a165a0656083a07360735073904370b240b2405175ba63b9a3b873b8549898b7a6b786b7a2b742b743a76497b397b097a68797b67386b576b276b073507370b2))).map Grid.toRows)
private def box30657_6_gram6_run0 : Option (Grid 12) := box30657_6_gram6_run0Rows.map Grid.ofRows
private theorem box30657_6_gram6_run0_eq : (box30657_6_gram5_left.bind (run row30657Orientation.signs 32 0xa0424051a041504150a9a9b695b6b5a65486a165a0656083a07360735073904370b240b2405175ba63b9a3b873b8549898b7a6b786b7a2b742b743a76497b397b097a68797b67386b576b276b073507370b2)) = box30657_6_gram6_run0 := by decide +kernel

private def box30657_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_6_gram6_run0.bind (run row30657Orientation.signs 9 0xa0424051a041504150a9a9b695b6b5a65486))).map Grid.toRows)
private def box30657_6_gram6_run32 : Option (Grid 12) := box30657_6_gram6_run32Rows.map Grid.ofRows
private theorem box30657_6_gram6_run32_eq : (box30657_6_gram6_run0.bind (run row30657Orientation.signs 9 0xa0424051a041504150a9a9b695b6b5a65486)) = box30657_6_gram6_run32 := by decide +kernel

private theorem box30657_6_gram6_run : box30657_6_gram5_left.bind (run row30657Orientation.signs 41 0xa0424051a041504150a9a9b695b6b5a65486a165a0656083a07360735073904370b240b2405175ba63b9a3b873b8549898b7a6b786b7a2b742b743a76497b397b097a68797b67386b576b276b073507370b2) = box30657_6_gram6_run32 :=
  run_from_eq row30657Orientation.signs 32 9 0xa0424051a041504150a9a9b695b6b5a65486a165a0656083a07360735073904370b240b2405175ba63b9a3b873b8549898b7a6b786b7a2b742b743a76497b397b097a68797b67386b576b276b073507370b2 box30657_6_gram6_run0_eq (box30657_6_gram6_run32_eq)

def box30657_6_gram6 : Tree 12 := .close 41 0xa0424051a041504150a9a9b695b6b5a65486a165a0656083a07360735073904370b240b2405175ba63b9a3b873b8549898b7a6b786b7a2b742b743a76497b397b097a68797b67386b576b276b073507370b2
private theorem box30657_6_gram6_checked : box30657_6_gram6.checkToFrom row30657Orientation.signs (fun _ => false) box30657_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box30657_6_gram6_run (by decide +kernel)

private def box30657_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_6_gram5_right.bind (run row30657Orientation.signs 32 0xa065a07460745073705370b240b2b072b0627062605240515041532075ba53a932a95287a9b695b6b5a692a652a65486b073507370b240b2532085ba75ba52ba32a9a6b786b742b76497b397b097a687528797b67586b576b27692763276b07350737062))).map Grid.toRows)
private def box30657_6_gram7_run0 : Option (Grid 12) := box30657_6_gram7_run0Rows.map Grid.ofRows
private theorem box30657_6_gram7_run0_eq : (box30657_6_gram5_right.bind (run row30657Orientation.signs 32 0xa065a07460745073705370b240b2b072b0627062605240515041532075ba53a932a95287a9b695b6b5a692a652a65486b073507370b240b2532085ba75ba52ba32a9a6b786b742b76497b397b097a687528797b67586b576b27692763276b07350737062)) = box30657_6_gram7_run0 := by decide +kernel

private def box30657_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_6_gram7_run0.bind (run row30657Orientation.signs 18 0xa065a07460745073705370b240b2b072b0627062605240515041532075ba53a932a95287))).map Grid.toRows)
private def box30657_6_gram7_run32 : Option (Grid 12) := box30657_6_gram7_run32Rows.map Grid.ofRows
private theorem box30657_6_gram7_run32_eq : (box30657_6_gram7_run0.bind (run row30657Orientation.signs 18 0xa065a07460745073705370b240b2b072b0627062605240515041532075ba53a932a95287)) = box30657_6_gram7_run32 := by decide +kernel

private theorem box30657_6_gram7_run : box30657_6_gram5_right.bind (run row30657Orientation.signs 50 0xa065a07460745073705370b240b2b072b0627062605240515041532075ba53a932a95287a9b695b6b5a692a652a65486b073507370b240b2532085ba75ba52ba32a9a6b786b742b76497b397b097a687528797b67586b576b27692763276b07350737062) = box30657_6_gram7_run32 :=
  run_from_eq row30657Orientation.signs 32 18 0xa065a07460745073705370b240b2b072b0627062605240515041532075ba53a932a95287a9b695b6b5a692a652a65486b073507370b240b2532085ba75ba52ba32a9a6b786b742b76497b397b097a687528797b67586b576b27692763276b07350737062 box30657_6_gram7_run0_eq (box30657_6_gram7_run32_eq)

def box30657_6_gram7 : Tree 12 := .close 50 0xa065a07460745073705370b240b2b072b0627062605240515041532075ba53a932a95287a9b695b6b5a692a652a65486b073507370b240b2532085ba75ba52ba32a9a6b786b742b76497b397b097a687528797b67586b576b27692763276b07350737062
private theorem box30657_6_gram7_checked : box30657_6_gram7.checkToFrom row30657Orientation.signs (fun _ => false) box30657_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box30657_6_gram7_run (by decide +kernel)

def box30657_6_gram5 : Tree 12 := .split 23 0xb073607370b2b07370b2b07370b2b07370b2a072b073b0727082b37680737386538686b782b7b38797b67386b276 6 7 (96853404766917) box30657_6_gram6 box30657_6_gram7
private theorem box30657_6_gram5_checked : box30657_6_gram5.checkToFrom row30657Orientation.signs (fun _ => false) box30657_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box30657_6_gram5_run box30657_6_gram5_left_eq box30657_6_gram5_right_eq box30657_6_gram6_checked box30657_6_gram7_checked

private def box30657_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_6_gram4_right.bind (run row30657Orientation.signs 32 0xa4212130312042b721b7318681a56185817571b4b174a1747162b261213063a932a9a38631868176b1a56185817571b4b174a1747162213063a932a931a6a386b1a56185a1758175a9b27162213063a932a9a6b7a9b692a631a6a386a685768561858675a1758175618485ba75ba63a9a6b764b7b576))).map Grid.toRows)
private def box30657_6_gram8_run0 : Option (Grid 12) := box30657_6_gram8_run0Rows.map Grid.ofRows
private theorem box30657_6_gram8_run0_eq : (box30657_6_gram4_right.bind (run row30657Orientation.signs 32 0xa4212130312042b721b7318681a56185817571b4b174a1747162b261213063a932a9a38631868176b1a56185817571b4b174a1747162213063a932a931a6a386b1a56185a1758175a9b27162213063a932a9a6b7a9b692a631a6a386a685768561858675a1758175618485ba75ba63a9a6b764b7b576)) = box30657_6_gram8_run0 := by decide +kernel

private def box30657_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_6_gram8_run0.bind (run row30657Orientation.signs 27 0xa4212130312042b721b7318681a56185817571b4b174a1747162b261213063a932a9a38631868176b1a56185817571b4b174a1747162))).map Grid.toRows)
private def box30657_6_gram8_run32 : Option (Grid 12) := box30657_6_gram8_run32Rows.map Grid.ofRows
private theorem box30657_6_gram8_run32_eq : (box30657_6_gram8_run0.bind (run row30657Orientation.signs 27 0xa4212130312042b721b7318681a56185817571b4b174a1747162b261213063a932a9a38631868176b1a56185817571b4b174a1747162)) = box30657_6_gram8_run32 := by decide +kernel

private theorem box30657_6_gram8_run : box30657_6_gram4_right.bind (run row30657Orientation.signs 59 0xa4212130312042b721b7318681a56185817571b4b174a1747162b261213063a932a9a38631868176b1a56185817571b4b174a1747162213063a932a931a6a386b1a56185a1758175a9b27162213063a932a9a6b7a9b692a631a6a386a685768561858675a1758175618485ba75ba63a9a6b764b7b576) = box30657_6_gram8_run32 :=
  run_from_eq row30657Orientation.signs 32 27 0xa4212130312042b721b7318681a56185817571b4b174a1747162b261213063a932a9a38631868176b1a56185817571b4b174a1747162213063a932a931a6a386b1a56185a1758175a9b27162213063a932a9a6b7a9b692a631a6a386a685768561858675a1758175618485ba75ba63a9a6b764b7b576 box30657_6_gram8_run0_eq (box30657_6_gram8_run32_eq)

def box30657_6_gram8 : Tree 12 := .close 59 0xa4212130312042b721b7318681a56185817571b4b174a1747162b261213063a932a9a38631868176b1a56185817571b4b174a1747162213063a932a931a6a386b1a56185a1758175a9b27162213063a932a9a6b7a9b692a631a6a386a685768561858675a1758175618485ba75ba63a9a6b764b7b576
private theorem box30657_6_gram8_checked : box30657_6_gram8.checkToFrom row30657Orientation.signs (fun _ => false) box30657_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box30657_6_gram8_run (by decide +kernel)

def box30657_6_gram4 : Tree 12 := .split 1 0x7586 6 7 (112211264103105) box30657_6_gram5 box30657_6_gram8
private theorem box30657_6_gram4_checked : box30657_6_gram4.checkToFrom row30657Orientation.signs (fun _ => false) box30657_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box30657_6_gram4_run box30657_6_gram4_left_eq box30657_6_gram4_right_eq box30657_6_gram5_checked box30657_6_gram8_checked

def box30657_6_gram0 : Tree 12 := .split 14 0x8174b07284a7a28771a47082a4b782b782ba73a9a4b842b753967685 6 7 (81495545430729) box30657_6_gram1 box30657_6_gram4
private theorem box30657_6_gram0_checked : box30657_6_gram0.checkToFrom row30657Orientation.signs (fun _ => false) box30657_6_start = true :=
  Tree.checkToFrom_split_eq box30657_6_gram0_run box30657_6_gram0_left_eq box30657_6_gram0_right_eq box30657_6_gram1_checked box30657_6_gram4_checked

def box30657_6 : CoherenceTree 12 := .box box30657_6_gram0

theorem box30657_6_checked : box30657_6.withAngles row30657Pattern row30657Orientation.signs row30657Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30657Pattern) (s := row30657Orientation.signs) (cuts := row30657Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box30657_6_gram0)
    box30657_6_start_eq box30657_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
