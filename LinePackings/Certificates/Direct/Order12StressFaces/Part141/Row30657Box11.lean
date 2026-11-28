module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30657 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30657_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30657Pattern row30657Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box30657_11_start : Option (Grid 12) := box30657_11_startRows.map Grid.ofRows
private theorem box30657_11_start_eq : (some (angleStart row30657Pattern row30657Cuts (207851678114774, 208221114021707))) = box30657_11_start := by decide +kernel

private def box30657_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_11_start.bind (run row30657Orientation.signs 11 0x817484a7a287a4b782b782ba73a9a4b85396a6857685))).map Grid.toRows)
private def box30657_11_gram0_run0 : Option (Grid 12) := box30657_11_gram0_run0Rows.map Grid.ofRows
private theorem box30657_11_gram0_run0_eq : (box30657_11_start.bind (run row30657Orientation.signs 11 0x817484a7a287a4b782b782ba73a9a4b85396a6857685)) = box30657_11_gram0_run0 := by decide +kernel

private theorem box30657_11_gram0_run : box30657_11_start.bind (run row30657Orientation.signs 11 0x817484a7a287a4b782b782ba73a9a4b85396a6857685) = box30657_11_gram0_run0 :=
  box30657_11_gram0_run0_eq

private def box30657_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_11_gram0_run0 0 0 6 7 (80868708554103) false).map Grid.toRows)
private def box30657_11_gram0_left : Option (Grid 12) := box30657_11_gram0_leftRows.map Grid.ofRows
private theorem box30657_11_gram0_left_eq : splitChild? row30657Orientation.signs box30657_11_gram0_run0 0 0 6 7 (80868708554103) false = box30657_11_gram0_left := by decide +kernel

private def box30657_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_11_gram0_run0 0 0 6 7 (80868708554103) true).map Grid.toRows)
private def box30657_11_gram0_right : Option (Grid 12) := box30657_11_gram0_rightRows.map Grid.ofRows
private theorem box30657_11_gram0_right_eq : splitChild? row30657Orientation.signs box30657_11_gram0_run0 0 0 6 7 (80868708554103) true = box30657_11_gram0_right := by decide +kernel

private theorem box30657_11_gram1_run : box30657_11_gram0_left.bind (run row30657Orientation.signs 0 0x0) = box30657_11_gram0_left :=
  run_from_zero row30657Orientation.signs 0 box30657_11_gram0_left

private def box30657_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_11_gram0_left 0 0 6 7 (53182339479600) false).map Grid.toRows)
private def box30657_11_gram1_left : Option (Grid 12) := box30657_11_gram1_leftRows.map Grid.ofRows
private theorem box30657_11_gram1_left_eq : splitChild? row30657Orientation.signs box30657_11_gram0_left 0 0 6 7 (53182339479600) false = box30657_11_gram1_left := by decide +kernel

private def box30657_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_11_gram0_left 0 0 6 7 (53182339479600) true).map Grid.toRows)
private def box30657_11_gram1_right : Option (Grid 12) := box30657_11_gram1_rightRows.map Grid.ofRows
private theorem box30657_11_gram1_right_eq : splitChild? row30657Orientation.signs box30657_11_gram0_left 0 0 6 7 (53182339479600) true = box30657_11_gram1_right := by decide +kernel

private def box30657_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_11_gram1_left.bind (run row30657Orientation.signs 9 0x639797b67396769363b7639797b67386b376))).map Grid.toRows)
private def box30657_11_gram2_run0 : Option (Grid 12) := box30657_11_gram2_run0Rows.map Grid.ofRows
private theorem box30657_11_gram2_run0_eq : (box30657_11_gram1_left.bind (run row30657Orientation.signs 9 0x639797b67396769363b7639797b67386b376)) = box30657_11_gram2_run0 := by decide +kernel

private theorem box30657_11_gram2_run : box30657_11_gram1_left.bind (run row30657Orientation.signs 9 0x639797b67396769363b7639797b67386b376) = box30657_11_gram2_run0 :=
  box30657_11_gram2_run0_eq

def box30657_11_gram2 : Tree 12 := .close 9 0x639797b67396769363b7639797b67386b376
private theorem box30657_11_gram2_checked : box30657_11_gram2.checkToFrom row30657Orientation.signs (fun _ => false) box30657_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box30657_11_gram2_run (by decide +kernel)

private def box30657_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_11_gram1_right.bind (run row30657Orientation.signs 17 0x63b9a3b8b37663b9b37671a4a07275baa9b6b5a67386a1657082a6b786b782b7b276))).map Grid.toRows)
private def box30657_11_gram3_run0 : Option (Grid 12) := box30657_11_gram3_run0Rows.map Grid.ofRows
private theorem box30657_11_gram3_run0_eq : (box30657_11_gram1_right.bind (run row30657Orientation.signs 17 0x63b9a3b8b37663b9b37671a4a07275baa9b6b5a67386a1657082a6b786b782b7b276)) = box30657_11_gram3_run0 := by decide +kernel

private theorem box30657_11_gram3_run : box30657_11_gram1_right.bind (run row30657Orientation.signs 17 0x63b9a3b8b37663b9b37671a4a07275baa9b6b5a67386a1657082a6b786b782b7b276) = box30657_11_gram3_run0 :=
  box30657_11_gram3_run0_eq

private def box30657_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_11_gram3_run0 0 0 6 7 (67025524016851) false).map Grid.toRows)
private def box30657_11_gram3_left : Option (Grid 12) := box30657_11_gram3_leftRows.map Grid.ofRows
private theorem box30657_11_gram3_left_eq : splitChild? row30657Orientation.signs box30657_11_gram3_run0 0 0 6 7 (67025524016851) false = box30657_11_gram3_left := by decide +kernel

private def box30657_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_11_gram3_run0 0 0 6 7 (67025524016851) true).map Grid.toRows)
private def box30657_11_gram3_right : Option (Grid 12) := box30657_11_gram3_rightRows.map Grid.ofRows
private theorem box30657_11_gram3_right_eq : splitChild? row30657Orientation.signs box30657_11_gram3_run0 0 0 6 7 (67025524016851) true = box30657_11_gram3_right := by decide +kernel

private def box30657_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_11_gram3_left.bind (run row30657Orientation.signs 32 0x20b7b07670949074b07370b290a24051504150a9a9b695b6b5a6b29654869276a09592a390a3b083a073807350737082706285a953a9a3b873b898b7a6b786b782b732b76497b39797b695b6b576b27697a3608380739863))).map Grid.toRows)
private def box30657_11_gram4_run0 : Option (Grid 12) := box30657_11_gram4_run0Rows.map Grid.ofRows
private theorem box30657_11_gram4_run0_eq : (box30657_11_gram3_left.bind (run row30657Orientation.signs 32 0x20b7b07670949074b07370b290a24051504150a9a9b695b6b5a6b29654869276a09592a390a3b083a073807350737082706285a953a9a3b873b898b7a6b786b782b732b76497b39797b695b6b576b27697a3608380739863)) = box30657_11_gram4_run0 := by decide +kernel

private def box30657_11_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_11_gram4_run0.bind (run row30657Orientation.signs 12 0x20b7b07670949074b07370b290a24051504150a9a9b695b6))).map Grid.toRows)
private def box30657_11_gram4_run32 : Option (Grid 12) := box30657_11_gram4_run32Rows.map Grid.ofRows
private theorem box30657_11_gram4_run32_eq : (box30657_11_gram4_run0.bind (run row30657Orientation.signs 12 0x20b7b07670949074b07370b290a24051504150a9a9b695b6)) = box30657_11_gram4_run32 := by decide +kernel

private theorem box30657_11_gram4_run : box30657_11_gram3_left.bind (run row30657Orientation.signs 44 0x20b7b07670949074b07370b290a24051504150a9a9b695b6b5a6b29654869276a09592a390a3b083a073807350737082706285a953a9a3b873b898b7a6b786b782b732b76497b39797b695b6b576b27697a3608380739863) = box30657_11_gram4_run32 :=
  run_from_eq row30657Orientation.signs 32 12 0x20b7b07670949074b07370b290a24051504150a9a9b695b6b5a6b29654869276a09592a390a3b083a073807350737082706285a953a9a3b873b898b7a6b786b782b732b76497b39797b695b6b576b27697a3608380739863 box30657_11_gram4_run0_eq (box30657_11_gram4_run32_eq)

def box30657_11_gram4 : Tree 12 := .close 44 0x20b7b07670949074b07370b290a24051504150a9a9b695b6b5a6b29654869276a09592a390a3b083a073807350737082706285a953a9a3b873b898b7a6b786b782b732b76497b39797b695b6b576b27697a3608380739863
private theorem box30657_11_gram4_checked : box30657_11_gram4.checkToFrom row30657Orientation.signs (fun _ => false) box30657_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box30657_11_gram4_run (by decide +kernel)

private def box30657_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_11_gram3_right.bind (run row30657Orientation.signs 32 0x607470b260724051504154867094b0735073904370b240b24051534185ba75ba53a943a76497a9b695b6b5a654867386317597a3b07350737082706285ba75ba63b953a9a3b873b8a6b786b782b742b76497b39797b695b6b576b27697a360838073))).map Grid.toRows)
private def box30657_11_gram5_run0 : Option (Grid 12) := box30657_11_gram5_run0Rows.map Grid.ofRows
private theorem box30657_11_gram5_run0_eq : (box30657_11_gram3_right.bind (run row30657Orientation.signs 32 0x607470b260724051504154867094b0735073904370b240b24051534185ba75ba53a943a76497a9b695b6b5a654867386317597a3b07350737082706285ba75ba63b953a9a3b873b8a6b786b782b742b76497b39797b695b6b576b27697a360838073)) = box30657_11_gram5_run0 := by decide +kernel

private def box30657_11_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_11_gram5_run0.bind (run row30657Orientation.signs 17 0x607470b260724051504154867094b0735073904370b240b24051534185ba75ba53a9))).map Grid.toRows)
private def box30657_11_gram5_run32 : Option (Grid 12) := box30657_11_gram5_run32Rows.map Grid.ofRows
private theorem box30657_11_gram5_run32_eq : (box30657_11_gram5_run0.bind (run row30657Orientation.signs 17 0x607470b260724051504154867094b0735073904370b240b24051534185ba75ba53a9)) = box30657_11_gram5_run32 := by decide +kernel

private theorem box30657_11_gram5_run : box30657_11_gram3_right.bind (run row30657Orientation.signs 49 0x607470b260724051504154867094b0735073904370b240b24051534185ba75ba53a943a76497a9b695b6b5a654867386317597a3b07350737082706285ba75ba63b953a9a3b873b8a6b786b782b742b76497b39797b695b6b576b27697a360838073) = box30657_11_gram5_run32 :=
  run_from_eq row30657Orientation.signs 32 17 0x607470b260724051504154867094b0735073904370b240b24051534185ba75ba53a943a76497a9b695b6b5a654867386317597a3b07350737082706285ba75ba63b953a9a3b873b8a6b786b782b742b76497b39797b695b6b576b27697a360838073 box30657_11_gram5_run0_eq (box30657_11_gram5_run32_eq)

def box30657_11_gram5 : Tree 12 := .close 49 0x607470b260724051504154867094b0735073904370b240b24051534185ba75ba53a943a76497a9b695b6b5a654867386317597a3b07350737082706285ba75ba63b953a9a3b873b8a6b786b782b742b76497b39797b695b6b576b27697a360838073
private theorem box30657_11_gram5_checked : box30657_11_gram5.checkToFrom row30657Orientation.signs (fun _ => false) box30657_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box30657_11_gram5_run (by decide +kernel)

def box30657_11_gram3 : Tree 12 := .split 17 0x63b9a3b8b37663b9b37671a4a07275baa9b6b5a67386a1657082a6b786b782b7b276 6 7 (67025524016851) box30657_11_gram4 box30657_11_gram5
private theorem box30657_11_gram3_checked : box30657_11_gram3.checkToFrom row30657Orientation.signs (fun _ => false) box30657_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box30657_11_gram3_run box30657_11_gram3_left_eq box30657_11_gram3_right_eq box30657_11_gram4_checked box30657_11_gram5_checked

def box30657_11_gram1 : Tree 12 := .split 0 0x0 6 7 (53182339479600) box30657_11_gram2 box30657_11_gram3
private theorem box30657_11_gram1_checked : box30657_11_gram1.checkToFrom row30657Orientation.signs (fun _ => false) box30657_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box30657_11_gram1_run box30657_11_gram1_left_eq box30657_11_gram1_right_eq box30657_11_gram2_checked box30657_11_gram3_checked

private theorem box30657_11_gram6_run : box30657_11_gram0_right.bind (run row30657Orientation.signs 0 0x0) = box30657_11_gram0_right :=
  run_from_zero row30657Orientation.signs 0 box30657_11_gram0_right

private def box30657_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_11_gram0_right 0 0 6 7 (108555077628606) false).map Grid.toRows)
private def box30657_11_gram6_left : Option (Grid 12) := box30657_11_gram6_leftRows.map Grid.ofRows
private theorem box30657_11_gram6_left_eq : splitChild? row30657Orientation.signs box30657_11_gram0_right 0 0 6 7 (108555077628606) false = box30657_11_gram6_left := by decide +kernel

private def box30657_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_11_gram0_right 0 0 6 7 (108555077628606) true).map Grid.toRows)
private def box30657_11_gram6_right : Option (Grid 12) := box30657_11_gram6_rightRows.map Grid.ofRows
private theorem box30657_11_gram6_right_eq : splitChild? row30657Orientation.signs box30657_11_gram0_right 0 0 6 7 (108555077628606) true = box30657_11_gram6_right := by decide +kernel

private def box30657_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_11_gram6_left.bind (run row30657Orientation.signs 8 0xb072a287a9b67082a6b786b782b7b276))).map Grid.toRows)
private def box30657_11_gram7_run0 : Option (Grid 12) := box30657_11_gram7_run0Rows.map Grid.ofRows
private theorem box30657_11_gram7_run0_eq : (box30657_11_gram6_left.bind (run row30657Orientation.signs 8 0xb072a287a9b67082a6b786b782b7b276)) = box30657_11_gram7_run0 := by decide +kernel

private theorem box30657_11_gram7_run : box30657_11_gram6_left.bind (run row30657Orientation.signs 8 0xb072a287a9b67082a6b786b782b7b276) = box30657_11_gram7_run0 :=
  box30657_11_gram7_run0_eq

private def box30657_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_11_gram7_run0 0 0 6 7 (94711893091354) false).map Grid.toRows)
private def box30657_11_gram7_left : Option (Grid 12) := box30657_11_gram7_leftRows.map Grid.ofRows
private theorem box30657_11_gram7_left_eq : splitChild? row30657Orientation.signs box30657_11_gram7_run0 0 0 6 7 (94711893091354) false = box30657_11_gram7_left := by decide +kernel

private def box30657_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_11_gram7_run0 0 0 6 7 (94711893091354) true).map Grid.toRows)
private def box30657_11_gram7_right : Option (Grid 12) := box30657_11_gram7_rightRows.map Grid.ofRows
private theorem box30657_11_gram7_right_eq : splitChild? row30657Orientation.signs box30657_11_gram7_run0 0 0 6 7 (94711893091354) true = box30657_11_gram7_right := by decide +kernel

private def box30657_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_11_gram7_left.bind (run row30657Orientation.signs 32 0xa042a032405150413270541050a9a0957094907490a3a07370b240b2b0a290a2405154863276a065b073a0736073507370b2a07285ba75ba53a9a287a9b695b6b5a6738653866083b073708263b973b8a6b786b782b742b76497b39797b6b276))).map Grid.toRows)
private def box30657_11_gram8_run0 : Option (Grid 12) := box30657_11_gram8_run0Rows.map Grid.ofRows
private theorem box30657_11_gram8_run0_eq : (box30657_11_gram7_left.bind (run row30657Orientation.signs 32 0xa042a032405150413270541050a9a0957094907490a3a07370b240b2b0a290a2405154863276a065b073a0736073507370b2a07285ba75ba53a9a287a9b695b6b5a6738653866083b073708263b973b8a6b786b782b742b76497b39797b6b276)) = box30657_11_gram8_run0 := by decide +kernel

private def box30657_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_11_gram8_run0.bind (run row30657Orientation.signs 16 0xa042a032405150413270541050a9a0957094907490a3a07370b240b2b0a290a2))).map Grid.toRows)
private def box30657_11_gram8_run32 : Option (Grid 12) := box30657_11_gram8_run32Rows.map Grid.ofRows
private theorem box30657_11_gram8_run32_eq : (box30657_11_gram8_run0.bind (run row30657Orientation.signs 16 0xa042a032405150413270541050a9a0957094907490a3a07370b240b2b0a290a2)) = box30657_11_gram8_run32 := by decide +kernel

private theorem box30657_11_gram8_run : box30657_11_gram7_left.bind (run row30657Orientation.signs 48 0xa042a032405150413270541050a9a0957094907490a3a07370b240b2b0a290a2405154863276a065b073a0736073507370b2a07285ba75ba53a9a287a9b695b6b5a6738653866083b073708263b973b8a6b786b782b742b76497b39797b6b276) = box30657_11_gram8_run32 :=
  run_from_eq row30657Orientation.signs 32 16 0xa042a032405150413270541050a9a0957094907490a3a07370b240b2b0a290a2405154863276a065b073a0736073507370b2a07285ba75ba53a9a287a9b695b6b5a6738653866083b073708263b973b8a6b786b782b742b76497b39797b6b276 box30657_11_gram8_run0_eq (box30657_11_gram8_run32_eq)

def box30657_11_gram8 : Tree 12 := .close 48 0xa042a032405150413270541050a9a0957094907490a3a07370b240b2b0a290a2405154863276a065b073a0736073507370b2a07285ba75ba53a9a287a9b695b6b5a6738653866083b073708263b973b8a6b786b782b742b76497b39797b6b276
private theorem box30657_11_gram8_checked : box30657_11_gram8.checkToFrom row30657Orientation.signs (fun _ => false) box30657_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box30657_11_gram8_run (by decide +kernel)

private def box30657_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_11_gram7_right.bind (run row30657Orientation.signs 32 0x21b7b19661a5719591757194b174a17491747162213091a5b175a17561753175719471622130532091a561a5a17531755073716270622130532032a9a386738653866175317571946073507370b2532063a932a95287a3867386538691a561a5a175b073507370b285ba75ba63a953a9a9b695b6b5a692a652a6a3867386b073708263a9a6b786b782b7b397528797b675867386b276))).map Grid.toRows)
private def box30657_11_gram9_run0 : Option (Grid 12) := box30657_11_gram9_run0Rows.map Grid.ofRows
private theorem box30657_11_gram9_run0_eq : (box30657_11_gram7_right.bind (run row30657Orientation.signs 32 0x21b7b19661a5719591757194b174a17491747162213091a5b175a17561753175719471622130532091a561a5a17531755073716270622130532032a9a386738653866175317571946073507370b2532063a932a95287a3867386538691a561a5a175b073507370b285ba75ba63a953a9a9b695b6b5a692a652a6a3867386b073708263a9a6b786b782b7b397528797b675867386b276)) = box30657_11_gram9_run0 := by decide +kernel

private def box30657_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_11_gram9_run0.bind (run row30657Orientation.signs 32 0x21b7b19661a5719591757194b174a17491747162213091a5b175a17561753175719471622130532091a561a5a17531755073716270622130532032a9a386738653866175317571946073507370b2532063a932a95287))).map Grid.toRows)
private def box30657_11_gram9_run32 : Option (Grid 12) := box30657_11_gram9_run32Rows.map Grid.ofRows
private theorem box30657_11_gram9_run32_eq : (box30657_11_gram9_run0.bind (run row30657Orientation.signs 32 0x21b7b19661a5719591757194b174a17491747162213091a5b175a17561753175719471622130532091a561a5a17531755073716270622130532032a9a386738653866175317571946073507370b2532063a932a95287)) = box30657_11_gram9_run32 := by decide +kernel

private def box30657_11_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_11_gram9_run32.bind (run row30657Orientation.signs 11 0x21b7b19661a5719591757194b174a174917471622130))).map Grid.toRows)
private def box30657_11_gram9_run64 : Option (Grid 12) := box30657_11_gram9_run64Rows.map Grid.ofRows
private theorem box30657_11_gram9_run64_eq : (box30657_11_gram9_run32.bind (run row30657Orientation.signs 11 0x21b7b19661a5719591757194b174a174917471622130)) = box30657_11_gram9_run64 := by decide +kernel

private theorem box30657_11_gram9_run : box30657_11_gram7_right.bind (run row30657Orientation.signs 75 0x21b7b19661a5719591757194b174a17491747162213091a5b175a17561753175719471622130532091a561a5a17531755073716270622130532032a9a386738653866175317571946073507370b2532063a932a95287a3867386538691a561a5a175b073507370b285ba75ba63a953a9a9b695b6b5a692a652a6a3867386b073708263a9a6b786b782b7b397528797b675867386b276) = box30657_11_gram9_run64 :=
  run_from_eq row30657Orientation.signs 32 43 0x21b7b19661a5719591757194b174a17491747162213091a5b175a17561753175719471622130532091a561a5a17531755073716270622130532032a9a386738653866175317571946073507370b2532063a932a95287a3867386538691a561a5a175b073507370b285ba75ba63a953a9a9b695b6b5a692a652a6a3867386b073708263a9a6b786b782b7b397528797b675867386b276 box30657_11_gram9_run0_eq (run_from_eq row30657Orientation.signs 32 11 0x21b7b19661a5719591757194b174a17491747162213091a5b175a17561753175719471622130532091a561a5a17531755073716270622130532032a9a386738653866175317571946073507370b2532063a932a95287 box30657_11_gram9_run32_eq (box30657_11_gram9_run64_eq))

def box30657_11_gram9 : Tree 12 := .close 75 0x21b7b19661a5719591757194b174a17491747162213091a5b175a17561753175719471622130532091a561a5a17531755073716270622130532032a9a386738653866175317571946073507370b2532063a932a95287a3867386538691a561a5a175b073507370b285ba75ba63a953a9a9b695b6b5a692a652a6a3867386b073708263a9a6b786b782b7b397528797b675867386b276
private theorem box30657_11_gram9_checked : box30657_11_gram9.checkToFrom row30657Orientation.signs (fun _ => false) box30657_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box30657_11_gram9_run (by decide +kernel)

def box30657_11_gram7 : Tree 12 := .split 8 0xb072a287a9b67082a6b786b782b7b276 6 7 (94711893091354) box30657_11_gram8 box30657_11_gram9
private theorem box30657_11_gram7_checked : box30657_11_gram7.checkToFrom row30657Orientation.signs (fun _ => false) box30657_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box30657_11_gram7_run box30657_11_gram7_left_eq box30657_11_gram7_right_eq box30657_11_gram8_checked box30657_11_gram9_checked

private def box30657_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_11_gram6_right.bind (run row30657Orientation.signs 32 0x82b743a7318681767385618560837162b2612130532063a93186817661858065b174507360a28072716270622130532032a960a981a6a3867386538631868176a0957385618590a3a0735073716270622130532063a932a960a981a6a3867386538631868176a0957385618590a37162a03232a02130532063a931868176b1a5a0956185817590a3a0927162a0515021213081a631a661858175a17490a37162a0515021213031a6a38691a56185a17581757162213063a932a931a6a3866185a175816361858175817490637162213063a932a9a9b698a692a631a6a38653866185a175817571b463a9a6b75287a9b6a386a68576858675b175618485ba75ba63a9a6b764b795b67586b576))).map Grid.toRows)
private def box30657_11_gram10_run0 : Option (Grid 12) := box30657_11_gram10_run0Rows.map Grid.ofRows
private theorem box30657_11_gram10_run0_eq : (box30657_11_gram6_right.bind (run row30657Orientation.signs 32 0x82b743a7318681767385618560837162b2612130532063a93186817661858065b174507360a28072716270622130532032a960a981a6a3867386538631868176a0957385618590a3a0735073716270622130532063a932a960a981a6a3867386538631868176a0957385618590a37162a03232a02130532063a931868176b1a5a0956185817590a3a0927162a0515021213081a631a661858175a17490a37162a0515021213031a6a38691a56185a17581757162213063a932a931a6a3866185a175816361858175817490637162213063a932a9a9b698a692a631a6a38653866185a175817571b463a9a6b75287a9b6a386a68576858675b175618485ba75ba63a9a6b764b795b67586b576)) = box30657_11_gram10_run0 := by decide +kernel

private def box30657_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_11_gram10_run0.bind (run row30657Orientation.signs 32 0x82b743a7318681767385618560837162b2612130532063a93186817661858065b174507360a28072716270622130532032a960a981a6a3867386538631868176a0957385618590a3a0735073716270622130532063a932a960a981a6a3867386538631868176a0957385618590a37162a03232a02130532063a931868176b1a5a0956185817590a3a0927162a0515021213081a631a661858175a17490a37162a0515021213031a6a38691a56185a17581757162213063a932a931a6a3866185a17581636185817581749063))).map Grid.toRows)
private def box30657_11_gram10_run32 : Option (Grid 12) := box30657_11_gram10_run32Rows.map Grid.ofRows
private theorem box30657_11_gram10_run32_eq : (box30657_11_gram10_run0.bind (run row30657Orientation.signs 32 0x82b743a7318681767385618560837162b2612130532063a93186817661858065b174507360a28072716270622130532032a960a981a6a3867386538631868176a0957385618590a3a0735073716270622130532063a932a960a981a6a3867386538631868176a0957385618590a37162a03232a02130532063a931868176b1a5a0956185817590a3a0927162a0515021213081a631a661858175a17490a37162a0515021213031a6a38691a56185a17581757162213063a932a931a6a3866185a17581636185817581749063)) = box30657_11_gram10_run32 := by decide +kernel

private def box30657_11_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_11_gram10_run32.bind (run row30657Orientation.signs 32 0x82b743a7318681767385618560837162b2612130532063a93186817661858065b174507360a28072716270622130532032a960a981a6a3867386538631868176a0957385618590a3a0735073716270622130532063a932a960a981a6a3867386538631868176a0957385618590a37162a03232a02130532063a931868176b1a5a0956185817590a3a0927162))).map Grid.toRows)
private def box30657_11_gram10_run64 : Option (Grid 12) := box30657_11_gram10_run64Rows.map Grid.ofRows
private theorem box30657_11_gram10_run64_eq : (box30657_11_gram10_run32.bind (run row30657Orientation.signs 32 0x82b743a7318681767385618560837162b2612130532063a93186817661858065b174507360a28072716270622130532032a960a981a6a3867386538631868176a0957385618590a3a0735073716270622130532063a932a960a981a6a3867386538631868176a0957385618590a37162a03232a02130532063a931868176b1a5a0956185817590a3a0927162)) = box30657_11_gram10_run64 := by decide +kernel

private def box30657_11_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_11_gram10_run64.bind (run row30657Orientation.signs 32 0x82b743a7318681767385618560837162b2612130532063a93186817661858065b174507360a28072716270622130532032a960a981a6a3867386538631868176a0957385618590a3a0735073))).map Grid.toRows)
private def box30657_11_gram10_run96 : Option (Grid 12) := box30657_11_gram10_run96Rows.map Grid.ofRows
private theorem box30657_11_gram10_run96_eq : (box30657_11_gram10_run64.bind (run row30657Orientation.signs 32 0x82b743a7318681767385618560837162b2612130532063a93186817661858065b174507360a28072716270622130532032a960a981a6a3867386538631868176a0957385618590a3a0735073)) = box30657_11_gram10_run96 := by decide +kernel

private def box30657_11_gram10_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_11_gram10_run96.bind (run row30657Orientation.signs 6 0x82b743a73186817673856185))).map Grid.toRows)
private def box30657_11_gram10_run128 : Option (Grid 12) := box30657_11_gram10_run128Rows.map Grid.ofRows
private theorem box30657_11_gram10_run128_eq : (box30657_11_gram10_run96.bind (run row30657Orientation.signs 6 0x82b743a73186817673856185)) = box30657_11_gram10_run128 := by decide +kernel

private theorem box30657_11_gram10_run : box30657_11_gram6_right.bind (run row30657Orientation.signs 134 0x82b743a7318681767385618560837162b2612130532063a93186817661858065b174507360a28072716270622130532032a960a981a6a3867386538631868176a0957385618590a3a0735073716270622130532063a932a960a981a6a3867386538631868176a0957385618590a37162a03232a02130532063a931868176b1a5a0956185817590a3a0927162a0515021213081a631a661858175a17490a37162a0515021213031a6a38691a56185a17581757162213063a932a931a6a3866185a175816361858175817490637162213063a932a9a9b698a692a631a6a38653866185a175817571b463a9a6b75287a9b6a386a68576858675b175618485ba75ba63a9a6b764b795b67586b576) = box30657_11_gram10_run128 :=
  run_from_eq row30657Orientation.signs 32 102 0x82b743a7318681767385618560837162b2612130532063a93186817661858065b174507360a28072716270622130532032a960a981a6a3867386538631868176a0957385618590a3a0735073716270622130532063a932a960a981a6a3867386538631868176a0957385618590a37162a03232a02130532063a931868176b1a5a0956185817590a3a0927162a0515021213081a631a661858175a17490a37162a0515021213031a6a38691a56185a17581757162213063a932a931a6a3866185a175816361858175817490637162213063a932a9a9b698a692a631a6a38653866185a175817571b463a9a6b75287a9b6a386a68576858675b175618485ba75ba63a9a6b764b795b67586b576 box30657_11_gram10_run0_eq (run_from_eq row30657Orientation.signs 32 70 0x82b743a7318681767385618560837162b2612130532063a93186817661858065b174507360a28072716270622130532032a960a981a6a3867386538631868176a0957385618590a3a0735073716270622130532063a932a960a981a6a3867386538631868176a0957385618590a37162a03232a02130532063a931868176b1a5a0956185817590a3a0927162a0515021213081a631a661858175a17490a37162a0515021213031a6a38691a56185a17581757162213063a932a931a6a3866185a17581636185817581749063 box30657_11_gram10_run32_eq (run_from_eq row30657Orientation.signs 32 38 0x82b743a7318681767385618560837162b2612130532063a93186817661858065b174507360a28072716270622130532032a960a981a6a3867386538631868176a0957385618590a3a0735073716270622130532063a932a960a981a6a3867386538631868176a0957385618590a37162a03232a02130532063a931868176b1a5a0956185817590a3a0927162 box30657_11_gram10_run64_eq (run_from_eq row30657Orientation.signs 32 6 0x82b743a7318681767385618560837162b2612130532063a93186817661858065b174507360a28072716270622130532032a960a981a6a3867386538631868176a0957385618590a3a0735073 box30657_11_gram10_run96_eq (box30657_11_gram10_run128_eq))))

private def box30657_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_11_gram10_run128 0 0 6 7 (120981292117111) false).map Grid.toRows)
private def box30657_11_gram10_left : Option (Grid 12) := box30657_11_gram10_leftRows.map Grid.ofRows
private theorem box30657_11_gram10_left_eq : splitChild? row30657Orientation.signs box30657_11_gram10_run128 0 0 6 7 (120981292117111) false = box30657_11_gram10_left := by decide +kernel

private def box30657_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_11_gram10_run128 0 0 6 7 (120981292117111) true).map Grid.toRows)
private def box30657_11_gram10_right : Option (Grid 12) := box30657_11_gram10_rightRows.map Grid.ofRows
private theorem box30657_11_gram10_right_eq : splitChild? row30657Orientation.signs box30657_11_gram10_run128 0 0 6 7 (120981292117111) true = box30657_11_gram10_right := by decide +kernel

private def box30657_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_11_gram10_left.bind (run row30657Orientation.signs 31 0x32102187318681956185917581757194917497549853716254812130532032a9a9b782b7a287528797b681a6b27652768176618531945073716270622130))).map Grid.toRows)
private def box30657_11_gram11_run0 : Option (Grid 12) := box30657_11_gram11_run0Rows.map Grid.ofRows
private theorem box30657_11_gram11_run0_eq : (box30657_11_gram10_left.bind (run row30657Orientation.signs 31 0x32102187318681956185917581757194917497549853716254812130532032a9a9b782b7a287528797b681a6b27652768176618531945073716270622130)) = box30657_11_gram11_run0 := by decide +kernel

private theorem box30657_11_gram11_run : box30657_11_gram10_left.bind (run row30657Orientation.signs 31 0x32102187318681956185917581757194917497549853716254812130532032a9a9b782b7a287528797b681a6b27652768176618531945073716270622130) = box30657_11_gram11_run0 :=
  box30657_11_gram11_run0_eq

def box30657_11_gram11 : Tree 12 := .close 31 0x32102187318681956185917581757194917497549853716254812130532032a9a9b782b7a287528797b681a6b27652768176618531945073716270622130
private theorem box30657_11_gram11_checked : box30657_11_gram11.checkToFrom row30657Orientation.signs (fun _ => false) box30657_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box30657_11_gram11_run (by decide +kernel)

private def box30657_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_11_gram10_right.bind (run row30657Orientation.signs 14 0x504140b7b4975497509797b675868675b075976590a3b092b0727062))).map Grid.toRows)
private def box30657_11_gram12_run0 : Option (Grid 12) := box30657_11_gram12_run0Rows.map Grid.ofRows
private theorem box30657_11_gram12_run0_eq : (box30657_11_gram10_right.bind (run row30657Orientation.signs 14 0x504140b7b4975497509797b675868675b075976590a3b092b0727062)) = box30657_11_gram12_run0 := by decide +kernel

private theorem box30657_11_gram12_run : box30657_11_gram10_right.bind (run row30657Orientation.signs 14 0x504140b7b4975497509797b675868675b075976590a3b092b0727062) = box30657_11_gram12_run0 :=
  box30657_11_gram12_run0_eq

def box30657_11_gram12 : Tree 12 := .close 14 0x504140b7b4975497509797b675868675b075976590a3b092b0727062
private theorem box30657_11_gram12_checked : box30657_11_gram12.checkToFrom row30657Orientation.signs (fun _ => false) box30657_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box30657_11_gram12_run (by decide +kernel)

def box30657_11_gram10 : Tree 12 := .split 134 0x82b743a7318681767385618560837162b2612130532063a93186817661858065b174507360a28072716270622130532032a960a981a6a3867386538631868176a0957385618590a3a0735073716270622130532063a932a960a981a6a3867386538631868176a0957385618590a37162a03232a02130532063a931868176b1a5a0956185817590a3a0927162a0515021213081a631a661858175a17490a37162a0515021213031a6a38691a56185a17581757162213063a932a931a6a3866185a175816361858175817490637162213063a932a9a9b698a692a631a6a38653866185a175817571b463a9a6b75287a9b6a386a68576858675b175618485ba75ba63a9a6b764b795b67586b576 6 7 (120981292117111) box30657_11_gram11 box30657_11_gram12
private theorem box30657_11_gram10_checked : box30657_11_gram10.checkToFrom row30657Orientation.signs (fun _ => false) box30657_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box30657_11_gram10_run box30657_11_gram10_left_eq box30657_11_gram10_right_eq box30657_11_gram11_checked box30657_11_gram12_checked

def box30657_11_gram6 : Tree 12 := .split 0 0x0 6 7 (108555077628606) box30657_11_gram7 box30657_11_gram10
private theorem box30657_11_gram6_checked : box30657_11_gram6.checkToFrom row30657Orientation.signs (fun _ => false) box30657_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box30657_11_gram6_run box30657_11_gram6_left_eq box30657_11_gram6_right_eq box30657_11_gram7_checked box30657_11_gram10_checked

def box30657_11_gram0 : Tree 12 := .split 11 0x817484a7a287a4b782b782ba73a9a4b85396a6857685 6 7 (80868708554103) box30657_11_gram1 box30657_11_gram6
private theorem box30657_11_gram0_checked : box30657_11_gram0.checkToFrom row30657Orientation.signs (fun _ => false) box30657_11_start = true :=
  Tree.checkToFrom_split_eq box30657_11_gram0_run box30657_11_gram0_left_eq box30657_11_gram0_right_eq box30657_11_gram1_checked box30657_11_gram6_checked

def box30657_11 : CoherenceTree 12 := .box box30657_11_gram0

theorem box30657_11_checked : box30657_11.withAngles row30657Pattern row30657Orientation.signs row30657Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30657Pattern) (s := row30657Orientation.signs) (cuts := row30657Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box30657_11_gram0)
    box30657_11_start_eq box30657_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
