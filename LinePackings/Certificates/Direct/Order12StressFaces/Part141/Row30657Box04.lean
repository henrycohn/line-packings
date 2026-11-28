module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30657 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30657_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30657Pattern row30657Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box30657_4_start : Option (Grid 12) := box30657_4_startRows.map Grid.ofRows
private theorem box30657_4_start_eq : (some (angleStart row30657Pattern row30657Cuts (205265626766245, 205635062673177))) = box30657_4_start := by decide +kernel

private def box30657_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_4_start.bind (run row30657Orientation.signs 15 0x84a781a7a28771a473b8a4b782b782bab3a973a9a4b842b753967586a685))).map Grid.toRows)
private def box30657_4_gram0_run0 : Option (Grid 12) := box30657_4_gram0_run0Rows.map Grid.ofRows
private theorem box30657_4_gram0_run0_eq : (box30657_4_start.bind (run row30657Orientation.signs 15 0x84a781a7a28771a473b8a4b782b782bab3a973a9a4b842b753967586a685)) = box30657_4_gram0_run0 := by decide +kernel

private theorem box30657_4_gram0_run : box30657_4_start.bind (run row30657Orientation.signs 15 0x84a781a7a28771a473b8a4b782b782bab3a973a9a4b842b753967586a685) = box30657_4_gram0_run0 :=
  box30657_4_gram0_run0_eq

private def box30657_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_4_gram0_run0 0 0 6 7 (81727981199094) false).map Grid.toRows)
private def box30657_4_gram0_left : Option (Grid 12) := box30657_4_gram0_leftRows.map Grid.ofRows
private theorem box30657_4_gram0_left_eq : splitChild? row30657Orientation.signs box30657_4_gram0_run0 0 0 6 7 (81727981199094) false = box30657_4_gram0_left := by decide +kernel

private def box30657_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_4_gram0_run0 0 0 6 7 (81727981199094) true).map Grid.toRows)
private def box30657_4_gram0_right : Option (Grid 12) := box30657_4_gram0_rightRows.map Grid.ofRows
private theorem box30657_4_gram0_right_eq : splitChild? row30657Orientation.signs box30657_4_gram0_run0 0 0 6 7 (81727981199094) true = box30657_4_gram0_right := by decide +kernel

private def box30657_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_4_gram0_left.bind (run row30657Orientation.signs 32 0x20b7b2967094b07492a390a3b042a042405132a050a9a095a06590a36083a073807360735073904370b25341a0415041314063b973b843a7b37675a3b07370b240b2a0724051534163b9a3b873b843a7b376b073507370b263b9a3b873b8b37675a3b07370b2534163b973b843a753864386b376b07370b263b9a3b873b8b376a165b073708275ba63b973b8a6b797b6b5865486b37686b476b4b083807364b7a6877386b3766472))).map Grid.toRows)
private def box30657_4_gram1_run0 : Option (Grid 12) := box30657_4_gram1_run0Rows.map Grid.ofRows
private theorem box30657_4_gram1_run0_eq : (box30657_4_gram0_left.bind (run row30657Orientation.signs 32 0x20b7b2967094b07492a390a3b042a042405132a050a9a095a06590a36083a073807360735073904370b25341a0415041314063b973b843a7b37675a3b07370b240b2a0724051534163b9a3b873b843a7b376b073507370b263b9a3b873b8b37675a3b07370b2534163b973b843a753864386b376b07370b263b9a3b873b8b376a165b073708275ba63b973b8a6b797b6b5865486b37686b476b4b083807364b7a6877386b3766472)) = box30657_4_gram1_run0 := by decide +kernel

private def box30657_4_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_4_gram1_run0.bind (run row30657Orientation.signs 32 0x20b7b2967094b07492a390a3b042a042405132a050a9a095a06590a36083a073807360735073904370b25341a0415041314063b973b843a7b37675a3b07370b240b2a0724051534163b9a3b873b843a7b376b073507370b263b9a3b873b8b37675a3b07370b25341))).map Grid.toRows)
private def box30657_4_gram1_run32 : Option (Grid 12) := box30657_4_gram1_run32Rows.map Grid.ofRows
private theorem box30657_4_gram1_run32_eq : (box30657_4_gram1_run0.bind (run row30657Orientation.signs 32 0x20b7b2967094b07492a390a3b042a042405132a050a9a095a06590a36083a073807360735073904370b25341a0415041314063b973b843a7b37675a3b07370b240b2a0724051534163b9a3b873b843a7b376b073507370b263b9a3b873b8b37675a3b07370b25341)) = box30657_4_gram1_run32 := by decide +kernel

private def box30657_4_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_4_gram1_run32.bind (run row30657Orientation.signs 20 0x20b7b2967094b07492a390a3b042a042405132a050a9a095a06590a36083a0738073607350739043))).map Grid.toRows)
private def box30657_4_gram1_run64 : Option (Grid 12) := box30657_4_gram1_run64Rows.map Grid.ofRows
private theorem box30657_4_gram1_run64_eq : (box30657_4_gram1_run32.bind (run row30657Orientation.signs 20 0x20b7b2967094b07492a390a3b042a042405132a050a9a095a06590a36083a0738073607350739043)) = box30657_4_gram1_run64 := by decide +kernel

private theorem box30657_4_gram1_run : box30657_4_gram0_left.bind (run row30657Orientation.signs 84 0x20b7b2967094b07492a390a3b042a042405132a050a9a095a06590a36083a073807360735073904370b25341a0415041314063b973b843a7b37675a3b07370b240b2a0724051534163b9a3b873b843a7b376b073507370b263b9a3b873b8b37675a3b07370b2534163b973b843a753864386b376b07370b263b9a3b873b8b376a165b073708275ba63b973b8a6b797b6b5865486b37686b476b4b083807364b7a6877386b3766472) = box30657_4_gram1_run64 :=
  run_from_eq row30657Orientation.signs 32 52 0x20b7b2967094b07492a390a3b042a042405132a050a9a095a06590a36083a073807360735073904370b25341a0415041314063b973b843a7b37675a3b07370b240b2a0724051534163b9a3b873b843a7b376b073507370b263b9a3b873b8b37675a3b07370b2534163b973b843a753864386b376b07370b263b9a3b873b8b376a165b073708275ba63b973b8a6b797b6b5865486b37686b476b4b083807364b7a6877386b3766472 box30657_4_gram1_run0_eq (run_from_eq row30657Orientation.signs 32 20 0x20b7b2967094b07492a390a3b042a042405132a050a9a095a06590a36083a073807360735073904370b25341a0415041314063b973b843a7b37675a3b07370b240b2a0724051534163b9a3b873b843a7b376b073507370b263b9a3b873b8b37675a3b07370b25341 box30657_4_gram1_run32_eq (box30657_4_gram1_run64_eq))

def box30657_4_gram1 : Tree 12 := .close 84 0x20b7b2967094b07492a390a3b042a042405132a050a9a095a06590a36083a073807360735073904370b25341a0415041314063b973b843a7b37675a3b07370b240b2a0724051534163b9a3b873b843a7b376b073507370b263b9a3b873b8b37675a3b07370b2534163b973b843a753864386b376b07370b263b9a3b873b8b376a165b073708275ba63b973b8a6b797b6b5865486b37686b476b4b083807364b7a6877386b3766472
private theorem box30657_4_gram1_checked : box30657_4_gram1.checkToFrom row30657Orientation.signs (fun _ => false) box30657_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box30657_4_gram1_run (by decide +kernel)

private theorem box30657_4_gram2_run : box30657_4_gram0_right.bind (run row30657Orientation.signs 0 0x0) = box30657_4_gram0_right :=
  run_from_zero row30657Orientation.signs 0 box30657_4_gram0_right

private def box30657_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_4_gram0_right 0 0 6 7 (113639501834686) false).map Grid.toRows)
private def box30657_4_gram2_left : Option (Grid 12) := box30657_4_gram2_leftRows.map Grid.ofRows
private theorem box30657_4_gram2_left_eq : splitChild? row30657Orientation.signs box30657_4_gram0_right 0 0 6 7 (113639501834686) false = box30657_4_gram2_left := by decide +kernel

private def box30657_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_4_gram0_right 0 0 6 7 (113639501834686) true).map Grid.toRows)
private def box30657_4_gram2_right : Option (Grid 12) := box30657_4_gram2_rightRows.map Grid.ofRows
private theorem box30657_4_gram2_right_eq : splitChild? row30657Orientation.signs box30657_4_gram0_right 0 0 6 7 (113639501834686) true = box30657_4_gram2_right := by decide +kernel

private def box30657_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_4_gram2_left.bind (run row30657Orientation.signs 14 0x60737082b376807375baa9b6b5a673865386a6b786b782b797b6b276))).map Grid.toRows)
private def box30657_4_gram3_run0 : Option (Grid 12) := box30657_4_gram3_run0Rows.map Grid.ofRows
private theorem box30657_4_gram3_run0_eq : (box30657_4_gram2_left.bind (run row30657Orientation.signs 14 0x60737082b376807375baa9b6b5a673865386a6b786b782b797b6b276)) = box30657_4_gram3_run0 := by decide +kernel

private theorem box30657_4_gram3_run : box30657_4_gram2_left.bind (run row30657Orientation.signs 14 0x60737082b376807375baa9b6b5a673865386a6b786b782b797b6b276) = box30657_4_gram3_run0 :=
  box30657_4_gram3_run0_eq

private def box30657_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_4_gram3_run0 0 0 6 7 (97683741516890) false).map Grid.toRows)
private def box30657_4_gram3_left : Option (Grid 12) := box30657_4_gram3_leftRows.map Grid.ofRows
private theorem box30657_4_gram3_left_eq : splitChild? row30657Orientation.signs box30657_4_gram3_run0 0 0 6 7 (97683741516890) false = box30657_4_gram3_left := by decide +kernel

private def box30657_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_4_gram3_run0 0 0 6 7 (97683741516890) true).map Grid.toRows)
private def box30657_4_gram3_right : Option (Grid 12) := box30657_4_gram3_rightRows.map Grid.ofRows
private theorem box30657_4_gram3_right_eq : splitChild? row30657Orientation.signs box30657_4_gram3_run0 0 0 6 7 (97683741516890) true = box30657_4_gram3_right := by decide +kernel

private def box30657_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_4_gram3_left.bind (run row30657Orientation.signs 14 0xb04240515486b07350737082b07282b742b76497b39797b67386b276))).map Grid.toRows)
private def box30657_4_gram4_run0 : Option (Grid 12) := box30657_4_gram4_run0Rows.map Grid.ofRows
private theorem box30657_4_gram4_run0_eq : (box30657_4_gram3_left.bind (run row30657Orientation.signs 14 0xb04240515486b07350737082b07282b742b76497b39797b67386b276)) = box30657_4_gram4_run0 := by decide +kernel

private theorem box30657_4_gram4_run : box30657_4_gram3_left.bind (run row30657Orientation.signs 14 0xb04240515486b07350737082b07282b742b76497b39797b67386b276) = box30657_4_gram4_run0 :=
  box30657_4_gram4_run0_eq

def box30657_4_gram4 : Tree 12 := .close 14 0xb04240515486b07350737082b07282b742b76497b39797b67386b276
private theorem box30657_4_gram4_checked : box30657_4_gram4.checkToFrom row30657Orientation.signs (fun _ => false) box30657_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box30657_4_gram4_run (by decide +kernel)

private def box30657_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_4_gram3_right.bind (run row30657Orientation.signs 30 0xa042a051405150415486a175a073507370b240b2532085ba75ba52ba32a986b7a2b742b76497528797b6b576b27692763276b0735073b072a0727062))).map Grid.toRows)
private def box30657_4_gram5_run0 : Option (Grid 12) := box30657_4_gram5_run0Rows.map Grid.ofRows
private theorem box30657_4_gram5_run0_eq : (box30657_4_gram3_right.bind (run row30657Orientation.signs 30 0xa042a051405150415486a175a073507370b240b2532085ba75ba52ba32a986b7a2b742b76497528797b6b576b27692763276b0735073b072a0727062)) = box30657_4_gram5_run0 := by decide +kernel

private theorem box30657_4_gram5_run : box30657_4_gram3_right.bind (run row30657Orientation.signs 30 0xa042a051405150415486a175a073507370b240b2532085ba75ba52ba32a986b7a2b742b76497528797b6b576b27692763276b0735073b072a0727062) = box30657_4_gram5_run0 :=
  box30657_4_gram5_run0_eq

def box30657_4_gram5 : Tree 12 := .close 30 0xa042a051405150415486a175a073507370b240b2532085ba75ba52ba32a986b7a2b742b76497528797b6b576b27692763276b0735073b072a0727062
private theorem box30657_4_gram5_checked : box30657_4_gram5.checkToFrom row30657Orientation.signs (fun _ => false) box30657_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box30657_4_gram5_run (by decide +kernel)

def box30657_4_gram3 : Tree 12 := .split 14 0x60737082b376807375baa9b6b5a673865386a6b786b782b797b6b276 6 7 (97683741516890) box30657_4_gram4 box30657_4_gram5
private theorem box30657_4_gram3_checked : box30657_4_gram3.checkToFrom row30657Orientation.signs (fun _ => false) box30657_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box30657_4_gram3_run box30657_4_gram3_left_eq box30657_4_gram3_right_eq box30657_4_gram4_checked box30657_4_gram5_checked

private def box30657_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_4_gram2_right.bind (run row30657Orientation.signs 32 0x321032a921b7a38631866185b175817571b4b1747162213063a932a931866185b175817571b48174a9b27162213063a932a992a631a6a3866185b17571b463a9a6b761a5a68576858675b175a1758175b16585ba75bab576))).map Grid.toRows)
private def box30657_4_gram6_run0 : Option (Grid 12) := box30657_4_gram6_run0Rows.map Grid.ofRows
private theorem box30657_4_gram6_run0_eq : (box30657_4_gram2_right.bind (run row30657Orientation.signs 32 0x321032a921b7a38631866185b175817571b4b1747162213063a932a931866185b175817571b48174a9b27162213063a932a992a631a6a3866185b17571b463a9a6b761a5a68576858675b175a1758175b16585ba75bab576)) = box30657_4_gram6_run0 := by decide +kernel

private def box30657_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_4_gram6_run0.bind (run row30657Orientation.signs 12 0x321032a921b7a38631866185b175817571b4b17471622130))).map Grid.toRows)
private def box30657_4_gram6_run32 : Option (Grid 12) := box30657_4_gram6_run32Rows.map Grid.ofRows
private theorem box30657_4_gram6_run32_eq : (box30657_4_gram6_run0.bind (run row30657Orientation.signs 12 0x321032a921b7a38631866185b175817571b4b17471622130)) = box30657_4_gram6_run32 := by decide +kernel

private theorem box30657_4_gram6_run : box30657_4_gram2_right.bind (run row30657Orientation.signs 44 0x321032a921b7a38631866185b175817571b4b1747162213063a932a931866185b175817571b48174a9b27162213063a932a992a631a6a3866185b17571b463a9a6b761a5a68576858675b175a1758175b16585ba75bab576) = box30657_4_gram6_run32 :=
  run_from_eq row30657Orientation.signs 32 12 0x321032a921b7a38631866185b175817571b4b1747162213063a932a931866185b175817571b48174a9b27162213063a932a992a631a6a3866185b17571b463a9a6b761a5a68576858675b175a1758175b16585ba75bab576 box30657_4_gram6_run0_eq (box30657_4_gram6_run32_eq)

def box30657_4_gram6 : Tree 12 := .close 44 0x321032a921b7a38631866185b175817571b4b1747162213063a932a931866185b175817571b48174a9b27162213063a932a992a631a6a3866185b17571b463a9a6b761a5a68576858675b175a1758175b16585ba75bab576
private theorem box30657_4_gram6_checked : box30657_4_gram6.checkToFrom row30657Orientation.signs (fun _ => false) box30657_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box30657_4_gram6_run (by decide +kernel)

def box30657_4_gram2 : Tree 12 := .split 0 0x0 6 7 (113639501834686) box30657_4_gram3 box30657_4_gram6
private theorem box30657_4_gram2_checked : box30657_4_gram2.checkToFrom row30657Orientation.signs (fun _ => false) box30657_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box30657_4_gram2_run box30657_4_gram2_left_eq box30657_4_gram2_right_eq box30657_4_gram3_checked box30657_4_gram6_checked

def box30657_4_gram0 : Tree 12 := .split 15 0x84a781a7a28771a473b8a4b782b782bab3a973a9a4b842b753967586a685 6 7 (81727981199094) box30657_4_gram1 box30657_4_gram2
private theorem box30657_4_gram0_checked : box30657_4_gram0.checkToFrom row30657Orientation.signs (fun _ => false) box30657_4_start = true :=
  Tree.checkToFrom_split_eq box30657_4_gram0_run box30657_4_gram0_left_eq box30657_4_gram0_right_eq box30657_4_gram1_checked box30657_4_gram2_checked

def box30657_4 : CoherenceTree 12 := .box box30657_4_gram0

theorem box30657_4_checked : box30657_4.withAngles row30657Pattern row30657Orientation.signs row30657Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30657Pattern) (s := row30657Orientation.signs) (cuts := row30657Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box30657_4_gram0)
    box30657_4_start_eq box30657_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
