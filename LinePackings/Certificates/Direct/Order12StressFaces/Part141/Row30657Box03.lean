module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30657 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30657_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30657Pattern row30657Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box30657_3_start : Option (Grid 12) := box30657_3_startRows.map Grid.ofRows
private theorem box30657_3_start_eq : (some (angleStart row30657Pattern row30657Cuts (204896190859312, 205265626766245))) = box30657_3_start := by decide +kernel

private def box30657_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_3_start.bind (run row30657Orientation.signs 14 0x84a7a28771a4a4b782b782bab3a973a9a4b842b753967586768597a3))).map Grid.toRows)
private def box30657_3_gram0_run0 : Option (Grid 12) := box30657_3_gram0_run0Rows.map Grid.ofRows
private theorem box30657_3_gram0_run0_eq : (box30657_3_start.bind (run row30657Orientation.signs 14 0x84a7a28771a4a4b782b782bab3a973a9a4b842b753967586768597a3)) = box30657_3_gram0_run0 := by decide +kernel

private theorem box30657_3_gram0_run : box30657_3_start.bind (run row30657Orientation.signs 14 0x84a7a28771a4a4b782b782bab3a973a9a4b842b753967586768597a3) = box30657_3_gram0_run0 :=
  box30657_3_gram0_run0_eq

private def box30657_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_3_gram0_run0 0 0 6 7 (81840281067037) false).map Grid.toRows)
private def box30657_3_gram0_left : Option (Grid 12) := box30657_3_gram0_leftRows.map Grid.ofRows
private theorem box30657_3_gram0_left_eq : splitChild? row30657Orientation.signs box30657_3_gram0_run0 0 0 6 7 (81840281067037) false = box30657_3_gram0_left := by decide +kernel

private def box30657_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_3_gram0_run0 0 0 6 7 (81840281067037) true).map Grid.toRows)
private def box30657_3_gram0_right : Option (Grid 12) := box30657_3_gram0_rightRows.map Grid.ofRows
private theorem box30657_3_gram0_right_eq : splitChild? row30657Orientation.signs box30657_3_gram0_run0 0 0 6 7 (81840281067037) true = box30657_3_gram0_right := by decide +kernel

private def box30657_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_3_gram0_left.bind (run row30657Orientation.signs 32 0x60426032405132a063b950a960a5a095a065a07360735073904370b240b2a07240515041a3b873b832b7b37675a3b073507370b240b2b07370b2534163b973b843a753864386b376b073708275ba63b9a3b873b8a6b7b5865486b37686b476b4b083807364b7a6877386b3766472))).map Grid.toRows)
private def box30657_3_gram1_run0 : Option (Grid 12) := box30657_3_gram1_run0Rows.map Grid.ofRows
private theorem box30657_3_gram1_run0_eq : (box30657_3_gram0_left.bind (run row30657Orientation.signs 32 0x60426032405132a063b950a960a5a095a065a07360735073904370b240b2a07240515041a3b873b832b7b37675a3b073507370b240b2b07370b2534163b973b843a753864386b376b073708275ba63b9a3b873b8a6b7b5865486b37686b476b4b083807364b7a6877386b3766472)) = box30657_3_gram1_run0 := by decide +kernel

private def box30657_3_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_3_gram1_run0.bind (run row30657Orientation.signs 23 0x60426032405132a063b950a960a5a095a065a07360735073904370b240b2a07240515041a3b873b832b7b37675a3))).map Grid.toRows)
private def box30657_3_gram1_run32 : Option (Grid 12) := box30657_3_gram1_run32Rows.map Grid.ofRows
private theorem box30657_3_gram1_run32_eq : (box30657_3_gram1_run0.bind (run row30657Orientation.signs 23 0x60426032405132a063b950a960a5a095a065a07360735073904370b240b2a07240515041a3b873b832b7b37675a3)) = box30657_3_gram1_run32 := by decide +kernel

private theorem box30657_3_gram1_run : box30657_3_gram0_left.bind (run row30657Orientation.signs 55 0x60426032405132a063b950a960a5a095a065a07360735073904370b240b2a07240515041a3b873b832b7b37675a3b073507370b240b2b07370b2534163b973b843a753864386b376b073708275ba63b9a3b873b8a6b7b5865486b37686b476b4b083807364b7a6877386b3766472) = box30657_3_gram1_run32 :=
  run_from_eq row30657Orientation.signs 32 23 0x60426032405132a063b950a960a5a095a065a07360735073904370b240b2a07240515041a3b873b832b7b37675a3b073507370b240b2b07370b2534163b973b843a753864386b376b073708275ba63b9a3b873b8a6b7b5865486b37686b476b4b083807364b7a6877386b3766472 box30657_3_gram1_run0_eq (box30657_3_gram1_run32_eq)

def box30657_3_gram1 : Tree 12 := .close 55 0x60426032405132a063b950a960a5a095a065a07360735073904370b240b2a07240515041a3b873b832b7b37675a3b073507370b240b2b07370b2534163b973b843a753864386b376b073708275ba63b9a3b873b8a6b7b5865486b37686b476b4b083807364b7a6877386b3766472
private theorem box30657_3_gram1_checked : box30657_3_gram1.checkToFrom row30657Orientation.signs (fun _ => false) box30657_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box30657_3_gram1_run (by decide +kernel)

private theorem box30657_3_gram2_run : box30657_3_gram0_right.bind (run row30657Orientation.signs 0 0x0) = box30657_3_gram0_right :=
  run_from_zero row30657Orientation.signs 0 box30657_3_gram0_right

private def box30657_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_3_gram0_right 0 0 6 7 (114346289022235) false).map Grid.toRows)
private def box30657_3_gram2_left : Option (Grid 12) := box30657_3_gram2_leftRows.map Grid.ofRows
private theorem box30657_3_gram2_left_eq : splitChild? row30657Orientation.signs box30657_3_gram0_right 0 0 6 7 (114346289022235) false = box30657_3_gram2_left := by decide +kernel

private def box30657_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_3_gram0_right 0 0 6 7 (114346289022235) true).map Grid.toRows)
private def box30657_3_gram2_right : Option (Grid 12) := box30657_3_gram2_rightRows.map Grid.ofRows
private theorem box30657_3_gram2_right_eq : splitChild? row30657Orientation.signs box30657_3_gram0_right 0 0 6 7 (114346289022235) true = box30657_3_gram2_right := by decide +kernel

private def box30657_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_3_gram2_left.bind (run row30657Orientation.signs 32 0x706370a260a27362a042405132a050a9a09590a3a0415041a0736073904370b240b2a0724051b073507370b2b073b072706260737082b376807375ba5486738653864386a6b786b764b782b742b7649797b6b576b276))).map Grid.toRows)
private def box30657_3_gram3_run0 : Option (Grid 12) := box30657_3_gram3_run0Rows.map Grid.ofRows
private theorem box30657_3_gram3_run0_eq : (box30657_3_gram2_left.bind (run row30657Orientation.signs 32 0x706370a260a27362a042405132a050a9a09590a3a0415041a0736073904370b240b2a0724051b073507370b2b073b072706260737082b376807375ba5486738653864386a6b786b764b782b742b7649797b6b576b276)) = box30657_3_gram3_run0 := by decide +kernel

private def box30657_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_3_gram3_run0.bind (run row30657Orientation.signs 11 0x706370a260a27362a042405132a050a9a09590a3a041))).map Grid.toRows)
private def box30657_3_gram3_run32 : Option (Grid 12) := box30657_3_gram3_run32Rows.map Grid.ofRows
private theorem box30657_3_gram3_run32_eq : (box30657_3_gram3_run0.bind (run row30657Orientation.signs 11 0x706370a260a27362a042405132a050a9a09590a3a041)) = box30657_3_gram3_run32 := by decide +kernel

private theorem box30657_3_gram3_run : box30657_3_gram2_left.bind (run row30657Orientation.signs 43 0x706370a260a27362a042405132a050a9a09590a3a0415041a0736073904370b240b2a0724051b073507370b2b073b072706260737082b376807375ba5486738653864386a6b786b764b782b742b7649797b6b576b276) = box30657_3_gram3_run32 :=
  run_from_eq row30657Orientation.signs 32 11 0x706370a260a27362a042405132a050a9a09590a3a0415041a0736073904370b240b2a0724051b073507370b2b073b072706260737082b376807375ba5486738653864386a6b786b764b782b742b7649797b6b576b276 box30657_3_gram3_run0_eq (box30657_3_gram3_run32_eq)

def box30657_3_gram3 : Tree 12 := .close 43 0x706370a260a27362a042405132a050a9a09590a3a0415041a0736073904370b240b2a0724051b073507370b2b073b072706260737082b376807375ba5486738653864386a6b786b764b782b742b7649797b6b576b276
private theorem box30657_3_gram3_checked : box30657_3_gram3.checkToFrom row30657Orientation.signs (fun _ => false) box30657_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box30657_3_gram3_run (by decide +kernel)

private def box30657_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_3_gram2_right.bind (run row30657Orientation.signs 32 0x76212130312032a9a38631866185817571b421b481747162213063a932a9a3866185b175317571b4a9b273b8b3a692a6538661a5a6858675b175a1758175b16585ba75ba63a9a6b7b576))).map Grid.toRows)
private def box30657_3_gram4_run0 : Option (Grid 12) := box30657_3_gram4_run0Rows.map Grid.ofRows
private theorem box30657_3_gram4_run0_eq : (box30657_3_gram2_right.bind (run row30657Orientation.signs 32 0x76212130312032a9a38631866185817571b421b481747162213063a932a9a3866185b175317571b4a9b273b8b3a692a6538661a5a6858675b175a1758175b16585ba75ba63a9a6b7b576)) = box30657_3_gram4_run0 := by decide +kernel

private def box30657_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_3_gram4_run0.bind (run row30657Orientation.signs 5 0x76212130312032a9a386))).map Grid.toRows)
private def box30657_3_gram4_run32 : Option (Grid 12) := box30657_3_gram4_run32Rows.map Grid.ofRows
private theorem box30657_3_gram4_run32_eq : (box30657_3_gram4_run0.bind (run row30657Orientation.signs 5 0x76212130312032a9a386)) = box30657_3_gram4_run32 := by decide +kernel

private theorem box30657_3_gram4_run : box30657_3_gram2_right.bind (run row30657Orientation.signs 37 0x76212130312032a9a38631866185817571b421b481747162213063a932a9a3866185b175317571b4a9b273b8b3a692a6538661a5a6858675b175a1758175b16585ba75ba63a9a6b7b576) = box30657_3_gram4_run32 :=
  run_from_eq row30657Orientation.signs 32 5 0x76212130312032a9a38631866185817571b421b481747162213063a932a9a3866185b175317571b4a9b273b8b3a692a6538661a5a6858675b175a1758175b16585ba75ba63a9a6b7b576 box30657_3_gram4_run0_eq (box30657_3_gram4_run32_eq)

def box30657_3_gram4 : Tree 12 := .close 37 0x76212130312032a9a38631866185817571b421b481747162213063a932a9a3866185b175317571b4a9b273b8b3a692a6538661a5a6858675b175a1758175b16585ba75ba63a9a6b7b576
private theorem box30657_3_gram4_checked : box30657_3_gram4.checkToFrom row30657Orientation.signs (fun _ => false) box30657_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box30657_3_gram4_run (by decide +kernel)

def box30657_3_gram2 : Tree 12 := .split 0 0x0 6 7 (114346289022235) box30657_3_gram3 box30657_3_gram4
private theorem box30657_3_gram2_checked : box30657_3_gram2.checkToFrom row30657Orientation.signs (fun _ => false) box30657_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box30657_3_gram2_run box30657_3_gram2_left_eq box30657_3_gram2_right_eq box30657_3_gram3_checked box30657_3_gram4_checked

def box30657_3_gram0 : Tree 12 := .split 14 0x84a7a28771a4a4b782b782bab3a973a9a4b842b753967586768597a3 6 7 (81840281067037) box30657_3_gram1 box30657_3_gram2
private theorem box30657_3_gram0_checked : box30657_3_gram0.checkToFrom row30657Orientation.signs (fun _ => false) box30657_3_start = true :=
  Tree.checkToFrom_split_eq box30657_3_gram0_run box30657_3_gram0_left_eq box30657_3_gram0_right_eq box30657_3_gram1_checked box30657_3_gram2_checked

def box30657_3 : CoherenceTree 12 := .box box30657_3_gram0

theorem box30657_3_checked : box30657_3.withAngles row30657Pattern row30657Orientation.signs row30657Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30657Pattern) (s := row30657Orientation.signs) (cuts := row30657Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box30657_3_gram0)
    box30657_3_start_eq box30657_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
