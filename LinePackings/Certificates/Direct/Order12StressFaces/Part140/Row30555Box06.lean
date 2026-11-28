module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30555Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30555Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30555 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30555_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30555Pattern row30555Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box30555_6_start : Option (Grid 12) := box30555_6_startRows.map Grid.ofRows
private theorem box30555_6_start_eq : (some (angleStart row30555Pattern row30555Cuts (208959985835573, 209329421742506))) = box30555_6_start := by decide +kernel

private def box30555_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_6_start.bind (run row30555Orientation.signs 32 0x712063b79783b382b372326032b787b286b2b382607282b032609875a194806387b286b270b2b082607282b063b7806386b270b2b382b082b37282b03260b520b07250b842b732b770b6328660b2b382b082b5728762b0623260))).map Grid.toRows)
private def box30555_6_gram0_run0 : Option (Grid 12) := box30555_6_gram0_run0Rows.map Grid.ofRows
private theorem box30555_6_gram0_run0_eq : (box30555_6_start.bind (run row30555Orientation.signs 32 0x712063b79783b382b372326032b787b286b2b382607282b032609875a194806387b286b270b2b082607282b063b7806386b270b2b382b082b37282b03260b520b07250b842b732b770b6328660b2b382b082b5728762b0623260)) = box30555_6_gram0_run0 := by decide +kernel

private def box30555_6_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_6_gram0_run0.bind (run row30555Orientation.signs 13 0x712063b79783b382b372326032b787b286b2b382607282b03260))).map Grid.toRows)
private def box30555_6_gram0_run32 : Option (Grid 12) := box30555_6_gram0_run32Rows.map Grid.ofRows
private theorem box30555_6_gram0_run32_eq : (box30555_6_gram0_run0.bind (run row30555Orientation.signs 13 0x712063b79783b382b372326032b787b286b2b382607282b03260)) = box30555_6_gram0_run32 := by decide +kernel

private theorem box30555_6_gram0_run : box30555_6_start.bind (run row30555Orientation.signs 45 0x712063b79783b382b372326032b787b286b2b382607282b032609875a194806387b286b270b2b082607282b063b7806386b270b2b382b082b37282b03260b520b07250b842b732b770b6328660b2b382b082b5728762b0623260) = box30555_6_gram0_run32 :=
  run_from_eq row30555Orientation.signs 32 13 0x712063b79783b382b372326032b787b286b2b382607282b032609875a194806387b286b270b2b082607282b063b7806386b270b2b382b082b37282b03260b520b07250b842b732b770b6328660b2b382b082b5728762b0623260 box30555_6_gram0_run0_eq (box30555_6_gram0_run32_eq)

private def box30555_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30555Orientation.signs box30555_6_gram0_run32 0 0 5 11 (95421381586213) false).map Grid.toRows)
private def box30555_6_gram0_left : Option (Grid 12) := box30555_6_gram0_leftRows.map Grid.ofRows
private theorem box30555_6_gram0_left_eq : splitChild? row30555Orientation.signs box30555_6_gram0_run32 0 0 5 11 (95421381586213) false = box30555_6_gram0_left := by decide +kernel

private def box30555_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30555Orientation.signs box30555_6_gram0_run32 0 0 5 11 (95421381586213) true).map Grid.toRows)
private def box30555_6_gram0_right : Option (Grid 12) := box30555_6_gram0_rightRows.map Grid.ofRows
private theorem box30555_6_gram0_right_eq : splitChild? row30555Orientation.signs box30555_6_gram0_run32 0 0 5 11 (95421381586213) true = box30555_6_gram0_right := by decide +kernel

private def box30555_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_6_gram0_left.bind (run row30555Orientation.signs 15 0x54717194a174b120712094a7a5975497b9839783215065b7987575b250b2))).map Grid.toRows)
private def box30555_6_gram1_run0 : Option (Grid 12) := box30555_6_gram1_run0Rows.map Grid.ofRows
private theorem box30555_6_gram1_run0_eq : (box30555_6_gram0_left.bind (run row30555Orientation.signs 15 0x54717194a174b120712094a7a5975497b9839783215065b7987575b250b2)) = box30555_6_gram1_run0 := by decide +kernel

private theorem box30555_6_gram1_run : box30555_6_gram0_left.bind (run row30555Orientation.signs 15 0x54717194a174b120712094a7a5975497b9839783215065b7987575b250b2) = box30555_6_gram1_run0 :=
  box30555_6_gram1_run0_eq

private def box30555_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30555Orientation.signs box30555_6_gram1_run0 0 0 5 11 (62099871922461) false).map Grid.toRows)
private def box30555_6_gram1_left : Option (Grid 12) := box30555_6_gram1_leftRows.map Grid.ofRows
private theorem box30555_6_gram1_left_eq : splitChild? row30555Orientation.signs box30555_6_gram1_run0 0 0 5 11 (62099871922461) false = box30555_6_gram1_left := by decide +kernel

private def box30555_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30555Orientation.signs box30555_6_gram1_run0 0 0 5 11 (62099871922461) true).map Grid.toRows)
private def box30555_6_gram1_right : Option (Grid 12) := box30555_6_gram1_rightRows.map Grid.ofRows
private theorem box30555_6_gram1_right_eq : splitChild? row30555Orientation.signs box30555_6_gram1_run0 0 0 5 11 (62099871922461) true = box30555_6_gram1_right := by decide +kernel

private def box30555_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_6_gram1_left.bind (run row30555Orientation.signs 32 0x617363a1a3916371a361316071a961a996b79185b975a175a1b4a5749783816354b2756261524251b941983131606150215054a7a59742b581b5ba759175a574b15475b265b250b2b152615265b0))).map Grid.toRows)
private def box30555_6_gram2_run0 : Option (Grid 12) := box30555_6_gram2_run0Rows.map Grid.ofRows
private theorem box30555_6_gram2_run0_eq : (box30555_6_gram1_left.bind (run row30555Orientation.signs 32 0x617363a1a3916371a361316071a961a996b79185b975a175a1b4a5749783816354b2756261524251b941983131606150215054a7a59742b581b5ba759175a574b15475b265b250b2b152615265b0)) = box30555_6_gram2_run0 := by decide +kernel

private def box30555_6_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_6_gram2_run0.bind (run row30555Orientation.signs 7 0x617363a1a3916371a361316071a9))).map Grid.toRows)
private def box30555_6_gram2_run32 : Option (Grid 12) := box30555_6_gram2_run32Rows.map Grid.ofRows
private theorem box30555_6_gram2_run32_eq : (box30555_6_gram2_run0.bind (run row30555Orientation.signs 7 0x617363a1a3916371a361316071a9)) = box30555_6_gram2_run32 := by decide +kernel

private theorem box30555_6_gram2_run : box30555_6_gram1_left.bind (run row30555Orientation.signs 39 0x617363a1a3916371a361316071a961a996b79185b975a175a1b4a5749783816354b2756261524251b941983131606150215054a7a59742b581b5ba759175a574b15475b265b250b2b152615265b0) = box30555_6_gram2_run32 :=
  run_from_eq row30555Orientation.signs 32 7 0x617363a1a3916371a361316071a961a996b79185b975a175a1b4a5749783816354b2756261524251b941983131606150215054a7a59742b581b5ba759175a574b15475b265b250b2b152615265b0 box30555_6_gram2_run0_eq (box30555_6_gram2_run32_eq)

def box30555_6_gram2 : Tree 12 := .close 39 0x617363a1a3916371a361316071a961a996b79185b975a175a1b4a5749783816354b2756261524251b941983131606150215054a7a59742b581b5ba759175a574b15475b265b250b2b152615265b0
private theorem box30555_6_gram2_checked : box30555_6_gram2.checkToFrom row30555Orientation.signs (fun _ => false) box30555_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box30555_6_gram2_run (by decide +kernel)

private def box30555_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_6_gram1_right.bind (run row30555Orientation.signs 32 0x541054a7a597a7b640b5ba7550b4ba74a57474b240b2ba42b0425471745142514051b5415041b12054a7a597a7b642b540b5ba757194a574b054978340b2ba427491547142514051504198b794a754a7a597a7b6a2b6ba75947591757194a574978340b2ba42547142514051ba41b94194a754a7a597a2b642b5ba759475a1759175b19471949874a574978384b25471425198b794a754a7a597b97594759175a2657194a57497837562547198b7b975917575b265b250b2))).map Grid.toRows)
private def box30555_6_gram3_run0 : Option (Grid 12) := box30555_6_gram3_run0Rows.map Grid.ofRows
private theorem box30555_6_gram3_run0_eq : (box30555_6_gram1_right.bind (run row30555Orientation.signs 32 0x541054a7a597a7b640b5ba7550b4ba74a57474b240b2ba42b0425471745142514051b5415041b12054a7a597a7b642b540b5ba757194a574b054978340b2ba427491547142514051504198b794a754a7a597a7b6a2b6ba75947591757194a574978340b2ba42547142514051ba41b94194a754a7a597a2b642b5ba759475a1759175b19471949874a574978384b25471425198b794a754a7a597b97594759175a2657194a57497837562547198b7b975917575b265b250b2)) = box30555_6_gram3_run0 := by decide +kernel

private def box30555_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_6_gram3_run0.bind (run row30555Orientation.signs 32 0x541054a7a597a7b640b5ba7550b4ba74a57474b240b2ba42b0425471745142514051b5415041b12054a7a597a7b642b540b5ba757194a574b054978340b2ba427491547142514051504198b794a754a7a597a7b6a2b6ba75947591757194a574978340b2ba42547142514051ba41b94194a754a7a597a2b6))).map Grid.toRows)
private def box30555_6_gram3_run32 : Option (Grid 12) := box30555_6_gram3_run32Rows.map Grid.ofRows
private theorem box30555_6_gram3_run32_eq : (box30555_6_gram3_run0.bind (run row30555Orientation.signs 32 0x541054a7a597a7b640b5ba7550b4ba74a57474b240b2ba42b0425471745142514051b5415041b12054a7a597a7b642b540b5ba757194a574b054978340b2ba427491547142514051504198b794a754a7a597a7b6a2b6ba75947591757194a574978340b2ba42547142514051ba41b94194a754a7a597a2b6)) = box30555_6_gram3_run32 := by decide +kernel

private def box30555_6_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_6_gram3_run32.bind (run row30555Orientation.signs 28 0x541054a7a597a7b640b5ba7550b4ba74a57474b240b2ba42b0425471745142514051b5415041b12054a7a597a7b642b540b5ba757194a574))).map Grid.toRows)
private def box30555_6_gram3_run64 : Option (Grid 12) := box30555_6_gram3_run64Rows.map Grid.ofRows
private theorem box30555_6_gram3_run64_eq : (box30555_6_gram3_run32.bind (run row30555Orientation.signs 28 0x541054a7a597a7b640b5ba7550b4ba74a57474b240b2ba42b0425471745142514051b5415041b12054a7a597a7b642b540b5ba757194a574)) = box30555_6_gram3_run64 := by decide +kernel

private theorem box30555_6_gram3_run : box30555_6_gram1_right.bind (run row30555Orientation.signs 92 0x541054a7a597a7b640b5ba7550b4ba74a57474b240b2ba42b0425471745142514051b5415041b12054a7a597a7b642b540b5ba757194a574b054978340b2ba427491547142514051504198b794a754a7a597a7b6a2b6ba75947591757194a574978340b2ba42547142514051ba41b94194a754a7a597a2b642b5ba759475a1759175b19471949874a574978384b25471425198b794a754a7a597b97594759175a2657194a57497837562547198b7b975917575b265b250b2) = box30555_6_gram3_run64 :=
  run_from_eq row30555Orientation.signs 32 60 0x541054a7a597a7b640b5ba7550b4ba74a57474b240b2ba42b0425471745142514051b5415041b12054a7a597a7b642b540b5ba757194a574b054978340b2ba427491547142514051504198b794a754a7a597a7b6a2b6ba75947591757194a574978340b2ba42547142514051ba41b94194a754a7a597a2b642b5ba759475a1759175b19471949874a574978384b25471425198b794a754a7a597b97594759175a2657194a57497837562547198b7b975917575b265b250b2 box30555_6_gram3_run0_eq (run_from_eq row30555Orientation.signs 32 28 0x541054a7a597a7b640b5ba7550b4ba74a57474b240b2ba42b0425471745142514051b5415041b12054a7a597a7b642b540b5ba757194a574b054978340b2ba427491547142514051504198b794a754a7a597a7b6a2b6ba75947591757194a574978340b2ba42547142514051ba41b94194a754a7a597a2b6 box30555_6_gram3_run32_eq (box30555_6_gram3_run64_eq))

def box30555_6_gram3 : Tree 12 := .close 92 0x541054a7a597a7b640b5ba7550b4ba74a57474b240b2ba42b0425471745142514051b5415041b12054a7a597a7b642b540b5ba757194a574b054978340b2ba427491547142514051504198b794a754a7a597a7b6a2b6ba75947591757194a574978340b2ba42547142514051ba41b94194a754a7a597a2b642b5ba759475a1759175b19471949874a574978384b25471425198b794a754a7a597b97594759175a2657194a57497837562547198b7b975917575b265b250b2
private theorem box30555_6_gram3_checked : box30555_6_gram3.checkToFrom row30555Orientation.signs (fun _ => false) box30555_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box30555_6_gram3_run (by decide +kernel)

def box30555_6_gram1 : Tree 12 := .split 15 0x54717194a174b120712094a7a5975497b9839783215065b7987575b250b2 5 11 (62099871922461) box30555_6_gram2 box30555_6_gram3
private theorem box30555_6_gram1_checked : box30555_6_gram1.checkToFrom row30555Orientation.signs (fun _ => false) box30555_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box30555_6_gram1_run box30555_6_gram1_left_eq box30555_6_gram1_right_eq box30555_6_gram2_checked box30555_6_gram3_checked

private def box30555_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_6_gram0_right.bind (run row30555Orientation.signs 32 0x651061a950b896b7b9859185a1b460b2b051b59781b5b985b185b19481638063316061a950b896b794a7ba97b59791856175a1749783816387b286b23160712021b992b781b58295b985617561b4b194985361323160b12021b992b7b597b985647561b4b194615254713190b120712021b992b7b5975497b9856475b194719494a7b5975497b985978353b898b7b597b985b97565b250b2))).map Grid.toRows)
private def box30555_6_gram4_run0 : Option (Grid 12) := box30555_6_gram4_run0Rows.map Grid.ofRows
private theorem box30555_6_gram4_run0_eq : (box30555_6_gram0_right.bind (run row30555Orientation.signs 32 0x651061a950b896b7b9859185a1b460b2b051b59781b5b985b185b19481638063316061a950b896b794a7ba97b59791856175a1749783816387b286b23160712021b992b781b58295b985617561b4b194985361323160b12021b992b7b597b985647561b4b194615254713190b120712021b992b7b5975497b9856475b194719494a7b5975497b985978353b898b7b597b985b97565b250b2)) = box30555_6_gram4_run0 := by decide +kernel

private def box30555_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_6_gram4_run0.bind (run row30555Orientation.signs 32 0x651061a950b896b7b9859185a1b460b2b051b59781b5b985b185b19481638063316061a950b896b794a7ba97b59791856175a1749783816387b286b23160712021b992b781b58295b985617561b4b194985361323160b120))).map Grid.toRows)
private def box30555_6_gram4_run32 : Option (Grid 12) := box30555_6_gram4_run32Rows.map Grid.ofRows
private theorem box30555_6_gram4_run32_eq : (box30555_6_gram4_run0.bind (run row30555Orientation.signs 32 0x651061a950b896b7b9859185a1b460b2b051b59781b5b985b185b19481638063316061a950b896b794a7ba97b59791856175a1749783816387b286b23160712021b992b781b58295b985617561b4b194985361323160b120)) = box30555_6_gram4_run32 := by decide +kernel

private def box30555_6_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_6_gram4_run32.bind (run row30555Orientation.signs 12 0x651061a950b896b7b9859185a1b460b2b051b59781b5b985))).map Grid.toRows)
private def box30555_6_gram4_run64 : Option (Grid 12) := box30555_6_gram4_run64Rows.map Grid.ofRows
private theorem box30555_6_gram4_run64_eq : (box30555_6_gram4_run32.bind (run row30555Orientation.signs 12 0x651061a950b896b7b9859185a1b460b2b051b59781b5b985)) = box30555_6_gram4_run64 := by decide +kernel

private theorem box30555_6_gram4_run : box30555_6_gram0_right.bind (run row30555Orientation.signs 76 0x651061a950b896b7b9859185a1b460b2b051b59781b5b985b185b19481638063316061a950b896b794a7ba97b59791856175a1749783816387b286b23160712021b992b781b58295b985617561b4b194985361323160b12021b992b7b597b985647561b4b194615254713190b120712021b992b7b5975497b9856475b194719494a7b5975497b985978353b898b7b597b985b97565b250b2) = box30555_6_gram4_run64 :=
  run_from_eq row30555Orientation.signs 32 44 0x651061a950b896b7b9859185a1b460b2b051b59781b5b985b185b19481638063316061a950b896b794a7ba97b59791856175a1749783816387b286b23160712021b992b781b58295b985617561b4b194985361323160b12021b992b7b597b985647561b4b194615254713190b120712021b992b7b5975497b9856475b194719494a7b5975497b985978353b898b7b597b985b97565b250b2 box30555_6_gram4_run0_eq (run_from_eq row30555Orientation.signs 32 12 0x651061a950b896b7b9859185a1b460b2b051b59781b5b985b185b19481638063316061a950b896b794a7ba97b59791856175a1749783816387b286b23160712021b992b781b58295b985617561b4b194985361323160b120 box30555_6_gram4_run32_eq (box30555_6_gram4_run64_eq))

def box30555_6_gram4 : Tree 12 := .close 76 0x651061a950b896b7b9859185a1b460b2b051b59781b5b985b185b19481638063316061a950b896b794a7ba97b59791856175a1749783816387b286b23160712021b992b781b58295b985617561b4b194985361323160b12021b992b7b597b985647561b4b194615254713190b120712021b992b7b5975497b9856475b194719494a7b5975497b985978353b898b7b597b985b97565b250b2
private theorem box30555_6_gram4_checked : box30555_6_gram4.checkToFrom row30555Orientation.signs (fun _ => false) box30555_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box30555_6_gram4_run (by decide +kernel)

def box30555_6_gram0 : Tree 12 := .split 45 0x712063b79783b382b372326032b787b286b2b382607282b032609875a194806387b286b270b2b082607282b063b7806386b270b2b382b082b37282b03260b520b07250b842b732b770b6328660b2b382b082b5728762b0623260 5 11 (95421381586213) box30555_6_gram1 box30555_6_gram4
private theorem box30555_6_gram0_checked : box30555_6_gram0.checkToFrom row30555Orientation.signs (fun _ => false) box30555_6_start = true :=
  Tree.checkToFrom_split_eq box30555_6_gram0_run box30555_6_gram0_left_eq box30555_6_gram0_right_eq box30555_6_gram1_checked box30555_6_gram4_checked

def box30555_6 : CoherenceTree 12 := .box box30555_6_gram0

theorem box30555_6_checked : box30555_6.withAngles row30555Pattern row30555Orientation.signs row30555Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30555Pattern) (s := row30555Orientation.signs) (cuts := row30555Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box30555_6_gram0)
    box30555_6_start_eq box30555_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
