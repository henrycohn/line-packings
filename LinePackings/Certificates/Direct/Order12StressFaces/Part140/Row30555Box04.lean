module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30555Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30555Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30555 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30555_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30555Pattern row30555Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box30555_4_start : Option (Grid 12) := box30555_4_startRows.map Grid.ofRows
private theorem box30555_4_start_eq : (some (angleStart row30555Pattern row30555Cuts (208221114021707, 208590549928640))) = box30555_4_start := by decide +kernel

private def box30555_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_4_start.bind (run row30555Orientation.signs 30 0x63b797838063b382b3723260712032b79875a19487b286b2b382607282b03260b52070b2b082b07282b050b842b770b632868063b082b5728762b062))).map Grid.toRows)
private def box30555_4_gram0_run0 : Option (Grid 12) := box30555_4_gram0_run0Rows.map Grid.ofRows
private theorem box30555_4_gram0_run0_eq : (box30555_4_start.bind (run row30555Orientation.signs 30 0x63b797838063b382b3723260712032b79875a19487b286b2b382607282b03260b52070b2b082b07282b050b842b770b632868063b082b5728762b062)) = box30555_4_gram0_run0 := by decide +kernel

private theorem box30555_4_gram0_run : box30555_4_start.bind (run row30555Orientation.signs 30 0x63b797838063b382b3723260712032b79875a19487b286b2b382607282b03260b52070b2b082b07282b050b842b770b632868063b082b5728762b062) = box30555_4_gram0_run0 :=
  box30555_4_gram0_run0_eq

private def box30555_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30555Orientation.signs box30555_4_gram0_run0 0 0 5 11 (98453283335590) false).map Grid.toRows)
private def box30555_4_gram0_left : Option (Grid 12) := box30555_4_gram0_leftRows.map Grid.ofRows
private theorem box30555_4_gram0_left_eq : splitChild? row30555Orientation.signs box30555_4_gram0_run0 0 0 5 11 (98453283335590) false = box30555_4_gram0_left := by decide +kernel

private def box30555_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30555Orientation.signs box30555_4_gram0_run0 0 0 5 11 (98453283335590) true).map Grid.toRows)
private def box30555_4_gram0_right : Option (Grid 12) := box30555_4_gram0_rightRows.map Grid.ofRows
private theorem box30555_4_gram0_right_eq : splitChild? row30555Orientation.signs box30555_4_gram0_run0 0 0 5 11 (98453283335590) true = box30555_4_gram0_right := by decide +kernel

private def box30555_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_4_gram0_left.bind (run row30555Orientation.signs 19 0x54719031316061a97194a174712094a7a5975497b983978396836152215065b7987575b250b2))).map Grid.toRows)
private def box30555_4_gram1_run0 : Option (Grid 12) := box30555_4_gram1_run0Rows.map Grid.ofRows
private theorem box30555_4_gram1_run0_eq : (box30555_4_gram0_left.bind (run row30555Orientation.signs 19 0x54719031316061a97194a174712094a7a5975497b983978396836152215065b7987575b250b2)) = box30555_4_gram1_run0 := by decide +kernel

private theorem box30555_4_gram1_run : box30555_4_gram0_left.bind (run row30555Orientation.signs 19 0x54719031316061a97194a174712094a7a5975497b983978396836152215065b7987575b250b2) = box30555_4_gram1_run0 :=
  box30555_4_gram1_run0_eq

private def box30555_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30555Orientation.signs box30555_4_gram1_run0 0 0 5 11 (62520722410024) false).map Grid.toRows)
private def box30555_4_gram1_left : Option (Grid 12) := box30555_4_gram1_leftRows.map Grid.ofRows
private theorem box30555_4_gram1_left_eq : splitChild? row30555Orientation.signs box30555_4_gram1_run0 0 0 5 11 (62520722410024) false = box30555_4_gram1_left := by decide +kernel

private def box30555_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30555Orientation.signs box30555_4_gram1_run0 0 0 5 11 (62520722410024) true).map Grid.toRows)
private def box30555_4_gram1_right : Option (Grid 12) := box30555_4_gram1_rightRows.map Grid.ofRows
private theorem box30555_4_gram1_right_eq : splitChild? row30555Orientation.signs box30555_4_gram1_run0 0 0 5 11 (62520722410024) true = box30555_4_gram1_right := by decide +kernel

private def box30555_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_4_gram1_left.bind (run row30555Orientation.signs 32 0x5241216042b961a996b794a754a791a7a59774b592b5a7959185b975a1b4a5749783816398b254b27562b15261524251b9413160215054a7a59792b542b581b5ba75b97591756175a574b15475b265b250b2b15265b0))).map Grid.toRows)
private def box30555_4_gram2_run0 : Option (Grid 12) := box30555_4_gram2_run0Rows.map Grid.ofRows
private theorem box30555_4_gram2_run0_eq : (box30555_4_gram1_left.bind (run row30555Orientation.signs 32 0x5241216042b961a996b794a754a791a7a59774b592b5a7959185b975a1b4a5749783816398b254b27562b15261524251b9413160215054a7a59792b542b581b5ba75b97591756175a574b15475b265b250b2b15265b0)) = box30555_4_gram2_run0 := by decide +kernel

private def box30555_4_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_4_gram2_run0.bind (run row30555Orientation.signs 11 0x5241216042b961a996b794a754a791a7a59774b592b5))).map Grid.toRows)
private def box30555_4_gram2_run32 : Option (Grid 12) := box30555_4_gram2_run32Rows.map Grid.ofRows
private theorem box30555_4_gram2_run32_eq : (box30555_4_gram2_run0.bind (run row30555Orientation.signs 11 0x5241216042b961a996b794a754a791a7a59774b592b5)) = box30555_4_gram2_run32 := by decide +kernel

private theorem box30555_4_gram2_run : box30555_4_gram1_left.bind (run row30555Orientation.signs 43 0x5241216042b961a996b794a754a791a7a59774b592b5a7959185b975a1b4a5749783816398b254b27562b15261524251b9413160215054a7a59792b542b581b5ba75b97591756175a574b15475b265b250b2b15265b0) = box30555_4_gram2_run32 :=
  run_from_eq row30555Orientation.signs 32 11 0x5241216042b961a996b794a754a791a7a59774b592b5a7959185b975a1b4a5749783816398b254b27562b15261524251b9413160215054a7a59792b542b581b5ba75b97591756175a574b15475b265b250b2b15265b0 box30555_4_gram2_run0_eq (box30555_4_gram2_run32_eq)

def box30555_4_gram2 : Tree 12 := .close 43 0x5241216042b961a996b794a754a791a7a59774b592b5a7959185b975a1b4a5749783816398b254b27562b15261524251b9413160215054a7a59792b542b581b5ba75b97591756175a574b15475b265b250b2b15265b0
private theorem box30555_4_gram2_checked : box30555_4_gram2.checkToFrom row30555Orientation.signs (fun _ => false) box30555_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box30555_4_gram2_run (by decide +kernel)

private def box30555_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_4_gram1_right.bind (run row30555Orientation.signs 32 0x408580b450b484b240b2845142514051b04150418160b12061a996b754a7a59742b59175b1947194a574a174b954b054978340b26072756261525471745142514051b9415041b120712094a754a7a59742b581b540b5b9859175b19471949874a574b1549783806387b286b265b284b270b2b0825471425198b0215065b754a7a59782b5b985b97598759175a57475b250b2))).map Grid.toRows)
private def box30555_4_gram3_run0 : Option (Grid 12) := box30555_4_gram3_run0Rows.map Grid.ofRows
private theorem box30555_4_gram3_run0_eq : (box30555_4_gram1_right.bind (run row30555Orientation.signs 32 0x408580b450b484b240b2845142514051b04150418160b12061a996b754a7a59742b59175b1947194a574a174b954b054978340b26072756261525471745142514051b9415041b120712094a754a7a59742b581b540b5b9859175b19471949874a574b1549783806387b286b265b284b270b2b0825471425198b0215065b754a7a59782b5b985b97598759175a57475b250b2)) = box30555_4_gram3_run0 := by decide +kernel

private def box30555_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_4_gram3_run0.bind (run row30555Orientation.signs 32 0x408580b450b484b240b2845142514051b04150418160b12061a996b754a7a59742b59175b1947194a574a174b954b054978340b26072756261525471745142514051b9415041b120712094a754a7a59742b5))).map Grid.toRows)
private def box30555_4_gram3_run32 : Option (Grid 12) := box30555_4_gram3_run32Rows.map Grid.ofRows
private theorem box30555_4_gram3_run32_eq : (box30555_4_gram3_run0.bind (run row30555Orientation.signs 32 0x408580b450b484b240b2845142514051b04150418160b12061a996b754a7a59742b59175b1947194a574a174b954b054978340b26072756261525471745142514051b9415041b120712094a754a7a59742b5)) = box30555_4_gram3_run32 := by decide +kernel

private def box30555_4_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_4_gram3_run32.bind (run row30555Orientation.signs 9 0x408580b450b484b240b2845142514051b041))).map Grid.toRows)
private def box30555_4_gram3_run64 : Option (Grid 12) := box30555_4_gram3_run64Rows.map Grid.ofRows
private theorem box30555_4_gram3_run64_eq : (box30555_4_gram3_run32.bind (run row30555Orientation.signs 9 0x408580b450b484b240b2845142514051b041)) = box30555_4_gram3_run64 := by decide +kernel

private theorem box30555_4_gram3_run : box30555_4_gram1_right.bind (run row30555Orientation.signs 73 0x408580b450b484b240b2845142514051b04150418160b12061a996b754a7a59742b59175b1947194a574a174b954b054978340b26072756261525471745142514051b9415041b120712094a754a7a59742b581b540b5b9859175b19471949874a574b1549783806387b286b265b284b270b2b0825471425198b0215065b754a7a59782b5b985b97598759175a57475b250b2) = box30555_4_gram3_run64 :=
  run_from_eq row30555Orientation.signs 32 41 0x408580b450b484b240b2845142514051b04150418160b12061a996b754a7a59742b59175b1947194a574a174b954b054978340b26072756261525471745142514051b9415041b120712094a754a7a59742b581b540b5b9859175b19471949874a574b1549783806387b286b265b284b270b2b0825471425198b0215065b754a7a59782b5b985b97598759175a57475b250b2 box30555_4_gram3_run0_eq (run_from_eq row30555Orientation.signs 32 9 0x408580b450b484b240b2845142514051b04150418160b12061a996b754a7a59742b59175b1947194a574a174b954b054978340b26072756261525471745142514051b9415041b120712094a754a7a59742b5 box30555_4_gram3_run32_eq (box30555_4_gram3_run64_eq))

def box30555_4_gram3 : Tree 12 := .close 73 0x408580b450b484b240b2845142514051b04150418160b12061a996b754a7a59742b59175b1947194a574a174b954b054978340b26072756261525471745142514051b9415041b120712094a754a7a59742b581b540b5b9859175b19471949874a574b1549783806387b286b265b284b270b2b0825471425198b0215065b754a7a59782b5b985b97598759175a57475b250b2
private theorem box30555_4_gram3_checked : box30555_4_gram3.checkToFrom row30555Orientation.signs (fun _ => false) box30555_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box30555_4_gram3_run (by decide +kernel)

def box30555_4_gram1 : Tree 12 := .split 19 0x54719031316061a97194a174712094a7a5975497b983978396836152215065b7987575b250b2 5 11 (62520722410024) box30555_4_gram2 box30555_4_gram3
private theorem box30555_4_gram1_checked : box30555_4_gram1.checkToFrom row30555Orientation.signs (fun _ => false) box30555_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box30555_4_gram1_run box30555_4_gram1_left_eq box30555_4_gram1_right_eq box30555_4_gram2_checked box30555_4_gram3_checked

private def box30555_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_4_gram0_right.bind (run row30555Orientation.signs 32 0x651061a950b896b7b9859185a17497838173806387b286b260b2b05150413160712021b961a950b896b792b7b59740b681b58295b9856475b194a17470b260b261525471b0515041b120712021b940b992b7b5975497b985b194719490b292b794a7b597b9859783985353b8b597b985b97565b250b2))).map Grid.toRows)
private def box30555_4_gram4_run0 : Option (Grid 12) := box30555_4_gram4_run0Rows.map Grid.ofRows
private theorem box30555_4_gram4_run0_eq : (box30555_4_gram0_right.bind (run row30555Orientation.signs 32 0x651061a950b896b7b9859185a17497838173806387b286b260b2b05150413160712021b961a950b896b792b7b59740b681b58295b9856475b194a17470b260b261525471b0515041b120712021b940b992b7b5975497b985b194719490b292b794a7b597b9859783985353b8b597b985b97565b250b2)) = box30555_4_gram4_run0 := by decide +kernel

private def box30555_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_4_gram4_run0.bind (run row30555Orientation.signs 27 0x651061a950b896b7b9859185a17497838173806387b286b260b2b05150413160712021b961a950b896b792b7b59740b681b58295b985))).map Grid.toRows)
private def box30555_4_gram4_run32 : Option (Grid 12) := box30555_4_gram4_run32Rows.map Grid.ofRows
private theorem box30555_4_gram4_run32_eq : (box30555_4_gram4_run0.bind (run row30555Orientation.signs 27 0x651061a950b896b7b9859185a17497838173806387b286b260b2b05150413160712021b961a950b896b792b7b59740b681b58295b985)) = box30555_4_gram4_run32 := by decide +kernel

private theorem box30555_4_gram4_run : box30555_4_gram0_right.bind (run row30555Orientation.signs 59 0x651061a950b896b7b9859185a17497838173806387b286b260b2b05150413160712021b961a950b896b792b7b59740b681b58295b9856475b194a17470b260b261525471b0515041b120712021b940b992b7b5975497b985b194719490b292b794a7b597b9859783985353b8b597b985b97565b250b2) = box30555_4_gram4_run32 :=
  run_from_eq row30555Orientation.signs 32 27 0x651061a950b896b7b9859185a17497838173806387b286b260b2b05150413160712021b961a950b896b792b7b59740b681b58295b9856475b194a17470b260b261525471b0515041b120712021b940b992b7b5975497b985b194719490b292b794a7b597b9859783985353b8b597b985b97565b250b2 box30555_4_gram4_run0_eq (box30555_4_gram4_run32_eq)

def box30555_4_gram4 : Tree 12 := .close 59 0x651061a950b896b7b9859185a17497838173806387b286b260b2b05150413160712021b961a950b896b792b7b59740b681b58295b9856475b194a17470b260b261525471b0515041b120712021b940b992b7b5975497b985b194719490b292b794a7b597b9859783985353b8b597b985b97565b250b2
private theorem box30555_4_gram4_checked : box30555_4_gram4.checkToFrom row30555Orientation.signs (fun _ => false) box30555_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box30555_4_gram4_run (by decide +kernel)

def box30555_4_gram0 : Tree 12 := .split 30 0x63b797838063b382b3723260712032b79875a19487b286b2b382607282b03260b52070b2b082b07282b050b842b770b632868063b082b5728762b062 5 11 (98453283335590) box30555_4_gram1 box30555_4_gram4
private theorem box30555_4_gram0_checked : box30555_4_gram0.checkToFrom row30555Orientation.signs (fun _ => false) box30555_4_start = true :=
  Tree.checkToFrom_split_eq box30555_4_gram0_run box30555_4_gram0_left_eq box30555_4_gram0_right_eq box30555_4_gram1_checked box30555_4_gram4_checked

def box30555_4 : CoherenceTree 12 := .box box30555_4_gram0

theorem box30555_4_checked : box30555_4.withAngles row30555Pattern row30555Orientation.signs row30555Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30555Pattern) (s := row30555Orientation.signs) (cuts := row30555Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box30555_4_gram0)
    box30555_4_start_eq box30555_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
