module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30555Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30555Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30555 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30555_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30555Pattern row30555Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box30555_5_start : Option (Grid 12) := box30555_5_startRows.map Grid.ofRows
private theorem box30555_5_start_eq : (some (angleStart row30555Pattern row30555Cuts (208590549928640, 208959985835573))) = box30555_5_start := by decide +kernel

private def box30555_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_5_start.bind (run row30555Orientation.signs 29 0xa194978387b270b2b08282b0b520b120712032b798758063215387b286b2b382b07282b0326050b842b770b632868063b0826082b5728762b062))).map Grid.toRows)
private def box30555_5_gram0_run0 : Option (Grid 12) := box30555_5_gram0_run0Rows.map Grid.ofRows
private theorem box30555_5_gram0_run0_eq : (box30555_5_start.bind (run row30555Orientation.signs 29 0xa194978387b270b2b08282b0b520b120712032b798758063215387b286b2b382b07282b0326050b842b770b632868063b0826082b5728762b062)) = box30555_5_gram0_run0 := by decide +kernel

private theorem box30555_5_gram0_run : box30555_5_start.bind (run row30555Orientation.signs 29 0xa194978387b270b2b08282b0b520b120712032b798758063215387b286b2b382b07282b0326050b842b770b632868063b0826082b5728762b062) = box30555_5_gram0_run0 :=
  box30555_5_gram0_run0_eq

private def box30555_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30555Orientation.signs box30555_5_gram0_run0 0 0 5 11 (96936633800139) false).map Grid.toRows)
private def box30555_5_gram0_left : Option (Grid 12) := box30555_5_gram0_leftRows.map Grid.ofRows
private theorem box30555_5_gram0_left_eq : splitChild? row30555Orientation.signs box30555_5_gram0_run0 0 0 5 11 (96936633800139) false = box30555_5_gram0_left := by decide +kernel

private def box30555_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30555Orientation.signs box30555_5_gram0_run0 0 0 5 11 (96936633800139) true).map Grid.toRows)
private def box30555_5_gram0_right : Option (Grid 12) := box30555_5_gram0_rightRows.map Grid.ofRows
private theorem box30555_5_gram0_right_eq : splitChild? row30555Orientation.signs box30555_5_gram0_run0 0 0 5 11 (96936633800139) true = box30555_5_gram0_right := by decide +kernel

private def box30555_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_5_gram0_left.bind (run row30555Orientation.signs 13 0x547154a77194a174712094a79783215065b7a597987575b250b2))).map Grid.toRows)
private def box30555_5_gram1_run0 : Option (Grid 12) := box30555_5_gram1_run0Rows.map Grid.ofRows
private theorem box30555_5_gram1_run0_eq : (box30555_5_gram0_left.bind (run row30555Orientation.signs 13 0x547154a77194a174712094a79783215065b7a597987575b250b2)) = box30555_5_gram1_run0 := by decide +kernel

private theorem box30555_5_gram1_run : box30555_5_gram0_left.bind (run row30555Orientation.signs 13 0x547154a77194a174712094a79783215065b7a597987575b250b2) = box30555_5_gram1_run0 :=
  box30555_5_gram1_run0_eq

private def box30555_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30555Orientation.signs box30555_5_gram1_run0 0 0 5 11 (62309462951233) false).map Grid.toRows)
private def box30555_5_gram1_left : Option (Grid 12) := box30555_5_gram1_leftRows.map Grid.ofRows
private theorem box30555_5_gram1_left_eq : splitChild? row30555Orientation.signs box30555_5_gram1_run0 0 0 5 11 (62309462951233) false = box30555_5_gram1_left := by decide +kernel

private def box30555_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30555Orientation.signs box30555_5_gram1_run0 0 0 5 11 (62309462951233) true).map Grid.toRows)
private def box30555_5_gram1_right : Option (Grid 12) := box30555_5_gram1_rightRows.map Grid.ofRows
private theorem box30555_5_gram1_right_eq : splitChild? row30555Orientation.signs box30555_5_gram1_run0 0 0 5 11 (62309462951233) true = box30555_5_gram1_right := by decide +kernel

private def box30555_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_5_gram1_left.bind (run row30555Orientation.signs 20 0xb54154a7a59774b5a574b154978354b275624251983154a7a59742b581b5a57475b265b2b15265b0))).map Grid.toRows)
private def box30555_5_gram2_run0 : Option (Grid 12) := box30555_5_gram2_run0Rows.map Grid.ofRows
private theorem box30555_5_gram2_run0_eq : (box30555_5_gram1_left.bind (run row30555Orientation.signs 20 0xb54154a7a59774b5a574b154978354b275624251983154a7a59742b581b5a57475b265b2b15265b0)) = box30555_5_gram2_run0 := by decide +kernel

private theorem box30555_5_gram2_run : box30555_5_gram1_left.bind (run row30555Orientation.signs 20 0xb54154a7a59774b5a574b154978354b275624251983154a7a59742b581b5a57475b265b2b15265b0) = box30555_5_gram2_run0 :=
  box30555_5_gram2_run0_eq

def box30555_5_gram2 : Tree 12 := .close 20 0xb54154a7a59774b5a574b154978354b275624251983154a7a59742b581b5a57475b265b2b15265b0
private theorem box30555_5_gram2_checked : box30555_5_gram2.checkToFrom row30555Orientation.signs (fun _ => false) box30555_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box30555_5_gram2_run (by decide +kernel)

private def box30555_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_5_gram1_right.bind (run row30555Orientation.signs 32 0x54b0b58054a7a597a7b6ba7550b4a574b0549783984384b240b2ba42b0424391547143717451425140515041316061a994a754a7a597a7b6a2b642b5ba759675947591757194a574978340b26072ba42547174514251ba41b120712094a754a7a597a2b642b5ba75a1759175a265b19471949874a574b1549783806387b286b284b270b250b2b0827562615243915471425198b754a7a59782b5b985b9759175a57475b265b2))).map Grid.toRows)
private def box30555_5_gram3_run0 : Option (Grid 12) := box30555_5_gram3_run0Rows.map Grid.ofRows
private theorem box30555_5_gram3_run0_eq : (box30555_5_gram1_right.bind (run row30555Orientation.signs 32 0x54b0b58054a7a597a7b6ba7550b4a574b0549783984384b240b2ba42b0424391547143717451425140515041316061a994a754a7a597a7b6a2b642b5ba759675947591757194a574978340b26072ba42547174514251ba41b120712094a754a7a597a2b642b5ba75a1759175a265b19471949874a574b1549783806387b286b284b270b250b2b0827562615243915471425198b754a7a59782b5b985b9759175a57475b265b2)) = box30555_5_gram3_run0 := by decide +kernel

private def box30555_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_5_gram3_run0.bind (run row30555Orientation.signs 32 0x54b0b58054a7a597a7b6ba7550b4a574b0549783984384b240b2ba42b0424391547143717451425140515041316061a994a754a7a597a7b6a2b642b5ba759675947591757194a574978340b26072ba42547174514251ba41b120712094a754a7a597a2b642b5))).map Grid.toRows)
private def box30555_5_gram3_run32 : Option (Grid 12) := box30555_5_gram3_run32Rows.map Grid.ofRows
private theorem box30555_5_gram3_run32_eq : (box30555_5_gram3_run0.bind (run row30555Orientation.signs 32 0x54b0b58054a7a597a7b6ba7550b4a574b0549783984384b240b2ba42b0424391547143717451425140515041316061a994a754a7a597a7b6a2b642b5ba759675947591757194a574978340b26072ba42547174514251ba41b120712094a754a7a597a2b642b5)) = box30555_5_gram3_run32 := by decide +kernel

private def box30555_5_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_5_gram3_run32.bind (run row30555Orientation.signs 19 0x54b0b58054a7a597a7b6ba7550b4a574b0549783984384b240b2ba42b0424391547143717451))).map Grid.toRows)
private def box30555_5_gram3_run64 : Option (Grid 12) := box30555_5_gram3_run64Rows.map Grid.ofRows
private theorem box30555_5_gram3_run64_eq : (box30555_5_gram3_run32.bind (run row30555Orientation.signs 19 0x54b0b58054a7a597a7b6ba7550b4a574b0549783984384b240b2ba42b0424391547143717451)) = box30555_5_gram3_run64 := by decide +kernel

private theorem box30555_5_gram3_run : box30555_5_gram1_right.bind (run row30555Orientation.signs 83 0x54b0b58054a7a597a7b6ba7550b4a574b0549783984384b240b2ba42b0424391547143717451425140515041316061a994a754a7a597a7b6a2b642b5ba759675947591757194a574978340b26072ba42547174514251ba41b120712094a754a7a597a2b642b5ba75a1759175a265b19471949874a574b1549783806387b286b284b270b250b2b0827562615243915471425198b754a7a59782b5b985b9759175a57475b265b2) = box30555_5_gram3_run64 :=
  run_from_eq row30555Orientation.signs 32 51 0x54b0b58054a7a597a7b6ba7550b4a574b0549783984384b240b2ba42b0424391547143717451425140515041316061a994a754a7a597a7b6a2b642b5ba759675947591757194a574978340b26072ba42547174514251ba41b120712094a754a7a597a2b642b5ba75a1759175a265b19471949874a574b1549783806387b286b284b270b250b2b0827562615243915471425198b754a7a59782b5b985b9759175a57475b265b2 box30555_5_gram3_run0_eq (run_from_eq row30555Orientation.signs 32 19 0x54b0b58054a7a597a7b6ba7550b4a574b0549783984384b240b2ba42b0424391547143717451425140515041316061a994a754a7a597a7b6a2b642b5ba759675947591757194a574978340b26072ba42547174514251ba41b120712094a754a7a597a2b642b5 box30555_5_gram3_run32_eq (box30555_5_gram3_run64_eq))

def box30555_5_gram3 : Tree 12 := .close 83 0x54b0b58054a7a597a7b6ba7550b4a574b0549783984384b240b2ba42b0424391547143717451425140515041316061a994a754a7a597a7b6a2b642b5ba759675947591757194a574978340b26072ba42547174514251ba41b120712094a754a7a597a2b642b5ba75a1759175a265b19471949874a574b1549783806387b286b284b270b250b2b0827562615243915471425198b754a7a59782b5b985b9759175a57475b265b2
private theorem box30555_5_gram3_checked : box30555_5_gram3.checkToFrom row30555Orientation.signs (fun _ => false) box30555_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box30555_5_gram3_run (by decide +kernel)

def box30555_5_gram1 : Tree 12 := .split 13 0x547154a77194a174712094a79783215065b7a597987575b250b2 5 11 (62309462951233) box30555_5_gram2 box30555_5_gram3
private theorem box30555_5_gram1_checked : box30555_5_gram1.checkToFrom row30555Orientation.signs (fun _ => false) box30555_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box30555_5_gram1_run box30555_5_gram1_left_eq box30555_5_gram1_right_eq box30555_5_gram2_checked box30555_5_gram3_checked

private def box30555_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_5_gram0_right.bind (run row30555Orientation.signs 32 0xb08580635061b05186b061a950b896b763b7b597b985b18591856175b194a174978381738063985387b286b2b372b051504132603160712075b954b953b921b994a7b59740b681b58295b985918561b4b1949783817387b270b260b26132b0513160b1207120312021b950b892b7b597b19781b58295b985647561b4b194985361525471b120712021b992b7b5975497b9856475b194719494a754a7b597a5975497b985978353b898b7b597b985b97565b250b2))).map Grid.toRows)
private def box30555_5_gram4_run0 : Option (Grid 12) := box30555_5_gram4_run0Rows.map Grid.ofRows
private theorem box30555_5_gram4_run0_eq : (box30555_5_gram0_right.bind (run row30555Orientation.signs 32 0xb08580635061b05186b061a950b896b763b7b597b985b18591856175b194a174978381738063985387b286b2b372b051504132603160712075b954b953b921b994a7b59740b681b58295b985918561b4b1949783817387b270b260b26132b0513160b1207120312021b950b892b7b597b19781b58295b985647561b4b194985361525471b120712021b992b7b5975497b9856475b194719494a754a7b597a5975497b985978353b898b7b597b985b97565b250b2)) = box30555_5_gram4_run0 := by decide +kernel

private def box30555_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_5_gram4_run0.bind (run row30555Orientation.signs 32 0xb08580635061b05186b061a950b896b763b7b597b985b18591856175b194a174978381738063985387b286b2b372b051504132603160712075b954b953b921b994a7b59740b681b58295b985918561b4b1949783817387b270b260b26132b0513160b1207120312021b950b892b7b597b19781b5))).map Grid.toRows)
private def box30555_5_gram4_run32 : Option (Grid 12) := box30555_5_gram4_run32Rows.map Grid.ofRows
private theorem box30555_5_gram4_run32_eq : (box30555_5_gram4_run0.bind (run row30555Orientation.signs 32 0xb08580635061b05186b061a950b896b763b7b597b985b18591856175b194a174978381738063985387b286b2b372b051504132603160712075b954b953b921b994a7b59740b681b58295b985918561b4b1949783817387b270b260b26132b0513160b1207120312021b950b892b7b597b19781b5)) = box30555_5_gram4_run32 := by decide +kernel

private def box30555_5_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30555_5_gram4_run32.bind (run row30555Orientation.signs 26 0xb08580635061b05186b061a950b896b763b7b597b985b18591856175b194a174978381738063985387b286b2b372b05150413260))).map Grid.toRows)
private def box30555_5_gram4_run64 : Option (Grid 12) := box30555_5_gram4_run64Rows.map Grid.ofRows
private theorem box30555_5_gram4_run64_eq : (box30555_5_gram4_run32.bind (run row30555Orientation.signs 26 0xb08580635061b05186b061a950b896b763b7b597b985b18591856175b194a174978381738063985387b286b2b372b05150413260)) = box30555_5_gram4_run64 := by decide +kernel

private theorem box30555_5_gram4_run : box30555_5_gram0_right.bind (run row30555Orientation.signs 90 0xb08580635061b05186b061a950b896b763b7b597b985b18591856175b194a174978381738063985387b286b2b372b051504132603160712075b954b953b921b994a7b59740b681b58295b985918561b4b1949783817387b270b260b26132b0513160b1207120312021b950b892b7b597b19781b58295b985647561b4b194985361525471b120712021b992b7b5975497b9856475b194719494a754a7b597a5975497b985978353b898b7b597b985b97565b250b2) = box30555_5_gram4_run64 :=
  run_from_eq row30555Orientation.signs 32 58 0xb08580635061b05186b061a950b896b763b7b597b985b18591856175b194a174978381738063985387b286b2b372b051504132603160712075b954b953b921b994a7b59740b681b58295b985918561b4b1949783817387b270b260b26132b0513160b1207120312021b950b892b7b597b19781b58295b985647561b4b194985361525471b120712021b992b7b5975497b9856475b194719494a754a7b597a5975497b985978353b898b7b597b985b97565b250b2 box30555_5_gram4_run0_eq (run_from_eq row30555Orientation.signs 32 26 0xb08580635061b05186b061a950b896b763b7b597b985b18591856175b194a174978381738063985387b286b2b372b051504132603160712075b954b953b921b994a7b59740b681b58295b985918561b4b1949783817387b270b260b26132b0513160b1207120312021b950b892b7b597b19781b5 box30555_5_gram4_run32_eq (box30555_5_gram4_run64_eq))

def box30555_5_gram4 : Tree 12 := .close 90 0xb08580635061b05186b061a950b896b763b7b597b985b18591856175b194a174978381738063985387b286b2b372b051504132603160712075b954b953b921b994a7b59740b681b58295b985918561b4b1949783817387b270b260b26132b0513160b1207120312021b950b892b7b597b19781b58295b985647561b4b194985361525471b120712021b992b7b5975497b9856475b194719494a754a7b597a5975497b985978353b898b7b597b985b97565b250b2
private theorem box30555_5_gram4_checked : box30555_5_gram4.checkToFrom row30555Orientation.signs (fun _ => false) box30555_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box30555_5_gram4_run (by decide +kernel)

def box30555_5_gram0 : Tree 12 := .split 29 0xa194978387b270b2b08282b0b520b120712032b798758063215387b286b2b382b07282b0326050b842b770b632868063b0826082b5728762b062 5 11 (96936633800139) box30555_5_gram1 box30555_5_gram4
private theorem box30555_5_gram0_checked : box30555_5_gram0.checkToFrom row30555Orientation.signs (fun _ => false) box30555_5_start = true :=
  Tree.checkToFrom_split_eq box30555_5_gram0_run box30555_5_gram0_left_eq box30555_5_gram0_right_eq box30555_5_gram1_checked box30555_5_gram4_checked

def box30555_5 : CoherenceTree 12 := .box box30555_5_gram0

theorem box30555_5_checked : box30555_5.withAngles row30555Pattern row30555Orientation.signs row30555Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30555Pattern) (s := row30555Orientation.signs) (cuts := row30555Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box30555_5_gram0)
    box30555_5_start_eq box30555_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
