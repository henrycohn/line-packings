module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9611Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9611Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9611 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9611_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9611Pattern row9611Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box9611_5_start : Option (Grid 12) := box9611_5_startRows.map Grid.ofRows
private theorem box9611_5_start_eq : (some (angleStart row9611Pattern row9611Cuts (207112806300908, 207482242207841))) = box9611_5_start := by decide +kernel

private def box9611_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_5_start.bind (run row9611Orientation.signs 32 0x90b8b064a25442632163904250426132603280316031403163214321b48054802130321092b8b286b0868164426321635042613243619241823180316031632143214021b26021303210b0868164426321636132603243616031632143212130321042632163613263214321213032104263216363214321213032102163213032102163213032102163213032102163814332402140431040314310403132604310436140212140))).map Grid.toRows)
private def box9611_5_gram0_run0 : Option (Grid 12) := box9611_5_gram0_run0Rows.map Grid.ofRows
private theorem box9611_5_gram0_run0_eq : (box9611_5_start.bind (run row9611Orientation.signs 32 0x90b8b064a25442632163904250426132603280316031403163214321b48054802130321092b8b286b0868164426321635042613243619241823180316031632143214021b26021303210b0868164426321636132603243616031632143212130321042632163613263214321213032104263216363214321213032102163213032102163213032102163213032102163814332402140431040314310403132604310436140212140)) = box9611_5_gram0_run0 := by decide +kernel

private def box9611_5_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_5_gram0_run0.bind (run row9611Orientation.signs 32 0x90b8b064a25442632163904250426132603280316031403163214321b48054802130321092b8b286b0868164426321635042613243619241823180316031632143214021b26021303210b08681644263216361326032436160316321432121303210426321636132))).map Grid.toRows)
private def box9611_5_gram0_run32 : Option (Grid 12) := box9611_5_gram0_run32Rows.map Grid.ofRows
private theorem box9611_5_gram0_run32_eq : (box9611_5_gram0_run0.bind (run row9611Orientation.signs 32 0x90b8b064a25442632163904250426132603280316031403163214321b48054802130321092b8b286b0868164426321635042613243619241823180316031632143214021b26021303210b08681644263216361326032436160316321432121303210426321636132)) = box9611_5_gram0_run32 := by decide +kernel

private def box9611_5_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_5_gram0_run32.bind (run row9611Orientation.signs 20 0x90b8b064a25442632163904250426132603280316031403163214321b48054802130321092b8b286))).map Grid.toRows)
private def box9611_5_gram0_run64 : Option (Grid 12) := box9611_5_gram0_run64Rows.map Grid.ofRows
private theorem box9611_5_gram0_run64_eq : (box9611_5_gram0_run32.bind (run row9611Orientation.signs 20 0x90b8b064a25442632163904250426132603280316031403163214321b48054802130321092b8b286)) = box9611_5_gram0_run64 := by decide +kernel

private theorem box9611_5_gram0_run : box9611_5_start.bind (run row9611Orientation.signs 84 0x90b8b064a25442632163904250426132603280316031403163214321b48054802130321092b8b286b0868164426321635042613243619241823180316031632143214021b26021303210b0868164426321636132603243616031632143212130321042632163613263214321213032104263216363214321213032102163213032102163213032102163213032102163814332402140431040314310403132604310436140212140) = box9611_5_gram0_run64 :=
  run_from_eq row9611Orientation.signs 32 52 0x90b8b064a25442632163904250426132603280316031403163214321b48054802130321092b8b286b0868164426321635042613243619241823180316031632143214021b26021303210b0868164426321636132603243616031632143212130321042632163613263214321213032104263216363214321213032102163213032102163213032102163213032102163814332402140431040314310403132604310436140212140 box9611_5_gram0_run0_eq (run_from_eq row9611Orientation.signs 32 20 0x90b8b064a25442632163904250426132603280316031403163214321b48054802130321092b8b286b0868164426321635042613243619241823180316031632143214021b26021303210b08681644263216361326032436160316321432121303210426321636132 box9611_5_gram0_run32_eq (box9611_5_gram0_run64_eq))

private def box9611_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_5_gram0_run64 0 0 1 9 (98570883173064) false).map Grid.toRows)
private def box9611_5_gram0_left : Option (Grid 12) := box9611_5_gram0_leftRows.map Grid.ofRows
private theorem box9611_5_gram0_left_eq : splitChild? row9611Orientation.signs box9611_5_gram0_run64 0 0 1 9 (98570883173064) false = box9611_5_gram0_left := by decide +kernel

private def box9611_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_5_gram0_run64 0 0 1 9 (98570883173064) true).map Grid.toRows)
private def box9611_5_gram0_right : Option (Grid 12) := box9611_5_gram0_rightRows.map Grid.ofRows
private theorem box9611_5_gram0_right_eq : splitChild? row9611Orientation.signs box9611_5_gram0_run64 0 0 1 9 (98570883173064) true = box9611_5_gram0_right := by decide +kernel

private def box9611_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_5_gram0_left.bind (run row9611Orientation.signs 11 0x90a5a094a453a0525342908143619041432154809540))).map Grid.toRows)
private def box9611_5_gram1_run0 : Option (Grid 12) := box9611_5_gram1_run0Rows.map Grid.ofRows
private theorem box9611_5_gram1_run0_eq : (box9611_5_gram0_left.bind (run row9611Orientation.signs 11 0x90a5a094a453a0525342908143619041432154809540)) = box9611_5_gram1_run0 := by decide +kernel

private theorem box9611_5_gram1_run : box9611_5_gram0_left.bind (run row9611Orientation.signs 11 0x90a5a094a453a0525342908143619041432154809540) = box9611_5_gram1_run0 :=
  box9611_5_gram1_run0_eq

def box9611_5_gram1 : Tree 12 := .close 11 0x90a5a094a453a0525342908143619041432154809540
private theorem box9611_5_gram1_checked : box9611_5_gram1.checkToFrom row9611Orientation.signs (fun _ => false) box9611_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box9611_5_gram1_run (by decide +kernel)

private def box9611_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_5_gram0_right.bind (run row9611Orientation.signs 16 0x40a990a5a094a453a05253429042504243619241432140215480954021303210))).map Grid.toRows)
private def box9611_5_gram2_run0 : Option (Grid 12) := box9611_5_gram2_run0Rows.map Grid.ofRows
private theorem box9611_5_gram2_run0_eq : (box9611_5_gram0_right.bind (run row9611Orientation.signs 16 0x40a990a5a094a453a05253429042504243619241432140215480954021303210)) = box9611_5_gram2_run0 := by decide +kernel

private theorem box9611_5_gram2_run : box9611_5_gram0_right.bind (run row9611Orientation.signs 16 0x40a990a5a094a453a05253429042504243619241432140215480954021303210) = box9611_5_gram2_run0 :=
  box9611_5_gram2_run0_eq

def box9611_5_gram2 : Tree 12 := .close 16 0x40a990a5a094a453a05253429042504243619241432140215480954021303210
private theorem box9611_5_gram2_checked : box9611_5_gram2.checkToFrom row9611Orientation.signs (fun _ => false) box9611_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box9611_5_gram2_run (by decide +kernel)

def box9611_5_gram0 : Tree 12 := .split 84 0x90b8b064a25442632163904250426132603280316031403163214321b48054802130321092b8b286b0868164426321635042613243619241823180316031632143214021b26021303210b0868164426321636132603243616031632143212130321042632163613263214321213032104263216363214321213032102163213032102163213032102163213032102163814332402140431040314310403132604310436140212140 1 9 (98570883173064) box9611_5_gram1 box9611_5_gram2
private theorem box9611_5_gram0_checked : box9611_5_gram0.checkToFrom row9611Orientation.signs (fun _ => false) box9611_5_start = true :=
  Tree.checkToFrom_split_eq box9611_5_gram0_run box9611_5_gram0_left_eq box9611_5_gram0_right_eq box9611_5_gram1_checked box9611_5_gram2_checked

def box9611_5 : CoherenceTree 12 := .box box9611_5_gram0

theorem box9611_5_checked : box9611_5.withAngles row9611Pattern row9611Orientation.signs row9611Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9611Pattern) (s := row9611Orientation.signs) (cuts := row9611Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box9611_5_gram0)
    box9611_5_start_eq box9611_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
