module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21113 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21113_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21113Pattern row21113Cuts (206004498580110, 206743370393976)))).map Grid.toRows)
private def box21113_2_start : Option (Grid 12) := box21113_2_startRows.map Grid.ofRows
private theorem box21113_2_start_eq : (some (angleStart row21113Pattern row21113Cuts (206004498580110, 206743370393976))) = box21113_2_start := by decide +kernel

private def box21113_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_2_start.bind (run row21113Orientation.signs 6 0x65815461738565a286b16140))).map Grid.toRows)
private def box21113_2_gram0_run0 : Option (Grid 12) := box21113_2_gram0_run0Rows.map Grid.ofRows
private theorem box21113_2_gram0_run0_eq : (box21113_2_start.bind (run row21113Orientation.signs 6 0x65815461738565a286b16140)) = box21113_2_gram0_run0 := by decide +kernel

private theorem box21113_2_gram0_run : box21113_2_start.bind (run row21113Orientation.signs 6 0x65815461738565a286b16140) = box21113_2_gram0_run0 :=
  box21113_2_gram0_run0_eq

private def box21113_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21113Orientation.signs box21113_2_gram0_run0 0 0 1 2 (81986642134916) false).map Grid.toRows)
private def box21113_2_gram0_left : Option (Grid 12) := box21113_2_gram0_leftRows.map Grid.ofRows
private theorem box21113_2_gram0_left_eq : splitChild? row21113Orientation.signs box21113_2_gram0_run0 0 0 1 2 (81986642134916) false = box21113_2_gram0_left := by decide +kernel

private def box21113_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21113Orientation.signs box21113_2_gram0_run0 0 0 1 2 (81986642134916) true).map Grid.toRows)
private def box21113_2_gram0_right : Option (Grid 12) := box21113_2_gram0_rightRows.map Grid.ofRows
private theorem box21113_2_gram0_right_eq : splitChild? row21113Orientation.signs box21113_2_gram0_run0 0 0 1 2 (81986642134916) true = box21113_2_gram0_right := by decide +kernel

private def box21113_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_2_gram0_left.bind (run row21113Orientation.signs 32 0xb781b741b460813074a97184b08480747054807384537453804360a2a462a73275328132b471a0514231a3215321b4607120321074a9a2b521b5847571b47194b78475848274735470548453745360a2a462a162b052b742a732b261b251a051b4606140541074a9a2b58253425360a2a462a162b152b052a732b251a0514231a321532150213210a2b521b54253a162b261b251))).map Grid.toRows)
private def box21113_2_gram1_run0 : Option (Grid 12) := box21113_2_gram1_run0Rows.map Grid.ofRows
private theorem box21113_2_gram1_run0_eq : (box21113_2_gram0_left.bind (run row21113Orientation.signs 32 0xb781b741b460813074a97184b08480747054807384537453804360a2a462a73275328132b471a0514231a3215321b4607120321074a9a2b521b5847571b47194b78475848274735470548453745360a2a462a162b052b742a732b261b251a051b4606140541074a9a2b58253425360a2a462a162b152b052a732b251a0514231a321532150213210a2b521b54253a162b261b251)) = box21113_2_gram1_run0 := by decide +kernel

private def box21113_2_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_2_gram1_run0.bind (run row21113Orientation.signs 32 0xb781b741b460813074a97184b08480747054807384537453804360a2a462a73275328132b471a0514231a3215321b4607120321074a9a2b521b5847571b47194b78475848274735470548453745360a2a462a162))).map Grid.toRows)
private def box21113_2_gram1_run32 : Option (Grid 12) := box21113_2_gram1_run32Rows.map Grid.ofRows
private theorem box21113_2_gram1_run32_eq : (box21113_2_gram1_run0.bind (run row21113Orientation.signs 32 0xb781b741b460813074a97184b08480747054807384537453804360a2a462a73275328132b471a0514231a3215321b4607120321074a9a2b521b5847571b47194b78475848274735470548453745360a2a462a162)) = box21113_2_gram1_run32 := by decide +kernel

private def box21113_2_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_2_gram1_run32.bind (run row21113Orientation.signs 10 0xb781b741b460813074a97184b084807470548073))).map Grid.toRows)
private def box21113_2_gram1_run64 : Option (Grid 12) := box21113_2_gram1_run64Rows.map Grid.ofRows
private theorem box21113_2_gram1_run64_eq : (box21113_2_gram1_run32.bind (run row21113Orientation.signs 10 0xb781b741b460813074a97184b084807470548073)) = box21113_2_gram1_run64 := by decide +kernel

private theorem box21113_2_gram1_run : box21113_2_gram0_left.bind (run row21113Orientation.signs 74 0xb781b741b460813074a97184b08480747054807384537453804360a2a462a73275328132b471a0514231a3215321b4607120321074a9a2b521b5847571b47194b78475848274735470548453745360a2a462a162b052b742a732b261b251a051b4606140541074a9a2b58253425360a2a462a162b152b052a732b251a0514231a321532150213210a2b521b54253a162b261b251) = box21113_2_gram1_run64 :=
  run_from_eq row21113Orientation.signs 32 42 0xb781b741b460813074a97184b08480747054807384537453804360a2a462a73275328132b471a0514231a3215321b4607120321074a9a2b521b5847571b47194b78475848274735470548453745360a2a462a162b052b742a732b261b251a051b4606140541074a9a2b58253425360a2a462a162b152b052a732b251a0514231a321532150213210a2b521b54253a162b261b251 box21113_2_gram1_run0_eq (run_from_eq row21113Orientation.signs 32 10 0xb781b741b460813074a97184b08480747054807384537453804360a2a462a73275328132b471a0514231a3215321b4607120321074a9a2b521b5847571b47194b78475848274735470548453745360a2a462a162 box21113_2_gram1_run32_eq (box21113_2_gram1_run64_eq))

def box21113_2_gram1 : Tree 12 := .close 74 0xb781b741b460813074a97184b08480747054807384537453804360a2a462a73275328132b471a0514231a3215321b4607120321074a9a2b521b5847571b47194b78475848274735470548453745360a2a462a162b052b742a732b261b251a051b4606140541074a9a2b58253425360a2a462a162b152b052a732b251a0514231a321532150213210a2b521b54253a162b261b251
private theorem box21113_2_gram1_checked : box21113_2_gram1.checkToFrom row21113Orientation.signs (fun _ => false) box21113_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box21113_2_gram1_run (by decide +kernel)

private def box21113_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_2_gram0_right.bind (run row21113Orientation.signs 16 0xa3b8a851b321a162b3527032b261b25121303210213032102130321021303210))).map Grid.toRows)
private def box21113_2_gram2_run0 : Option (Grid 12) := box21113_2_gram2_run0Rows.map Grid.ofRows
private theorem box21113_2_gram2_run0_eq : (box21113_2_gram0_right.bind (run row21113Orientation.signs 16 0xa3b8a851b321a162b3527032b261b25121303210213032102130321021303210)) = box21113_2_gram2_run0 := by decide +kernel

private theorem box21113_2_gram2_run : box21113_2_gram0_right.bind (run row21113Orientation.signs 16 0xa3b8a851b321a162b3527032b261b25121303210213032102130321021303210) = box21113_2_gram2_run0 :=
  box21113_2_gram2_run0_eq

private def box21113_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21113Orientation.signs box21113_2_gram2_run0 0 0 1 2 (92880521025062) false).map Grid.toRows)
private def box21113_2_gram2_left : Option (Grid 12) := box21113_2_gram2_leftRows.map Grid.ofRows
private theorem box21113_2_gram2_left_eq : splitChild? row21113Orientation.signs box21113_2_gram2_run0 0 0 1 2 (92880521025062) false = box21113_2_gram2_left := by decide +kernel

private def box21113_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21113Orientation.signs box21113_2_gram2_run0 0 0 1 2 (92880521025062) true).map Grid.toRows)
private def box21113_2_gram2_right : Option (Grid 12) := box21113_2_gram2_rightRows.map Grid.ofRows
private theorem box21113_2_gram2_right_eq : splitChild? row21113Orientation.signs box21113_2_gram2_run0 0 0 1 2 (92880521025062) true = box21113_2_gram2_right := by decide +kernel

private def box21113_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_2_gram2_left.bind (run row21113Orientation.signs 32 0x7143743274a973b871847342a732b761b3217640614074a9a3b8a2b584537453a462b35260527642a732b261a82176216140541074a9a3b8a2b5738582536543a462a162b352635260526542a7327132b261b25142316521b321a32153215021712042103210))).map Grid.toRows)
private def box21113_2_gram3_run0 : Option (Grid 12) := box21113_2_gram3_run0Rows.map Grid.ofRows
private theorem box21113_2_gram3_run0_eq : (box21113_2_gram2_left.bind (run row21113Orientation.signs 32 0x7143743274a973b871847342a732b761b3217640614074a9a3b8a2b584537453a462b35260527642a732b261a82176216140541074a9a3b8a2b5738582536543a462a162b352635260526542a7327132b261b25142316521b321a32153215021712042103210)) = box21113_2_gram3_run0 := by decide +kernel

private def box21113_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_2_gram3_run0.bind (run row21113Orientation.signs 19 0x7143743274a973b871847342a732b761b3217640614074a9a3b8a2b584537453a462b3526052))).map Grid.toRows)
private def box21113_2_gram3_run32 : Option (Grid 12) := box21113_2_gram3_run32Rows.map Grid.ofRows
private theorem box21113_2_gram3_run32_eq : (box21113_2_gram3_run0.bind (run row21113Orientation.signs 19 0x7143743274a973b871847342a732b761b3217640614074a9a3b8a2b584537453a462b3526052)) = box21113_2_gram3_run32 := by decide +kernel

private theorem box21113_2_gram3_run : box21113_2_gram2_left.bind (run row21113Orientation.signs 51 0x7143743274a973b871847342a732b761b3217640614074a9a3b8a2b584537453a462b35260527642a732b261a82176216140541074a9a3b8a2b5738582536543a462a162b352635260526542a7327132b261b25142316521b321a32153215021712042103210) = box21113_2_gram3_run32 :=
  run_from_eq row21113Orientation.signs 32 19 0x7143743274a973b871847342a732b761b3217640614074a9a3b8a2b584537453a462b35260527642a732b261a82176216140541074a9a3b8a2b5738582536543a462a162b352635260526542a7327132b261b25142316521b321a32153215021712042103210 box21113_2_gram3_run0_eq (box21113_2_gram3_run32_eq)

def box21113_2_gram3 : Tree 12 := .close 51 0x7143743274a973b871847342a732b761b3217640614074a9a3b8a2b584537453a462b35260527642a732b261a82176216140541074a9a3b8a2b5738582536543a462a162b352635260526542a7327132b261b25142316521b321a32153215021712042103210
private theorem box21113_2_gram3_checked : box21113_2_gram3.checkToFrom row21113Orientation.signs (fun _ => false) box21113_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box21113_2_gram3_run (by decide +kernel)

private def box21113_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_2_gram2_right.bind (run row21113Orientation.signs 32 0x90b690a6b096b9a5a094b084967495748074905495a374537342704295327532b06153217640614021305410321074a9a3b8907673859674a462b352605276427042a7327532b261a0514231a82176216521b321a32153215021b460824061402130742071204210321074a9a3b89087a2b57385985384538253a462a162b352b05260526542a7327532743254327032b261b251805142316521b321a321732153215021213071203210))).map Grid.toRows)
private def box21113_2_gram4_run0 : Option (Grid 12) := box21113_2_gram4_run0Rows.map Grid.ofRows
private theorem box21113_2_gram4_run0_eq : (box21113_2_gram2_right.bind (run row21113Orientation.signs 32 0x90b690a6b096b9a5a094b084967495748074905495a374537342704295327532b06153217640614021305410321074a9a3b8907673859674a462b352605276427042a7327532b261a0514231a82176216521b321a32153215021b460824061402130742071204210321074a9a3b89087a2b57385985384538253a462a162b352b05260526542a7327532743254327032b261b251805142316521b321a321732153215021213071203210)) = box21113_2_gram4_run0 := by decide +kernel

private def box21113_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_2_gram4_run0.bind (run row21113Orientation.signs 32 0x90b690a6b096b9a5a094b084967495748074905495a374537342704295327532b06153217640614021305410321074a9a3b8907673859674a462b352605276427042a7327532b261a0514231a82176216521b321a32153215021b4608240614021307420712042103210))).map Grid.toRows)
private def box21113_2_gram4_run32 : Option (Grid 12) := box21113_2_gram4_run32Rows.map Grid.ofRows
private theorem box21113_2_gram4_run32_eq : (box21113_2_gram4_run0.bind (run row21113Orientation.signs 32 0x90b690a6b096b9a5a094b084967495748074905495a374537342704295327532b06153217640614021305410321074a9a3b8907673859674a462b352605276427042a7327532b261a0514231a82176216521b321a32153215021b4608240614021307420712042103210)) = box21113_2_gram4_run32 := by decide +kernel

private def box21113_2_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_2_gram4_run32.bind (run row21113Orientation.signs 21 0x90b690a6b096b9a5a094b084967495748074905495a374537342704295327532b0615321764061402130))).map Grid.toRows)
private def box21113_2_gram4_run64 : Option (Grid 12) := box21113_2_gram4_run64Rows.map Grid.ofRows
private theorem box21113_2_gram4_run64_eq : (box21113_2_gram4_run32.bind (run row21113Orientation.signs 21 0x90b690a6b096b9a5a094b084967495748074905495a374537342704295327532b0615321764061402130)) = box21113_2_gram4_run64 := by decide +kernel

private theorem box21113_2_gram4_run : box21113_2_gram2_right.bind (run row21113Orientation.signs 85 0x90b690a6b096b9a5a094b084967495748074905495a374537342704295327532b06153217640614021305410321074a9a3b8907673859674a462b352605276427042a7327532b261a0514231a82176216521b321a32153215021b460824061402130742071204210321074a9a3b89087a2b57385985384538253a462a162b352b05260526542a7327532743254327032b261b251805142316521b321a321732153215021213071203210) = box21113_2_gram4_run64 :=
  run_from_eq row21113Orientation.signs 32 53 0x90b690a6b096b9a5a094b084967495748074905495a374537342704295327532b06153217640614021305410321074a9a3b8907673859674a462b352605276427042a7327532b261a0514231a82176216521b321a32153215021b460824061402130742071204210321074a9a3b89087a2b57385985384538253a462a162b352b05260526542a7327532743254327032b261b251805142316521b321a321732153215021213071203210 box21113_2_gram4_run0_eq (run_from_eq row21113Orientation.signs 32 21 0x90b690a6b096b9a5a094b084967495748074905495a374537342704295327532b06153217640614021305410321074a9a3b8907673859674a462b352605276427042a7327532b261a0514231a82176216521b321a32153215021b4608240614021307420712042103210 box21113_2_gram4_run32_eq (box21113_2_gram4_run64_eq))

def box21113_2_gram4 : Tree 12 := .close 85 0x90b690a6b096b9a5a094b084967495748074905495a374537342704295327532b06153217640614021305410321074a9a3b8907673859674a462b352605276427042a7327532b261a0514231a82176216521b321a32153215021b460824061402130742071204210321074a9a3b89087a2b57385985384538253a462a162b352b05260526542a7327532743254327032b261b251805142316521b321a321732153215021213071203210
private theorem box21113_2_gram4_checked : box21113_2_gram4.checkToFrom row21113Orientation.signs (fun _ => false) box21113_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box21113_2_gram4_run (by decide +kernel)

def box21113_2_gram2 : Tree 12 := .split 16 0xa3b8a851b321a162b3527032b261b25121303210213032102130321021303210 1 2 (92880521025062) box21113_2_gram3 box21113_2_gram4
private theorem box21113_2_gram2_checked : box21113_2_gram2.checkToFrom row21113Orientation.signs (fun _ => false) box21113_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box21113_2_gram2_run box21113_2_gram2_left_eq box21113_2_gram2_right_eq box21113_2_gram3_checked box21113_2_gram4_checked

def box21113_2_gram0 : Tree 12 := .split 6 0x65815461738565a286b16140 1 2 (81986642134916) box21113_2_gram1 box21113_2_gram2
private theorem box21113_2_gram0_checked : box21113_2_gram0.checkToFrom row21113Orientation.signs (fun _ => false) box21113_2_start = true :=
  Tree.checkToFrom_split_eq box21113_2_gram0_run box21113_2_gram0_left_eq box21113_2_gram0_right_eq box21113_2_gram1_checked box21113_2_gram2_checked

def box21113_2 : CoherenceTree 12 := .box box21113_2_gram0

theorem box21113_2_checked : box21113_2.withAngles row21113Pattern row21113Orientation.signs row21113Cuts
    (fun _ _ => false) (206004498580110, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21113Pattern) (s := row21113Orientation.signs) (cuts := row21113Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206743370393976)) (t := box21113_2_gram0)
    box21113_2_start_eq box21113_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
