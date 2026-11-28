module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21111Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21111Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21111 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21111_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21111Pattern row21111Cuts (205265626766245, 206004498580110)))).map Grid.toRows)
private def box21111_1_start : Option (Grid 12) := box21111_1_startRows.map Grid.ofRows
private theorem box21111_1_start_eq : (some (angleStart row21111Pattern row21111Cuts (205265626766245, 206004498580110))) = box21111_1_start := by decide +kernel

private def box21111_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21111_1_start.bind (run row21111Orientation.signs 14 0x21303210215354322130321042532153326063406140213063103210))).map Grid.toRows)
private def box21111_1_gram0_run0 : Option (Grid 12) := box21111_1_gram0_run0Rows.map Grid.ofRows
private theorem box21111_1_gram0_run0_eq : (box21111_1_start.bind (run row21111Orientation.signs 14 0x21303210215354322130321042532153326063406140213063103210)) = box21111_1_gram0_run0 := by decide +kernel

private theorem box21111_1_gram0_run : box21111_1_start.bind (run row21111Orientation.signs 14 0x21303210215354322130321042532153326063406140213063103210) = box21111_1_gram0_run0 :=
  box21111_1_gram0_run0_eq

private def box21111_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21111Orientation.signs box21111_1_gram0_run0 0 0 1 2 (80442604783422) false).map Grid.toRows)
private def box21111_1_gram0_left : Option (Grid 12) := box21111_1_gram0_leftRows.map Grid.ofRows
private theorem box21111_1_gram0_left_eq : splitChild? row21111Orientation.signs box21111_1_gram0_run0 0 0 1 2 (80442604783422) false = box21111_1_gram0_left := by decide +kernel

private def box21111_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21111Orientation.signs box21111_1_gram0_run0 0 0 1 2 (80442604783422) true).map Grid.toRows)
private def box21111_1_gram0_right : Option (Grid 12) := box21111_1_gram0_rightRows.map Grid.ofRows
private theorem box21111_1_gram0_right_eq : splitChild? row21111Orientation.signs box21111_1_gram0_run0 0 0 1 2 (80442604783422) true = box21111_1_gram0_right := by decide +kernel

private def box21111_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21111_1_gram0_left.bind (run row21111Orientation.signs 32 0xb264b472b462746276b1b261b25142316140321074a942b6a7b5a4b521b5b4a5b1a5ba54b4626052a432a1327132b2514231ba215410321021b565b2b1527152b261b2515021))).map Grid.toRows)
private def box21111_1_gram1_run0 : Option (Grid 12) := box21111_1_gram1_run0Rows.map Grid.ofRows
private theorem box21111_1_gram1_run0_eq : (box21111_1_gram0_left.bind (run row21111Orientation.signs 32 0xb264b472b462746276b1b261b25142316140321074a942b6a7b5a4b521b5b4a5b1a5ba54b4626052a432a1327132b2514231ba215410321021b565b2b1527152b261b2515021)) = box21111_1_gram1_run0 := by decide +kernel

private def box21111_1_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21111_1_gram1_run0.bind (run row21111Orientation.signs 3 0xb264b472b462))).map Grid.toRows)
private def box21111_1_gram1_run32 : Option (Grid 12) := box21111_1_gram1_run32Rows.map Grid.ofRows
private theorem box21111_1_gram1_run32_eq : (box21111_1_gram1_run0.bind (run row21111Orientation.signs 3 0xb264b472b462)) = box21111_1_gram1_run32 := by decide +kernel

private theorem box21111_1_gram1_run : box21111_1_gram0_left.bind (run row21111Orientation.signs 35 0xb264b472b462746276b1b261b25142316140321074a942b6a7b5a4b521b5b4a5b1a5ba54b4626052a432a1327132b2514231ba215410321021b565b2b1527152b261b2515021) = box21111_1_gram1_run32 :=
  run_from_eq row21111Orientation.signs 32 3 0xb264b472b462746276b1b261b25142316140321074a942b6a7b5a4b521b5b4a5b1a5ba54b4626052a432a1327132b2514231ba215410321021b565b2b1527152b261b2515021 box21111_1_gram1_run0_eq (box21111_1_gram1_run32_eq)

def box21111_1_gram1 : Tree 12 := .close 35 0xb264b472b462746276b1b261b25142316140321074a942b6a7b5a4b521b5b4a5b1a5ba54b4626052a432a1327132b2514231ba215410321021b565b2b1527152b261b2515021
private theorem box21111_1_gram1_checked : box21111_1_gram1.checkToFrom row21111Orientation.signs (fun _ => false) box21111_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box21111_1_gram1_run (by decide +kernel)

private def box21111_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21111_1_gram0_right.bind (run row21111Orientation.signs 32 0x74a9b1a5a732a1327132a460739595a3a253a051a621a3b8b3a2b352a132b261b251614021303210a3b8a6b5b1a5b3526052a132b251ba21652173215021213071203210a6406540213054103210b1a5a653a453b3a2a432a1327032b261b251a0514231ba2150216540213054103210a132b261502121303210))).map Grid.toRows)
private def box21111_1_gram2_run0 : Option (Grid 12) := box21111_1_gram2_run0Rows.map Grid.ofRows
private theorem box21111_1_gram2_run0_eq : (box21111_1_gram0_right.bind (run row21111Orientation.signs 32 0x74a9b1a5a732a1327132a460739595a3a253a051a621a3b8b3a2b352a132b261b251614021303210a3b8a6b5b1a5b3526052a132b251ba21652173215021213071203210a6406540213054103210b1a5a653a453b3a2a432a1327032b261b251a0514231ba2150216540213054103210a132b261502121303210)) = box21111_1_gram2_run0 := by decide +kernel

private def box21111_1_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21111_1_gram2_run0.bind (run row21111Orientation.signs 29 0x74a9b1a5a732a1327132a460739595a3a253a051a621a3b8b3a2b352a132b261b251614021303210a3b8a6b5b1a5b3526052a132b251ba216521))).map Grid.toRows)
private def box21111_1_gram2_run32 : Option (Grid 12) := box21111_1_gram2_run32Rows.map Grid.ofRows
private theorem box21111_1_gram2_run32_eq : (box21111_1_gram2_run0.bind (run row21111Orientation.signs 29 0x74a9b1a5a732a1327132a460739595a3a253a051a621a3b8b3a2b352a132b261b251614021303210a3b8a6b5b1a5b3526052a132b251ba216521)) = box21111_1_gram2_run32 := by decide +kernel

private theorem box21111_1_gram2_run : box21111_1_gram0_right.bind (run row21111Orientation.signs 61 0x74a9b1a5a732a1327132a460739595a3a253a051a621a3b8b3a2b352a132b261b251614021303210a3b8a6b5b1a5b3526052a132b251ba21652173215021213071203210a6406540213054103210b1a5a653a453b3a2a432a1327032b261b251a0514231ba2150216540213054103210a132b261502121303210) = box21111_1_gram2_run32 :=
  run_from_eq row21111Orientation.signs 32 29 0x74a9b1a5a732a1327132a460739595a3a253a051a621a3b8b3a2b352a132b261b251614021303210a3b8a6b5b1a5b3526052a132b251ba21652173215021213071203210a6406540213054103210b1a5a653a453b3a2a432a1327032b261b251a0514231ba2150216540213054103210a132b261502121303210 box21111_1_gram2_run0_eq (box21111_1_gram2_run32_eq)

private def box21111_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21111Orientation.signs box21111_1_gram2_run32 0 0 1 2 (91392790151815) false).map Grid.toRows)
private def box21111_1_gram2_left : Option (Grid 12) := box21111_1_gram2_leftRows.map Grid.ofRows
private theorem box21111_1_gram2_left_eq : splitChild? row21111Orientation.signs box21111_1_gram2_run32 0 0 1 2 (91392790151815) false = box21111_1_gram2_left := by decide +kernel

private def box21111_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21111Orientation.signs box21111_1_gram2_run32 0 0 1 2 (91392790151815) true).map Grid.toRows)
private def box21111_1_gram2_right : Option (Grid 12) := box21111_1_gram2_rightRows.map Grid.ofRows
private theorem box21111_1_gram2_right_eq : splitChild? row21111Orientation.signs box21111_1_gram2_run32 0 0 1 2 (91392790151815) true = box21111_1_gram2_right := by decide +kernel

private def box21111_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21111_1_gram2_left.bind (run row21111Orientation.signs 32 0x764276b1b7617640614074a9b7a84297a4b5b1a5a79492a3a253a4b2b4627462b152605276426542a732a432a132713276b1b261b251543142316521732153215021712042103210))).map Grid.toRows)
private def box21111_1_gram3_run0 : Option (Grid 12) := box21111_1_gram3_run0Rows.map Grid.ofRows
private theorem box21111_1_gram3_run0_eq : (box21111_1_gram2_left.bind (run row21111Orientation.signs 32 0x764276b1b7617640614074a9b7a84297a4b5b1a5a79492a3a253a4b2b4627462b152605276426542a732a432a132713276b1b261b251543142316521732153215021712042103210)) = box21111_1_gram3_run0 := by decide +kernel

private def box21111_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21111_1_gram3_run0.bind (run row21111Orientation.signs 4 0x764276b1b7617640))).map Grid.toRows)
private def box21111_1_gram3_run32 : Option (Grid 12) := box21111_1_gram3_run32Rows.map Grid.ofRows
private theorem box21111_1_gram3_run32_eq : (box21111_1_gram3_run0.bind (run row21111Orientation.signs 4 0x764276b1b7617640)) = box21111_1_gram3_run32 := by decide +kernel

private theorem box21111_1_gram3_run : box21111_1_gram2_left.bind (run row21111Orientation.signs 36 0x764276b1b7617640614074a9b7a84297a4b5b1a5a79492a3a253a4b2b4627462b152605276426542a732a432a132713276b1b261b251543142316521732153215021712042103210) = box21111_1_gram3_run32 :=
  run_from_eq row21111Orientation.signs 32 4 0x764276b1b7617640614074a9b7a84297a4b5b1a5a79492a3a253a4b2b4627462b152605276426542a732a432a132713276b1b261b251543142316521732153215021712042103210 box21111_1_gram3_run0_eq (box21111_1_gram3_run32_eq)

def box21111_1_gram3 : Tree 12 := .close 36 0x764276b1b7617640614074a9b7a84297a4b5b1a5a79492a3a253a4b2b4627462b152605276426542a732a432a132713276b1b261b251543142316521732153215021712042103210
private theorem box21111_1_gram3_checked : box21111_1_gram3.checkToFrom row21111Orientation.signs (fun _ => false) box21111_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box21111_1_gram3_run (by decide +kernel)

private def box21111_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21111_1_gram2_right.bind (run row21111Orientation.signs 29 0xb761764061407120b7a8b1a57495a79495a39573a4537462605276426542a7327532a432a132713276b142316521732153215021213071203210))).map Grid.toRows)
private def box21111_1_gram4_run0 : Option (Grid 12) := box21111_1_gram4_run0Rows.map Grid.ofRows
private theorem box21111_1_gram4_run0_eq : (box21111_1_gram2_right.bind (run row21111Orientation.signs 29 0xb761764061407120b7a8b1a57495a79495a39573a4537462605276426542a7327532a432a132713276b142316521732153215021213071203210)) = box21111_1_gram4_run0 := by decide +kernel

private theorem box21111_1_gram4_run : box21111_1_gram2_right.bind (run row21111Orientation.signs 29 0xb761764061407120b7a8b1a57495a79495a39573a4537462605276426542a7327532a432a132713276b142316521732153215021213071203210) = box21111_1_gram4_run0 :=
  box21111_1_gram4_run0_eq

def box21111_1_gram4 : Tree 12 := .close 29 0xb761764061407120b7a8b1a57495a79495a39573a4537462605276426542a7327532a432a132713276b142316521732153215021213071203210
private theorem box21111_1_gram4_checked : box21111_1_gram4.checkToFrom row21111Orientation.signs (fun _ => false) box21111_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box21111_1_gram4_run (by decide +kernel)

def box21111_1_gram2 : Tree 12 := .split 61 0x74a9b1a5a732a1327132a460739595a3a253a051a621a3b8b3a2b352a132b261b251614021303210a3b8a6b5b1a5b3526052a132b251ba21652173215021213071203210a6406540213054103210b1a5a653a453b3a2a432a1327032b261b251a0514231ba2150216540213054103210a132b261502121303210 1 2 (91392790151815) box21111_1_gram3 box21111_1_gram4
private theorem box21111_1_gram2_checked : box21111_1_gram2.checkToFrom row21111Orientation.signs (fun _ => false) box21111_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box21111_1_gram2_run box21111_1_gram2_left_eq box21111_1_gram2_right_eq box21111_1_gram3_checked box21111_1_gram4_checked

def box21111_1_gram0 : Tree 12 := .split 14 0x21303210215354322130321042532153326063406140213063103210 1 2 (80442604783422) box21111_1_gram1 box21111_1_gram2
private theorem box21111_1_gram0_checked : box21111_1_gram0.checkToFrom row21111Orientation.signs (fun _ => false) box21111_1_start = true :=
  Tree.checkToFrom_split_eq box21111_1_gram0_run box21111_1_gram0_left_eq box21111_1_gram0_right_eq box21111_1_gram1_checked box21111_1_gram2_checked

def box21111_1 : CoherenceTree 12 := .box box21111_1_gram0

theorem box21111_1_checked : box21111_1.withAngles row21111Pattern row21111Orientation.signs row21111Cuts
    (fun _ _ => false) (205265626766245, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21111Pattern) (s := row21111Orientation.signs) (cuts := row21111Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206004498580110)) (t := box21111_1_gram0)
    box21111_1_start_eq box21111_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
