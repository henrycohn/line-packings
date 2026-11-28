module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21113 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21113_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21113Pattern row21113Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box21113_3_start : Option (Grid 12) := box21113_3_startRows.map Grid.ofRows
private theorem box21113_3_start_eq : (some (angleStart row21113Pattern row21113Cuts (206743370393976, 207112806300908))) = box21113_3_start := by decide +kernel

private def box21113_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_3_start.bind (run row21113Orientation.signs 3 0x614054206310))).map Grid.toRows)
private def box21113_3_gram0_run0 : Option (Grid 12) := box21113_3_gram0_run0Rows.map Grid.ofRows
private theorem box21113_3_gram0_run0_eq : (box21113_3_start.bind (run row21113Orientation.signs 3 0x614054206310)) = box21113_3_gram0_run0 := by decide +kernel

private theorem box21113_3_gram0_run : box21113_3_start.bind (run row21113Orientation.signs 3 0x614054206310) = box21113_3_gram0_run0 :=
  box21113_3_gram0_run0_eq

private def box21113_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21113Orientation.signs box21113_3_gram0_run0 0 0 1 2 (82735225716012) false).map Grid.toRows)
private def box21113_3_gram0_left : Option (Grid 12) := box21113_3_gram0_leftRows.map Grid.ofRows
private theorem box21113_3_gram0_left_eq : splitChild? row21113Orientation.signs box21113_3_gram0_run0 0 0 1 2 (82735225716012) false = box21113_3_gram0_left := by decide +kernel

private def box21113_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21113Orientation.signs box21113_3_gram0_run0 0 0 1 2 (82735225716012) true).map Grid.toRows)
private def box21113_3_gram0_right : Option (Grid 12) := box21113_3_gram0_rightRows.map Grid.ofRows
private theorem box21113_3_gram0_right_eq : splitChild? row21113Orientation.signs box21113_3_gram0_run0 0 0 1 2 (82735225716012) true = box21113_3_gram0_right := by decide +kernel

private def box21113_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_3_gram0_left.bind (run row21113Orientation.signs 32 0x73b87364b761b3217640634061407120321074a921b57054745360a2a4627642a732b261a0516140541074a9a2b5a354425360a2a462a152a732b251a0514231a3215321502154103210a2b521b5b1a57385a162b261b2515021))).map Grid.toRows)
private def box21113_3_gram1_run0 : Option (Grid 12) := box21113_3_gram1_run0Rows.map Grid.ofRows
private theorem box21113_3_gram1_run0_eq : (box21113_3_gram0_left.bind (run row21113Orientation.signs 32 0x73b87364b761b3217640634061407120321074a921b57054745360a2a4627642a732b261a0516140541074a9a2b5a354425360a2a462a152a732b251a0514231a3215321502154103210a2b521b5b1a57385a162b261b2515021)) = box21113_3_gram1_run0 := by decide +kernel

private def box21113_3_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_3_gram1_run0.bind (run row21113Orientation.signs 13 0x73b87364b761b3217640634061407120321074a921b570547453))).map Grid.toRows)
private def box21113_3_gram1_run32 : Option (Grid 12) := box21113_3_gram1_run32Rows.map Grid.ofRows
private theorem box21113_3_gram1_run32_eq : (box21113_3_gram1_run0.bind (run row21113Orientation.signs 13 0x73b87364b761b3217640634061407120321074a921b570547453)) = box21113_3_gram1_run32 := by decide +kernel

private theorem box21113_3_gram1_run : box21113_3_gram0_left.bind (run row21113Orientation.signs 45 0x73b87364b761b3217640634061407120321074a921b57054745360a2a4627642a732b261a0516140541074a9a2b5a354425360a2a462a152a732b251a0514231a3215321502154103210a2b521b5b1a57385a162b261b2515021) = box21113_3_gram1_run32 :=
  run_from_eq row21113Orientation.signs 32 13 0x73b87364b761b3217640634061407120321074a921b57054745360a2a4627642a732b261a0516140541074a9a2b5a354425360a2a462a152a732b251a0514231a3215321502154103210a2b521b5b1a57385a162b261b2515021 box21113_3_gram1_run0_eq (box21113_3_gram1_run32_eq)

def box21113_3_gram1 : Tree 12 := .close 45 0x73b87364b761b3217640634061407120321074a921b57054745360a2a4627642a732b261a0516140541074a9a2b5a354425360a2a462a152a732b251a0514231a3215321502154103210a2b521b5b1a57385a162b261b2515021
private theorem box21113_3_gram1_checked : box21113_3_gram1.checkToFrom row21113Orientation.signs (fun _ => false) box21113_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box21113_3_gram1_run (by decide +kernel)

private def box21113_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_3_gram0_right.bind (run row21113Orientation.signs 32 0xa3b8a2b5b352b0526052b2616521b32161406052b2616543634061402130321073856052a851b251652153215021213032106543a1627032634021305410321053215021213032102130321021303210))).map Grid.toRows)
private def box21113_3_gram2_run0 : Option (Grid 12) := box21113_3_gram2_run0Rows.map Grid.ofRows
private theorem box21113_3_gram2_run0_eq : (box21113_3_gram0_right.bind (run row21113Orientation.signs 32 0xa3b8a2b5b352b0526052b2616521b32161406052b2616543634061402130321073856052a851b251652153215021213032106543a1627032634021305410321053215021213032102130321021303210)) = box21113_3_gram2_run0 := by decide +kernel

private def box21113_3_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_3_gram2_run0.bind (run row21113Orientation.signs 8 0xa3b8a2b5b352b0526052b2616521b321))).map Grid.toRows)
private def box21113_3_gram2_run32 : Option (Grid 12) := box21113_3_gram2_run32Rows.map Grid.ofRows
private theorem box21113_3_gram2_run32_eq : (box21113_3_gram2_run0.bind (run row21113Orientation.signs 8 0xa3b8a2b5b352b0526052b2616521b321)) = box21113_3_gram2_run32 := by decide +kernel

private theorem box21113_3_gram2_run : box21113_3_gram0_right.bind (run row21113Orientation.signs 40 0xa3b8a2b5b352b0526052b2616521b32161406052b2616543634061402130321073856052a851b251652153215021213032106543a1627032634021305410321053215021213032102130321021303210) = box21113_3_gram2_run32 :=
  run_from_eq row21113Orientation.signs 32 8 0xa3b8a2b5b352b0526052b2616521b32161406052b2616543634061402130321073856052a851b251652153215021213032106543a1627032634021305410321053215021213032102130321021303210 box21113_3_gram2_run0_eq (box21113_3_gram2_run32_eq)

private def box21113_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21113Orientation.signs box21113_3_gram2_run32 0 0 1 2 (92887812555936) false).map Grid.toRows)
private def box21113_3_gram2_left : Option (Grid 12) := box21113_3_gram2_leftRows.map Grid.ofRows
private theorem box21113_3_gram2_left_eq : splitChild? row21113Orientation.signs box21113_3_gram2_run32 0 0 1 2 (92887812555936) false = box21113_3_gram2_left := by decide +kernel

private def box21113_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21113Orientation.signs box21113_3_gram2_run32 0 0 1 2 (92887812555936) true).map Grid.toRows)
private def box21113_3_gram2_right : Option (Grid 12) := box21113_3_gram2_rightRows.map Grid.ofRows
private theorem box21113_3_gram2_right_eq : splitChild? row21113Orientation.signs box21113_3_gram2_run32 0 0 1 2 (92887812555936) true = box21113_3_gram2_right := by decide +kernel

private def box21113_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_3_gram2_left.bind (run row21113Orientation.signs 32 0xb784b4718471b761b4607640614074a9b784718484537453a462b0526052b742764273427142a732541074a9a2b56543a3b2b462a462b35263526542a732b261b251423165217421a3217321532150216140712042103210))).map Grid.toRows)
private def box21113_3_gram3_run0 : Option (Grid 12) := box21113_3_gram3_run0Rows.map Grid.ofRows
private theorem box21113_3_gram3_run0_eq : (box21113_3_gram2_left.bind (run row21113Orientation.signs 32 0xb784b4718471b761b4607640614074a9b784718484537453a462b0526052b742764273427142a732541074a9a2b56543a3b2b462a462b35263526542a732b261b251423165217421a3217321532150216140712042103210)) = box21113_3_gram3_run0 := by decide +kernel

private def box21113_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_3_gram3_run0.bind (run row21113Orientation.signs 12 0xb784b4718471b761b4607640614074a9b784718484537453))).map Grid.toRows)
private def box21113_3_gram3_run32 : Option (Grid 12) := box21113_3_gram3_run32Rows.map Grid.ofRows
private theorem box21113_3_gram3_run32_eq : (box21113_3_gram3_run0.bind (run row21113Orientation.signs 12 0xb784b4718471b761b4607640614074a9b784718484537453)) = box21113_3_gram3_run32 := by decide +kernel

private theorem box21113_3_gram3_run : box21113_3_gram2_left.bind (run row21113Orientation.signs 44 0xb784b4718471b761b4607640614074a9b784718484537453a462b0526052b742764273427142a732541074a9a2b56543a3b2b462a462b35263526542a732b261b251423165217421a3217321532150216140712042103210) = box21113_3_gram3_run32 :=
  run_from_eq row21113Orientation.signs 32 12 0xb784b4718471b761b4607640614074a9b784718484537453a462b0526052b742764273427142a732541074a9a2b56543a3b2b462a462b35263526542a732b261b251423165217421a3217321532150216140712042103210 box21113_3_gram3_run0_eq (box21113_3_gram3_run32_eq)

def box21113_3_gram3 : Tree 12 := .close 44 0xb784b4718471b761b4607640614074a9b784718484537453a462b0526052b742764273427142a732541074a9a2b56543a3b2b462a462b35263526542a732b261b251423165217421a3217321532150216140712042103210
private theorem box21113_3_gram3_checked : box21113_3_gram3.checkToFrom row21113Orientation.signs (fun _ => false) box21113_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box21113_3_gram3_run (by decide +kernel)

private def box21113_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_3_gram2_right.bind (run row21113Orientation.signs 32 0x4096907696b5b9a5b9749674957495a36543a3b2b352605270427532b781b761b261b2517621652153215021b46076406340614021307420712054104210321074a97385a462b052605276426542a732753274327132b261b25142316521a32173215321b0215021213071203210))).map Grid.toRows)
private def box21113_3_gram4_run0 : Option (Grid 12) := box21113_3_gram4_run0Rows.map Grid.ofRows
private theorem box21113_3_gram4_run0_eq : (box21113_3_gram2_right.bind (run row21113Orientation.signs 32 0x4096907696b5b9a5b9749674957495a36543a3b2b352605270427532b781b761b261b2517621652153215021b46076406340614021307420712054104210321074a97385a462b052605276426542a732753274327132b261b25142316521a32173215321b0215021213071203210)) = box21113_3_gram4_run0 := by decide +kernel

private def box21113_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_3_gram4_run0.bind (run row21113Orientation.signs 23 0x4096907696b5b9a5b9749674957495a36543a3b2b352605270427532b781b761b261b2517621652153215021b460))).map Grid.toRows)
private def box21113_3_gram4_run32 : Option (Grid 12) := box21113_3_gram4_run32Rows.map Grid.ofRows
private theorem box21113_3_gram4_run32_eq : (box21113_3_gram4_run0.bind (run row21113Orientation.signs 23 0x4096907696b5b9a5b9749674957495a36543a3b2b352605270427532b781b761b261b2517621652153215021b460)) = box21113_3_gram4_run32 := by decide +kernel

private theorem box21113_3_gram4_run : box21113_3_gram2_right.bind (run row21113Orientation.signs 55 0x4096907696b5b9a5b9749674957495a36543a3b2b352605270427532b781b761b261b2517621652153215021b46076406340614021307420712054104210321074a97385a462b052605276426542a732753274327132b261b25142316521a32173215321b0215021213071203210) = box21113_3_gram4_run32 :=
  run_from_eq row21113Orientation.signs 32 23 0x4096907696b5b9a5b9749674957495a36543a3b2b352605270427532b781b761b261b2517621652153215021b46076406340614021307420712054104210321074a97385a462b052605276426542a732753274327132b261b25142316521a32173215321b0215021213071203210 box21113_3_gram4_run0_eq (box21113_3_gram4_run32_eq)

def box21113_3_gram4 : Tree 12 := .close 55 0x4096907696b5b9a5b9749674957495a36543a3b2b352605270427532b781b761b261b2517621652153215021b46076406340614021307420712054104210321074a97385a462b052605276426542a732753274327132b261b25142316521a32173215321b0215021213071203210
private theorem box21113_3_gram4_checked : box21113_3_gram4.checkToFrom row21113Orientation.signs (fun _ => false) box21113_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box21113_3_gram4_run (by decide +kernel)

def box21113_3_gram2 : Tree 12 := .split 40 0xa3b8a2b5b352b0526052b2616521b32161406052b2616543634061402130321073856052a851b251652153215021213032106543a1627032634021305410321053215021213032102130321021303210 1 2 (92887812555936) box21113_3_gram3 box21113_3_gram4
private theorem box21113_3_gram2_checked : box21113_3_gram2.checkToFrom row21113Orientation.signs (fun _ => false) box21113_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box21113_3_gram2_run box21113_3_gram2_left_eq box21113_3_gram2_right_eq box21113_3_gram3_checked box21113_3_gram4_checked

def box21113_3_gram0 : Tree 12 := .split 3 0x614054206310 1 2 (82735225716012) box21113_3_gram1 box21113_3_gram2
private theorem box21113_3_gram0_checked : box21113_3_gram0.checkToFrom row21113Orientation.signs (fun _ => false) box21113_3_start = true :=
  Tree.checkToFrom_split_eq box21113_3_gram0_run box21113_3_gram0_left_eq box21113_3_gram0_right_eq box21113_3_gram1_checked box21113_3_gram2_checked

def box21113_3 : CoherenceTree 12 := .box box21113_3_gram0

theorem box21113_3_checked : box21113_3.withAngles row21113Pattern row21113Orientation.signs row21113Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21113Pattern) (s := row21113Orientation.signs) (cuts := row21113Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box21113_3_gram0)
    box21113_3_start_eq box21113_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
