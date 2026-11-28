module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22002Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22002Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22002 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22002_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22002Pattern row22002Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box22002_4_start : Option (Grid 12) := box22002_4_startRows.map Grid.ofRows
private theorem box22002_4_start_eq : (some (angleStart row22002Pattern row22002Cuts (206743370393976, 207112806300908))) = box22002_4_start := by decide +kernel

private def box22002_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_4_start.bind (run row22002Orientation.signs 32 0x73b973a9a3b8b3a8b3757064a273215343a221307420321073b973a9a3b8b3a8b375706498b3a27321307420321073b973a9a3b8b3a8b37521532130321073b973a9a3b8b3a8b37521532130321073b973a9a3b8b3a8b37521532130321073b973a9a3b8b3a8b3757064215321307420321073b973a9a3b8b3a8b3757064215321307420321073b973a9a3b8b3a873b9a3b8b3a82153213073203210a3b8b3a87064215321303210b3a9a3b8b3a874857094215354813251946021303210))).map Grid.toRows)
private def box22002_4_gram0_run0 : Option (Grid 12) := box22002_4_gram0_run0Rows.map Grid.ofRows
private theorem box22002_4_gram0_run0_eq : (box22002_4_start.bind (run row22002Orientation.signs 32 0x73b973a9a3b8b3a8b3757064a273215343a221307420321073b973a9a3b8b3a8b375706498b3a27321307420321073b973a9a3b8b3a8b37521532130321073b973a9a3b8b3a8b37521532130321073b973a9a3b8b3a8b37521532130321073b973a9a3b8b3a8b3757064215321307420321073b973a9a3b8b3a8b3757064215321307420321073b973a9a3b8b3a873b9a3b8b3a82153213073203210a3b8b3a87064215321303210b3a9a3b8b3a874857094215354813251946021303210)) = box22002_4_gram0_run0 := by decide +kernel

private def box22002_4_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_4_gram0_run0.bind (run row22002Orientation.signs 32 0x73b973a9a3b8b3a8b3757064a273215343a221307420321073b973a9a3b8b3a8b375706498b3a27321307420321073b973a9a3b8b3a8b37521532130321073b973a9a3b8b3a8b37521532130321073b973a9a3b8b3a8b37521532130321073b973a9a3b8b3a8b3757064215321307420321073b973a9a3b8b3a8b3757064))).map Grid.toRows)
private def box22002_4_gram0_run32 : Option (Grid 12) := box22002_4_gram0_run32Rows.map Grid.ofRows
private theorem box22002_4_gram0_run32_eq : (box22002_4_gram0_run0.bind (run row22002Orientation.signs 32 0x73b973a9a3b8b3a8b3757064a273215343a221307420321073b973a9a3b8b3a8b375706498b3a27321307420321073b973a9a3b8b3a8b37521532130321073b973a9a3b8b3a8b37521532130321073b973a9a3b8b3a8b37521532130321073b973a9a3b8b3a8b3757064215321307420321073b973a9a3b8b3a8b3757064)) = box22002_4_gram0_run32 := by decide +kernel

private def box22002_4_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_4_gram0_run32.bind (run row22002Orientation.signs 31 0x73b973a9a3b8b3a8b3757064a273215343a221307420321073b973a9a3b8b3a8b375706498b3a27321307420321073b973a9a3b8b3a8b375215321303210))).map Grid.toRows)
private def box22002_4_gram0_run64 : Option (Grid 12) := box22002_4_gram0_run64Rows.map Grid.ofRows
private theorem box22002_4_gram0_run64_eq : (box22002_4_gram0_run32.bind (run row22002Orientation.signs 31 0x73b973a9a3b8b3a8b3757064a273215343a221307420321073b973a9a3b8b3a8b375706498b3a27321307420321073b973a9a3b8b3a8b375215321303210)) = box22002_4_gram0_run64 := by decide +kernel

private theorem box22002_4_gram0_run : box22002_4_start.bind (run row22002Orientation.signs 95 0x73b973a9a3b8b3a8b3757064a273215343a221307420321073b973a9a3b8b3a8b375706498b3a27321307420321073b973a9a3b8b3a8b37521532130321073b973a9a3b8b3a8b37521532130321073b973a9a3b8b3a8b37521532130321073b973a9a3b8b3a8b3757064215321307420321073b973a9a3b8b3a8b3757064215321307420321073b973a9a3b8b3a873b9a3b8b3a82153213073203210a3b8b3a87064215321303210b3a9a3b8b3a874857094215354813251946021303210) = box22002_4_gram0_run64 :=
  run_from_eq row22002Orientation.signs 32 63 0x73b973a9a3b8b3a8b3757064a273215343a221307420321073b973a9a3b8b3a8b375706498b3a27321307420321073b973a9a3b8b3a8b37521532130321073b973a9a3b8b3a8b37521532130321073b973a9a3b8b3a8b37521532130321073b973a9a3b8b3a8b3757064215321307420321073b973a9a3b8b3a8b3757064215321307420321073b973a9a3b8b3a873b9a3b8b3a82153213073203210a3b8b3a87064215321303210b3a9a3b8b3a874857094215354813251946021303210 box22002_4_gram0_run0_eq (run_from_eq row22002Orientation.signs 32 31 0x73b973a9a3b8b3a8b3757064a273215343a221307420321073b973a9a3b8b3a8b375706498b3a27321307420321073b973a9a3b8b3a8b37521532130321073b973a9a3b8b3a8b37521532130321073b973a9a3b8b3a8b37521532130321073b973a9a3b8b3a8b3757064215321307420321073b973a9a3b8b3a8b3757064 box22002_4_gram0_run32_eq (box22002_4_gram0_run64_eq))

private def box22002_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_4_gram0_run64 0 0 1 6 (-114671920349500) false).map Grid.toRows)
private def box22002_4_gram0_left : Option (Grid 12) := box22002_4_gram0_leftRows.map Grid.ofRows
private theorem box22002_4_gram0_left_eq : splitChild? row22002Orientation.signs box22002_4_gram0_run64 0 0 1 6 (-114671920349500) false = box22002_4_gram0_left := by decide +kernel

private def box22002_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_4_gram0_run64 0 0 1 6 (-114671920349500) true).map Grid.toRows)
private def box22002_4_gram0_right : Option (Grid 12) := box22002_4_gram0_rightRows.map Grid.ofRows
private theorem box22002_4_gram0_right_eq : splitChild? row22002Orientation.signs box22002_4_gram0_run64 0 0 1 6 (-114671920349500) true = box22002_4_gram0_right := by decide +kernel

private def box22002_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_4_gram0_left.bind (run row22002Orientation.signs 32 0xa19791a6a19671b5716571a46184a164b1a391a3a6938693a6726372a13265a186416341a23121307420321091baa3b8b3a8b1a8a276b375a1647064a6938693215343a2a6726372a1326341213074203210))).map Grid.toRows)
private def box22002_4_gram1_run0 : Option (Grid 12) := box22002_4_gram1_run0Rows.map Grid.ofRows
private theorem box22002_4_gram1_run0_eq : (box22002_4_gram0_left.bind (run row22002Orientation.signs 32 0xa19791a6a19671b5716571a46184a164b1a391a3a6938693a6726372a13265a186416341a23121307420321091baa3b8b3a8b1a8a276b375a1647064a6938693215343a2a6726372a1326341213074203210)) = box22002_4_gram1_run0 := by decide +kernel

private def box22002_4_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_4_gram1_run0.bind (run row22002Orientation.signs 9 0xa19791a6a19671b5716571a46184a164b1a3))).map Grid.toRows)
private def box22002_4_gram1_run32 : Option (Grid 12) := box22002_4_gram1_run32Rows.map Grid.ofRows
private theorem box22002_4_gram1_run32_eq : (box22002_4_gram1_run0.bind (run row22002Orientation.signs 9 0xa19791a6a19671b5716571a46184a164b1a3)) = box22002_4_gram1_run32 := by decide +kernel

private theorem box22002_4_gram1_run : box22002_4_gram0_left.bind (run row22002Orientation.signs 41 0xa19791a6a19671b5716571a46184a164b1a391a3a6938693a6726372a13265a186416341a23121307420321091baa3b8b3a8b1a8a276b375a1647064a6938693215343a2a6726372a1326341213074203210) = box22002_4_gram1_run32 :=
  run_from_eq row22002Orientation.signs 32 9 0xa19791a6a19671b5716571a46184a164b1a391a3a6938693a6726372a13265a186416341a23121307420321091baa3b8b3a8b1a8a276b375a1647064a6938693215343a2a6726372a1326341213074203210 box22002_4_gram1_run0_eq (box22002_4_gram1_run32_eq)

def box22002_4_gram1 : Tree 12 := .close 41 0xa19791a6a19671b5716571a46184a164b1a391a3a6938693a6726372a13265a186416341a23121307420321091baa3b8b3a8b1a8a276b375a1647064a6938693215343a2a6726372a1326341213074203210
private theorem box22002_4_gram1_checked : box22002_4_gram1.checkToFrom row22002Orientation.signs (fun _ => false) box22002_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box22002_4_gram1_run (by decide +kernel)

private def box22002_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_4_gram0_right.bind (run row22002Orientation.signs 2 0xa6726372))).map Grid.toRows)
private def box22002_4_gram2_run0 : Option (Grid 12) := box22002_4_gram2_run0Rows.map Grid.ofRows
private theorem box22002_4_gram2_run0_eq : (box22002_4_gram0_right.bind (run row22002Orientation.signs 2 0xa6726372)) = box22002_4_gram2_run0 := by decide +kernel

private theorem box22002_4_gram2_run : box22002_4_gram0_right.bind (run row22002Orientation.signs 2 0xa6726372) = box22002_4_gram2_run0 :=
  box22002_4_gram2_run0_eq

private def box22002_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_4_gram2_run0 0 0 1 6 (-68451477373796) false).map Grid.toRows)
private def box22002_4_gram2_left : Option (Grid 12) := box22002_4_gram2_leftRows.map Grid.ofRows
private theorem box22002_4_gram2_left_eq : splitChild? row22002Orientation.signs box22002_4_gram2_run0 0 0 1 6 (-68451477373796) false = box22002_4_gram2_left := by decide +kernel

private def box22002_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_4_gram2_run0 0 0 1 6 (-68451477373796) true).map Grid.toRows)
private def box22002_4_gram2_right : Option (Grid 12) := box22002_4_gram2_rightRows.map Grid.ofRows
private theorem box22002_4_gram2_right_eq : splitChild? row22002Orientation.signs box22002_4_gram2_run0 0 0 1 6 (-68451477373796) true = box22002_4_gram2_right := by decide +kernel

private theorem box22002_4_gram3_run : box22002_4_gram2_left.bind (run row22002Orientation.signs 0 0x0) = box22002_4_gram2_left :=
  run_from_zero row22002Orientation.signs 0 box22002_4_gram2_left

private def box22002_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_4_gram2_left 0 0 1 2 (82735117265462) false).map Grid.toRows)
private def box22002_4_gram3_left : Option (Grid 12) := box22002_4_gram3_leftRows.map Grid.ofRows
private theorem box22002_4_gram3_left_eq : splitChild? row22002Orientation.signs box22002_4_gram2_left 0 0 1 2 (82735117265462) false = box22002_4_gram3_left := by decide +kernel

private def box22002_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_4_gram2_left 0 0 1 2 (82735117265462) true).map Grid.toRows)
private def box22002_4_gram3_right : Option (Grid 12) := box22002_4_gram3_rightRows.map Grid.ofRows
private theorem box22002_4_gram3_right_eq : splitChild? row22002Orientation.signs box22002_4_gram2_left 0 0 1 2 (82735117265462) true = box22002_4_gram3_right := by decide +kernel

private def box22002_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_4_gram3_left.bind (run row22002Orientation.signs 4 0xa342325142314321))).map Grid.toRows)
private def box22002_4_gram4_run0 : Option (Grid 12) := box22002_4_gram4_run0Rows.map Grid.ofRows
private theorem box22002_4_gram4_run0_eq : (box22002_4_gram3_left.bind (run row22002Orientation.signs 4 0xa342325142314321)) = box22002_4_gram4_run0 := by decide +kernel

private theorem box22002_4_gram4_run : box22002_4_gram3_left.bind (run row22002Orientation.signs 4 0xa342325142314321) = box22002_4_gram4_run0 :=
  box22002_4_gram4_run0_eq

def box22002_4_gram4 : Tree 12 := .close 4 0xa342325142314321
private theorem box22002_4_gram4_checked : box22002_4_gram4.checkToFrom row22002Orientation.signs (fun _ => false) box22002_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box22002_4_gram4_run (by decide +kernel)

private def box22002_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_4_gram3_right.bind (run row22002Orientation.signs 9 0xa253a543a24343a2a5325432432121303210))).map Grid.toRows)
private def box22002_4_gram5_run0 : Option (Grid 12) := box22002_4_gram5_run0Rows.map Grid.ofRows
private theorem box22002_4_gram5_run0_eq : (box22002_4_gram3_right.bind (run row22002Orientation.signs 9 0xa253a543a24343a2a5325432432121303210)) = box22002_4_gram5_run0 := by decide +kernel

private theorem box22002_4_gram5_run : box22002_4_gram3_right.bind (run row22002Orientation.signs 9 0xa253a543a24343a2a5325432432121303210) = box22002_4_gram5_run0 :=
  box22002_4_gram5_run0_eq

def box22002_4_gram5 : Tree 12 := .close 9 0xa253a543a24343a2a5325432432121303210
private theorem box22002_4_gram5_checked : box22002_4_gram5.checkToFrom row22002Orientation.signs (fun _ => false) box22002_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box22002_4_gram5_run (by decide +kernel)

def box22002_4_gram3 : Tree 12 := .split 0 0x0 1 2 (82735117265462) box22002_4_gram4 box22002_4_gram5
private theorem box22002_4_gram3_checked : box22002_4_gram3.checkToFrom row22002Orientation.signs (fun _ => false) box22002_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box22002_4_gram3_run box22002_4_gram3_left_eq box22002_4_gram3_right_eq box22002_4_gram4_checked box22002_4_gram5_checked

private def box22002_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_4_gram2_right.bind (run row22002Orientation.signs 32 0x103232616341432121303210217671a474627162a13242312130712032102196a27692a3a693916343a2a67263723210a3b8a276b3752184a6938253a6726372736221303210a27621848253a6728230a276a6728061a276a69386936310))).map Grid.toRows)
private def box22002_4_gram6_run0 : Option (Grid 12) := box22002_4_gram6_run0Rows.map Grid.ofRows
private theorem box22002_4_gram6_run0_eq : (box22002_4_gram2_right.bind (run row22002Orientation.signs 32 0x103232616341432121303210217671a474627162a13242312130712032102196a27692a3a693916343a2a67263723210a3b8a276b3752184a6938253a6726372736221303210a27621848253a6728230a276a6728061a276a69386936310)) = box22002_4_gram6_run0 := by decide +kernel

private def box22002_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_4_gram6_run0.bind (run row22002Orientation.signs 15 0x103232616341432121303210217671a474627162a1324231213071203210))).map Grid.toRows)
private def box22002_4_gram6_run32 : Option (Grid 12) := box22002_4_gram6_run32Rows.map Grid.ofRows
private theorem box22002_4_gram6_run32_eq : (box22002_4_gram6_run0.bind (run row22002Orientation.signs 15 0x103232616341432121303210217671a474627162a1324231213071203210)) = box22002_4_gram6_run32 := by decide +kernel

private theorem box22002_4_gram6_run : box22002_4_gram2_right.bind (run row22002Orientation.signs 47 0x103232616341432121303210217671a474627162a13242312130712032102196a27692a3a693916343a2a67263723210a3b8a276b3752184a6938253a6726372736221303210a27621848253a6728230a276a6728061a276a69386936310) = box22002_4_gram6_run32 :=
  run_from_eq row22002Orientation.signs 32 15 0x103232616341432121303210217671a474627162a13242312130712032102196a27692a3a693916343a2a67263723210a3b8a276b3752184a6938253a6726372736221303210a27621848253a6728230a276a6728061a276a69386936310 box22002_4_gram6_run0_eq (box22002_4_gram6_run32_eq)

def box22002_4_gram6 : Tree 12 := .close 47 0x103232616341432121303210217671a474627162a13242312130712032102196a27692a3a693916343a2a67263723210a3b8a276b3752184a6938253a6726372736221303210a27621848253a6728230a276a6728061a276a69386936310
private theorem box22002_4_gram6_checked : box22002_4_gram6.checkToFrom row22002Orientation.signs (fun _ => false) box22002_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box22002_4_gram6_run (by decide +kernel)

def box22002_4_gram2 : Tree 12 := .split 2 0xa6726372 1 6 (-68451477373796) box22002_4_gram3 box22002_4_gram6
private theorem box22002_4_gram2_checked : box22002_4_gram2.checkToFrom row22002Orientation.signs (fun _ => false) box22002_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box22002_4_gram2_run box22002_4_gram2_left_eq box22002_4_gram2_right_eq box22002_4_gram3_checked box22002_4_gram6_checked

def box22002_4_gram0 : Tree 12 := .split 95 0x73b973a9a3b8b3a8b3757064a273215343a221307420321073b973a9a3b8b3a8b375706498b3a27321307420321073b973a9a3b8b3a8b37521532130321073b973a9a3b8b3a8b37521532130321073b973a9a3b8b3a8b37521532130321073b973a9a3b8b3a8b3757064215321307420321073b973a9a3b8b3a8b3757064215321307420321073b973a9a3b8b3a873b9a3b8b3a82153213073203210a3b8b3a87064215321303210b3a9a3b8b3a874857094215354813251946021303210 1 6 (-114671920349500) box22002_4_gram1 box22002_4_gram2
private theorem box22002_4_gram0_checked : box22002_4_gram0.checkToFrom row22002Orientation.signs (fun _ => false) box22002_4_start = true :=
  Tree.checkToFrom_split_eq box22002_4_gram0_run box22002_4_gram0_left_eq box22002_4_gram0_right_eq box22002_4_gram1_checked box22002_4_gram2_checked

def box22002_4 : CoherenceTree 12 := .box box22002_4_gram0

theorem box22002_4_checked : box22002_4.withAngles row22002Pattern row22002Orientation.signs row22002Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22002Pattern) (s := row22002Orientation.signs) (cuts := row22002Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box22002_4_gram0)
    box22002_4_start_eq box22002_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
