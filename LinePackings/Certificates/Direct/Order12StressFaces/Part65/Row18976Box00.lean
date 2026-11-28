module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18976 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18976_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18976Pattern row18976Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box18976_0_start : Option (Grid 12) := box18976_0_startRows.map Grid.ofRows
private theorem box18976_0_start_eq : (some (angleStart row18976Pattern row18976Cuts (203787883138514, 204157319045446))) = box18976_0_start := by decide +kernel

private def box18976_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_0_start.bind (run row18976Orientation.signs 16 0x2130321021533210215361522130321021536532213032106153215321303210))).map Grid.toRows)
private def box18976_0_gram0_run0 : Option (Grid 12) := box18976_0_gram0_run0Rows.map Grid.ofRows
private theorem box18976_0_gram0_run0_eq : (box18976_0_start.bind (run row18976Orientation.signs 16 0x2130321021533210215361522130321021536532213032106153215321303210)) = box18976_0_gram0_run0 := by decide +kernel

private theorem box18976_0_gram0_run : box18976_0_start.bind (run row18976Orientation.signs 16 0x2130321021533210215361522130321021536532213032106153215321303210) = box18976_0_gram0_run0 :=
  box18976_0_gram0_run0_eq

private def box18976_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_0_gram0_run0 0 0 4 5 (111320701832466) false).map Grid.toRows)
private def box18976_0_gram0_left : Option (Grid 12) := box18976_0_gram0_leftRows.map Grid.ofRows
private theorem box18976_0_gram0_left_eq : splitChild? row18976Orientation.signs box18976_0_gram0_run0 0 0 4 5 (111320701832466) false = box18976_0_gram0_left := by decide +kernel

private def box18976_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_0_gram0_run0 0 0 4 5 (111320701832466) true).map Grid.toRows)
private def box18976_0_gram0_right : Option (Grid 12) := box18976_0_gram0_rightRows.map Grid.ofRows
private theorem box18976_0_gram0_right_eq : splitChild? row18976Orientation.signs box18976_0_gram0_run0 0 0 4 5 (111320701832466) true = box18976_0_gram0_right := by decide +kernel

private def box18976_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_0_gram0_left.bind (run row18976Orientation.signs 30 0x428643656480608461326032653264312130321082656184816321536532613264312130321043656184856381636453215365326132435121303210))).map Grid.toRows)
private def box18976_0_gram1_run0 : Option (Grid 12) := box18976_0_gram1_run0Rows.map Grid.ofRows
private theorem box18976_0_gram1_run0_eq : (box18976_0_gram0_left.bind (run row18976Orientation.signs 30 0x428643656480608461326032653264312130321082656184816321536532613264312130321043656184856381636453215365326132435121303210)) = box18976_0_gram1_run0 := by decide +kernel

private theorem box18976_0_gram1_run : box18976_0_gram0_left.bind (run row18976Orientation.signs 30 0x428643656480608461326032653264312130321082656184816321536532613264312130321043656184856381636453215365326132435121303210) = box18976_0_gram1_run0 :=
  box18976_0_gram1_run0_eq

private def box18976_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_0_gram1_run0 0 0 3 4 (156833739706098) false).map Grid.toRows)
private def box18976_0_gram1_left : Option (Grid 12) := box18976_0_gram1_leftRows.map Grid.ofRows
private theorem box18976_0_gram1_left_eq : splitChild? row18976Orientation.signs box18976_0_gram1_run0 0 0 3 4 (156833739706098) false = box18976_0_gram1_left := by decide +kernel

private def box18976_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_0_gram1_run0 0 0 3 4 (156833739706098) true).map Grid.toRows)
private def box18976_0_gram1_right : Option (Grid 12) := box18976_0_gram1_rightRows.map Grid.ofRows
private theorem box18976_0_gram1_right_eq : splitChild? row18976Orientation.signs box18976_0_gram1_run0 0 0 3 4 (156833739706098) true = box18976_0_gram1_right := by decide +kernel

private def box18976_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_0_gram1_left.bind (run row18976Orientation.signs 23 0x32848264326463545463426343626532643142318240632042864365618460846354546364538243814342314031))).map Grid.toRows)
private def box18976_0_gram2_run0 : Option (Grid 12) := box18976_0_gram2_run0Rows.map Grid.ofRows
private theorem box18976_0_gram2_run0_eq : (box18976_0_gram1_left.bind (run row18976Orientation.signs 23 0x32848264326463545463426343626532643142318240632042864365618460846354546364538243814342314031)) = box18976_0_gram2_run0 := by decide +kernel

private theorem box18976_0_gram2_run : box18976_0_gram1_left.bind (run row18976Orientation.signs 23 0x32848264326463545463426343626532643142318240632042864365618460846354546364538243814342314031) = box18976_0_gram2_run0 :=
  box18976_0_gram2_run0_eq

def box18976_0_gram2 : Tree 12 := .close 23 0x32848264326463545463426343626532643142318240632042864365618460846354546364538243814342314031
private theorem box18976_0_gram2_checked : box18976_0_gram2.checkToFrom row18976Orientation.signs (fun _ => false) box18976_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box18976_0_gram2_run (by decide +kernel)

private def box18976_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_0_gram1_right.bind (run row18976Orientation.signs 12 0x816381434362613232614231632121303210216361848143))).map Grid.toRows)
private def box18976_0_gram3_run0 : Option (Grid 12) := box18976_0_gram3_run0Rows.map Grid.ofRows
private theorem box18976_0_gram3_run0_eq : (box18976_0_gram1_right.bind (run row18976Orientation.signs 12 0x816381434362613232614231632121303210216361848143)) = box18976_0_gram3_run0 := by decide +kernel

private theorem box18976_0_gram3_run : box18976_0_gram1_right.bind (run row18976Orientation.signs 12 0x816381434362613232614231632121303210216361848143) = box18976_0_gram3_run0 :=
  box18976_0_gram3_run0_eq

def box18976_0_gram3 : Tree 12 := .close 12 0x816381434362613232614231632121303210216361848143
private theorem box18976_0_gram3_checked : box18976_0_gram3.checkToFrom row18976Orientation.signs (fun _ => false) box18976_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box18976_0_gram3_run (by decide +kernel)

def box18976_0_gram1 : Tree 12 := .split 30 0x428643656480608461326032653264312130321082656184816321536532613264312130321043656184856381636453215365326132435121303210 3 4 (156833739706098) box18976_0_gram2 box18976_0_gram3
private theorem box18976_0_gram1_checked : box18976_0_gram1.checkToFrom row18976Orientation.signs (fun _ => false) box18976_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box18976_0_gram1_run box18976_0_gram1_left_eq box18976_0_gram1_right_eq box18976_0_gram2_checked box18976_0_gram3_checked

private def box18976_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_0_gram0_right.bind (run row18976Orientation.signs 27 0x42b1b25442b1b25442b15021213032108265b25481634253215365326132603242b14231ba212130321043852153a152213042103210))).map Grid.toRows)
private def box18976_0_gram4_run0 : Option (Grid 12) := box18976_0_gram4_run0Rows.map Grid.ofRows
private theorem box18976_0_gram4_run0_eq : (box18976_0_gram0_right.bind (run row18976Orientation.signs 27 0x42b1b25442b1b25442b15021213032108265b25481634253215365326132603242b14231ba212130321043852153a152213042103210)) = box18976_0_gram4_run0 := by decide +kernel

private theorem box18976_0_gram4_run : box18976_0_gram0_right.bind (run row18976Orientation.signs 27 0x42b1b25442b1b25442b15021213032108265b25481634253215365326132603242b14231ba212130321043852153a152213042103210) = box18976_0_gram4_run0 :=
  box18976_0_gram4_run0_eq

private def box18976_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_0_gram4_run0 0 0 3 4 (129011136444165) false).map Grid.toRows)
private def box18976_0_gram4_left : Option (Grid 12) := box18976_0_gram4_leftRows.map Grid.ofRows
private theorem box18976_0_gram4_left_eq : splitChild? row18976Orientation.signs box18976_0_gram4_run0 0 0 3 4 (129011136444165) false = box18976_0_gram4_left := by decide +kernel

private def box18976_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_0_gram4_run0 0 0 3 4 (129011136444165) true).map Grid.toRows)
private def box18976_0_gram4_right : Option (Grid 12) := box18976_0_gram4_rightRows.map Grid.ofRows
private theorem box18976_0_gram4_right_eq : splitChild? row18976Orientation.signs box18976_0_gram4_run0 0 0 3 4 (129011136444165) true = box18976_0_gram4_right := by decide +kernel

private def box18976_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_0_gram4_left.bind (run row18976Orientation.signs 32 0xb461b641b421426064a961846084a632a4326432613221303210a3b721b44263b352643242b1ba2121303210428621636432428661848253643285416453425381434031))).map Grid.toRows)
private def box18976_0_gram5_run0 : Option (Grid 12) := box18976_0_gram5_run0Rows.map Grid.ofRows
private theorem box18976_0_gram5_run0_eq : (box18976_0_gram4_left.bind (run row18976Orientation.signs 32 0xb461b641b421426064a961846084a632a4326432613221303210a3b721b44263b352643242b1ba2121303210428621636432428661848253643285416453425381434031)) = box18976_0_gram5_run0 := by decide +kernel

private def box18976_0_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_0_gram5_run0.bind (run row18976Orientation.signs 2 0xb461b641))).map Grid.toRows)
private def box18976_0_gram5_run32 : Option (Grid 12) := box18976_0_gram5_run32Rows.map Grid.ofRows
private theorem box18976_0_gram5_run32_eq : (box18976_0_gram5_run0.bind (run row18976Orientation.signs 2 0xb461b641)) = box18976_0_gram5_run32 := by decide +kernel

private theorem box18976_0_gram5_run : box18976_0_gram4_left.bind (run row18976Orientation.signs 34 0xb461b641b421426064a961846084a632a4326432613221303210a3b721b44263b352643242b1ba2121303210428621636432428661848253643285416453425381434031) = box18976_0_gram5_run32 :=
  run_from_eq row18976Orientation.signs 32 2 0xb461b641b421426064a961846084a632a4326432613221303210a3b721b44263b352643242b1ba2121303210428621636432428661848253643285416453425381434031 box18976_0_gram5_run0_eq (box18976_0_gram5_run32_eq)

def box18976_0_gram5 : Tree 12 := .close 34 0xb461b641b421426064a961846084a632a4326432613221303210a3b721b44263b352643242b1ba2121303210428621636432428661848253643285416453425381434031
private theorem box18976_0_gram5_checked : box18976_0_gram5.checkToFrom row18976Orientation.signs (fun _ => false) box18976_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box18976_0_gram5_run (by decide +kernel)

private def box18976_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_0_gram4_right.bind (run row18976Orientation.signs 16 0x6480642064a960844253a632a451405153416431a3b761845432b34164314231))).map Grid.toRows)
private def box18976_0_gram6_run0 : Option (Grid 12) := box18976_0_gram6_run0Rows.map Grid.ofRows
private theorem box18976_0_gram6_run0_eq : (box18976_0_gram4_right.bind (run row18976Orientation.signs 16 0x6480642064a960844253a632a451405153416431a3b761845432b34164314231)) = box18976_0_gram6_run0 := by decide +kernel

private theorem box18976_0_gram6_run : box18976_0_gram4_right.bind (run row18976Orientation.signs 16 0x6480642064a960844253a632a451405153416431a3b761845432b34164314231) = box18976_0_gram6_run0 :=
  box18976_0_gram6_run0_eq

def box18976_0_gram6 : Tree 12 := .close 16 0x6480642064a960844253a632a451405153416431a3b761845432b34164314231
private theorem box18976_0_gram6_checked : box18976_0_gram6.checkToFrom row18976Orientation.signs (fun _ => false) box18976_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box18976_0_gram6_run (by decide +kernel)

def box18976_0_gram4 : Tree 12 := .split 27 0x42b1b25442b1b25442b15021213032108265b25481634253215365326132603242b14231ba212130321043852153a152213042103210 3 4 (129011136444165) box18976_0_gram5 box18976_0_gram6
private theorem box18976_0_gram4_checked : box18976_0_gram4.checkToFrom row18976Orientation.signs (fun _ => false) box18976_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box18976_0_gram4_run box18976_0_gram4_left_eq box18976_0_gram4_right_eq box18976_0_gram5_checked box18976_0_gram6_checked

def box18976_0_gram0 : Tree 12 := .split 16 0x2130321021533210215361522130321021536532213032106153215321303210 4 5 (111320701832466) box18976_0_gram1 box18976_0_gram4
private theorem box18976_0_gram0_checked : box18976_0_gram0.checkToFrom row18976Orientation.signs (fun _ => false) box18976_0_start = true :=
  Tree.checkToFrom_split_eq box18976_0_gram0_run box18976_0_gram0_left_eq box18976_0_gram0_right_eq box18976_0_gram1_checked box18976_0_gram4_checked

def box18976_0 : CoherenceTree 12 := .box box18976_0_gram0

theorem box18976_0_checked : box18976_0.withAngles row18976Pattern row18976Orientation.signs row18976Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18976Pattern) (s := row18976Orientation.signs) (cuts := row18976Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box18976_0_gram0)
    box18976_0_start_eq box18976_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
