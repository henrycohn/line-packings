module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27971Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27971Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27971 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27971_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27971Pattern row27971Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box27971_6_start : Option (Grid 12) := box27971_6_startRows.map Grid.ofRows
private theorem box27971_6_start_eq : (some (angleStart row27971Pattern row27971Cuts (207112806300908, 207482242207841))) = box27971_6_start := by decide +kernel

private def box27971_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_6_start.bind (run row27971Orientation.signs 11 0x3210213032102130321061b32130321063b8b198b093))).map Grid.toRows)
private def box27971_6_gram0_run0 : Option (Grid 12) := box27971_6_gram0_run0Rows.map Grid.ofRows
private theorem box27971_6_gram0_run0_eq : (box27971_6_start.bind (run row27971Orientation.signs 11 0x3210213032102130321061b32130321063b8b198b093)) = box27971_6_gram0_run0 := by decide +kernel

private theorem box27971_6_gram0_run : box27971_6_start.bind (run row27971Orientation.signs 11 0x3210213032102130321061b32130321063b8b198b093) = box27971_6_gram0_run0 :=
  box27971_6_gram0_run0_eq

private def box27971_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_6_gram0_run0 0 0 1 11 (94791783171388) false).map Grid.toRows)
private def box27971_6_gram0_left : Option (Grid 12) := box27971_6_gram0_leftRows.map Grid.ofRows
private theorem box27971_6_gram0_left_eq : splitChild? row27971Orientation.signs box27971_6_gram0_run0 0 0 1 11 (94791783171388) false = box27971_6_gram0_left := by decide +kernel

private def box27971_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_6_gram0_run0 0 0 1 11 (94791783171388) true).map Grid.toRows)
private def box27971_6_gram0_right : Option (Grid 12) := box27971_6_gram0_rightRows.map Grid.ofRows
private theorem box27971_6_gram0_right_eq : splitChild? row27971Orientation.signs box27971_6_gram0_run0 0 0 1 11 (94791783171388) true = box27971_6_gram0_right := by decide +kernel

private def box27971_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_6_gram0_left.bind (run row27971Orientation.signs 2 0x91b881b3))).map Grid.toRows)
private def box27971_6_gram1_run0 : Option (Grid 12) := box27971_6_gram1_run0Rows.map Grid.ofRows
private theorem box27971_6_gram1_run0_eq : (box27971_6_gram0_left.bind (run row27971Orientation.signs 2 0x91b881b3)) = box27971_6_gram1_run0 := by decide +kernel

private theorem box27971_6_gram1_run : box27971_6_gram0_left.bind (run row27971Orientation.signs 2 0x91b881b3) = box27971_6_gram1_run0 :=
  box27971_6_gram1_run0_eq

private def box27971_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_6_gram1_run0 0 0 1 11 (59054595016651) false).map Grid.toRows)
private def box27971_6_gram1_left : Option (Grid 12) := box27971_6_gram1_leftRows.map Grid.ofRows
private theorem box27971_6_gram1_left_eq : splitChild? row27971Orientation.signs box27971_6_gram1_run0 0 0 1 11 (59054595016651) false = box27971_6_gram1_left := by decide +kernel

private def box27971_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_6_gram1_run0 0 0 1 11 (59054595016651) true).map Grid.toRows)
private def box27971_6_gram1_right : Option (Grid 12) := box27971_6_gram1_rightRows.map Grid.ofRows
private theorem box27971_6_gram1_right_eq : splitChild? row27971Orientation.signs box27971_6_gram1_run0 0 0 1 11 (59054595016651) true = box27971_6_gram1_right := by decide +kernel

private def box27971_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_6_gram1_left.bind (run row27971Orientation.signs 31 0x312032b621b6637276b173b132b1b78176817381b2612180b210321061a871b482b38193b45343b14391b78161b021b0b210a19591b381b380b3b451b031))).map Grid.toRows)
private def box27971_6_gram2_run0 : Option (Grid 12) := box27971_6_gram2_run0Rows.map Grid.ofRows
private theorem box27971_6_gram2_run0_eq : (box27971_6_gram1_left.bind (run row27971Orientation.signs 31 0x312032b621b6637276b173b132b1b78176817381b2612180b210321061a871b482b38193b45343b14391b78161b021b0b210a19591b381b380b3b451b031)) = box27971_6_gram2_run0 := by decide +kernel

private theorem box27971_6_gram2_run : box27971_6_gram1_left.bind (run row27971Orientation.signs 31 0x312032b621b6637276b173b132b1b78176817381b2612180b210321061a871b482b38193b45343b14391b78161b021b0b210a19591b381b380b3b451b031) = box27971_6_gram2_run0 :=
  box27971_6_gram2_run0_eq

def box27971_6_gram2 : Tree 12 := .close 31 0x312032b621b6637276b173b132b1b78176817381b2612180b210321061a871b482b38193b45343b14391b78161b021b0b210a19591b381b380b3b451b031
private theorem box27971_6_gram2_checked : box27971_6_gram2.checkToFrom row27971Orientation.signs (fun _ => false) box27971_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box27971_6_gram2_run (by decide +kernel)

private def box27971_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_6_gram1_right.bind (run row27971Orientation.signs 32 0x218686b361b363b2638232b18271b23121306320321032872187b2a682a6a28332b1827121803210b2a682a6a25332b1827152b021803210b2a682a6a25332b16081827152b061b021803210b2a682a6a253827121803210529792b6b2a6a253827121b073b85297b2a6a25375b1b7819781803132105297a2b68193ba5375b1b781927121b0b2105210a39596b475b4b27495b394b391b381b361b380b3504353b143b150b1b781b451b031))).map Grid.toRows)
private def box27971_6_gram3_run0 : Option (Grid 12) := box27971_6_gram3_run0Rows.map Grid.ofRows
private theorem box27971_6_gram3_run0_eq : (box27971_6_gram1_right.bind (run row27971Orientation.signs 32 0x218686b361b363b2638232b18271b23121306320321032872187b2a682a6a28332b1827121803210b2a682a6a25332b1827152b021803210b2a682a6a25332b16081827152b061b021803210b2a682a6a253827121803210529792b6b2a6a253827121b073b85297b2a6a25375b1b7819781803132105297a2b68193ba5375b1b781927121b0b2105210a39596b475b4b27495b394b391b381b361b380b3504353b143b150b1b781b451b031)) = box27971_6_gram3_run0 := by decide +kernel

private def box27971_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_6_gram3_run0.bind (run row27971Orientation.signs 32 0x218686b361b363b2638232b18271b23121306320321032872187b2a682a6a28332b1827121803210b2a682a6a25332b1827152b021803210b2a682a6a25332b16081827152b061b021803210b2a682a6a253827121803210529792b6b2a6a253827121b073b85297b2a6a253))).map Grid.toRows)
private def box27971_6_gram3_run32 : Option (Grid 12) := box27971_6_gram3_run32Rows.map Grid.ofRows
private theorem box27971_6_gram3_run32_eq : (box27971_6_gram3_run0.bind (run row27971Orientation.signs 32 0x218686b361b363b2638232b18271b23121306320321032872187b2a682a6a28332b1827121803210b2a682a6a25332b1827152b021803210b2a682a6a25332b16081827152b061b021803210b2a682a6a253827121803210529792b6b2a6a253827121b073b85297b2a6a253)) = box27971_6_gram3_run32 := by decide +kernel

private def box27971_6_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_6_gram3_run32.bind (run row27971Orientation.signs 22 0x218686b361b363b2638232b18271b23121306320321032872187b2a682a6a28332b1827121803210b2a682a6))).map Grid.toRows)
private def box27971_6_gram3_run64 : Option (Grid 12) := box27971_6_gram3_run64Rows.map Grid.ofRows
private theorem box27971_6_gram3_run64_eq : (box27971_6_gram3_run32.bind (run row27971Orientation.signs 22 0x218686b361b363b2638232b18271b23121306320321032872187b2a682a6a28332b1827121803210b2a682a6)) = box27971_6_gram3_run64 := by decide +kernel

private theorem box27971_6_gram3_run : box27971_6_gram1_right.bind (run row27971Orientation.signs 86 0x218686b361b363b2638232b18271b23121306320321032872187b2a682a6a28332b1827121803210b2a682a6a25332b1827152b021803210b2a682a6a25332b16081827152b061b021803210b2a682a6a253827121803210529792b6b2a6a253827121b073b85297b2a6a25375b1b7819781803132105297a2b68193ba5375b1b781927121b0b2105210a39596b475b4b27495b394b391b381b361b380b3504353b143b150b1b781b451b031) = box27971_6_gram3_run64 :=
  run_from_eq row27971Orientation.signs 32 54 0x218686b361b363b2638232b18271b23121306320321032872187b2a682a6a28332b1827121803210b2a682a6a25332b1827152b021803210b2a682a6a25332b16081827152b061b021803210b2a682a6a253827121803210529792b6b2a6a253827121b073b85297b2a6a25375b1b7819781803132105297a2b68193ba5375b1b781927121b0b2105210a39596b475b4b27495b394b391b381b361b380b3504353b143b150b1b781b451b031 box27971_6_gram3_run0_eq (run_from_eq row27971Orientation.signs 32 22 0x218686b361b363b2638232b18271b23121306320321032872187b2a682a6a28332b1827121803210b2a682a6a25332b1827152b021803210b2a682a6a25332b16081827152b061b021803210b2a682a6a253827121803210529792b6b2a6a253827121b073b85297b2a6a253 box27971_6_gram3_run32_eq (box27971_6_gram3_run64_eq))

def box27971_6_gram3 : Tree 12 := .close 86 0x218686b361b363b2638232b18271b23121306320321032872187b2a682a6a28332b1827121803210b2a682a6a25332b1827152b021803210b2a682a6a25332b16081827152b061b021803210b2a682a6a253827121803210529792b6b2a6a253827121b073b85297b2a6a25375b1b7819781803132105297a2b68193ba5375b1b781927121b0b2105210a39596b475b4b27495b394b391b381b361b380b3504353b143b150b1b781b451b031
private theorem box27971_6_gram3_checked : box27971_6_gram3.checkToFrom row27971Orientation.signs (fun _ => false) box27971_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box27971_6_gram3_run (by decide +kernel)

def box27971_6_gram1 : Tree 12 := .split 2 0x91b881b3 1 11 (59054595016651) box27971_6_gram2 box27971_6_gram3
private theorem box27971_6_gram1_checked : box27971_6_gram1.checkToFrom row27971Orientation.signs (fun _ => false) box27971_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27971_6_gram1_run box27971_6_gram1_left_eq box27971_6_gram1_right_eq box27971_6_gram2_checked box27971_6_gram3_checked

private def box27971_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_6_gram0_right.bind (run row27971Orientation.signs 31 0x8210218782a686b481b380b38091a2818271b451b03121b091b864a8a184b274b15481b384b1b781b451b03171b4b154b451b154b451b15491b3b781b451))).map Grid.toRows)
private def box27971_6_gram4_run0 : Option (Grid 12) := box27971_6_gram4_run0Rows.map Grid.ofRows
private theorem box27971_6_gram4_run0_eq : (box27971_6_gram0_right.bind (run row27971Orientation.signs 31 0x8210218782a686b481b380b38091a2818271b451b03121b091b864a8a184b274b15481b384b1b781b451b03171b4b154b451b154b451b15491b3b781b451)) = box27971_6_gram4_run0 := by decide +kernel

private theorem box27971_6_gram4_run : box27971_6_gram0_right.bind (run row27971Orientation.signs 31 0x8210218782a686b481b380b38091a2818271b451b03121b091b864a8a184b274b15481b384b1b781b451b03171b4b154b451b154b451b15491b3b781b451) = box27971_6_gram4_run0 :=
  box27971_6_gram4_run0_eq

def box27971_6_gram4 : Tree 12 := .close 31 0x8210218782a686b481b380b38091a2818271b451b03121b091b864a8a184b274b15481b384b1b781b451b03171b4b154b451b154b451b15491b3b781b451
private theorem box27971_6_gram4_checked : box27971_6_gram4.checkToFrom row27971Orientation.signs (fun _ => false) box27971_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box27971_6_gram4_run (by decide +kernel)

def box27971_6_gram0 : Tree 12 := .split 11 0x3210213032102130321061b32130321063b8b198b093 1 11 (94791783171388) box27971_6_gram1 box27971_6_gram4
private theorem box27971_6_gram0_checked : box27971_6_gram0.checkToFrom row27971Orientation.signs (fun _ => false) box27971_6_start = true :=
  Tree.checkToFrom_split_eq box27971_6_gram0_run box27971_6_gram0_left_eq box27971_6_gram0_right_eq box27971_6_gram1_checked box27971_6_gram4_checked

def box27971_6 : CoherenceTree 12 := .box box27971_6_gram0

theorem box27971_6_checked : box27971_6.withAngles row27971Pattern row27971Orientation.signs row27971Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27971Pattern) (s := row27971Orientation.signs) (cuts := row27971Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27971_6_gram0)
    box27971_6_start_eq box27971_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
