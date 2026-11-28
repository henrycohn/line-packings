module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11387Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11387Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11387 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11387_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11387Pattern row11387Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box11387_13_start : Option (Grid 12) := box11387_13_startRows.map Grid.ofRows
private theorem box11387_13_start_eq : (some (angleStart row11387Pattern row11387Cuts (208590549928640, 208959985835573))) = box11387_13_start := by decide +kernel

private def box11387_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_13_start.bind (run row11387Orientation.signs 32 0xb263b37264526580421061a86571603140318163216342538143613260324381213061a853763276827387638163814363727632613243813276726381436372a1726172a76276326130213064a8a7b63276a18472636372763265803270))).map Grid.toRows)
private def box11387_13_gram0_run0 : Option (Grid 12) := box11387_13_gram0_run0Rows.map Grid.ofRows
private theorem box11387_13_gram0_run0_eq : (box11387_13_start.bind (run row11387Orientation.signs 32 0xb263b37264526580421061a86571603140318163216342538143613260324381213061a853763276827387638163814363727632613243813276726381436372a1726172a76276326130213064a8a7b63276a18472636372763265803270)) = box11387_13_gram0_run0 := by decide +kernel

private def box11387_13_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_13_gram0_run0.bind (run row11387Orientation.signs 15 0xb263b37264526580421061a8657160314031816321634253814361326032))).map Grid.toRows)
private def box11387_13_gram0_run32 : Option (Grid 12) := box11387_13_gram0_run32Rows.map Grid.ofRows
private theorem box11387_13_gram0_run32_eq : (box11387_13_gram0_run0.bind (run row11387Orientation.signs 15 0xb263b37264526580421061a8657160314031816321634253814361326032)) = box11387_13_gram0_run32 := by decide +kernel

private theorem box11387_13_gram0_run : box11387_13_start.bind (run row11387Orientation.signs 47 0xb263b37264526580421061a86571603140318163216342538143613260324381213061a853763276827387638163814363727632613243813276726381436372a1726172a76276326130213064a8a7b63276a18472636372763265803270) = box11387_13_gram0_run32 :=
  run_from_eq row11387Orientation.signs 32 15 0xb263b37264526580421061a86571603140318163216342538143613260324381213061a853763276827387638163814363727632613243813276726381436372a1726172a76276326130213064a8a7b63276a18472636372763265803270 box11387_13_gram0_run0_eq (box11387_13_gram0_run32_eq)

private def box11387_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_13_gram0_run32 0 0 0 5 (89104774438689) false).map Grid.toRows)
private def box11387_13_gram0_left : Option (Grid 12) := box11387_13_gram0_leftRows.map Grid.ofRows
private theorem box11387_13_gram0_left_eq : splitChild? row11387Orientation.signs box11387_13_gram0_run32 0 0 0 5 (89104774438689) false = box11387_13_gram0_left := by decide +kernel

private def box11387_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_13_gram0_run32 0 0 0 5 (89104774438689) true).map Grid.toRows)
private def box11387_13_gram0_right : Option (Grid 12) := box11387_13_gram0_rightRows.map Grid.ofRows
private theorem box11387_13_gram0_right_eq : splitChild? row11387Orientation.signs box11387_13_gram0_run32 0 0 0 5 (89104774438689) true = box11387_13_gram0_right := by decide +kernel

private theorem box11387_13_gram1_run : box11387_13_gram0_left.bind (run row11387Orientation.signs 0 0x0) = box11387_13_gram0_left :=
  run_from_zero row11387Orientation.signs 0 box11387_13_gram0_left

private def box11387_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_13_gram0_left 0 0 3 5 (-113362278853458) false).map Grid.toRows)
private def box11387_13_gram1_left : Option (Grid 12) := box11387_13_gram1_leftRows.map Grid.ofRows
private theorem box11387_13_gram1_left_eq : splitChild? row11387Orientation.signs box11387_13_gram0_left 0 0 3 5 (-113362278853458) false = box11387_13_gram1_left := by decide +kernel

private def box11387_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_13_gram0_left 0 0 3 5 (-113362278853458) true).map Grid.toRows)
private def box11387_13_gram1_right : Option (Grid 12) := box11387_13_gram1_rightRows.map Grid.ofRows
private theorem box11387_13_gram1_right_eq : splitChild? row11387Orientation.signs box11387_13_gram0_left 0 0 3 5 (-113362278853458) true = box11387_13_gram1_right := by decide +kernel

private def box11387_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_13_gram1_left.bind (run row11387Orientation.signs 19 0x81a6a1868163613232412130432061a881638143613232414031213043203241403143204253))).map Grid.toRows)
private def box11387_13_gram2_run0 : Option (Grid 12) := box11387_13_gram2_run0Rows.map Grid.ofRows
private theorem box11387_13_gram2_run0_eq : (box11387_13_gram1_left.bind (run row11387Orientation.signs 19 0x81a6a1868163613232412130432061a881638143613232414031213043203241403143204253)) = box11387_13_gram2_run0 := by decide +kernel

private theorem box11387_13_gram2_run : box11387_13_gram1_left.bind (run row11387Orientation.signs 19 0x81a6a1868163613232412130432061a881638143613232414031213043203241403143204253) = box11387_13_gram2_run0 :=
  box11387_13_gram2_run0_eq

def box11387_13_gram2 : Tree 12 := .close 19 0x81a6a1868163613232412130432061a881638143613232414031213043203241403143204253
private theorem box11387_13_gram2_checked : box11387_13_gram2.checkToFrom row11387Orientation.signs (fun _ => false) box11387_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box11387_13_gram2_run (by decide +kernel)

private def box11387_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_13_gram1_right.bind (run row11387Orientation.signs 32 0xa341a32121303210a4b921a7a28682767285a78382738753ba72a172a3527632b43271324361a72121304210321061a821a787a6a786a286b3765376b276827672856583648382738163875381436372763264327132613243614031a72121304210321061a887a6a2865376827672856583718382738163216387534253814363726432613243614031a721421061a887a6a28653768276728565838273876381632163875381436372643243614031a72161a8a1865376827672856583875342538143a762643243616450a2865376827665738753))).map Grid.toRows)
private def box11387_13_gram3_run0 : Option (Grid 12) := box11387_13_gram3_run0Rows.map Grid.ofRows
private theorem box11387_13_gram3_run0_eq : (box11387_13_gram1_right.bind (run row11387Orientation.signs 32 0xa341a32121303210a4b921a7a28682767285a78382738753ba72a172a3527632b43271324361a72121304210321061a821a787a6a786a286b3765376b276827672856583648382738163875381436372763264327132613243614031a72121304210321061a887a6a2865376827672856583718382738163216387534253814363726432613243614031a721421061a887a6a28653768276728565838273876381632163875381436372643243614031a72161a8a1865376827672856583875342538143a762643243616450a2865376827665738753)) = box11387_13_gram3_run0 := by decide +kernel

private def box11387_13_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_13_gram3_run0.bind (run row11387Orientation.signs 32 0xa341a32121303210a4b921a7a28682767285a78382738753ba72a172a3527632b43271324361a72121304210321061a821a787a6a786a286b3765376b276827672856583648382738163875381436372763264327132613243614031a72121304210321061a887a6a2865376827672856583718382738163216387534253814363726432613243614031a721421061a887a6a2865376))).map Grid.toRows)
private def box11387_13_gram3_run32 : Option (Grid 12) := box11387_13_gram3_run32Rows.map Grid.ofRows
private theorem box11387_13_gram3_run32_eq : (box11387_13_gram3_run0.bind (run row11387Orientation.signs 32 0xa341a32121303210a4b921a7a28682767285a78382738753ba72a172a3527632b43271324361a72121304210321061a821a787a6a786a286b3765376b276827672856583648382738163875381436372763264327132613243614031a72121304210321061a887a6a2865376827672856583718382738163216387534253814363726432613243614031a721421061a887a6a2865376)) = box11387_13_gram3_run32 := by decide +kernel

private def box11387_13_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_13_gram3_run32.bind (run row11387Orientation.signs 32 0xa341a32121303210a4b921a7a28682767285a78382738753ba72a172a3527632b43271324361a72121304210321061a821a787a6a786a286b3765376b276827672856583648382738163875381436372763264327132))).map Grid.toRows)
private def box11387_13_gram3_run64 : Option (Grid 12) := box11387_13_gram3_run64Rows.map Grid.ofRows
private theorem box11387_13_gram3_run64_eq : (box11387_13_gram3_run32.bind (run row11387Orientation.signs 32 0xa341a32121303210a4b921a7a28682767285a78382738753ba72a172a3527632b43271324361a72121304210321061a821a787a6a786a286b3765376b276827672856583648382738163875381436372763264327132)) = box11387_13_gram3_run64 := by decide +kernel

private def box11387_13_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_13_gram3_run64.bind (run row11387Orientation.signs 11 0xa341a32121303210a4b921a7a28682767285a7838273))).map Grid.toRows)
private def box11387_13_gram3_run96 : Option (Grid 12) := box11387_13_gram3_run96Rows.map Grid.ofRows
private theorem box11387_13_gram3_run96_eq : (box11387_13_gram3_run64.bind (run row11387Orientation.signs 11 0xa341a32121303210a4b921a7a28682767285a7838273)) = box11387_13_gram3_run96 := by decide +kernel

private theorem box11387_13_gram3_run : box11387_13_gram1_right.bind (run row11387Orientation.signs 107 0xa341a32121303210a4b921a7a28682767285a78382738753ba72a172a3527632b43271324361a72121304210321061a821a787a6a786a286b3765376b276827672856583648382738163875381436372763264327132613243614031a72121304210321061a887a6a2865376827672856583718382738163216387534253814363726432613243614031a721421061a887a6a28653768276728565838273876381632163875381436372643243614031a72161a8a1865376827672856583875342538143a762643243616450a2865376827665738753) = box11387_13_gram3_run96 :=
  run_from_eq row11387Orientation.signs 32 75 0xa341a32121303210a4b921a7a28682767285a78382738753ba72a172a3527632b43271324361a72121304210321061a821a787a6a786a286b3765376b276827672856583648382738163875381436372763264327132613243614031a72121304210321061a887a6a2865376827672856583718382738163216387534253814363726432613243614031a721421061a887a6a28653768276728565838273876381632163875381436372643243614031a72161a8a1865376827672856583875342538143a762643243616450a2865376827665738753 box11387_13_gram3_run0_eq (run_from_eq row11387Orientation.signs 32 43 0xa341a32121303210a4b921a7a28682767285a78382738753ba72a172a3527632b43271324361a72121304210321061a821a787a6a786a286b3765376b276827672856583648382738163875381436372763264327132613243614031a72121304210321061a887a6a2865376827672856583718382738163216387534253814363726432613243614031a721421061a887a6a2865376 box11387_13_gram3_run32_eq (run_from_eq row11387Orientation.signs 32 11 0xa341a32121303210a4b921a7a28682767285a78382738753ba72a172a3527632b43271324361a72121304210321061a821a787a6a786a286b3765376b276827672856583648382738163875381436372763264327132 box11387_13_gram3_run64_eq (box11387_13_gram3_run96_eq)))

def box11387_13_gram3 : Tree 12 := .close 107 0xa341a32121303210a4b921a7a28682767285a78382738753ba72a172a3527632b43271324361a72121304210321061a821a787a6a786a286b3765376b276827672856583648382738163875381436372763264327132613243614031a72121304210321061a887a6a2865376827672856583718382738163216387534253814363726432613243614031a721421061a887a6a28653768276728565838273876381632163875381436372643243614031a72161a8a1865376827672856583875342538143a762643243616450a2865376827665738753
private theorem box11387_13_gram3_checked : box11387_13_gram3.checkToFrom row11387Orientation.signs (fun _ => false) box11387_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box11387_13_gram3_run (by decide +kernel)

def box11387_13_gram1 : Tree 12 := .split 0 0x0 3 5 (-113362278853458) box11387_13_gram2 box11387_13_gram3
private theorem box11387_13_gram1_checked : box11387_13_gram1.checkToFrom row11387Orientation.signs (fun _ => false) box11387_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box11387_13_gram1_run box11387_13_gram1_left_eq box11387_13_gram1_right_eq box11387_13_gram2_checked box11387_13_gram3_checked

private def box11387_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_13_gram0_right.bind (run row11387Orientation.signs 4 0x7610706260526580))).map Grid.toRows)
private def box11387_13_gram4_run0 : Option (Grid 12) := box11387_13_gram4_run0Rows.map Grid.ofRows
private theorem box11387_13_gram4_run0_eq : (box11387_13_gram0_right.bind (run row11387Orientation.signs 4 0x7610706260526580)) = box11387_13_gram4_run0 := by decide +kernel

private theorem box11387_13_gram4_run : box11387_13_gram0_right.bind (run row11387Orientation.signs 4 0x7610706260526580) = box11387_13_gram4_run0 :=
  box11387_13_gram4_run0_eq

def box11387_13_gram4 : Tree 12 := .close 4 0x7610706260526580
private theorem box11387_13_gram4_checked : box11387_13_gram4.checkToFrom row11387Orientation.signs (fun _ => false) box11387_13_gram0_right = true :=
  Tree.checkToFrom_close_eq box11387_13_gram4_run (by decide +kernel)

def box11387_13_gram0 : Tree 12 := .split 47 0xb263b37264526580421061a86571603140318163216342538143613260324381213061a853763276827387638163814363727632613243813276726381436372a1726172a76276326130213064a8a7b63276a18472636372763265803270 0 5 (89104774438689) box11387_13_gram1 box11387_13_gram4
private theorem box11387_13_gram0_checked : box11387_13_gram0.checkToFrom row11387Orientation.signs (fun _ => false) box11387_13_start = true :=
  Tree.checkToFrom_split_eq box11387_13_gram0_run box11387_13_gram0_left_eq box11387_13_gram0_right_eq box11387_13_gram1_checked box11387_13_gram4_checked

def box11387_13 : CoherenceTree 12 := .box box11387_13_gram0

theorem box11387_13_checked : box11387_13.withAngles row11387Pattern row11387Orientation.signs row11387Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11387Pattern) (s := row11387Orientation.signs) (cuts := row11387Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box11387_13_gram0)
    box11387_13_start_eq box11387_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
