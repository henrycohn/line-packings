module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12717 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12717_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12717Pattern row12717Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box12717_10_start : Option (Grid 12) := box12717_10_startRows.map Grid.ofRows
private theorem box12717_10_start_eq : (some (angleStart row12717Pattern row12717Cuts (207482242207841, 207851678114774))) = box12717_10_start := by decide +kernel

private def box12717_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_10_start.bind (run row12717Orientation.signs 21 0x21303210954391438143213032105398984395432130321053984398984395432130321061a743955394))).map Grid.toRows)
private def box12717_10_gram0_run0 : Option (Grid 12) := box12717_10_gram0_run0Rows.map Grid.ofRows
private theorem box12717_10_gram0_run0_eq : (box12717_10_start.bind (run row12717Orientation.signs 21 0x21303210954391438143213032105398984395432130321053984398984395432130321061a743955394)) = box12717_10_gram0_run0 := by decide +kernel

private theorem box12717_10_gram0_run : box12717_10_start.bind (run row12717Orientation.signs 21 0x21303210954391438143213032105398984395432130321053984398984395432130321061a743955394) = box12717_10_gram0_run0 :=
  box12717_10_gram0_run0_eq

private def box12717_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_10_gram0_run0 0 0 3 10 (-126721242383913) false).map Grid.toRows)
private def box12717_10_gram0_left : Option (Grid 12) := box12717_10_gram0_leftRows.map Grid.ofRows
private theorem box12717_10_gram0_left_eq : splitChild? row12717Orientation.signs box12717_10_gram0_run0 0 0 3 10 (-126721242383913) false = box12717_10_gram0_left := by decide +kernel

private def box12717_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_10_gram0_run0 0 0 3 10 (-126721242383913) true).map Grid.toRows)
private def box12717_10_gram0_right : Option (Grid 12) := box12717_10_gram0_rightRows.map Grid.ofRows
private theorem box12717_10_gram0_right_eq : splitChild? row12717Orientation.signs box12717_10_gram0_run0 0 0 3 10 (-126721242383913) true = box12717_10_gram0_right := by decide +kernel

private def box12717_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_10_gram0_left.bind (run row12717Orientation.signs 15 0x91a7a19491a7a19491a7a19491a7a19491a7a19491a7a19491a7a954a943))).map Grid.toRows)
private def box12717_10_gram1_run0 : Option (Grid 12) := box12717_10_gram1_run0Rows.map Grid.ofRows
private theorem box12717_10_gram1_run0_eq : (box12717_10_gram0_left.bind (run row12717Orientation.signs 15 0x91a7a19491a7a19491a7a19491a7a19491a7a19491a7a19491a7a954a943)) = box12717_10_gram1_run0 := by decide +kernel

private theorem box12717_10_gram1_run : box12717_10_gram0_left.bind (run row12717Orientation.signs 15 0x91a7a19491a7a19491a7a19491a7a19491a7a19491a7a19491a7a954a943) = box12717_10_gram1_run0 :=
  box12717_10_gram1_run0_eq

private def box12717_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_10_gram1_run0 0 0 3 10 (-167286460249344) false).map Grid.toRows)
private def box12717_10_gram1_left : Option (Grid 12) := box12717_10_gram1_leftRows.map Grid.ofRows
private theorem box12717_10_gram1_left_eq : splitChild? row12717Orientation.signs box12717_10_gram1_run0 0 0 3 10 (-167286460249344) false = box12717_10_gram1_left := by decide +kernel

private def box12717_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_10_gram1_run0 0 0 3 10 (-167286460249344) true).map Grid.toRows)
private def box12717_10_gram1_right : Option (Grid 12) := box12717_10_gram1_rightRows.map Grid.ofRows
private theorem box12717_10_gram1_right_eq : splitChild? row12717Orientation.signs box12717_10_gram1_run0 0 0 3 10 (-167286460249344) true = box12717_10_gram1_right := by decide +kernel

private def box12717_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_10_gram1_left.bind (run row12717Orientation.signs 32 0xa65464939643653243a1657163406430321064b9b49893a721a684a55394a194a95440a3b493a073a843984395439143604361a296a163a143a16471403161a021306120321064b9b498539893a791a761a721a684a5a194b384a954a354b4937183a843984395439143814396a143a160a16120539893a791a761a784a55394a194b384a954b4937183a843984395439143814360a243a1539893a791a784a5a194b384a954b4937183a073a84398439543914381437081539893a791a784a5a19487a38193a84398439143814343a1a031))).map Grid.toRows)
private def box12717_10_gram2_run0 : Option (Grid 12) := box12717_10_gram2_run0Rows.map Grid.ofRows
private theorem box12717_10_gram2_run0_eq : (box12717_10_gram1_left.bind (run row12717Orientation.signs 32 0xa65464939643653243a1657163406430321064b9b49893a721a684a55394a194a95440a3b493a073a843984395439143604361a296a163a143a16471403161a021306120321064b9b498539893a791a761a721a684a5a194b384a954a354b4937183a843984395439143814396a143a160a16120539893a791a761a784a55394a194b384a954b4937183a843984395439143814360a243a1539893a791a784a5a194b384a954b4937183a073a84398439543914381437081539893a791a784a5a19487a38193a84398439143814343a1a031)) = box12717_10_gram2_run0 := by decide +kernel

private def box12717_10_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_10_gram2_run0.bind (run row12717Orientation.signs 32 0xa65464939643653243a1657163406430321064b9b49893a721a684a55394a194a95440a3b493a073a843984395439143604361a296a163a143a16471403161a021306120321064b9b498539893a791a761a721a684a5a194b384a954a354b4937183a843984395439143814396a143a160a16120539893a791a761a784a55394a194b384a954b4937183a843984395439143))).map Grid.toRows)
private def box12717_10_gram2_run32 : Option (Grid 12) := box12717_10_gram2_run32Rows.map Grid.ofRows
private theorem box12717_10_gram2_run32_eq : (box12717_10_gram2_run0.bind (run row12717Orientation.signs 32 0xa65464939643653243a1657163406430321064b9b49893a721a684a55394a194a95440a3b493a073a843984395439143604361a296a163a143a16471403161a021306120321064b9b498539893a791a761a721a684a5a194b384a954a354b4937183a843984395439143814396a143a160a16120539893a791a761a784a55394a194b384a954b4937183a843984395439143)) = box12717_10_gram2_run32 := by decide +kernel

private def box12717_10_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_10_gram2_run32.bind (run row12717Orientation.signs 32 0xa65464939643653243a1657163406430321064b9b49893a721a684a55394a194a95440a3b493a073a843984395439143604361a296a163a143a16471403161a021306120321064b9b498539893a791a761a7))).map Grid.toRows)
private def box12717_10_gram2_run64 : Option (Grid 12) := box12717_10_gram2_run64Rows.map Grid.ofRows
private theorem box12717_10_gram2_run64_eq : (box12717_10_gram2_run32.bind (run row12717Orientation.signs 32 0xa65464939643653243a1657163406430321064b9b49893a721a684a55394a194a95440a3b493a073a843984395439143604361a296a163a143a16471403161a021306120321064b9b498539893a791a761a7)) = box12717_10_gram2_run64 := by decide +kernel

private def box12717_10_gram2_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_10_gram2_run64.bind (run row12717Orientation.signs 9 0xa65464939643653243a16571634064303210))).map Grid.toRows)
private def box12717_10_gram2_run96 : Option (Grid 12) := box12717_10_gram2_run96Rows.map Grid.ofRows
private theorem box12717_10_gram2_run96_eq : (box12717_10_gram2_run64.bind (run row12717Orientation.signs 9 0xa65464939643653243a16571634064303210)) = box12717_10_gram2_run96 := by decide +kernel

private theorem box12717_10_gram2_run : box12717_10_gram1_left.bind (run row12717Orientation.signs 105 0xa65464939643653243a1657163406430321064b9b49893a721a684a55394a194a95440a3b493a073a843984395439143604361a296a163a143a16471403161a021306120321064b9b498539893a791a761a721a684a5a194b384a954a354b4937183a843984395439143814396a143a160a16120539893a791a761a784a55394a194b384a954b4937183a843984395439143814360a243a1539893a791a784a5a194b384a954b4937183a073a84398439543914381437081539893a791a784a5a19487a38193a84398439143814343a1a031) = box12717_10_gram2_run96 :=
  run_from_eq row12717Orientation.signs 32 73 0xa65464939643653243a1657163406430321064b9b49893a721a684a55394a194a95440a3b493a073a843984395439143604361a296a163a143a16471403161a021306120321064b9b498539893a791a761a721a684a5a194b384a954a354b4937183a843984395439143814396a143a160a16120539893a791a761a784a55394a194b384a954b4937183a843984395439143814360a243a1539893a791a784a5a194b384a954b4937183a073a84398439543914381437081539893a791a784a5a19487a38193a84398439143814343a1a031 box12717_10_gram2_run0_eq (run_from_eq row12717Orientation.signs 32 41 0xa65464939643653243a1657163406430321064b9b49893a721a684a55394a194a95440a3b493a073a843984395439143604361a296a163a143a16471403161a021306120321064b9b498539893a791a761a721a684a5a194b384a954a354b4937183a843984395439143814396a143a160a16120539893a791a761a784a55394a194b384a954b4937183a843984395439143 box12717_10_gram2_run32_eq (run_from_eq row12717Orientation.signs 32 9 0xa65464939643653243a1657163406430321064b9b49893a721a684a55394a194a95440a3b493a073a843984395439143604361a296a163a143a16471403161a021306120321064b9b498539893a791a761a7 box12717_10_gram2_run64_eq (box12717_10_gram2_run96_eq)))

def box12717_10_gram2 : Tree 12 := .close 105 0xa65464939643653243a1657163406430321064b9b49893a721a684a55394a194a95440a3b493a073a843984395439143604361a296a163a143a16471403161a021306120321064b9b498539893a791a761a721a684a5a194b384a954a354b4937183a843984395439143814396a143a160a16120539893a791a761a784a55394a194b384a954b4937183a843984395439143814360a243a1539893a791a784a5a194b384a954b4937183a073a84398439543914381437081539893a791a784a5a19487a38193a84398439143814343a1a031
private theorem box12717_10_gram2_checked : box12717_10_gram2.checkToFrom row12717Orientation.signs (fun _ => false) box12717_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box12717_10_gram2_run (by decide +kernel)

private def box12717_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_10_gram1_right.bind (run row12717Orientation.signs 5 0xa073708193a763a787a3))).map Grid.toRows)
private def box12717_10_gram3_run0 : Option (Grid 12) := box12717_10_gram3_run0Rows.map Grid.ofRows
private theorem box12717_10_gram3_run0_eq : (box12717_10_gram1_right.bind (run row12717Orientation.signs 5 0xa073708193a763a787a3)) = box12717_10_gram3_run0 := by decide +kernel

private theorem box12717_10_gram3_run : box12717_10_gram1_right.bind (run row12717Orientation.signs 5 0xa073708193a763a787a3) = box12717_10_gram3_run0 :=
  box12717_10_gram3_run0_eq

private def box12717_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_10_gram3_run0 0 0 3 4 (51883833561901) false).map Grid.toRows)
private def box12717_10_gram3_left : Option (Grid 12) := box12717_10_gram3_leftRows.map Grid.ofRows
private theorem box12717_10_gram3_left_eq : splitChild? row12717Orientation.signs box12717_10_gram3_run0 0 0 3 4 (51883833561901) false = box12717_10_gram3_left := by decide +kernel

private def box12717_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_10_gram3_run0 0 0 3 4 (51883833561901) true).map Grid.toRows)
private def box12717_10_gram3_right : Option (Grid 12) := box12717_10_gram3_rightRows.map Grid.ofRows
private theorem box12717_10_gram3_right_eq : splitChild? row12717Orientation.signs box12717_10_gram3_run0 0 0 3 4 (51883833561901) true = box12717_10_gram3_right := by decide +kernel

private def box12717_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_10_gram3_left.bind (run row12717Orientation.signs 23 0x312032a621a6638461838691a6719671643161a06120a07360a221a0a05481937093509391438143904390314031))).map Grid.toRows)
private def box12717_10_gram4_run0 : Option (Grid 12) := box12717_10_gram4_run0Rows.map Grid.ofRows
private theorem box12717_10_gram4_run0_eq : (box12717_10_gram3_left.bind (run row12717Orientation.signs 23 0x312032a621a6638461838691a6719671643161a06120a07360a221a0a05481937093509391438143904390314031)) = box12717_10_gram4_run0 := by decide +kernel

private theorem box12717_10_gram4_run : box12717_10_gram3_left.bind (run row12717Orientation.signs 23 0x312032a621a6638461838691a6719671643161a06120a07360a221a0a05481937093509391438143904390314031) = box12717_10_gram4_run0 :=
  box12717_10_gram4_run0_eq

def box12717_10_gram4 : Tree 12 := .close 23 0x312032a621a6638461838691a6719671643161a06120a07360a221a0a05481937093509391438143904390314031
private theorem box12717_10_gram4_checked : box12717_10_gram4.checkToFrom row12717Orientation.signs (fun _ => false) box12717_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box12717_10_gram4_run (by decide +kernel)

private def box12717_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_10_gram3_right.bind (run row12717Orientation.signs 1 0x9341))).map Grid.toRows)
private def box12717_10_gram5_run0 : Option (Grid 12) := box12717_10_gram5_run0Rows.map Grid.ofRows
private theorem box12717_10_gram5_run0_eq : (box12717_10_gram3_right.bind (run row12717Orientation.signs 1 0x9341)) = box12717_10_gram5_run0 := by decide +kernel

private theorem box12717_10_gram5_run : box12717_10_gram3_right.bind (run row12717Orientation.signs 1 0x9341) = box12717_10_gram5_run0 :=
  box12717_10_gram5_run0_eq

def box12717_10_gram5 : Tree 12 := .close 1 0x9341
private theorem box12717_10_gram5_checked : box12717_10_gram5.checkToFrom row12717Orientation.signs (fun _ => false) box12717_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box12717_10_gram5_run (by decide +kernel)

def box12717_10_gram3 : Tree 12 := .split 5 0xa073708193a763a787a3 3 4 (51883833561901) box12717_10_gram4 box12717_10_gram5
private theorem box12717_10_gram3_checked : box12717_10_gram3.checkToFrom row12717Orientation.signs (fun _ => false) box12717_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box12717_10_gram3_run box12717_10_gram3_left_eq box12717_10_gram3_right_eq box12717_10_gram4_checked box12717_10_gram5_checked

def box12717_10_gram1 : Tree 12 := .split 15 0x91a7a19491a7a19491a7a19491a7a19491a7a19491a7a19491a7a954a943 3 10 (-167286460249344) box12717_10_gram2 box12717_10_gram3
private theorem box12717_10_gram1_checked : box12717_10_gram1.checkToFrom row12717Orientation.signs (fun _ => false) box12717_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box12717_10_gram1_run box12717_10_gram1_left_eq box12717_10_gram1_right_eq box12717_10_gram2_checked box12717_10_gram3_checked

private def box12717_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_10_gram0_right.bind (run row12717Orientation.signs 32 0xa031a394a194a954a0545093a07395439143934140315398439891a743a5a3955394a194a9547093984395439143904390819341903140315398439891a743a55394a194a9549843954391435398439891a743a55394a194a954954391a743a5a394a954a953))).map Grid.toRows)
private def box12717_10_gram6_run0 : Option (Grid 12) := box12717_10_gram6_run0Rows.map Grid.ofRows
private theorem box12717_10_gram6_run0_eq : (box12717_10_gram0_right.bind (run row12717Orientation.signs 32 0xa031a394a194a954a0545093a07395439143934140315398439891a743a5a3955394a194a9547093984395439143904390819341903140315398439891a743a55394a194a9549843954391435398439891a743a55394a194a954954391a743a5a394a954a953)) = box12717_10_gram6_run0 := by decide +kernel

private def box12717_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_10_gram6_run0.bind (run row12717Orientation.signs 19 0xa031a394a194a954a0545093a07395439143934140315398439891a743a5a3955394a194a954))).map Grid.toRows)
private def box12717_10_gram6_run32 : Option (Grid 12) := box12717_10_gram6_run32Rows.map Grid.ofRows
private theorem box12717_10_gram6_run32_eq : (box12717_10_gram6_run0.bind (run row12717Orientation.signs 19 0xa031a394a194a954a0545093a07395439143934140315398439891a743a5a3955394a194a954)) = box12717_10_gram6_run32 := by decide +kernel

private theorem box12717_10_gram6_run : box12717_10_gram0_right.bind (run row12717Orientation.signs 51 0xa031a394a194a954a0545093a07395439143934140315398439891a743a5a3955394a194a9547093984395439143904390819341903140315398439891a743a55394a194a9549843954391435398439891a743a55394a194a954954391a743a5a394a954a953) = box12717_10_gram6_run32 :=
  run_from_eq row12717Orientation.signs 32 19 0xa031a394a194a954a0545093a07395439143934140315398439891a743a5a3955394a194a9547093984395439143904390819341903140315398439891a743a55394a194a9549843954391435398439891a743a55394a194a954954391a743a5a394a954a953 box12717_10_gram6_run0_eq (box12717_10_gram6_run32_eq)

def box12717_10_gram6 : Tree 12 := .close 51 0xa031a394a194a954a0545093a07395439143934140315398439891a743a5a3955394a194a9547093984395439143904390819341903140315398439891a743a55394a194a9549843954391435398439891a743a55394a194a954954391a743a5a394a954a953
private theorem box12717_10_gram6_checked : box12717_10_gram6.checkToFrom row12717Orientation.signs (fun _ => false) box12717_10_gram0_right = true :=
  Tree.checkToFrom_close_eq box12717_10_gram6_run (by decide +kernel)

def box12717_10_gram0 : Tree 12 := .split 21 0x21303210954391438143213032105398984395432130321053984398984395432130321061a743955394 3 10 (-126721242383913) box12717_10_gram1 box12717_10_gram6
private theorem box12717_10_gram0_checked : box12717_10_gram0.checkToFrom row12717Orientation.signs (fun _ => false) box12717_10_start = true :=
  Tree.checkToFrom_split_eq box12717_10_gram0_run box12717_10_gram0_left_eq box12717_10_gram0_right_eq box12717_10_gram1_checked box12717_10_gram6_checked

def box12717_10 : CoherenceTree 12 := .box box12717_10_gram0

theorem box12717_10_checked : box12717_10.withAngles row12717Pattern row12717Orientation.signs row12717Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12717Pattern) (s := row12717Orientation.signs) (cuts := row12717Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box12717_10_gram0)
    box12717_10_start_eq box12717_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
