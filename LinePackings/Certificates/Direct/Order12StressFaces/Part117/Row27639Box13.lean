module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27639 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27639_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27639Pattern row27639Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box27639_13_start : Option (Grid 12) := box27639_13_startRows.map Grid.ofRows
private theorem box27639_13_start_eq : (some (angleStart row27639Pattern row27639Cuts (208590549928640, 208959985835573))) = box27639_13_start := by decide +kernel

private def box27639_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_13_start.bind (run row27639Orientation.signs 3 0xa39586b19140))).map Grid.toRows)
private def box27639_13_gram0_run0 : Option (Grid 12) := box27639_13_gram0_run0Rows.map Grid.ofRows
private theorem box27639_13_gram0_run0_eq : (box27639_13_start.bind (run row27639Orientation.signs 3 0xa39586b19140)) = box27639_13_gram0_run0 := by decide +kernel

private theorem box27639_13_gram0_run : box27639_13_start.bind (run row27639Orientation.signs 3 0xa39586b19140) = box27639_13_gram0_run0 :=
  box27639_13_gram0_run0_eq

private def box27639_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_13_gram0_run0 0 0 1 9 (126676915688970) false).map Grid.toRows)
private def box27639_13_gram0_left : Option (Grid 12) := box27639_13_gram0_leftRows.map Grid.ofRows
private theorem box27639_13_gram0_left_eq : splitChild? row27639Orientation.signs box27639_13_gram0_run0 0 0 1 9 (126676915688970) false = box27639_13_gram0_left := by decide +kernel

private def box27639_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_13_gram0_run0 0 0 1 9 (126676915688970) true).map Grid.toRows)
private def box27639_13_gram0_right : Option (Grid 12) := box27639_13_gram0_rightRows.map Grid.ofRows
private theorem box27639_13_gram0_right_eq : splitChild? row27639Orientation.signs box27639_13_gram0_run0 0 0 1 9 (126676915688970) true = box27639_13_gram0_right := by decide +kernel

private def box27639_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_13_gram0_left.bind (run row27639Orientation.signs 1 0x9681))).map Grid.toRows)
private def box27639_13_gram1_run0 : Option (Grid 12) := box27639_13_gram1_run0Rows.map Grid.ofRows
private theorem box27639_13_gram1_run0_eq : (box27639_13_gram0_left.bind (run row27639Orientation.signs 1 0x9681)) = box27639_13_gram1_run0 := by decide +kernel

private theorem box27639_13_gram1_run : box27639_13_gram0_left.bind (run row27639Orientation.signs 1 0x9681) = box27639_13_gram1_run0 :=
  box27639_13_gram1_run0_eq

private def box27639_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_13_gram1_run0 0 0 1 9 (88646335927270) false).map Grid.toRows)
private def box27639_13_gram1_left : Option (Grid 12) := box27639_13_gram1_leftRows.map Grid.ofRows
private theorem box27639_13_gram1_left_eq : splitChild? row27639Orientation.signs box27639_13_gram1_run0 0 0 1 9 (88646335927270) false = box27639_13_gram1_left := by decide +kernel

private def box27639_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_13_gram1_run0 0 0 1 9 (88646335927270) true).map Grid.toRows)
private def box27639_13_gram1_right : Option (Grid 12) := box27639_13_gram1_rightRows.map Grid.ofRows
private theorem box27639_13_gram1_right_eq : splitChild? row27639Orientation.signs box27639_13_gram1_run0 0 0 1 9 (88646335927270) true = box27639_13_gram1_right := by decide +kernel

private def box27639_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_13_gram1_left.bind (run row27639Orientation.signs 10 0x943143b9b486b386639484938691439196819861))).map Grid.toRows)
private def box27639_13_gram2_run0 : Option (Grid 12) := box27639_13_gram2_run0Rows.map Grid.ofRows
private theorem box27639_13_gram2_run0_eq : (box27639_13_gram1_left.bind (run row27639Orientation.signs 10 0x943143b9b486b386639484938691439196819861)) = box27639_13_gram2_run0 := by decide +kernel

private theorem box27639_13_gram2_run : box27639_13_gram1_left.bind (run row27639Orientation.signs 10 0x943143b9b486b386639484938691439196819861) = box27639_13_gram2_run0 :=
  box27639_13_gram2_run0_eq

def box27639_13_gram2 : Tree 12 := .close 10 0x943143b9b486b386639484938691439196819861
private theorem box27639_13_gram2_checked : box27639_13_gram2.checkToFrom row27639Orientation.signs (fun _ => false) box27639_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box27639_13_gram2_run (by decide +kernel)

private def box27639_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_13_gram1_right.bind (run row27639Orientation.signs 7 0x8193986121606194968198619031))).map Grid.toRows)
private def box27639_13_gram3_run0 : Option (Grid 12) := box27639_13_gram3_run0Rows.map Grid.ofRows
private theorem box27639_13_gram3_run0_eq : (box27639_13_gram1_right.bind (run row27639Orientation.signs 7 0x8193986121606194968198619031)) = box27639_13_gram3_run0 := by decide +kernel

private theorem box27639_13_gram3_run : box27639_13_gram1_right.bind (run row27639Orientation.signs 7 0x8193986121606194968198619031) = box27639_13_gram3_run0 :=
  box27639_13_gram3_run0_eq

private def box27639_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_13_gram3_run0 0 0 1 11 (56189028544254) false).map Grid.toRows)
private def box27639_13_gram3_left : Option (Grid 12) := box27639_13_gram3_leftRows.map Grid.ofRows
private theorem box27639_13_gram3_left_eq : splitChild? row27639Orientation.signs box27639_13_gram3_run0 0 0 1 11 (56189028544254) false = box27639_13_gram3_left := by decide +kernel

private def box27639_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_13_gram3_run0 0 0 1 11 (56189028544254) true).map Grid.toRows)
private def box27639_13_gram3_right : Option (Grid 12) := box27639_13_gram3_rightRows.map Grid.ofRows
private theorem box27639_13_gram3_right_eq : splitChild? row27639Orientation.signs box27639_13_gram3_run0 0 0 1 11 (56189028544254) true = box27639_13_gram3_right := by decide +kernel

private def box27639_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_13_gram3_left.bind (run row27639Orientation.signs 3 0x918698b196b1))).map Grid.toRows)
private def box27639_13_gram4_run0 : Option (Grid 12) := box27639_13_gram4_run0Rows.map Grid.ofRows
private theorem box27639_13_gram4_run0_eq : (box27639_13_gram3_left.bind (run row27639Orientation.signs 3 0x918698b196b1)) = box27639_13_gram4_run0 := by decide +kernel

private theorem box27639_13_gram4_run : box27639_13_gram3_left.bind (run row27639Orientation.signs 3 0x918698b196b1) = box27639_13_gram4_run0 :=
  box27639_13_gram4_run0_eq

def box27639_13_gram4 : Tree 12 := .close 3 0x918698b196b1
private theorem box27639_13_gram4_checked : box27639_13_gram4.checkToFrom row27639Orientation.signs (fun _ => false) box27639_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box27639_13_gram4_run (by decide +kernel)

private def box27639_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_13_gram3_right.bind (run row27639Orientation.signs 32 0x63212130321063b9b396b386619496839863326163212130321063b9b386918661943261632121303210326121303210b398639898b6918661943261219096b8639898b692b6918663946194819343919281b26182619031219096b8619898b692b68196b286b1869186619481938261219096b8619898b692b681b6b28686b196819861b261))).map Grid.toRows)
private def box27639_13_gram5_run0 : Option (Grid 12) := box27639_13_gram5_run0Rows.map Grid.ofRows
private theorem box27639_13_gram5_run0_eq : (box27639_13_gram3_right.bind (run row27639Orientation.signs 32 0x63212130321063b9b396b386619496839863326163212130321063b9b386918661943261632121303210326121303210b398639898b6918661943261219096b8639898b692b6918663946194819343919281b26182619031219096b8619898b692b68196b286b1869186619481938261219096b8619898b692b681b6b28686b196819861b261)) = box27639_13_gram5_run0 := by decide +kernel

private def box27639_13_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_13_gram5_run0.bind (run row27639Orientation.signs 32 0x63212130321063b9b396b386619496839863326163212130321063b9b386918661943261632121303210326121303210b398639898b6918661943261219096b8639898b692b6))).map Grid.toRows)
private def box27639_13_gram5_run32 : Option (Grid 12) := box27639_13_gram5_run32Rows.map Grid.ofRows
private theorem box27639_13_gram5_run32_eq : (box27639_13_gram5_run0.bind (run row27639Orientation.signs 32 0x63212130321063b9b396b386619496839863326163212130321063b9b386918661943261632121303210326121303210b398639898b6918661943261219096b8639898b692b6)) = box27639_13_gram5_run32 := by decide +kernel

private def box27639_13_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_13_gram5_run32.bind (run row27639Orientation.signs 3 0x632121303210))).map Grid.toRows)
private def box27639_13_gram5_run64 : Option (Grid 12) := box27639_13_gram5_run64Rows.map Grid.ofRows
private theorem box27639_13_gram5_run64_eq : (box27639_13_gram5_run32.bind (run row27639Orientation.signs 3 0x632121303210)) = box27639_13_gram5_run64 := by decide +kernel

private theorem box27639_13_gram5_run : box27639_13_gram3_right.bind (run row27639Orientation.signs 67 0x63212130321063b9b396b386619496839863326163212130321063b9b386918661943261632121303210326121303210b398639898b6918661943261219096b8639898b692b6918663946194819343919281b26182619031219096b8619898b692b68196b286b1869186619481938261219096b8619898b692b681b6b28686b196819861b261) = box27639_13_gram5_run64 :=
  run_from_eq row27639Orientation.signs 32 35 0x63212130321063b9b396b386619496839863326163212130321063b9b386918661943261632121303210326121303210b398639898b6918661943261219096b8639898b692b6918663946194819343919281b26182619031219096b8619898b692b68196b286b1869186619481938261219096b8619898b692b681b6b28686b196819861b261 box27639_13_gram5_run0_eq (run_from_eq row27639Orientation.signs 32 3 0x63212130321063b9b396b386619496839863326163212130321063b9b386918661943261632121303210326121303210b398639898b6918661943261219096b8639898b692b6 box27639_13_gram5_run32_eq (box27639_13_gram5_run64_eq))

def box27639_13_gram5 : Tree 12 := .close 67 0x63212130321063b9b396b386619496839863326163212130321063b9b386918661943261632121303210326121303210b398639898b6918661943261219096b8639898b692b6918663946194819343919281b26182619031219096b8619898b692b68196b286b1869186619481938261219096b8619898b692b681b6b28686b196819861b261
private theorem box27639_13_gram5_checked : box27639_13_gram5.checkToFrom row27639Orientation.signs (fun _ => false) box27639_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box27639_13_gram5_run (by decide +kernel)

def box27639_13_gram3 : Tree 12 := .split 7 0x8193986121606194968198619031 1 11 (56189028544254) box27639_13_gram4 box27639_13_gram5
private theorem box27639_13_gram3_checked : box27639_13_gram3.checkToFrom row27639Orientation.signs (fun _ => false) box27639_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box27639_13_gram3_run box27639_13_gram3_left_eq box27639_13_gram3_right_eq box27639_13_gram4_checked box27639_13_gram5_checked

def box27639_13_gram1 : Tree 12 := .split 1 0x9681 1 9 (88646335927270) box27639_13_gram2 box27639_13_gram3
private theorem box27639_13_gram1_checked : box27639_13_gram1.checkToFrom row27639Orientation.signs (fun _ => false) box27639_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27639_13_gram1_run box27639_13_gram1_left_eq box27639_13_gram1_right_eq box27639_13_gram2_checked box27639_13_gram3_checked

private def box27639_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_13_gram0_right.bind (run row27639Orientation.signs 1 0xa195))).map Grid.toRows)
private def box27639_13_gram6_run0 : Option (Grid 12) := box27639_13_gram6_run0Rows.map Grid.ofRows
private theorem box27639_13_gram6_run0_eq : (box27639_13_gram0_right.bind (run row27639Orientation.signs 1 0xa195)) = box27639_13_gram6_run0 := by decide +kernel

private theorem box27639_13_gram6_run : box27639_13_gram0_right.bind (run row27639Orientation.signs 1 0xa195) = box27639_13_gram6_run0 :=
  box27639_13_gram6_run0_eq

private def box27639_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_13_gram6_run0 0 0 1 9 (164707495450670) false).map Grid.toRows)
private def box27639_13_gram6_left : Option (Grid 12) := box27639_13_gram6_leftRows.map Grid.ofRows
private theorem box27639_13_gram6_left_eq : splitChild? row27639Orientation.signs box27639_13_gram6_run0 0 0 1 9 (164707495450670) false = box27639_13_gram6_left := by decide +kernel

private def box27639_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_13_gram6_run0 0 0 1 9 (164707495450670) true).map Grid.toRows)
private def box27639_13_gram6_right : Option (Grid 12) := box27639_13_gram6_rightRows.map Grid.ofRows
private theorem box27639_13_gram6_right_eq : splitChild? row27639Orientation.signs box27639_13_gram6_run0 0 0 1 9 (164707495450670) true = box27639_13_gram6_right := by decide +kernel

private def box27639_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_13_gram6_left.bind (run row27639Orientation.signs 7 0x3210216061946094968198619031))).map Grid.toRows)
private def box27639_13_gram7_run0 : Option (Grid 12) := box27639_13_gram7_run0Rows.map Grid.ofRows
private theorem box27639_13_gram7_run0_eq : (box27639_13_gram6_left.bind (run row27639Orientation.signs 7 0x3210216061946094968198619031)) = box27639_13_gram7_run0 := by decide +kernel

private theorem box27639_13_gram7_run : box27639_13_gram6_left.bind (run row27639Orientation.signs 7 0x3210216061946094968198619031) = box27639_13_gram7_run0 :=
  box27639_13_gram7_run0_eq

private def box27639_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_13_gram7_run0 0 0 1 11 (55705861621126) false).map Grid.toRows)
private def box27639_13_gram7_left : Option (Grid 12) := box27639_13_gram7_leftRows.map Grid.ofRows
private theorem box27639_13_gram7_left_eq : splitChild? row27639Orientation.signs box27639_13_gram7_run0 0 0 1 11 (55705861621126) false = box27639_13_gram7_left := by decide +kernel

private def box27639_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_13_gram7_run0 0 0 1 11 (55705861621126) true).map Grid.toRows)
private def box27639_13_gram7_right : Option (Grid 12) := box27639_13_gram7_rightRows.map Grid.ofRows
private theorem box27639_13_gram7_right_eq : splitChild? row27639Orientation.signs box27639_13_gram7_run0 0 0 1 11 (55705861621126) true = box27639_13_gram7_right := by decide +kernel

private def box27639_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_13_gram7_left.bind (run row27639Orientation.signs 2 0xa0515061))).map Grid.toRows)
private def box27639_13_gram8_run0 : Option (Grid 12) := box27639_13_gram8_run0Rows.map Grid.ofRows
private theorem box27639_13_gram8_run0_eq : (box27639_13_gram7_left.bind (run row27639Orientation.signs 2 0xa0515061)) = box27639_13_gram8_run0 := by decide +kernel

private theorem box27639_13_gram8_run : box27639_13_gram7_left.bind (run row27639Orientation.signs 2 0xa0515061) = box27639_13_gram8_run0 :=
  box27639_13_gram8_run0_eq

private def box27639_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_13_gram8_run0 0 0 1 9 (145692205569820) false).map Grid.toRows)
private def box27639_13_gram8_left : Option (Grid 12) := box27639_13_gram8_leftRows.map Grid.ofRows
private theorem box27639_13_gram8_left_eq : splitChild? row27639Orientation.signs box27639_13_gram8_run0 0 0 1 9 (145692205569820) false = box27639_13_gram8_left := by decide +kernel

private def box27639_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_13_gram8_run0 0 0 1 9 (145692205569820) true).map Grid.toRows)
private def box27639_13_gram8_right : Option (Grid 12) := box27639_13_gram8_rightRows.map Grid.ofRows
private theorem box27639_13_gram8_right_eq : splitChild? row27639Orientation.signs box27639_13_gram8_run0 0 0 1 9 (145692205569820) true = box27639_13_gram8_right := by decide +kernel

private def box27639_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_13_gram8_left.bind (run row27639Orientation.signs 32 0xa0838063a392a092a382a872a2919261826190618061a3419631923163216021a190a940213061203210a287a092a062926182613261a841923160312190a2878193639163819861846192618261a651a841923121606120321092b660948193968198618461b261403160212160923061946094849381934391a0914091968198619031))).map Grid.toRows)
private def box27639_13_gram9_run0 : Option (Grid 12) := box27639_13_gram9_run0Rows.map Grid.ofRows
private theorem box27639_13_gram9_run0_eq : (box27639_13_gram8_left.bind (run row27639Orientation.signs 32 0xa0838063a392a092a382a872a2919261826190618061a3419631923163216021a190a940213061203210a287a092a062926182613261a841923160312190a2878193639163819861846192618261a651a841923121606120321092b660948193968198618461b261403160212160923061946094849381934391a0914091968198619031)) = box27639_13_gram9_run0 := by decide +kernel

private def box27639_13_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_13_gram9_run0.bind (run row27639Orientation.signs 32 0xa0838063a392a092a382a872a2919261826190618061a3419631923163216021a190a940213061203210a287a092a062926182613261a841923160312190a28781936391))).map Grid.toRows)
private def box27639_13_gram9_run32 : Option (Grid 12) := box27639_13_gram9_run32Rows.map Grid.ofRows
private theorem box27639_13_gram9_run32_eq : (box27639_13_gram9_run0.bind (run row27639Orientation.signs 32 0xa0838063a392a092a382a872a2919261826190618061a3419631923163216021a190a940213061203210a287a092a062926182613261a841923160312190a28781936391)) = box27639_13_gram9_run32 := by decide +kernel

private def box27639_13_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_13_gram9_run32.bind (run row27639Orientation.signs 2 0xa0838063))).map Grid.toRows)
private def box27639_13_gram9_run64 : Option (Grid 12) := box27639_13_gram9_run64Rows.map Grid.ofRows
private theorem box27639_13_gram9_run64_eq : (box27639_13_gram9_run32.bind (run row27639Orientation.signs 2 0xa0838063)) = box27639_13_gram9_run64 := by decide +kernel

private theorem box27639_13_gram9_run : box27639_13_gram8_left.bind (run row27639Orientation.signs 66 0xa0838063a392a092a382a872a2919261826190618061a3419631923163216021a190a940213061203210a287a092a062926182613261a841923160312190a2878193639163819861846192618261a651a841923121606120321092b660948193968198618461b261403160212160923061946094849381934391a0914091968198619031) = box27639_13_gram9_run64 :=
  run_from_eq row27639Orientation.signs 32 34 0xa0838063a392a092a382a872a2919261826190618061a3419631923163216021a190a940213061203210a287a092a062926182613261a841923160312190a2878193639163819861846192618261a651a841923121606120321092b660948193968198618461b261403160212160923061946094849381934391a0914091968198619031 box27639_13_gram9_run0_eq (run_from_eq row27639Orientation.signs 32 2 0xa0838063a392a092a382a872a2919261826190618061a3419631923163216021a190a940213061203210a287a092a062926182613261a841923160312190a28781936391 box27639_13_gram9_run32_eq (box27639_13_gram9_run64_eq))

def box27639_13_gram9 : Tree 12 := .close 66 0xa0838063a392a092a382a872a2919261826190618061a3419631923163216021a190a940213061203210a287a092a062926182613261a841923160312190a2878193639163819861846192618261a651a841923121606120321092b660948193968198618461b261403160212160923061946094849381934391a0914091968198619031
private theorem box27639_13_gram9_checked : box27639_13_gram9.checkToFrom row27639Orientation.signs (fun _ => false) box27639_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box27639_13_gram9_run (by decide +kernel)

private def box27639_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_13_gram8_right.bind (run row27639Orientation.signs 32 0xa621a290213061203210a28790b6b096a6b2ba92a192b261926182613261b06196319231603163216021a290a94021303210a287a09282613261219032a9a28792b6b2618261a84192312190321092b6639163818461b2619231216061203210609492838261a051a341403160212160a19563946194609484938193439150914091968198619031))).map Grid.toRows)
private def box27639_13_gram10_run0 : Option (Grid 12) := box27639_13_gram10_run0Rows.map Grid.ofRows
private theorem box27639_13_gram10_run0_eq : (box27639_13_gram8_right.bind (run row27639Orientation.signs 32 0xa621a290213061203210a28790b6b096a6b2ba92a192b261926182613261b06196319231603163216021a290a94021303210a287a09282613261219032a9a28792b6b2618261a84192312190321092b6639163818461b2619231216061203210609492838261a051a341403160212160a19563946194609484938193439150914091968198619031)) = box27639_13_gram10_run0 := by decide +kernel

private def box27639_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_13_gram10_run0.bind (run row27639Orientation.signs 32 0xa621a290213061203210a28790b6b096a6b2ba92a192b261926182613261b06196319231603163216021a290a94021303210a287a09282613261219032a9a28792b6b2618261a841))).map Grid.toRows)
private def box27639_13_gram10_run32 : Option (Grid 12) := box27639_13_gram10_run32Rows.map Grid.ofRows
private theorem box27639_13_gram10_run32_eq : (box27639_13_gram10_run0.bind (run row27639Orientation.signs 32 0xa621a290213061203210a28790b6b096a6b2ba92a192b261926182613261b06196319231603163216021a290a94021303210a287a09282613261219032a9a28792b6b2618261a841)) = box27639_13_gram10_run32 := by decide +kernel

private def box27639_13_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_13_gram10_run32.bind (run row27639Orientation.signs 4 0xa621a29021306120))).map Grid.toRows)
private def box27639_13_gram10_run64 : Option (Grid 12) := box27639_13_gram10_run64Rows.map Grid.ofRows
private theorem box27639_13_gram10_run64_eq : (box27639_13_gram10_run32.bind (run row27639Orientation.signs 4 0xa621a29021306120)) = box27639_13_gram10_run64 := by decide +kernel

private theorem box27639_13_gram10_run : box27639_13_gram8_right.bind (run row27639Orientation.signs 68 0xa621a290213061203210a28790b6b096a6b2ba92a192b261926182613261b06196319231603163216021a290a94021303210a287a09282613261219032a9a28792b6b2618261a84192312190321092b6639163818461b2619231216061203210609492838261a051a341403160212160a19563946194609484938193439150914091968198619031) = box27639_13_gram10_run64 :=
  run_from_eq row27639Orientation.signs 32 36 0xa621a290213061203210a28790b6b096a6b2ba92a192b261926182613261b06196319231603163216021a290a94021303210a287a09282613261219032a9a28792b6b2618261a84192312190321092b6639163818461b2619231216061203210609492838261a051a341403160212160a19563946194609484938193439150914091968198619031 box27639_13_gram10_run0_eq (run_from_eq row27639Orientation.signs 32 4 0xa621a290213061203210a28790b6b096a6b2ba92a192b261926182613261b06196319231603163216021a290a94021303210a287a09282613261219032a9a28792b6b2618261a841 box27639_13_gram10_run32_eq (box27639_13_gram10_run64_eq))

def box27639_13_gram10 : Tree 12 := .close 68 0xa621a290213061203210a28790b6b096a6b2ba92a192b261926182613261b06196319231603163216021a290a94021303210a287a09282613261219032a9a28792b6b2618261a84192312190321092b6639163818461b2619231216061203210609492838261a051a341403160212160a19563946194609484938193439150914091968198619031
private theorem box27639_13_gram10_checked : box27639_13_gram10.checkToFrom row27639Orientation.signs (fun _ => false) box27639_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box27639_13_gram10_run (by decide +kernel)

def box27639_13_gram8 : Tree 12 := .split 2 0xa0515061 1 9 (145692205569820) box27639_13_gram9 box27639_13_gram10
private theorem box27639_13_gram8_checked : box27639_13_gram8.checkToFrom row27639Orientation.signs (fun _ => false) box27639_13_gram7_left = true :=
  Tree.checkToFrom_split_eq box27639_13_gram8_run box27639_13_gram8_left_eq box27639_13_gram8_right_eq box27639_13_gram9_checked box27639_13_gram10_checked

private def box27639_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_13_gram7_right.bind (run row27639Orientation.signs 17 0x219092b6b261219096b898b692b6b2612160602196b898b6b186619498b196b186b1))).map Grid.toRows)
private def box27639_13_gram11_run0 : Option (Grid 12) := box27639_13_gram11_run0Rows.map Grid.ofRows
private theorem box27639_13_gram11_run0_eq : (box27639_13_gram7_right.bind (run row27639Orientation.signs 17 0x219092b6b261219096b898b692b6b2612160602196b898b6b186619498b196b186b1)) = box27639_13_gram11_run0 := by decide +kernel

private theorem box27639_13_gram11_run : box27639_13_gram7_right.bind (run row27639Orientation.signs 17 0x219092b6b261219096b898b692b6b2612160602196b898b6b186619498b196b186b1) = box27639_13_gram11_run0 :=
  box27639_13_gram11_run0_eq

private def box27639_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_13_gram11_run0 0 0 1 9 (145692205569820) false).map Grid.toRows)
private def box27639_13_gram11_left : Option (Grid 12) := box27639_13_gram11_leftRows.map Grid.ofRows
private theorem box27639_13_gram11_left_eq : splitChild? row27639Orientation.signs box27639_13_gram11_run0 0 0 1 9 (145692205569820) false = box27639_13_gram11_left := by decide +kernel

private def box27639_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_13_gram11_run0 0 0 1 9 (145692205569820) true).map Grid.toRows)
private def box27639_13_gram11_right : Option (Grid 12) := box27639_13_gram11_rightRows.map Grid.ofRows
private theorem box27639_13_gram11_right_eq : splitChild? row27639Orientation.signs box27639_13_gram11_run0 0 0 1 9 (145692205569820) true = box27639_13_gram11_right := by decide +kernel

private def box27639_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_13_gram11_left.bind (run row27639Orientation.signs 32 0x605265b15261506160316321602121306120321052a9a28792b6609465b152b1b26182613261a841923140312190321092b6b18663946194849381934391b2619231903121903210))).map Grid.toRows)
private def box27639_13_gram12_run0 : Option (Grid 12) := box27639_13_gram12_run0Rows.map Grid.ofRows
private theorem box27639_13_gram12_run0_eq : (box27639_13_gram11_left.bind (run row27639Orientation.signs 32 0x605265b15261506160316321602121306120321052a9a28792b6609465b152b1b26182613261a841923140312190321092b6b18663946194849381934391b2619231903121903210)) = box27639_13_gram12_run0 := by decide +kernel

private def box27639_13_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_13_gram12_run0.bind (run row27639Orientation.signs 4 0x605265b152615061))).map Grid.toRows)
private def box27639_13_gram12_run32 : Option (Grid 12) := box27639_13_gram12_run32Rows.map Grid.ofRows
private theorem box27639_13_gram12_run32_eq : (box27639_13_gram12_run0.bind (run row27639Orientation.signs 4 0x605265b152615061)) = box27639_13_gram12_run32 := by decide +kernel

private theorem box27639_13_gram12_run : box27639_13_gram11_left.bind (run row27639Orientation.signs 36 0x605265b15261506160316321602121306120321052a9a28792b6609465b152b1b26182613261a841923140312190321092b6b18663946194849381934391b2619231903121903210) = box27639_13_gram12_run32 :=
  run_from_eq row27639Orientation.signs 32 4 0x605265b15261506160316321602121306120321052a9a28792b6609465b152b1b26182613261a841923140312190321092b6b18663946194849381934391b2619231903121903210 box27639_13_gram12_run0_eq (box27639_13_gram12_run32_eq)

def box27639_13_gram12 : Tree 12 := .close 36 0x605265b15261506160316321602121306120321052a9a28792b6609465b152b1b26182613261a841923140312190321092b6b18663946194849381934391b2619231903121903210
private theorem box27639_13_gram12_checked : box27639_13_gram12.checkToFrom row27639Orientation.signs (fun _ => false) box27639_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box27639_13_gram12_run (by decide +kernel)

private def box27639_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_13_gram11_right.bind (run row27639Orientation.signs 1 0xb091))).map Grid.toRows)
private def box27639_13_gram13_run0 : Option (Grid 12) := box27639_13_gram13_run0Rows.map Grid.ofRows
private theorem box27639_13_gram13_run0_eq : (box27639_13_gram11_right.bind (run row27639Orientation.signs 1 0xb091)) = box27639_13_gram13_run0 := by decide +kernel

private theorem box27639_13_gram13_run : box27639_13_gram11_right.bind (run row27639Orientation.signs 1 0xb091) = box27639_13_gram13_run0 :=
  box27639_13_gram13_run0_eq

def box27639_13_gram13 : Tree 12 := .close 1 0xb091
private theorem box27639_13_gram13_checked : box27639_13_gram13.checkToFrom row27639Orientation.signs (fun _ => false) box27639_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box27639_13_gram13_run (by decide +kernel)

def box27639_13_gram11 : Tree 12 := .split 17 0x219092b6b261219096b898b692b6b2612160602196b898b6b186619498b196b186b1 1 9 (145692205569820) box27639_13_gram12 box27639_13_gram13
private theorem box27639_13_gram11_checked : box27639_13_gram11.checkToFrom row27639Orientation.signs (fun _ => false) box27639_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box27639_13_gram11_run box27639_13_gram11_left_eq box27639_13_gram11_right_eq box27639_13_gram12_checked box27639_13_gram13_checked

def box27639_13_gram7 : Tree 12 := .split 7 0x3210216061946094968198619031 1 11 (55705861621126) box27639_13_gram8 box27639_13_gram11
private theorem box27639_13_gram7_checked : box27639_13_gram7.checkToFrom row27639Orientation.signs (fun _ => false) box27639_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box27639_13_gram7_run box27639_13_gram7_left_eq box27639_13_gram7_right_eq box27639_13_gram8_checked box27639_13_gram11_checked

private def box27639_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_13_gram6_right.bind (run row27639Orientation.signs 1 0x96b1))).map Grid.toRows)
private def box27639_13_gram14_run0 : Option (Grid 12) := box27639_13_gram14_run0Rows.map Grid.ofRows
private theorem box27639_13_gram14_run0_eq : (box27639_13_gram6_right.bind (run row27639Orientation.signs 1 0x96b1)) = box27639_13_gram14_run0 := by decide +kernel

private theorem box27639_13_gram14_run : box27639_13_gram6_right.bind (run row27639Orientation.signs 1 0x96b1) = box27639_13_gram14_run0 :=
  box27639_13_gram14_run0_eq

private def box27639_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_13_gram14_run0 0 0 1 9 (182199160248294) false).map Grid.toRows)
private def box27639_13_gram14_left : Option (Grid 12) := box27639_13_gram14_leftRows.map Grid.ofRows
private theorem box27639_13_gram14_left_eq : splitChild? row27639Orientation.signs box27639_13_gram14_run0 0 0 1 9 (182199160248294) false = box27639_13_gram14_left := by decide +kernel

private def box27639_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_13_gram14_run0 0 0 1 9 (182199160248294) true).map Grid.toRows)
private def box27639_13_gram14_right : Option (Grid 12) := box27639_13_gram14_rightRows.map Grid.ofRows
private theorem box27639_13_gram14_right_eq : splitChild? row27639Orientation.signs box27639_13_gram14_run0 0 0 1 9 (182199160248294) true = box27639_13_gram14_right := by decide +kernel

private def box27639_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_13_gram14_left.bind (run row27639Orientation.signs 32 0x91323261923163212130321092b6b261213032103295529092b6b2615261923121606120b210321092b6b195609465b1953140314351534121605210b1956394619454914391b091509195319031))).map Grid.toRows)
private def box27639_13_gram15_run0 : Option (Grid 12) := box27639_13_gram15_run0Rows.map Grid.ofRows
private theorem box27639_13_gram15_run0_eq : (box27639_13_gram14_left.bind (run row27639Orientation.signs 32 0x91323261923163212130321092b6b261213032103295529092b6b2615261923121606120b210321092b6b195609465b1953140314351534121605210b1956394619454914391b091509195319031)) = box27639_13_gram15_run0 := by decide +kernel

private def box27639_13_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_13_gram15_run0.bind (run row27639Orientation.signs 7 0x91323261923163212130321092b6))).map Grid.toRows)
private def box27639_13_gram15_run32 : Option (Grid 12) := box27639_13_gram15_run32Rows.map Grid.ofRows
private theorem box27639_13_gram15_run32_eq : (box27639_13_gram15_run0.bind (run row27639Orientation.signs 7 0x91323261923163212130321092b6)) = box27639_13_gram15_run32 := by decide +kernel

private theorem box27639_13_gram15_run : box27639_13_gram14_left.bind (run row27639Orientation.signs 39 0x91323261923163212130321092b6b261213032103295529092b6b2615261923121606120b210321092b6b195609465b1953140314351534121605210b1956394619454914391b091509195319031) = box27639_13_gram15_run32 :=
  run_from_eq row27639Orientation.signs 32 7 0x91323261923163212130321092b6b261213032103295529092b6b2615261923121606120b210321092b6b195609465b1953140314351534121605210b1956394619454914391b091509195319031 box27639_13_gram15_run0_eq (box27639_13_gram15_run32_eq)

def box27639_13_gram15 : Tree 12 := .close 39 0x91323261923163212130321092b6b261213032103295529092b6b2615261923121606120b210321092b6b195609465b1953140314351534121605210b1956394619454914391b091509195319031
private theorem box27639_13_gram15_checked : box27639_13_gram15.checkToFrom row27639Orientation.signs (fun _ => false) box27639_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box27639_13_gram15_run (by decide +kernel)

private def box27639_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_13_gram14_right.bind (run row27639Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27639_13_gram16_run0 : Option (Grid 12) := box27639_13_gram16_run0Rows.map Grid.ofRows
private theorem box27639_13_gram16_run0_eq : (box27639_13_gram14_right.bind (run row27639Orientation.signs 1 0x9051)) = box27639_13_gram16_run0 := by decide +kernel

private theorem box27639_13_gram16_run : box27639_13_gram14_right.bind (run row27639Orientation.signs 1 0x9051) = box27639_13_gram16_run0 :=
  box27639_13_gram16_run0_eq

def box27639_13_gram16 : Tree 12 := .close 1 0x9051
private theorem box27639_13_gram16_checked : box27639_13_gram16.checkToFrom row27639Orientation.signs (fun _ => false) box27639_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box27639_13_gram16_run (by decide +kernel)

def box27639_13_gram14 : Tree 12 := .split 1 0x96b1 1 9 (182199160248294) box27639_13_gram15 box27639_13_gram16
private theorem box27639_13_gram14_checked : box27639_13_gram14.checkToFrom row27639Orientation.signs (fun _ => false) box27639_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box27639_13_gram14_run box27639_13_gram14_left_eq box27639_13_gram14_right_eq box27639_13_gram15_checked box27639_13_gram16_checked

def box27639_13_gram6 : Tree 12 := .split 1 0xa195 1 9 (164707495450670) box27639_13_gram7 box27639_13_gram14
private theorem box27639_13_gram6_checked : box27639_13_gram6.checkToFrom row27639Orientation.signs (fun _ => false) box27639_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27639_13_gram6_run box27639_13_gram6_left_eq box27639_13_gram6_right_eq box27639_13_gram7_checked box27639_13_gram14_checked

def box27639_13_gram0 : Tree 12 := .split 3 0xa39586b19140 1 9 (126676915688970) box27639_13_gram1 box27639_13_gram6
private theorem box27639_13_gram0_checked : box27639_13_gram0.checkToFrom row27639Orientation.signs (fun _ => false) box27639_13_start = true :=
  Tree.checkToFrom_split_eq box27639_13_gram0_run box27639_13_gram0_left_eq box27639_13_gram0_right_eq box27639_13_gram1_checked box27639_13_gram6_checked

def box27639_13 : CoherenceTree 12 := .box box27639_13_gram0

theorem box27639_13_checked : box27639_13.withAngles row27639Pattern row27639Orientation.signs row27639Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27639Pattern) (s := row27639Orientation.signs) (cuts := row27639Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27639_13_gram0)
    box27639_13_start_eq box27639_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
