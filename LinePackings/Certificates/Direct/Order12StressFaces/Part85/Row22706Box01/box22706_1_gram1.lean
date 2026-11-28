module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box01.Bounds

/-! # Gram checks for row 22706 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22706_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram0_left.bind (run row22706Orientation.signs 13 0x5021213032102153213032102153213032102153435121303210))).map Grid.toRows)
private def box22706_1_gram1_run0 : Option (Grid 12) := box22706_1_gram1_run0Rows.map Grid.ofRows
private theorem box22706_1_gram1_run0_eq : (box22706_1_gram0_left.bind (run row22706Orientation.signs 13 0x5021213032102153213032102153213032102153435121303210)) = box22706_1_gram1_run0 := by decide +kernel

private theorem box22706_1_gram1_run : box22706_1_gram0_left.bind (run row22706Orientation.signs 13 0x5021213032102153213032102153213032102153435121303210) = box22706_1_gram1_run0 :=
  box22706_1_gram1_run0_eq

private def box22706_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_1_gram1_run0 0 0 4 5 (65744366799136) false).map Grid.toRows)
private def box22706_1_gram1_left : Option (Grid 12) := box22706_1_gram1_leftRows.map Grid.ofRows
private theorem box22706_1_gram1_left_eq : splitChild? row22706Orientation.signs box22706_1_gram1_run0 0 0 4 5 (65744366799136) false = box22706_1_gram1_left := by decide +kernel

private def box22706_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_1_gram1_run0 0 0 4 5 (65744366799136) true).map Grid.toRows)
private def box22706_1_gram1_right : Option (Grid 12) := box22706_1_gram1_rightRows.map Grid.ofRows
private theorem box22706_1_gram1_right_eq : splitChild? row22706Orientation.signs box22706_1_gram1_run0 0 0 4 5 (65744366799136) true = box22706_1_gram1_right := by decide +kernel

private def box22706_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram1_left.bind (run row22706Orientation.signs 32 0x76547532543132a06490a3404395769473649754605495a390a3a25363a29562635254a1a051a34192a032a0a6906490a940a154605490a3a25354a1a051a3415064a15443516540))).map Grid.toRows)
private def box22706_1_gram2_run0 : Option (Grid 12) := box22706_1_gram2_run0Rows.map Grid.ofRows
private theorem box22706_1_gram2_run0_eq : (box22706_1_gram1_left.bind (run row22706Orientation.signs 32 0x76547532543132a06490a3404395769473649754605495a390a3a25363a29562635254a1a051a34192a032a0a6906490a940a154605490a3a25354a1a051a3415064a15443516540)) = box22706_1_gram2_run0 := by decide +kernel

private def box22706_1_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram2_run0.bind (run row22706Orientation.signs 4 0x76547532543132a0))).map Grid.toRows)
private def box22706_1_gram2_run32 : Option (Grid 12) := box22706_1_gram2_run32Rows.map Grid.ofRows
private theorem box22706_1_gram2_run32_eq : (box22706_1_gram2_run0.bind (run row22706Orientation.signs 4 0x76547532543132a0)) = box22706_1_gram2_run32 := by decide +kernel

private theorem box22706_1_gram2_run : box22706_1_gram1_left.bind (run row22706Orientation.signs 36 0x76547532543132a06490a3404395769473649754605495a390a3a25363a29562635254a1a051a34192a032a0a6906490a940a154605490a3a25354a1a051a3415064a15443516540) = box22706_1_gram2_run32 :=
  run_from_eq row22706Orientation.signs 32 4 0x76547532543132a06490a3404395769473649754605495a390a3a25363a29562635254a1a051a34192a032a0a6906490a940a154605490a3a25354a1a051a3415064a15443516540 box22706_1_gram2_run0_eq (box22706_1_gram2_run32_eq)

def box22706_1_gram2 : Tree 12 := .close 36 0x76547532543132a06490a3404395769473649754605495a390a3a25363a29562635254a1a051a34192a032a0a6906490a940a154605490a3a25354a1a051a3415064a15443516540
private theorem box22706_1_gram2_checked : box22706_1_gram2.checkToFrom row22706Orientation.signs (fun _ => false) box22706_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box22706_1_gram2_run (by decide +kernel)

private def box22706_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram1_right.bind (run row22706Orientation.signs 2 0xa251a154))).map Grid.toRows)
private def box22706_1_gram3_run0 : Option (Grid 12) := box22706_1_gram3_run0Rows.map Grid.ofRows
private theorem box22706_1_gram3_run0_eq : (box22706_1_gram1_right.bind (run row22706Orientation.signs 2 0xa251a154)) = box22706_1_gram3_run0 := by decide +kernel

private theorem box22706_1_gram3_run : box22706_1_gram1_right.bind (run row22706Orientation.signs 2 0xa251a154) = box22706_1_gram3_run0 :=
  box22706_1_gram3_run0_eq

private def box22706_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_1_gram3_run0 0 0 0 5 (161330786046403) false).map Grid.toRows)
private def box22706_1_gram3_left : Option (Grid 12) := box22706_1_gram3_leftRows.map Grid.ofRows
private theorem box22706_1_gram3_left_eq : splitChild? row22706Orientation.signs box22706_1_gram3_run0 0 0 0 5 (161330786046403) false = box22706_1_gram3_left := by decide +kernel

private def box22706_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_1_gram3_run0 0 0 0 5 (161330786046403) true).map Grid.toRows)
private def box22706_1_gram3_right : Option (Grid 12) := box22706_1_gram3_rightRows.map Grid.ofRows
private theorem box22706_1_gram3_right_eq : splitChild? row22706Orientation.signs box22706_1_gram3_run0 0 0 0 5 (161330786046403) true = box22706_1_gram3_right := by decide +kernel

private def box22706_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram3_left.bind (run row22706Orientation.signs 32 0x40b6b4a5b583b083b3a285714051a3415341853143215021649054604260645021506540213053203210b2a6a6747164a7547654a154a253615260527642a73275327351435142514051a3417621a3215021649054602150a640654021306120531032104375a25360524351a0514051a341502164905460215065402130532032106052435180515021215065405310))).map Grid.toRows)
private def box22706_1_gram4_run0 : Option (Grid 12) := box22706_1_gram4_run0Rows.map Grid.ofRows
private theorem box22706_1_gram4_run0_eq : (box22706_1_gram3_left.bind (run row22706Orientation.signs 32 0x40b6b4a5b583b083b3a285714051a3415341853143215021649054604260645021506540213053203210b2a6a6747164a7547654a154a253615260527642a73275327351435142514051a3417621a3215021649054602150a640654021306120531032104375a25360524351a0514051a341502164905460215065402130532032106052435180515021215065405310)) = box22706_1_gram4_run0 := by decide +kernel

private def box22706_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram4_run0.bind (run row22706Orientation.signs 32 0x40b6b4a5b583b083b3a285714051a3415341853143215021649054604260645021506540213053203210b2a6a6747164a7547654a154a253615260527642a73275327351435142514051a3417621a321))).map Grid.toRows)
private def box22706_1_gram4_run32 : Option (Grid 12) := box22706_1_gram4_run32Rows.map Grid.ofRows
private theorem box22706_1_gram4_run32_eq : (box22706_1_gram4_run0.bind (run row22706Orientation.signs 32 0x40b6b4a5b583b083b3a285714051a3415341853143215021649054604260645021506540213053203210b2a6a6747164a7547654a154a253615260527642a73275327351435142514051a3417621a321)) = box22706_1_gram4_run32 := by decide +kernel

private def box22706_1_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram4_run32.bind (run row22706Orientation.signs 8 0x40b6b4a5b583b083b3a285714051a341))).map Grid.toRows)
private def box22706_1_gram4_run64 : Option (Grid 12) := box22706_1_gram4_run64Rows.map Grid.ofRows
private theorem box22706_1_gram4_run64_eq : (box22706_1_gram4_run32.bind (run row22706Orientation.signs 8 0x40b6b4a5b583b083b3a285714051a341)) = box22706_1_gram4_run64 := by decide +kernel

private theorem box22706_1_gram4_run : box22706_1_gram3_left.bind (run row22706Orientation.signs 72 0x40b6b4a5b583b083b3a285714051a3415341853143215021649054604260645021506540213053203210b2a6a6747164a7547654a154a253615260527642a73275327351435142514051a3417621a3215021649054602150a640654021306120531032104375a25360524351a0514051a341502164905460215065402130532032106052435180515021215065405310) = box22706_1_gram4_run64 :=
  run_from_eq row22706Orientation.signs 32 40 0x40b6b4a5b583b083b3a285714051a3415341853143215021649054604260645021506540213053203210b2a6a6747164a7547654a154a253615260527642a73275327351435142514051a3417621a3215021649054602150a640654021306120531032104375a25360524351a0514051a341502164905460215065402130532032106052435180515021215065405310 box22706_1_gram4_run0_eq (run_from_eq row22706Orientation.signs 32 8 0x40b6b4a5b583b083b3a285714051a3415341853143215021649054604260645021506540213053203210b2a6a6747164a7547654a154a253615260527642a73275327351435142514051a3417621a321 box22706_1_gram4_run32_eq (box22706_1_gram4_run64_eq))

def box22706_1_gram4 : Tree 12 := .close 72 0x40b6b4a5b583b083b3a285714051a3415341853143215021649054604260645021506540213053203210b2a6a6747164a7547654a154a253615260527642a73275327351435142514051a3417621a3215021649054602150a640654021306120531032104375a25360524351a0514051a341502164905460215065402130532032106052435180515021215065405310
private theorem box22706_1_gram4_checked : box22706_1_gram4.checkToFrom row22706Orientation.signs (fun _ => false) box22706_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box22706_1_gram4_run (by decide +kernel)

private theorem box22706_1_gram5_run : box22706_1_gram3_right.bind (run row22706Orientation.signs 0 0x0) = box22706_1_gram3_right :=
  run_from_zero row22706Orientation.signs 0 box22706_1_gram3_right

private def box22706_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_1_gram3_right 0 0 4 5 (88874764824676) false).map Grid.toRows)
private def box22706_1_gram5_left : Option (Grid 12) := box22706_1_gram5_leftRows.map Grid.ofRows
private theorem box22706_1_gram5_left_eq : splitChild? row22706Orientation.signs box22706_1_gram3_right 0 0 4 5 (88874764824676) false = box22706_1_gram5_left := by decide +kernel

private def box22706_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_1_gram3_right 0 0 4 5 (88874764824676) true).map Grid.toRows)
private def box22706_1_gram5_right : Option (Grid 12) := box22706_1_gram5_rightRows.map Grid.ofRows
private theorem box22706_1_gram5_right_eq : splitChild? row22706Orientation.signs box22706_1_gram3_right 0 0 4 5 (88874764824676) true = box22706_1_gram5_right := by decide +kernel

private def box22706_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram5_left.bind (run row22706Orientation.signs 4 0xa751a341a1544351))).map Grid.toRows)
private def box22706_1_gram6_run0 : Option (Grid 12) := box22706_1_gram6_run0Rows.map Grid.ofRows
private theorem box22706_1_gram6_run0_eq : (box22706_1_gram5_left.bind (run row22706Orientation.signs 4 0xa751a341a1544351)) = box22706_1_gram6_run0 := by decide +kernel

private theorem box22706_1_gram6_run : box22706_1_gram5_left.bind (run row22706Orientation.signs 4 0xa751a341a1544351) = box22706_1_gram6_run0 :=
  box22706_1_gram6_run0_eq

private def box22706_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_1_gram6_run0 0 0 0 5 (182928770499391) false).map Grid.toRows)
private def box22706_1_gram6_left : Option (Grid 12) := box22706_1_gram6_leftRows.map Grid.ofRows
private theorem box22706_1_gram6_left_eq : splitChild? row22706Orientation.signs box22706_1_gram6_run0 0 0 0 5 (182928770499391) false = box22706_1_gram6_left := by decide +kernel

private def box22706_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_1_gram6_run0 0 0 0 5 (182928770499391) true).map Grid.toRows)
private def box22706_1_gram6_right : Option (Grid 12) := box22706_1_gram6_rightRows.map Grid.ofRows
private theorem box22706_1_gram6_right_eq : splitChild? row22706Orientation.signs box22706_1_gram6_run0 0 0 0 5 (182928770499391) true = box22706_1_gram6_right := by decide +kernel

private def box22706_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram6_left.bind (run row22706Orientation.signs 32 0xa6b8a8b6a832867182712130321086baa39561757164765461549562615276427532a3414231a82192a064904260a940a640654021303210a25360528271a35173514351a0514051215065405310))).map Grid.toRows)
private def box22706_1_gram7_run0 : Option (Grid 12) := box22706_1_gram7_run0Rows.map Grid.ofRows
private theorem box22706_1_gram7_run0_eq : (box22706_1_gram6_left.bind (run row22706Orientation.signs 32 0xa6b8a8b6a832867182712130321086baa39561757164765461549562615276427532a3414231a82192a064904260a940a640654021303210a25360528271a35173514351a0514051215065405310)) = box22706_1_gram7_run0 := by decide +kernel

private def box22706_1_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram7_run0.bind (run row22706Orientation.signs 7 0xa6b8a8b6a8328671827121303210))).map Grid.toRows)
private def box22706_1_gram7_run32 : Option (Grid 12) := box22706_1_gram7_run32Rows.map Grid.ofRows
private theorem box22706_1_gram7_run32_eq : (box22706_1_gram7_run0.bind (run row22706Orientation.signs 7 0xa6b8a8b6a8328671827121303210)) = box22706_1_gram7_run32 := by decide +kernel

private theorem box22706_1_gram7_run : box22706_1_gram6_left.bind (run row22706Orientation.signs 39 0xa6b8a8b6a832867182712130321086baa39561757164765461549562615276427532a3414231a82192a064904260a940a640654021303210a25360528271a35173514351a0514051215065405310) = box22706_1_gram7_run32 :=
  run_from_eq row22706Orientation.signs 32 7 0xa6b8a8b6a832867182712130321086baa39561757164765461549562615276427532a3414231a82192a064904260a940a640654021303210a25360528271a35173514351a0514051215065405310 box22706_1_gram7_run0_eq (box22706_1_gram7_run32_eq)

def box22706_1_gram7 : Tree 12 := .close 39 0xa6b8a8b6a832867182712130321086baa39561757164765461549562615276427532a3414231a82192a064904260a940a640654021303210a25360528271a35173514351a0514051215065405310
private theorem box22706_1_gram7_checked : box22706_1_gram7.checkToFrom row22706Orientation.signs (fun _ => false) box22706_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box22706_1_gram7_run (by decide +kernel)

private def box22706_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram6_right.bind (run row22706Orientation.signs 32 0xb296b9a2b296b9a26052b296b9a26540b296b9a264903210b296a2532153b9a23210b29692a3a2532153b9a292a03210b29692a3b9a2b296b9a2b296a2532153b9a23210b29692a3a2532153b9a2605292a065403210b2a6b1a592a3a2532153b5a2a940a6403210a25321536052a351a0514051215065405310))).map Grid.toRows)
private def box22706_1_gram8_run0 : Option (Grid 12) := box22706_1_gram8_run0Rows.map Grid.ofRows
private theorem box22706_1_gram8_run0_eq : (box22706_1_gram6_right.bind (run row22706Orientation.signs 32 0xb296b9a2b296b9a26052b296b9a26540b296b9a264903210b296a2532153b9a23210b29692a3a2532153b9a292a03210b29692a3b9a2b296b9a2b296a2532153b9a23210b29692a3a2532153b9a2605292a065403210b2a6b1a592a3a2532153b5a2a940a6403210a25321536052a351a0514051215065405310)) = box22706_1_gram8_run0 := by decide +kernel

private def box22706_1_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram8_run0.bind (run row22706Orientation.signs 29 0xb296b9a2b296b9a26052b296b9a26540b296b9a264903210b296a2532153b9a23210b29692a3a2532153b9a292a03210b29692a3b9a2b296b9a2))).map Grid.toRows)
private def box22706_1_gram8_run32 : Option (Grid 12) := box22706_1_gram8_run32Rows.map Grid.ofRows
private theorem box22706_1_gram8_run32_eq : (box22706_1_gram8_run0.bind (run row22706Orientation.signs 29 0xb296b9a2b296b9a26052b296b9a26540b296b9a264903210b296a2532153b9a23210b29692a3a2532153b9a292a03210b29692a3b9a2b296b9a2)) = box22706_1_gram8_run32 := by decide +kernel

private theorem box22706_1_gram8_run : box22706_1_gram6_right.bind (run row22706Orientation.signs 61 0xb296b9a2b296b9a26052b296b9a26540b296b9a264903210b296a2532153b9a23210b29692a3a2532153b9a292a03210b29692a3b9a2b296b9a2b296a2532153b9a23210b29692a3a2532153b9a2605292a065403210b2a6b1a592a3a2532153b5a2a940a6403210a25321536052a351a0514051215065405310) = box22706_1_gram8_run32 :=
  run_from_eq row22706Orientation.signs 32 29 0xb296b9a2b296b9a26052b296b9a26540b296b9a264903210b296a2532153b9a23210b29692a3a2532153b9a292a03210b29692a3b9a2b296b9a2b296a2532153b9a23210b29692a3a2532153b9a2605292a065403210b2a6b1a592a3a2532153b5a2a940a6403210a25321536052a351a0514051215065405310 box22706_1_gram8_run0_eq (box22706_1_gram8_run32_eq)

private def box22706_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_1_gram8_run32 0 0 4 5 (77309565811906) false).map Grid.toRows)
private def box22706_1_gram8_left : Option (Grid 12) := box22706_1_gram8_leftRows.map Grid.ofRows
private theorem box22706_1_gram8_left_eq : splitChild? row22706Orientation.signs box22706_1_gram8_run32 0 0 4 5 (77309565811906) false = box22706_1_gram8_left := by decide +kernel

private def box22706_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_1_gram8_run32 0 0 4 5 (77309565811906) true).map Grid.toRows)
private def box22706_1_gram8_right : Option (Grid 12) := box22706_1_gram8_rightRows.map Grid.ofRows
private theorem box22706_1_gram8_right_eq : splitChild? row22706Orientation.signs box22706_1_gram8_run32 0 0 4 5 (77309565811906) true = box22706_1_gram8_right := by decide +kernel

private def box22706_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram8_left.bind (run row22706Orientation.signs 32 0x21a8a8b6a674a7547654a253a83286b18671a34132a06490a64086ba43956475617575647654615490a3a253b1a2956260527642a8328271a051a34164904260a94071a4a754a1544253435140516540))).map Grid.toRows)
private def box22706_1_gram9_run0 : Option (Grid 12) := box22706_1_gram9_run0Rows.map Grid.ofRows
private theorem box22706_1_gram9_run0_eq : (box22706_1_gram8_left.bind (run row22706Orientation.signs 32 0x21a8a8b6a674a7547654a253a83286b18671a34132a06490a64086ba43956475617575647654615490a3a253b1a2956260527642a8328271a051a34164904260a94071a4a754a1544253435140516540)) = box22706_1_gram9_run0 := by decide +kernel

private def box22706_1_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram9_run0.bind (run row22706Orientation.signs 8 0x21a8a8b6a674a7547654a253a83286b1))).map Grid.toRows)
private def box22706_1_gram9_run32 : Option (Grid 12) := box22706_1_gram9_run32Rows.map Grid.ofRows
private theorem box22706_1_gram9_run32_eq : (box22706_1_gram9_run0.bind (run row22706Orientation.signs 8 0x21a8a8b6a674a7547654a253a83286b1)) = box22706_1_gram9_run32 := by decide +kernel

private theorem box22706_1_gram9_run : box22706_1_gram8_left.bind (run row22706Orientation.signs 40 0x21a8a8b6a674a7547654a253a83286b18671a34132a06490a64086ba43956475617575647654615490a3a253b1a2956260527642a8328271a051a34164904260a94071a4a754a1544253435140516540) = box22706_1_gram9_run32 :=
  run_from_eq row22706Orientation.signs 32 8 0x21a8a8b6a674a7547654a253a83286b18671a34132a06490a64086ba43956475617575647654615490a3a253b1a2956260527642a8328271a051a34164904260a94071a4a754a1544253435140516540 box22706_1_gram9_run0_eq (box22706_1_gram9_run32_eq)

def box22706_1_gram9 : Tree 12 := .close 40 0x21a8a8b6a674a7547654a253a83286b18671a34132a06490a64086ba43956475617575647654615490a3a253b1a2956260527642a8328271a051a34164904260a94071a4a754a1544253435140516540
private theorem box22706_1_gram9_checked : box22706_1_gram9.checkToFrom row22706Orientation.signs (fun _ => false) box22706_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box22706_1_gram9_run (by decide +kernel)

private def box22706_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram8_right.bind (run row22706Orientation.signs 32 0x521021b8b187b296b7a492a3b9a2b1a292a032a0b460a94082bab29692a3b083a253b9a2b3a26052a83280328271a051a34192a0a9406540b29671a4a754a154a054b9a243514051))).map Grid.toRows)
private def box22706_1_gram10_run0 : Option (Grid 12) := box22706_1_gram10_run0Rows.map Grid.ofRows
private theorem box22706_1_gram10_run0_eq : (box22706_1_gram8_right.bind (run row22706Orientation.signs 32 0x521021b8b187b296b7a492a3b9a2b1a292a032a0b460a94082bab29692a3b083a253b9a2b3a26052a83280328271a051a34192a0a9406540b29671a4a754a154a054b9a243514051)) = box22706_1_gram10_run0 := by decide +kernel

private def box22706_1_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram10_run0.bind (run row22706Orientation.signs 4 0x521021b8b187b296))).map Grid.toRows)
private def box22706_1_gram10_run32 : Option (Grid 12) := box22706_1_gram10_run32Rows.map Grid.ofRows
private theorem box22706_1_gram10_run32_eq : (box22706_1_gram10_run0.bind (run row22706Orientation.signs 4 0x521021b8b187b296)) = box22706_1_gram10_run32 := by decide +kernel

private theorem box22706_1_gram10_run : box22706_1_gram8_right.bind (run row22706Orientation.signs 36 0x521021b8b187b296b7a492a3b9a2b1a292a032a0b460a94082bab29692a3b083a253b9a2b3a26052a83280328271a051a34192a0a9406540b29671a4a754a154a054b9a243514051) = box22706_1_gram10_run32 :=
  run_from_eq row22706Orientation.signs 32 4 0x521021b8b187b296b7a492a3b9a2b1a292a032a0b460a94082bab29692a3b083a253b9a2b3a26052a83280328271a051a34192a0a9406540b29671a4a754a154a054b9a243514051 box22706_1_gram10_run0_eq (box22706_1_gram10_run32_eq)

def box22706_1_gram10 : Tree 12 := .close 36 0x521021b8b187b296b7a492a3b9a2b1a292a032a0b460a94082bab29692a3b083a253b9a2b3a26052a83280328271a051a34192a0a9406540b29671a4a754a154a054b9a243514051
private theorem box22706_1_gram10_checked : box22706_1_gram10.checkToFrom row22706Orientation.signs (fun _ => false) box22706_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box22706_1_gram10_run (by decide +kernel)

def box22706_1_gram8 : Tree 12 := .split 61 0xb296b9a2b296b9a26052b296b9a26540b296b9a264903210b296a2532153b9a23210b29692a3a2532153b9a292a03210b29692a3b9a2b296b9a2b296a2532153b9a23210b29692a3a2532153b9a2605292a065403210b2a6b1a592a3a2532153b5a2a940a6403210a25321536052a351a0514051215065405310 4 5 (77309565811906) box22706_1_gram9 box22706_1_gram10
private theorem box22706_1_gram8_checked : box22706_1_gram8.checkToFrom row22706Orientation.signs (fun _ => false) box22706_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box22706_1_gram8_run box22706_1_gram8_left_eq box22706_1_gram8_right_eq box22706_1_gram9_checked box22706_1_gram10_checked

def box22706_1_gram6 : Tree 12 := .split 4 0xa751a341a1544351 0 5 (182928770499391) box22706_1_gram7 box22706_1_gram8
private theorem box22706_1_gram6_checked : box22706_1_gram6.checkToFrom row22706Orientation.signs (fun _ => false) box22706_1_gram5_left = true :=
  Tree.checkToFrom_split_eq box22706_1_gram6_run box22706_1_gram6_left_eq box22706_1_gram6_right_eq box22706_1_gram7_checked box22706_1_gram8_checked

private def box22706_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram5_right.bind (run row22706Orientation.signs 11 0xa2538571a64071a4a754a751a051a3416490a1544051))).map Grid.toRows)
private def box22706_1_gram11_run0 : Option (Grid 12) := box22706_1_gram11_run0Rows.map Grid.ofRows
private theorem box22706_1_gram11_run0_eq : (box22706_1_gram5_right.bind (run row22706Orientation.signs 11 0xa2538571a64071a4a754a751a051a3416490a1544051)) = box22706_1_gram11_run0 := by decide +kernel

private theorem box22706_1_gram11_run : box22706_1_gram5_right.bind (run row22706Orientation.signs 11 0xa2538571a64071a4a754a751a051a3416490a1544051) = box22706_1_gram11_run0 :=
  box22706_1_gram11_run0_eq

private def box22706_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_1_gram11_run0 0 0 0 5 (182928770499391) false).map Grid.toRows)
private def box22706_1_gram11_left : Option (Grid 12) := box22706_1_gram11_leftRows.map Grid.ofRows
private theorem box22706_1_gram11_left_eq : splitChild? row22706Orientation.signs box22706_1_gram11_run0 0 0 0 5 (182928770499391) false = box22706_1_gram11_left := by decide +kernel

private def box22706_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_1_gram11_run0 0 0 0 5 (182928770499391) true).map Grid.toRows)
private def box22706_1_gram11_right : Option (Grid 12) := box22706_1_gram11_rightRows.map Grid.ofRows
private theorem box22706_1_gram11_right_eq : splitChild? row22706Orientation.signs box22706_1_gram11_run0 0 0 0 5 (182928770499391) true = box22706_1_gram11_right := by decide +kernel

private def box22706_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram11_left.bind (run row22706Orientation.signs 32 0x40b6b485847585b4b5a4b083b3a2b5327532b4a0b460b2a6b083a253b3a2b562b062a341a3216490a6406540843021303210b2a6a2536052a35173514351a051805140518531a3213250215065405310))).map Grid.toRows)
private def box22706_1_gram12_run0 : Option (Grid 12) := box22706_1_gram12_run0Rows.map Grid.ofRows
private theorem box22706_1_gram12_run0_eq : (box22706_1_gram11_left.bind (run row22706Orientation.signs 32 0x40b6b485847585b4b5a4b083b3a2b5327532b4a0b460b2a6b083a253b3a2b562b062a341a3216490a6406540843021303210b2a6a2536052a35173514351a051805140518531a3213250215065405310)) = box22706_1_gram12_run0 := by decide +kernel

private def box22706_1_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram12_run0.bind (run row22706Orientation.signs 8 0x40b6b485847585b4b5a4b083b3a2b532))).map Grid.toRows)
private def box22706_1_gram12_run32 : Option (Grid 12) := box22706_1_gram12_run32Rows.map Grid.ofRows
private theorem box22706_1_gram12_run32_eq : (box22706_1_gram12_run0.bind (run row22706Orientation.signs 8 0x40b6b485847585b4b5a4b083b3a2b532)) = box22706_1_gram12_run32 := by decide +kernel

private theorem box22706_1_gram12_run : box22706_1_gram11_left.bind (run row22706Orientation.signs 40 0x40b6b485847585b4b5a4b083b3a2b5327532b4a0b460b2a6b083a253b3a2b562b062a341a3216490a6406540843021303210b2a6a2536052a35173514351a051805140518531a3213250215065405310) = box22706_1_gram12_run32 :=
  run_from_eq row22706Orientation.signs 32 8 0x40b6b485847585b4b5a4b083b3a2b5327532b4a0b460b2a6b083a253b3a2b562b062a341a3216490a6406540843021303210b2a6a2536052a35173514351a051805140518531a3213250215065405310 box22706_1_gram12_run0_eq (box22706_1_gram12_run32_eq)

def box22706_1_gram12 : Tree 12 := .close 40 0x40b6b485847585b4b5a4b083b3a2b5327532b4a0b460b2a6b083a253b3a2b562b062a341a3216490a6406540843021303210b2a6a2536052a35173514351a051805140518531a3213250215065405310
private theorem box22706_1_gram12_checked : box22706_1_gram12.checkToFrom row22706Orientation.signs (fun _ => false) box22706_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box22706_1_gram12_run (by decide +kernel)

private def box22706_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram11_right.bind (run row22706Orientation.signs 13 0x3210b2a6a253215332102153a6403210a351a051405121505310))).map Grid.toRows)
private def box22706_1_gram13_run0 : Option (Grid 12) := box22706_1_gram13_run0Rows.map Grid.ofRows
private theorem box22706_1_gram13_run0_eq : (box22706_1_gram11_right.bind (run row22706Orientation.signs 13 0x3210b2a6a253215332102153a6403210a351a051405121505310)) = box22706_1_gram13_run0 := by decide +kernel

private theorem box22706_1_gram13_run : box22706_1_gram11_right.bind (run row22706Orientation.signs 13 0x3210b2a6a253215332102153a6403210a351a051405121505310) = box22706_1_gram13_run0 :=
  box22706_1_gram13_run0_eq

private def box22706_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_1_gram13_run0 0 0 4 5 (100439963837446) false).map Grid.toRows)
private def box22706_1_gram13_left : Option (Grid 12) := box22706_1_gram13_leftRows.map Grid.ofRows
private theorem box22706_1_gram13_left_eq : splitChild? row22706Orientation.signs box22706_1_gram13_run0 0 0 4 5 (100439963837446) false = box22706_1_gram13_left := by decide +kernel

private def box22706_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_1_gram13_run0 0 0 4 5 (100439963837446) true).map Grid.toRows)
private def box22706_1_gram13_right : Option (Grid 12) := box22706_1_gram13_rightRows.map Grid.ofRows
private theorem box22706_1_gram13_right_eq : splitChild? row22706Orientation.signs box22706_1_gram13_run0 0 0 4 5 (100439963837446) true = box22706_1_gram13_right := by decide +kernel

private def box22706_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram13_left.bind (run row22706Orientation.signs 27 0xb7a4b781b460b083b3a2b1a2806186bab2a661a56154b183a253b3a2a8328271a341a640654061a571a4a754a154a054435140516540))).map Grid.toRows)
private def box22706_1_gram14_run0 : Option (Grid 12) := box22706_1_gram14_run0Rows.map Grid.ofRows
private theorem box22706_1_gram14_run0_eq : (box22706_1_gram13_left.bind (run row22706Orientation.signs 27 0xb7a4b781b460b083b3a2b1a2806186bab2a661a56154b183a253b3a2a8328271a341a640654061a571a4a754a154a054435140516540)) = box22706_1_gram14_run0 := by decide +kernel

private theorem box22706_1_gram14_run : box22706_1_gram13_left.bind (run row22706Orientation.signs 27 0xb7a4b781b460b083b3a2b1a2806186bab2a661a56154b183a253b3a2a8328271a341a640654061a571a4a754a154a054435140516540) = box22706_1_gram14_run0 :=
  box22706_1_gram14_run0_eq

def box22706_1_gram14 : Tree 12 := .close 27 0xb7a4b781b460b083b3a2b1a2806186bab2a661a56154b183a253b3a2a8328271a341a640654061a571a4a754a154a054435140516540
private theorem box22706_1_gram14_checked : box22706_1_gram14.checkToFrom row22706Orientation.signs (fun _ => false) box22706_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box22706_1_gram14_run (by decide +kernel)

private def box22706_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_1_gram13_right.bind (run row22706Orientation.signs 30 0xa0b660b4b083b3a280a2a352a052b4a0b460b4a9a2b6b2a6b283b083a253b043b3a280728271a351a051a940a64071a470a4a754a154a05443514051))).map Grid.toRows)
private def box22706_1_gram15_run0 : Option (Grid 12) := box22706_1_gram15_run0Rows.map Grid.ofRows
private theorem box22706_1_gram15_run0_eq : (box22706_1_gram13_right.bind (run row22706Orientation.signs 30 0xa0b660b4b083b3a280a2a352a052b4a0b460b4a9a2b6b2a6b283b083a253b043b3a280728271a351a051a940a64071a470a4a754a154a05443514051)) = box22706_1_gram15_run0 := by decide +kernel

private theorem box22706_1_gram15_run : box22706_1_gram13_right.bind (run row22706Orientation.signs 30 0xa0b660b4b083b3a280a2a352a052b4a0b460b4a9a2b6b2a6b283b083a253b043b3a280728271a351a051a940a64071a470a4a754a154a05443514051) = box22706_1_gram15_run0 :=
  box22706_1_gram15_run0_eq

def box22706_1_gram15 : Tree 12 := .close 30 0xa0b660b4b083b3a280a2a352a052b4a0b460b4a9a2b6b2a6b283b083a253b043b3a280728271a351a051a940a64071a470a4a754a154a05443514051
private theorem box22706_1_gram15_checked : box22706_1_gram15.checkToFrom row22706Orientation.signs (fun _ => false) box22706_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box22706_1_gram15_run (by decide +kernel)

def box22706_1_gram13 : Tree 12 := .split 13 0x3210b2a6a253215332102153a6403210a351a051405121505310 4 5 (100439963837446) box22706_1_gram14 box22706_1_gram15
private theorem box22706_1_gram13_checked : box22706_1_gram13.checkToFrom row22706Orientation.signs (fun _ => false) box22706_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box22706_1_gram13_run box22706_1_gram13_left_eq box22706_1_gram13_right_eq box22706_1_gram14_checked box22706_1_gram15_checked

def box22706_1_gram11 : Tree 12 := .split 11 0xa2538571a64071a4a754a751a051a3416490a1544051 0 5 (182928770499391) box22706_1_gram12 box22706_1_gram13
private theorem box22706_1_gram11_checked : box22706_1_gram11.checkToFrom row22706Orientation.signs (fun _ => false) box22706_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box22706_1_gram11_run box22706_1_gram11_left_eq box22706_1_gram11_right_eq box22706_1_gram12_checked box22706_1_gram13_checked

def box22706_1_gram5 : Tree 12 := .split 0 0x0 4 5 (88874764824676) box22706_1_gram6 box22706_1_gram11
private theorem box22706_1_gram5_checked : box22706_1_gram5.checkToFrom row22706Orientation.signs (fun _ => false) box22706_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box22706_1_gram5_run box22706_1_gram5_left_eq box22706_1_gram5_right_eq box22706_1_gram6_checked box22706_1_gram11_checked

def box22706_1_gram3 : Tree 12 := .split 2 0xa251a154 0 5 (161330786046403) box22706_1_gram4 box22706_1_gram5
private theorem box22706_1_gram3_checked : box22706_1_gram3.checkToFrom row22706Orientation.signs (fun _ => false) box22706_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box22706_1_gram3_run box22706_1_gram3_left_eq box22706_1_gram3_right_eq box22706_1_gram4_checked box22706_1_gram5_checked

def box22706_1_gram1 : Tree 12 := .split 13 0x5021213032102153213032102153213032102153435121303210 4 5 (65744366799136) box22706_1_gram2 box22706_1_gram3
theorem box22706_1_gram1_checked : box22706_1_gram1.checkToFrom row22706Orientation.signs (fun _ => false) box22706_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box22706_1_gram1_run box22706_1_gram1_left_eq box22706_1_gram1_right_eq box22706_1_gram2_checked box22706_1_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
