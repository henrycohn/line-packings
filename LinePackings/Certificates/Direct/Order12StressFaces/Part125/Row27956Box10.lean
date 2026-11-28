module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27956Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27956Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27956 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27956_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27956Pattern row27956Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box27956_10_start : Option (Grid 12) := box27956_10_startRows.map Grid.ofRows
private theorem box27956_10_start_eq : (some (angleStart row27956Pattern row27956Cuts (209329421742506, 209698857649439))) = box27956_10_start := by decide +kernel

private def box27956_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_10_start.bind (run row27956Orientation.signs 6 0x735443503210502121508541))).map Grid.toRows)
private def box27956_10_gram0_run0 : Option (Grid 12) := box27956_10_gram0_run0Rows.map Grid.ofRows
private theorem box27956_10_gram0_run0_eq : (box27956_10_start.bind (run row27956Orientation.signs 6 0x735443503210502121508541)) = box27956_10_gram0_run0 := by decide +kernel

private theorem box27956_10_gram0_run : box27956_10_start.bind (run row27956Orientation.signs 6 0x735443503210502121508541) = box27956_10_gram0_run0 :=
  box27956_10_gram0_run0_eq

private def box27956_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_10_gram0_run0 0 0 3 7 (101589842281189) false).map Grid.toRows)
private def box27956_10_gram0_left : Option (Grid 12) := box27956_10_gram0_leftRows.map Grid.ofRows
private theorem box27956_10_gram0_left_eq : splitChild? row27956Orientation.signs box27956_10_gram0_run0 0 0 3 7 (101589842281189) false = box27956_10_gram0_left := by decide +kernel

private def box27956_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_10_gram0_run0 0 0 3 7 (101589842281189) true).map Grid.toRows)
private def box27956_10_gram0_right : Option (Grid 12) := box27956_10_gram0_rightRows.map Grid.ofRows
private theorem box27956_10_gram0_right_eq : splitChild? row27956Orientation.signs box27956_10_gram0_run0 0 0 3 7 (101589842281189) true = box27956_10_gram0_right := by decide +kernel

private theorem box27956_10_gram1_run : box27956_10_gram0_left.bind (run row27956Orientation.signs 0 0x0) = box27956_10_gram0_left :=
  run_from_zero row27956Orientation.signs 0 box27956_10_gram0_left

private def box27956_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_10_gram0_left 0 0 3 7 (65733107117395) false).map Grid.toRows)
private def box27956_10_gram1_left : Option (Grid 12) := box27956_10_gram1_leftRows.map Grid.ofRows
private theorem box27956_10_gram1_left_eq : splitChild? row27956Orientation.signs box27956_10_gram0_left 0 0 3 7 (65733107117395) false = box27956_10_gram1_left := by decide +kernel

private def box27956_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_10_gram0_left 0 0 3 7 (65733107117395) true).map Grid.toRows)
private def box27956_10_gram1_right : Option (Grid 12) := box27956_10_gram1_rightRows.map Grid.ofRows
private theorem box27956_10_gram1_right_eq : splitChild? row27956Orientation.signs box27956_10_gram0_left 0 0 3 7 (65733107117395) true = box27956_10_gram1_right := by decide +kernel

private def box27956_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_10_gram1_left.bind (run row27956Orientation.signs 5 0xa3955341437143757031))).map Grid.toRows)
private def box27956_10_gram2_run0 : Option (Grid 12) := box27956_10_gram2_run0Rows.map Grid.ofRows
private theorem box27956_10_gram2_run0_eq : (box27956_10_gram1_left.bind (run row27956Orientation.signs 5 0xa3955341437143757031)) = box27956_10_gram2_run0 := by decide +kernel

private theorem box27956_10_gram2_run : box27956_10_gram1_left.bind (run row27956Orientation.signs 5 0xa3955341437143757031) = box27956_10_gram2_run0 :=
  box27956_10_gram2_run0_eq

private def box27956_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_10_gram2_run0 0 0 3 7 (47804739535498) false).map Grid.toRows)
private def box27956_10_gram2_left : Option (Grid 12) := box27956_10_gram2_leftRows.map Grid.ofRows
private theorem box27956_10_gram2_left_eq : splitChild? row27956Orientation.signs box27956_10_gram2_run0 0 0 3 7 (47804739535498) false = box27956_10_gram2_left := by decide +kernel

private def box27956_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_10_gram2_run0 0 0 3 7 (47804739535498) true).map Grid.toRows)
private def box27956_10_gram2_right : Option (Grid 12) := box27956_10_gram2_rightRows.map Grid.ofRows
private theorem box27956_10_gram2_right_eq : splitChild? row27956Orientation.signs box27956_10_gram2_run0 0 0 3 7 (47804739535498) true = box27956_10_gram2_right := by decide +kernel

private def box27956_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_10_gram2_left.bind (run row27956Orientation.signs 29 0x40b9b475b783b753b392b35294a0b2503250b084527392539053b052a052534150414031327092a552738073a2539253a0535371437170313270))).map Grid.toRows)
private def box27956_10_gram3_run0 : Option (Grid 12) := box27956_10_gram3_run0Rows.map Grid.ofRows
private theorem box27956_10_gram3_run0_eq : (box27956_10_gram2_left.bind (run row27956Orientation.signs 29 0x40b9b475b783b753b392b35294a0b2503250b084527392539053b052a052534150414031327092a552738073a2539253a0535371437170313270)) = box27956_10_gram3_run0 := by decide +kernel

private theorem box27956_10_gram3_run : box27956_10_gram2_left.bind (run row27956Orientation.signs 29 0x40b9b475b783b753b392b35294a0b2503250b084527392539053b052a052534150414031327092a552738073a2539253a0535371437170313270) = box27956_10_gram3_run0 :=
  box27956_10_gram3_run0_eq

def box27956_10_gram3 : Tree 12 := .close 29 0x40b9b475b783b753b392b35294a0b2503250b084527392539053b052a052534150414031327092a552738073a2539253a0535371437170313270
private theorem box27956_10_gram3_checked : box27956_10_gram3.checkToFrom row27956Orientation.signs (fun _ => false) box27956_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box27956_10_gram3_run (by decide +kernel)

private def box27956_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_10_gram2_right.bind (run row27956Orientation.signs 32 0xa754a593a352a5323271a721213032a5a395a574a1745273a753a253a352a74032a5a395a5745273a753a072a74032a5a395a5745273a753a253a043a352a052534140313270a3955273a253a053a35253714371507170313270))).map Grid.toRows)
private def box27956_10_gram4_run0 : Option (Grid 12) := box27956_10_gram4_run0Rows.map Grid.ofRows
private theorem box27956_10_gram4_run0_eq : (box27956_10_gram2_right.bind (run row27956Orientation.signs 32 0xa754a593a352a5323271a721213032a5a395a574a1745273a753a253a352a74032a5a395a5745273a753a072a74032a5a395a5745273a753a253a043a352a052534140313270a3955273a253a053a35253714371507170313270)) = box27956_10_gram4_run0 := by decide +kernel

private def box27956_10_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_10_gram4_run0.bind (run row27956Orientation.signs 13 0xa754a593a352a5323271a721213032a5a395a574a1745273a753))).map Grid.toRows)
private def box27956_10_gram4_run32 : Option (Grid 12) := box27956_10_gram4_run32Rows.map Grid.ofRows
private theorem box27956_10_gram4_run32_eq : (box27956_10_gram4_run0.bind (run row27956Orientation.signs 13 0xa754a593a352a5323271a721213032a5a395a574a1745273a753)) = box27956_10_gram4_run32 := by decide +kernel

private theorem box27956_10_gram4_run : box27956_10_gram2_right.bind (run row27956Orientation.signs 45 0xa754a593a352a5323271a721213032a5a395a574a1745273a753a253a352a74032a5a395a5745273a753a072a74032a5a395a5745273a753a253a043a352a052534140313270a3955273a253a053a35253714371507170313270) = box27956_10_gram4_run32 :=
  run_from_eq row27956Orientation.signs 32 13 0xa754a593a352a5323271a721213032a5a395a574a1745273a753a253a352a74032a5a395a5745273a753a072a74032a5a395a5745273a753a253a043a352a052534140313270a3955273a253a053a35253714371507170313270 box27956_10_gram4_run0_eq (box27956_10_gram4_run32_eq)

def box27956_10_gram4 : Tree 12 := .close 45 0xa754a593a352a5323271a721213032a5a395a574a1745273a753a253a352a74032a5a395a5745273a753a072a74032a5a395a5745273a753a253a043a352a052534140313270a3955273a253a053a35253714371507170313270
private theorem box27956_10_gram4_checked : box27956_10_gram4.checkToFrom row27956Orientation.signs (fun _ => false) box27956_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box27956_10_gram4_run (by decide +kernel)

def box27956_10_gram2 : Tree 12 := .split 5 0xa3955341437143757031 3 7 (47804739535498) box27956_10_gram3 box27956_10_gram4
private theorem box27956_10_gram2_checked : box27956_10_gram2.checkToFrom row27956Orientation.signs (fun _ => false) box27956_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box27956_10_gram2_run box27956_10_gram2_left_eq box27956_10_gram2_right_eq box27956_10_gram3_checked box27956_10_gram4_checked

private def box27956_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_10_gram1_right.bind (run row27956Orientation.signs 3 0x827185718173))).map Grid.toRows)
private def box27956_10_gram5_run0 : Option (Grid 12) := box27956_10_gram5_run0Rows.map Grid.ofRows
private theorem box27956_10_gram5_run0_eq : (box27956_10_gram1_right.bind (run row27956Orientation.signs 3 0x827185718173)) = box27956_10_gram5_run0 := by decide +kernel

private theorem box27956_10_gram5_run : box27956_10_gram1_right.bind (run row27956Orientation.signs 3 0x827185718173) = box27956_10_gram5_run0 :=
  box27956_10_gram5_run0_eq

private def box27956_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_10_gram5_run0 0 0 3 7 (83661474699292) false).map Grid.toRows)
private def box27956_10_gram5_left : Option (Grid 12) := box27956_10_gram5_leftRows.map Grid.ofRows
private theorem box27956_10_gram5_left_eq : splitChild? row27956Orientation.signs box27956_10_gram5_run0 0 0 3 7 (83661474699292) false = box27956_10_gram5_left := by decide +kernel

private def box27956_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_10_gram5_run0 0 0 3 7 (83661474699292) true).map Grid.toRows)
private def box27956_10_gram5_right : Option (Grid 12) := box27956_10_gram5_rightRows.map Grid.ofRows
private theorem box27956_10_gram5_right_eq : splitChild? row27956Orientation.signs box27956_10_gram5_run0 0 0 3 7 (83661474699292) true = box27956_10_gram5_right := by decide +kernel

private def box27956_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_10_gram5_left.bind (run row27956Orientation.signs 32 0x94b892a532a5a395a574a753a2539143a072a352527194a0a740213032a5a395a57490839873a753a253a072a3525271a7402130972032a5a395a57490839873a753a253a053a072a352a740972092a532a5a395a574a753a072a3529840a740a395a574a753a253a072a352a740a395a574a753a072a352a740a395a574a753a253a062a352a740a3956084a574a753a253a062a35294a0a74064a832a5a3956084a574a753a253a543a072a352a840a74064a8a395a893a753a2539253a543a043a852a352a05264b8528792a5a395a853a253a05390538571847153414031827032705287a3959783857381738073985350435371437150717031))).map Grid.toRows)
private def box27956_10_gram6_run0 : Option (Grid 12) := box27956_10_gram6_run0Rows.map Grid.ofRows
private theorem box27956_10_gram6_run0_eq : (box27956_10_gram5_left.bind (run row27956Orientation.signs 32 0x94b892a532a5a395a574a753a2539143a072a352527194a0a740213032a5a395a57490839873a753a253a072a3525271a7402130972032a5a395a57490839873a753a253a053a072a352a740972092a532a5a395a574a753a072a3529840a740a395a574a753a253a072a352a740a395a574a753a072a352a740a395a574a753a253a062a352a740a3956084a574a753a253a062a35294a0a74064a832a5a3956084a574a753a253a543a072a352a840a74064a8a395a893a753a2539253a543a043a852a352a05264b8528792a5a395a853a253a05390538571847153414031827032705287a3959783857381738073985350435371437150717031)) = box27956_10_gram6_run0 := by decide +kernel

private def box27956_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_10_gram6_run0.bind (run row27956Orientation.signs 32 0x94b892a532a5a395a574a753a2539143a072a352527194a0a740213032a5a395a57490839873a753a253a072a3525271a7402130972032a5a395a57490839873a753a253a053a072a352a740972092a532a5a395a574a753a072a3529840a740a395a574a753a253a072a352a740a395a574a753a072a352a740a395a574a753a253a062a352a740a3956084a574a753a253a062a35294a0a74064a832a5a3956084a574a753a253a543a072a352a840a74064a8a395a893a753a253))).map Grid.toRows)
private def box27956_10_gram6_run32 : Option (Grid 12) := box27956_10_gram6_run32Rows.map Grid.ofRows
private theorem box27956_10_gram6_run32_eq : (box27956_10_gram6_run0.bind (run row27956Orientation.signs 32 0x94b892a532a5a395a574a753a2539143a072a352527194a0a740213032a5a395a57490839873a753a253a072a3525271a7402130972032a5a395a57490839873a753a253a053a072a352a740972092a532a5a395a574a753a072a3529840a740a395a574a753a253a072a352a740a395a574a753a072a352a740a395a574a753a253a062a352a740a3956084a574a753a253a062a35294a0a74064a832a5a3956084a574a753a253a543a072a352a840a74064a8a395a893a753a253)) = box27956_10_gram6_run32 := by decide +kernel

private def box27956_10_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_10_gram6_run32.bind (run row27956Orientation.signs 32 0x94b892a532a5a395a574a753a2539143a072a352527194a0a740213032a5a395a57490839873a753a253a072a3525271a7402130972032a5a395a57490839873a753a253a053a072a352a740972092a532a5a395a574a753a072a3529840a740a395a574a753a253a072a352a740a395a574a753a072a352a740a395))).map Grid.toRows)
private def box27956_10_gram6_run64 : Option (Grid 12) := box27956_10_gram6_run64Rows.map Grid.ofRows
private theorem box27956_10_gram6_run64_eq : (box27956_10_gram6_run32.bind (run row27956Orientation.signs 32 0x94b892a532a5a395a574a753a2539143a072a352527194a0a740213032a5a395a57490839873a753a253a072a3525271a7402130972032a5a395a57490839873a753a253a053a072a352a740972092a532a5a395a574a753a072a3529840a740a395a574a753a253a072a352a740a395a574a753a072a352a740a395)) = box27956_10_gram6_run64 := by decide +kernel

private def box27956_10_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_10_gram6_run64.bind (run row27956Orientation.signs 30 0x94b892a532a5a395a574a753a2539143a072a352527194a0a740213032a5a395a57490839873a753a253a072a3525271a7402130972032a5a395a574))).map Grid.toRows)
private def box27956_10_gram6_run96 : Option (Grid 12) := box27956_10_gram6_run96Rows.map Grid.ofRows
private theorem box27956_10_gram6_run96_eq : (box27956_10_gram6_run64.bind (run row27956Orientation.signs 30 0x94b892a532a5a395a574a753a2539143a072a352527194a0a740213032a5a395a57490839873a753a253a072a3525271a7402130972032a5a395a574)) = box27956_10_gram6_run96 := by decide +kernel

private theorem box27956_10_gram6_run : box27956_10_gram5_left.bind (run row27956Orientation.signs 126 0x94b892a532a5a395a574a753a2539143a072a352527194a0a740213032a5a395a57490839873a753a253a072a3525271a7402130972032a5a395a57490839873a753a253a053a072a352a740972092a532a5a395a574a753a072a3529840a740a395a574a753a253a072a352a740a395a574a753a072a352a740a395a574a753a253a062a352a740a3956084a574a753a253a062a35294a0a74064a832a5a3956084a574a753a253a543a072a352a840a74064a8a395a893a753a2539253a543a043a852a352a05264b8528792a5a395a853a253a05390538571847153414031827032705287a3959783857381738073985350435371437150717031) = box27956_10_gram6_run96 :=
  run_from_eq row27956Orientation.signs 32 94 0x94b892a532a5a395a574a753a2539143a072a352527194a0a740213032a5a395a57490839873a753a253a072a3525271a7402130972032a5a395a57490839873a753a253a053a072a352a740972092a532a5a395a574a753a072a3529840a740a395a574a753a253a072a352a740a395a574a753a072a352a740a395a574a753a253a062a352a740a3956084a574a753a253a062a35294a0a74064a832a5a3956084a574a753a253a543a072a352a840a74064a8a395a893a753a2539253a543a043a852a352a05264b8528792a5a395a853a253a05390538571847153414031827032705287a3959783857381738073985350435371437150717031 box27956_10_gram6_run0_eq (run_from_eq row27956Orientation.signs 32 62 0x94b892a532a5a395a574a753a2539143a072a352527194a0a740213032a5a395a57490839873a753a253a072a3525271a7402130972032a5a395a57490839873a753a253a053a072a352a740972092a532a5a395a574a753a072a3529840a740a395a574a753a253a072a352a740a395a574a753a072a352a740a395a574a753a253a062a352a740a3956084a574a753a253a062a35294a0a74064a832a5a3956084a574a753a253a543a072a352a840a74064a8a395a893a753a253 box27956_10_gram6_run32_eq (run_from_eq row27956Orientation.signs 32 30 0x94b892a532a5a395a574a753a2539143a072a352527194a0a740213032a5a395a57490839873a753a253a072a3525271a7402130972032a5a395a57490839873a753a253a053a072a352a740972092a532a5a395a574a753a072a3529840a740a395a574a753a253a072a352a740a395a574a753a072a352a740a395 box27956_10_gram6_run64_eq (box27956_10_gram6_run96_eq)))

private def box27956_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_10_gram6_run96 0 0 3 7 (74697290908343) false).map Grid.toRows)
private def box27956_10_gram6_left : Option (Grid 12) := box27956_10_gram6_leftRows.map Grid.ofRows
private theorem box27956_10_gram6_left_eq : splitChild? row27956Orientation.signs box27956_10_gram6_run96 0 0 3 7 (74697290908343) false = box27956_10_gram6_left := by decide +kernel

private def box27956_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_10_gram6_run96 0 0 3 7 (74697290908343) true).map Grid.toRows)
private def box27956_10_gram6_right : Option (Grid 12) := box27956_10_gram6_rightRows.map Grid.ofRows
private theorem box27956_10_gram6_right_eq : splitChild? row27956Orientation.signs box27956_10_gram6_run96 0 0 3 7 (74697290908343) true = box27956_10_gram6_right := by decide +kernel

private def box27956_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_10_gram6_left.bind (run row27956Orientation.signs 32 0xa983a873a372a732a2818271a721a790a1903270a34082302130732032a5a395a574a174a8939783908398735273917381738073a753a2539143a043a072a3525371437152717031972194a03270a7402130))).map Grid.toRows)
private def box27956_10_gram7_run0 : Option (Grid 12) := box27956_10_gram7_run0Rows.map Grid.ofRows
private theorem box27956_10_gram7_run0_eq : (box27956_10_gram6_left.bind (run row27956Orientation.signs 32 0xa983a873a372a732a2818271a721a790a1903270a34082302130732032a5a395a574a174a8939783908398735273917381738073a753a2539143a043a072a3525371437152717031972194a03270a7402130)) = box27956_10_gram7_run0 := by decide +kernel

private def box27956_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_10_gram7_run0.bind (run row27956Orientation.signs 9 0xa983a873a372a732a2818271a721a790a190))).map Grid.toRows)
private def box27956_10_gram7_run32 : Option (Grid 12) := box27956_10_gram7_run32Rows.map Grid.ofRows
private theorem box27956_10_gram7_run32_eq : (box27956_10_gram7_run0.bind (run row27956Orientation.signs 9 0xa983a873a372a732a2818271a721a790a190)) = box27956_10_gram7_run32 := by decide +kernel

private theorem box27956_10_gram7_run : box27956_10_gram6_left.bind (run row27956Orientation.signs 41 0xa983a873a372a732a2818271a721a790a1903270a34082302130732032a5a395a574a174a8939783908398735273917381738073a753a2539143a043a072a3525371437152717031972194a03270a7402130) = box27956_10_gram7_run32 :=
  run_from_eq row27956Orientation.signs 32 9 0xa983a873a372a732a2818271a721a790a1903270a34082302130732032a5a395a574a174a8939783908398735273917381738073a753a2539143a043a072a3525371437152717031972194a03270a7402130 box27956_10_gram7_run0_eq (box27956_10_gram7_run32_eq)

def box27956_10_gram7 : Tree 12 := .close 41 0xa983a873a372a732a2818271a721a790a1903270a34082302130732032a5a395a574a174a8939783908398735273917381738073a753a2539143a043a072a3525371437152717031972194a03270a7402130
private theorem box27956_10_gram7_checked : box27956_10_gram7.checkToFrom row27956Orientation.signs (fun _ => false) box27956_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box27956_10_gram7_run (by decide +kernel)

private def box27956_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_10_gram6_right.bind (run row27956Orientation.signs 32 0xa084a893849380737092a372a072a281847182714031a72194a0a79092703270213092a532a5a395a574a174a893a793978352738173907397539543a043a072a35253714371703194a03270a740))).map Grid.toRows)
private def box27956_10_gram8_run0 : Option (Grid 12) := box27956_10_gram8_run0Rows.map Grid.ofRows
private theorem box27956_10_gram8_run0_eq : (box27956_10_gram6_right.bind (run row27956Orientation.signs 32 0xa084a893849380737092a372a072a281847182714031a72194a0a79092703270213092a532a5a395a574a174a893a793978352738173907397539543a043a072a35253714371703194a03270a740)) = box27956_10_gram8_run0 := by decide +kernel

private def box27956_10_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_10_gram8_run0.bind (run row27956Orientation.signs 7 0xa084a893849380737092a372a072))).map Grid.toRows)
private def box27956_10_gram8_run32 : Option (Grid 12) := box27956_10_gram8_run32Rows.map Grid.ofRows
private theorem box27956_10_gram8_run32_eq : (box27956_10_gram8_run0.bind (run row27956Orientation.signs 7 0xa084a893849380737092a372a072)) = box27956_10_gram8_run32 := by decide +kernel

private theorem box27956_10_gram8_run : box27956_10_gram6_right.bind (run row27956Orientation.signs 39 0xa084a893849380737092a372a072a281847182714031a72194a0a79092703270213092a532a5a395a574a174a893a793978352738173907397539543a043a072a35253714371703194a03270a740) = box27956_10_gram8_run32 :=
  run_from_eq row27956Orientation.signs 32 7 0xa084a893849380737092a372a072a281847182714031a72194a0a79092703270213092a532a5a395a574a174a893a793978352738173907397539543a043a072a35253714371703194a03270a740 box27956_10_gram8_run0_eq (box27956_10_gram8_run32_eq)

def box27956_10_gram8 : Tree 12 := .close 39 0xa084a893849380737092a372a072a281847182714031a72194a0a79092703270213092a532a5a395a574a174a893a793978352738173907397539543a043a072a35253714371703194a03270a740
private theorem box27956_10_gram8_checked : box27956_10_gram8.checkToFrom row27956Orientation.signs (fun _ => false) box27956_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box27956_10_gram8_run (by decide +kernel)

def box27956_10_gram6 : Tree 12 := .split 126 0x94b892a532a5a395a574a753a2539143a072a352527194a0a740213032a5a395a57490839873a753a253a072a3525271a7402130972032a5a395a57490839873a753a253a053a072a352a740972092a532a5a395a574a753a072a3529840a740a395a574a753a253a072a352a740a395a574a753a072a352a740a395a574a753a253a062a352a740a3956084a574a753a253a062a35294a0a74064a832a5a3956084a574a753a253a543a072a352a840a74064a8a395a893a753a2539253a543a043a852a352a05264b8528792a5a395a853a253a05390538571847153414031827032705287a3959783857381738073985350435371437150717031 3 7 (74697290908343) box27956_10_gram7 box27956_10_gram8
private theorem box27956_10_gram6_checked : box27956_10_gram6.checkToFrom row27956Orientation.signs (fun _ => false) box27956_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box27956_10_gram6_run box27956_10_gram6_left_eq box27956_10_gram6_right_eq box27956_10_gram7_checked box27956_10_gram8_checked

private def box27956_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_10_gram5_right.bind (run row27956Orientation.signs 32 0xa395a574a253a352a790a7403210a395a574a062a790a74021303210a253a043a062a352a395a574a253a3525271a790a74021303210a395a574a062a79021303210a253a04321303210a395a574a790a740b384a043a062a3526084a253a543a352b78152712130321064a8b475b175a893a352a84242712130321064b85287a395b785a893987390739753a253857184718271527153414031327021303210a395978381732173807398534253b3525371437132717031))).map Grid.toRows)
private def box27956_10_gram9_run0 : Option (Grid 12) := box27956_10_gram9_run0Rows.map Grid.ofRows
private theorem box27956_10_gram9_run0_eq : (box27956_10_gram5_right.bind (run row27956Orientation.signs 32 0xa395a574a253a352a790a7403210a395a574a062a790a74021303210a253a043a062a352a395a574a253a3525271a790a74021303210a395a574a062a79021303210a253a04321303210a395a574a790a740b384a043a062a3526084a253a543a352b78152712130321064a8b475b175a893a352a84242712130321064b85287a395b785a893987390739753a253857184718271527153414031327021303210a395978381732173807398534253b3525371437132717031)) = box27956_10_gram9_run0 := by decide +kernel

private def box27956_10_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_10_gram9_run0.bind (run row27956Orientation.signs 32 0xa395a574a253a352a790a7403210a395a574a062a790a74021303210a253a043a062a352a395a574a253a3525271a790a74021303210a395a574a062a79021303210a253a04321303210a395a574a790a740b384a043a062a3526084a253a543a352b78152712130321064a8b475b175a893a352a8424271))).map Grid.toRows)
private def box27956_10_gram9_run32 : Option (Grid 12) := box27956_10_gram9_run32Rows.map Grid.ofRows
private theorem box27956_10_gram9_run32_eq : (box27956_10_gram9_run0.bind (run row27956Orientation.signs 32 0xa395a574a253a352a790a7403210a395a574a062a790a74021303210a253a043a062a352a395a574a253a3525271a790a74021303210a395a574a062a79021303210a253a04321303210a395a574a790a740b384a043a062a3526084a253a543a352b78152712130321064a8b475b175a893a352a8424271)) = box27956_10_gram9_run32 := by decide +kernel

private def box27956_10_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_10_gram9_run32.bind (run row27956Orientation.signs 28 0xa395a574a253a352a790a7403210a395a574a062a790a74021303210a253a043a062a352a395a574a253a3525271a790a74021303210a395))).map Grid.toRows)
private def box27956_10_gram9_run64 : Option (Grid 12) := box27956_10_gram9_run64Rows.map Grid.ofRows
private theorem box27956_10_gram9_run64_eq : (box27956_10_gram9_run32.bind (run row27956Orientation.signs 28 0xa395a574a253a352a790a7403210a395a574a062a790a74021303210a253a043a062a352a395a574a253a3525271a790a74021303210a395)) = box27956_10_gram9_run64 := by decide +kernel

private theorem box27956_10_gram9_run : box27956_10_gram5_right.bind (run row27956Orientation.signs 92 0xa395a574a253a352a790a7403210a395a574a062a790a74021303210a253a043a062a352a395a574a253a3525271a790a74021303210a395a574a062a79021303210a253a04321303210a395a574a790a740b384a043a062a3526084a253a543a352b78152712130321064a8b475b175a893a352a84242712130321064b85287a395b785a893987390739753a253857184718271527153414031327021303210a395978381732173807398534253b3525371437132717031) = box27956_10_gram9_run64 :=
  run_from_eq row27956Orientation.signs 32 60 0xa395a574a253a352a790a7403210a395a574a062a790a74021303210a253a043a062a352a395a574a253a3525271a790a74021303210a395a574a062a79021303210a253a04321303210a395a574a790a740b384a043a062a3526084a253a543a352b78152712130321064a8b475b175a893a352a84242712130321064b85287a395b785a893987390739753a253857184718271527153414031327021303210a395978381732173807398534253b3525371437132717031 box27956_10_gram9_run0_eq (run_from_eq row27956Orientation.signs 32 28 0xa395a574a253a352a790a7403210a395a574a062a790a74021303210a253a043a062a352a395a574a253a3525271a790a74021303210a395a574a062a79021303210a253a04321303210a395a574a790a740b384a043a062a3526084a253a543a352b78152712130321064a8b475b175a893a352a8424271 box27956_10_gram9_run32_eq (box27956_10_gram9_run64_eq))

private def box27956_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_10_gram9_run64 0 0 3 7 (92625658490240) false).map Grid.toRows)
private def box27956_10_gram9_left : Option (Grid 12) := box27956_10_gram9_leftRows.map Grid.ofRows
private theorem box27956_10_gram9_left_eq : splitChild? row27956Orientation.signs box27956_10_gram9_run64 0 0 3 7 (92625658490240) false = box27956_10_gram9_left := by decide +kernel

private def box27956_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_10_gram9_run64 0 0 3 7 (92625658490240) true).map Grid.toRows)
private def box27956_10_gram9_right : Option (Grid 12) := box27956_10_gram9_rightRows.map Grid.ofRows
private theorem box27956_10_gram9_right_eq : splitChild? row27956Orientation.signs box27956_10_gram9_run64 0 0 3 7 (92625658490240) true = box27956_10_gram9_right := by decide +kernel

private def box27956_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_10_gram9_left.bind (run row27956Orientation.signs 32 0x943232404230432042a994b892a532a5a395b475b784a574a79395739273a753a2539843a543a352a281847182714271403194a0a890218082703270528792a5a395b785b475a1749783987395738573817390738073b753a7539753a543a043a062a352537143717031))).map Grid.toRows)
private def box27956_10_gram10_run0 : Option (Grid 12) := box27956_10_gram10_run0Rows.map Grid.ofRows
private theorem box27956_10_gram10_run0_eq : (box27956_10_gram9_left.bind (run row27956Orientation.signs 32 0x943232404230432042a994b892a532a5a395b475b784a574a79395739273a753a2539843a543a352a281847182714271403194a0a890218082703270528792a5a395b785b475a1749783987395738573817390738073b753a7539753a543a043a062a352537143717031)) = box27956_10_gram10_run0 := by decide +kernel

private def box27956_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_10_gram10_run0.bind (run row27956Orientation.signs 21 0x943232404230432042a994b892a532a5a395b475b784a574a79395739273a753a2539843a543a352a281))).map Grid.toRows)
private def box27956_10_gram10_run32 : Option (Grid 12) := box27956_10_gram10_run32Rows.map Grid.ofRows
private theorem box27956_10_gram10_run32_eq : (box27956_10_gram10_run0.bind (run row27956Orientation.signs 21 0x943232404230432042a994b892a532a5a395b475b784a574a79395739273a753a2539843a543a352a281)) = box27956_10_gram10_run32 := by decide +kernel

private theorem box27956_10_gram10_run : box27956_10_gram9_left.bind (run row27956Orientation.signs 53 0x943232404230432042a994b892a532a5a395b475b784a574a79395739273a753a2539843a543a352a281847182714271403194a0a890218082703270528792a5a395b785b475a1749783987395738573817390738073b753a7539753a543a043a062a352537143717031) = box27956_10_gram10_run32 :=
  run_from_eq row27956Orientation.signs 32 21 0x943232404230432042a994b892a532a5a395b475b784a574a79395739273a753a2539843a543a352a281847182714271403194a0a890218082703270528792a5a395b785b475a1749783987395738573817390738073b753a7539753a543a043a062a352537143717031 box27956_10_gram10_run0_eq (box27956_10_gram10_run32_eq)

def box27956_10_gram10 : Tree 12 := .close 53 0x943232404230432042a994b892a532a5a395b475b784a574a79395739273a753a2539843a543a352a281847182714271403194a0a890218082703270528792a5a395b785b475a1749783987395738573817390738073b753a7539753a543a043a062a352537143717031
private theorem box27956_10_gram10_checked : box27956_10_gram10.checkToFrom row27956Orientation.signs (fun _ => false) box27956_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box27956_10_gram10_run (by decide +kernel)

private def box27956_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_10_gram9_right.bind (run row27956Orientation.signs 32 0x3210219792a532a5a395a574a27495739143a742a28182715271427194a0a890a7902130a095a174a79397839573817390738073975353714371327150717031))).map Grid.toRows)
private def box27956_10_gram11_run0 : Option (Grid 12) := box27956_10_gram11_run0Rows.map Grid.ofRows
private theorem box27956_10_gram11_run0_eq : (box27956_10_gram9_right.bind (run row27956Orientation.signs 32 0x3210219792a532a5a395a574a27495739143a742a28182715271427194a0a890a7902130a095a174a79397839573817390738073975353714371327150717031)) = box27956_10_gram11_run0 := by decide +kernel

private theorem box27956_10_gram11_run : box27956_10_gram9_right.bind (run row27956Orientation.signs 32 0x3210219792a532a5a395a574a27495739143a742a28182715271427194a0a890a7902130a095a174a79397839573817390738073975353714371327150717031) = box27956_10_gram11_run0 :=
  box27956_10_gram11_run0_eq

def box27956_10_gram11 : Tree 12 := .close 32 0x3210219792a532a5a395a574a27495739143a742a28182715271427194a0a890a7902130a095a174a79397839573817390738073975353714371327150717031
private theorem box27956_10_gram11_checked : box27956_10_gram11.checkToFrom row27956Orientation.signs (fun _ => false) box27956_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box27956_10_gram11_run (by decide +kernel)

def box27956_10_gram9 : Tree 12 := .split 92 0xa395a574a253a352a790a7403210a395a574a062a790a74021303210a253a043a062a352a395a574a253a3525271a790a74021303210a395a574a062a79021303210a253a04321303210a395a574a790a740b384a043a062a3526084a253a543a352b78152712130321064a8b475b175a893a352a84242712130321064b85287a395b785a893987390739753a253857184718271527153414031327021303210a395978381732173807398534253b3525371437132717031 3 7 (92625658490240) box27956_10_gram10 box27956_10_gram11
private theorem box27956_10_gram9_checked : box27956_10_gram9.checkToFrom row27956Orientation.signs (fun _ => false) box27956_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box27956_10_gram9_run box27956_10_gram9_left_eq box27956_10_gram9_right_eq box27956_10_gram10_checked box27956_10_gram11_checked

def box27956_10_gram5 : Tree 12 := .split 3 0x827185718173 3 7 (83661474699292) box27956_10_gram6 box27956_10_gram9
private theorem box27956_10_gram5_checked : box27956_10_gram5.checkToFrom row27956Orientation.signs (fun _ => false) box27956_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box27956_10_gram5_run box27956_10_gram5_left_eq box27956_10_gram5_right_eq box27956_10_gram6_checked box27956_10_gram9_checked

def box27956_10_gram1 : Tree 12 := .split 0 0x0 3 7 (65733107117395) box27956_10_gram2 box27956_10_gram5
private theorem box27956_10_gram1_checked : box27956_10_gram1.checkToFrom row27956Orientation.signs (fun _ => false) box27956_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27956_10_gram1_run box27956_10_gram1_left_eq box27956_10_gram1_right_eq box27956_10_gram2_checked box27956_10_gram5_checked

private def box27956_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_10_gram0_right.bind (run row27956Orientation.signs 32 0x42a992a5a2959475a574a79397839283957382739753a352a742537152714271732121303210a395a2959783928382737321423021305310321098b3217392535043b35243713271))).map Grid.toRows)
private def box27956_10_gram12_run0 : Option (Grid 12) := box27956_10_gram12_run0Rows.map Grid.ofRows
private theorem box27956_10_gram12_run0_eq : (box27956_10_gram0_right.bind (run row27956Orientation.signs 32 0x42a992a5a2959475a574a79397839283957382739753a352a742537152714271732121303210a395a2959783928382737321423021305310321098b3217392535043b35243713271)) = box27956_10_gram12_run0 := by decide +kernel

private def box27956_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_10_gram12_run0.bind (run row27956Orientation.signs 4 0x42a992a5a2959475))).map Grid.toRows)
private def box27956_10_gram12_run32 : Option (Grid 12) := box27956_10_gram12_run32Rows.map Grid.ofRows
private theorem box27956_10_gram12_run32_eq : (box27956_10_gram12_run0.bind (run row27956Orientation.signs 4 0x42a992a5a2959475)) = box27956_10_gram12_run32 := by decide +kernel

private theorem box27956_10_gram12_run : box27956_10_gram0_right.bind (run row27956Orientation.signs 36 0x42a992a5a2959475a574a79397839283957382739753a352a742537152714271732121303210a395a2959783928382737321423021305310321098b3217392535043b35243713271) = box27956_10_gram12_run32 :=
  run_from_eq row27956Orientation.signs 32 4 0x42a992a5a2959475a574a79397839283957382739753a352a742537152714271732121303210a395a2959783928382737321423021305310321098b3217392535043b35243713271 box27956_10_gram12_run0_eq (box27956_10_gram12_run32_eq)

def box27956_10_gram12 : Tree 12 := .close 36 0x42a992a5a2959475a574a79397839283957382739753a352a742537152714271732121303210a395a2959783928382737321423021305310321098b3217392535043b35243713271
private theorem box27956_10_gram12_checked : box27956_10_gram12.checkToFrom row27956Orientation.signs (fun _ => false) box27956_10_gram0_right = true :=
  Tree.checkToFrom_close_eq box27956_10_gram12_run (by decide +kernel)

def box27956_10_gram0 : Tree 12 := .split 6 0x735443503210502121508541 3 7 (101589842281189) box27956_10_gram1 box27956_10_gram12
private theorem box27956_10_gram0_checked : box27956_10_gram0.checkToFrom row27956Orientation.signs (fun _ => false) box27956_10_start = true :=
  Tree.checkToFrom_split_eq box27956_10_gram0_run box27956_10_gram0_left_eq box27956_10_gram0_right_eq box27956_10_gram1_checked box27956_10_gram12_checked

def box27956_10 : CoherenceTree 12 := .box box27956_10_gram0

theorem box27956_10_checked : box27956_10.withAngles row27956Pattern row27956Orientation.signs row27956Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27956Pattern) (s := row27956Orientation.signs) (cuts := row27956Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27956_10_gram0)
    box27956_10_start_eq box27956_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
