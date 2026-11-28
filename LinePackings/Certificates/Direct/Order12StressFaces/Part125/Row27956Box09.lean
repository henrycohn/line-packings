module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27956Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27956Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27956 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27956_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27956Pattern row27956Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box27956_9_start : Option (Grid 12) := box27956_9_startRows.map Grid.ofRows
private theorem box27956_9_start_eq : (some (angleStart row27956Pattern row27956Cuts (208959985835573, 209329421742506))) = box27956_9_start := by decide +kernel

private def box27956_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_9_start.bind (run row27956Orientation.signs 11 0x735432105021215098b1b781857143718271b0518541))).map Grid.toRows)
private def box27956_9_gram0_run0 : Option (Grid 12) := box27956_9_gram0_run0Rows.map Grid.ofRows
private theorem box27956_9_gram0_run0_eq : (box27956_9_start.bind (run row27956Orientation.signs 11 0x735432105021215098b1b781857143718271b0518541)) = box27956_9_gram0_run0 := by decide +kernel

private theorem box27956_9_gram0_run : box27956_9_start.bind (run row27956Orientation.signs 11 0x735432105021215098b1b781857143718271b0518541) = box27956_9_gram0_run0 :=
  box27956_9_gram0_run0_eq

private def box27956_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_9_gram0_run0 0 0 3 7 (102483512420074) false).map Grid.toRows)
private def box27956_9_gram0_left : Option (Grid 12) := box27956_9_gram0_leftRows.map Grid.ofRows
private theorem box27956_9_gram0_left_eq : splitChild? row27956Orientation.signs box27956_9_gram0_run0 0 0 3 7 (102483512420074) false = box27956_9_gram0_left := by decide +kernel

private def box27956_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_9_gram0_run0 0 0 3 7 (102483512420074) true).map Grid.toRows)
private def box27956_9_gram0_right : Option (Grid 12) := box27956_9_gram0_rightRows.map Grid.ofRows
private theorem box27956_9_gram0_right_eq : splitChild? row27956Orientation.signs box27956_9_gram0_run0 0 0 3 7 (102483512420074) true = box27956_9_gram0_right := by decide +kernel

private def box27956_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_9_gram0_left.bind (run row27956Orientation.signs 2 0x97b89853))).map Grid.toRows)
private def box27956_9_gram1_run0 : Option (Grid 12) := box27956_9_gram1_run0Rows.map Grid.ofRows
private theorem box27956_9_gram1_run0_eq : (box27956_9_gram0_left.bind (run row27956Orientation.signs 2 0x97b89853)) = box27956_9_gram1_run0 := by decide +kernel

private theorem box27956_9_gram1_run : box27956_9_gram0_left.bind (run row27956Orientation.signs 2 0x97b89853) = box27956_9_gram1_run0 :=
  box27956_9_gram1_run0_eq

private def box27956_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_9_gram1_run0 0 0 3 7 (65630937339392) false).map Grid.toRows)
private def box27956_9_gram1_left : Option (Grid 12) := box27956_9_gram1_leftRows.map Grid.ofRows
private theorem box27956_9_gram1_left_eq : splitChild? row27956Orientation.signs box27956_9_gram1_run0 0 0 3 7 (65630937339392) false = box27956_9_gram1_left := by decide +kernel

private def box27956_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_9_gram1_run0 0 0 3 7 (65630937339392) true).map Grid.toRows)
private def box27956_9_gram1_right : Option (Grid 12) := box27956_9_gram1_rightRows.map Grid.ofRows
private theorem box27956_9_gram1_right_eq : splitChild? row27956Orientation.signs box27956_9_gram1_run0 0 0 3 7 (65630937339392) true = box27956_9_gram1_right := by decide +kernel

private def box27956_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_9_gram1_left.bind (run row27956Orientation.signs 9 0xa39552735341504140314371327043757031))).map Grid.toRows)
private def box27956_9_gram2_run0 : Option (Grid 12) := box27956_9_gram2_run0Rows.map Grid.ofRows
private theorem box27956_9_gram2_run0_eq : (box27956_9_gram1_left.bind (run row27956Orientation.signs 9 0xa39552735341504140314371327043757031)) = box27956_9_gram2_run0 := by decide +kernel

private theorem box27956_9_gram2_run : box27956_9_gram1_left.bind (run row27956Orientation.signs 9 0xa39552735341504140314371327043757031) = box27956_9_gram2_run0 :=
  box27956_9_gram2_run0_eq

private def box27956_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_9_gram2_run0 0 0 3 7 (47204649799051) false).map Grid.toRows)
private def box27956_9_gram2_left : Option (Grid 12) := box27956_9_gram2_leftRows.map Grid.ofRows
private theorem box27956_9_gram2_left_eq : splitChild? row27956Orientation.signs box27956_9_gram2_run0 0 0 3 7 (47204649799051) false = box27956_9_gram2_left := by decide +kernel

private def box27956_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_9_gram2_run0 0 0 3 7 (47204649799051) true).map Grid.toRows)
private def box27956_9_gram2_right : Option (Grid 12) := box27956_9_gram2_rightRows.map Grid.ofRows
private theorem box27956_9_gram2_right_eq : splitChild? row27956Orientation.signs box27956_9_gram2_run0 0 0 3 7 (47204649799051) true = box27956_9_gram2_right := by decide +kernel

private def box27956_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_9_gram2_left.bind (run row27956Orientation.signs 32 0xa95395b2a372b2a1a721ba903250ba40a540213073b892a532a5a395b175b084a574a174a754a593b7835273b753a753a2539253a0539053b392b352a352a052847153415041403192703270b25092a532a5b384b0845273817380739753a2539253a0539053a143a35253714371507170313270))).map Grid.toRows)
private def box27956_9_gram3_run0 : Option (Grid 12) := box27956_9_gram3_run0Rows.map Grid.ofRows
private theorem box27956_9_gram3_run0_eq : (box27956_9_gram2_left.bind (run row27956Orientation.signs 32 0xa95395b2a372b2a1a721ba903250ba40a540213073b892a532a5a395b175b084a574a174a754a593b7835273b753a753a2539253a0539053b392b352a352a052847153415041403192703270b25092a532a5b384b0845273817380739753a2539253a0539053a143a35253714371507170313270)) = box27956_9_gram3_run0 := by decide +kernel

private def box27956_9_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_9_gram3_run0.bind (run row27956Orientation.signs 26 0xa95395b2a372b2a1a721ba903250ba40a540213073b892a532a5a395b175b084a574a174a754a593b7835273b753a753a2539253))).map Grid.toRows)
private def box27956_9_gram3_run32 : Option (Grid 12) := box27956_9_gram3_run32Rows.map Grid.ofRows
private theorem box27956_9_gram3_run32_eq : (box27956_9_gram3_run0.bind (run row27956Orientation.signs 26 0xa95395b2a372b2a1a721ba903250ba40a540213073b892a532a5a395b175b084a574a174a754a593b7835273b753a753a2539253)) = box27956_9_gram3_run32 := by decide +kernel

private theorem box27956_9_gram3_run : box27956_9_gram2_left.bind (run row27956Orientation.signs 58 0xa95395b2a372b2a1a721ba903250ba40a540213073b892a532a5a395b175b084a574a174a754a593b7835273b753a753a2539253a0539053b392b352a352a052847153415041403192703270b25092a532a5b384b0845273817380739753a2539253a0539053a143a35253714371507170313270) = box27956_9_gram3_run32 :=
  run_from_eq row27956Orientation.signs 32 26 0xa95395b2a372b2a1a721ba903250ba40a540213073b892a532a5a395b175b084a574a174a754a593b7835273b753a753a2539253a0539053b392b352a352a052847153415041403192703270b25092a532a5b384b0845273817380739753a2539253a0539053a143a35253714371507170313270 box27956_9_gram3_run0_eq (box27956_9_gram3_run32_eq)

def box27956_9_gram3 : Tree 12 := .close 58 0xa95395b2a372b2a1a721ba903250ba40a540213073b892a532a5a395b175b084a574a174a754a593b7835273b753a753a2539253a0539053b392b352a352a052847153415041403192703270b25092a532a5b384b0845273817380739753a2539253a0539053a143a35253714371507170313270
private theorem box27956_9_gram3_checked : box27956_9_gram3.checkToFrom row27956Orientation.signs (fun _ => false) box27956_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box27956_9_gram3_run (by decide +kernel)

private def box27956_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_9_gram2_right.bind (run row27956Orientation.signs 31 0x732032a5a395a5745273a753a253a721a740213032a5a395a574a1745273a753a253a053a352a0525341403132705273a253a05353714371507170313270))).map Grid.toRows)
private def box27956_9_gram4_run0 : Option (Grid 12) := box27956_9_gram4_run0Rows.map Grid.ofRows
private theorem box27956_9_gram4_run0_eq : (box27956_9_gram2_right.bind (run row27956Orientation.signs 31 0x732032a5a395a5745273a753a253a721a740213032a5a395a574a1745273a753a253a053a352a0525341403132705273a253a05353714371507170313270)) = box27956_9_gram4_run0 := by decide +kernel

private theorem box27956_9_gram4_run : box27956_9_gram2_right.bind (run row27956Orientation.signs 31 0x732032a5a395a5745273a753a253a721a740213032a5a395a574a1745273a753a253a053a352a0525341403132705273a253a05353714371507170313270) = box27956_9_gram4_run0 :=
  box27956_9_gram4_run0_eq

def box27956_9_gram4 : Tree 12 := .close 31 0x732032a5a395a5745273a753a253a721a740213032a5a395a574a1745273a753a253a053a352a0525341403132705273a253a05353714371507170313270
private theorem box27956_9_gram4_checked : box27956_9_gram4.checkToFrom row27956Orientation.signs (fun _ => false) box27956_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box27956_9_gram4_run (by decide +kernel)

def box27956_9_gram2 : Tree 12 := .split 9 0xa39552735341504140314371327043757031 3 7 (47204649799051) box27956_9_gram3 box27956_9_gram4
private theorem box27956_9_gram2_checked : box27956_9_gram2.checkToFrom row27956Orientation.signs (fun _ => false) box27956_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box27956_9_gram2_run box27956_9_gram2_left_eq box27956_9_gram2_right_eq box27956_9_gram3_checked box27956_9_gram4_checked

private def box27956_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_9_gram1_right.bind (run row27956Orientation.signs 9 0x85713210a395437597838173217398535371))).map Grid.toRows)
private def box27956_9_gram5_run0 : Option (Grid 12) := box27956_9_gram5_run0Rows.map Grid.ofRows
private theorem box27956_9_gram5_run0_eq : (box27956_9_gram1_right.bind (run row27956Orientation.signs 9 0x85713210a395437597838173217398535371)) = box27956_9_gram5_run0 := by decide +kernel

private theorem box27956_9_gram5_run : box27956_9_gram1_right.bind (run row27956Orientation.signs 9 0x85713210a395437597838173217398535371) = box27956_9_gram5_run0 :=
  box27956_9_gram5_run0_eq

private def box27956_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_9_gram5_run0 0 0 3 7 (84057224879733) false).map Grid.toRows)
private def box27956_9_gram5_left : Option (Grid 12) := box27956_9_gram5_leftRows.map Grid.ofRows
private theorem box27956_9_gram5_left_eq : splitChild? row27956Orientation.signs box27956_9_gram5_run0 0 0 3 7 (84057224879733) false = box27956_9_gram5_left := by decide +kernel

private def box27956_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_9_gram5_run0 0 0 3 7 (84057224879733) true).map Grid.toRows)
private def box27956_9_gram5_right : Option (Grid 12) := box27956_9_gram5_rightRows.map Grid.ofRows
private theorem box27956_9_gram5_right_eq : splitChild? row27956Orientation.signs box27956_9_gram5_run0 0 0 3 7 (84057224879733) true = box27956_9_gram5_right := by decide +kernel

private def box27956_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_9_gram5_left.bind (run row27956Orientation.signs 32 0x42a994b892a5b475a57495a3a79392839873b753b392a35292718271527142713271b721a721972194a02130b2a692a532a5a395a574a1749073a753a25395439143a072ba62b3525271a72194a0ba4021309720b2a692a532a5a395a574a17490839873a753a2539253a043a072a3525271ba40a740213032a5a395b475b175ba84b084a574a893a753a253a543a072a352b781a740a395b475b175a753a253a543a043a072a3525287a395b7859853a75397539453a2534253a352857184715341403132705287a39597838573817380739853a253537143717031))).map Grid.toRows)
private def box27956_9_gram6_run0 : Option (Grid 12) := box27956_9_gram6_run0Rows.map Grid.ofRows
private theorem box27956_9_gram6_run0_eq : (box27956_9_gram5_left.bind (run row27956Orientation.signs 32 0x42a994b892a5b475a57495a3a79392839873b753b392a35292718271527142713271b721a721972194a02130b2a692a532a5a395a574a1749073a753a25395439143a072ba62b3525271a72194a0ba4021309720b2a692a532a5a395a574a17490839873a753a2539253a043a072a3525271ba40a740213032a5a395b475b175ba84b084a574a893a753a253a543a072a352b781a740a395b475b175a753a253a543a043a072a3525287a395b7859853a75397539453a2534253a352857184715341403132705287a39597838573817380739853a253537143717031)) = box27956_9_gram6_run0 := by decide +kernel

private def box27956_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_9_gram6_run0.bind (run row27956Orientation.signs 32 0x42a994b892a5b475a57495a3a79392839873b753b392a35292718271527142713271b721a721972194a02130b2a692a532a5a395a574a1749073a753a25395439143a072ba62b3525271a72194a0ba4021309720b2a692a532a5a395a574a17490839873a753a2539253a043a072a3525271ba40a740213032a5a395b475b175ba84b084a574a893a753a253a543a072a352b781a740a395b475b175))).map Grid.toRows)
private def box27956_9_gram6_run32 : Option (Grid 12) := box27956_9_gram6_run32Rows.map Grid.ofRows
private theorem box27956_9_gram6_run32_eq : (box27956_9_gram6_run0.bind (run row27956Orientation.signs 32 0x42a994b892a5b475a57495a3a79392839873b753b392a35292718271527142713271b721a721972194a02130b2a692a532a5a395a574a1749073a753a25395439143a072ba62b3525271a72194a0ba4021309720b2a692a532a5a395a574a17490839873a753a2539253a043a072a3525271ba40a740213032a5a395b475b175ba84b084a574a893a753a253a543a072a352b781a740a395b475b175)) = box27956_9_gram6_run32 := by decide +kernel

private def box27956_9_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_9_gram6_run32.bind (run row27956Orientation.signs 32 0x42a994b892a5b475a57495a3a79392839873b753b392a35292718271527142713271b721a721972194a02130b2a692a532a5a395a574a1749073a753a25395439143a072ba62b3525271a72194a0ba4021309720b2a692a532a5a395))).map Grid.toRows)
private def box27956_9_gram6_run64 : Option (Grid 12) := box27956_9_gram6_run64Rows.map Grid.ofRows
private theorem box27956_9_gram6_run64_eq : (box27956_9_gram6_run32.bind (run row27956Orientation.signs 32 0x42a994b892a5b475a57495a3a79392839873b753b392a35292718271527142713271b721a721972194a02130b2a692a532a5a395a574a1749073a753a25395439143a072ba62b3525271a72194a0ba4021309720b2a692a532a5a395)) = box27956_9_gram6_run64 := by decide +kernel

private def box27956_9_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_9_gram6_run64.bind (run row27956Orientation.signs 14 0x42a994b892a5b475a57495a3a79392839873b753b392a35292718271))).map Grid.toRows)
private def box27956_9_gram6_run96 : Option (Grid 12) := box27956_9_gram6_run96Rows.map Grid.ofRows
private theorem box27956_9_gram6_run96_eq : (box27956_9_gram6_run64.bind (run row27956Orientation.signs 14 0x42a994b892a5b475a57495a3a79392839873b753b392a35292718271)) = box27956_9_gram6_run96 := by decide +kernel

private theorem box27956_9_gram6_run : box27956_9_gram5_left.bind (run row27956Orientation.signs 110 0x42a994b892a5b475a57495a3a79392839873b753b392a35292718271527142713271b721a721972194a02130b2a692a532a5a395a574a1749073a753a25395439143a072ba62b3525271a72194a0ba4021309720b2a692a532a5a395a574a17490839873a753a2539253a043a072a3525271ba40a740213032a5a395b475b175ba84b084a574a893a753a253a543a072a352b781a740a395b475b175a753a253a543a043a072a3525287a395b7859853a75397539453a2534253a352857184715341403132705287a39597838573817380739853a253537143717031) = box27956_9_gram6_run96 :=
  run_from_eq row27956Orientation.signs 32 78 0x42a994b892a5b475a57495a3a79392839873b753b392a35292718271527142713271b721a721972194a02130b2a692a532a5a395a574a1749073a753a25395439143a072ba62b3525271a72194a0ba4021309720b2a692a532a5a395a574a17490839873a753a2539253a043a072a3525271ba40a740213032a5a395b475b175ba84b084a574a893a753a253a543a072a352b781a740a395b475b175a753a253a543a043a072a3525287a395b7859853a75397539453a2534253a352857184715341403132705287a39597838573817380739853a253537143717031 box27956_9_gram6_run0_eq (run_from_eq row27956Orientation.signs 32 46 0x42a994b892a5b475a57495a3a79392839873b753b392a35292718271527142713271b721a721972194a02130b2a692a532a5a395a574a1749073a753a25395439143a072ba62b3525271a72194a0ba4021309720b2a692a532a5a395a574a17490839873a753a2539253a043a072a3525271ba40a740213032a5a395b475b175ba84b084a574a893a753a253a543a072a352b781a740a395b475b175 box27956_9_gram6_run32_eq (run_from_eq row27956Orientation.signs 32 14 0x42a994b892a5b475a57495a3a79392839873b753b392a35292718271527142713271b721a721972194a02130b2a692a532a5a395a574a1749073a753a25395439143a072ba62b3525271a72194a0ba4021309720b2a692a532a5a395 box27956_9_gram6_run64_eq (box27956_9_gram6_run96_eq)))

def box27956_9_gram6 : Tree 12 := .close 110 0x42a994b892a5b475a57495a3a79392839873b753b392a35292718271527142713271b721a721972194a02130b2a692a532a5a395a574a1749073a753a25395439143a072ba62b3525271a72194a0ba4021309720b2a692a532a5a395a574a17490839873a753a2539253a043a072a3525271ba40a740213032a5a395b475b175ba84b084a574a893a753a253a543a072a352b781a740a395b475b175a753a253a543a043a072a3525287a395b7859853a75397539453a2534253a352857184715341403132705287a39597838573817380739853a253537143717031
private theorem box27956_9_gram6_checked : box27956_9_gram6.checkToFrom row27956Orientation.signs (fun _ => false) box27956_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box27956_9_gram6_run (by decide +kernel)

private def box27956_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_9_gram5_right.bind (run row27956Orientation.signs 32 0x92a5a395a5749273a253a062a790a740a395a574a253a043a062a790a7403210a395a574a253a043a062a352a790a740a395a574a253a043a062a790a740a395a574a253a043a062a3525271a790a74021303210a395a574a253a043a062a352a790a74021303210a395a574a253a543a043a062a352a790a74021303210a395a253a543a043a062a352527121303210a3956084a253a543a35252712130321064a8a395a893a253a543a852a352a89152712130321064b8a395917390739753a25384718271534140313270213032105287a395978398738573817321738073985397535371437132717031))).map Grid.toRows)
private def box27956_9_gram7_run0 : Option (Grid 12) := box27956_9_gram7_run0Rows.map Grid.ofRows
private theorem box27956_9_gram7_run0_eq : (box27956_9_gram5_right.bind (run row27956Orientation.signs 32 0x92a5a395a5749273a253a062a790a740a395a574a253a043a062a790a7403210a395a574a253a043a062a352a790a740a395a574a253a043a062a790a740a395a574a253a043a062a3525271a790a74021303210a395a574a253a043a062a352a790a74021303210a395a574a253a543a043a062a352a790a74021303210a395a253a543a043a062a352527121303210a3956084a253a543a35252712130321064a8a395a893a253a543a852a352a89152712130321064b8a395917390739753a25384718271534140313270213032105287a395978398738573817321738073985397535371437132717031)) = box27956_9_gram7_run0 := by decide +kernel

private def box27956_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_9_gram7_run0.bind (run row27956Orientation.signs 32 0x92a5a395a5749273a253a062a790a740a395a574a253a043a062a790a7403210a395a574a253a043a062a352a790a740a395a574a253a043a062a790a740a395a574a253a043a062a3525271a790a74021303210a395a574a253a043a062a352a790a74021303210a395a574a253a543a043a062a352a790a74021303210a395a253a543a043a062a352527121303210a3956084a253a543a35252712130321064a8a395a893a253a543a852))).map Grid.toRows)
private def box27956_9_gram7_run32 : Option (Grid 12) := box27956_9_gram7_run32Rows.map Grid.ofRows
private theorem box27956_9_gram7_run32_eq : (box27956_9_gram7_run0.bind (run row27956Orientation.signs 32 0x92a5a395a5749273a253a062a790a740a395a574a253a043a062a790a7403210a395a574a253a043a062a352a790a740a395a574a253a043a062a790a740a395a574a253a043a062a3525271a790a74021303210a395a574a253a043a062a352a790a74021303210a395a574a253a543a043a062a352a790a74021303210a395a253a543a043a062a352527121303210a3956084a253a543a35252712130321064a8a395a893a253a543a852)) = box27956_9_gram7_run32 := by decide +kernel

private def box27956_9_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_9_gram7_run32.bind (run row27956Orientation.signs 32 0x92a5a395a5749273a253a062a790a740a395a574a253a043a062a790a7403210a395a574a253a043a062a352a790a740a395a574a253a043a062a790a740a395a574a253a043a062a3525271a790a74021303210a395a574a253a043a062a352a790a74021303210a395a574))).map Grid.toRows)
private def box27956_9_gram7_run64 : Option (Grid 12) := box27956_9_gram7_run64Rows.map Grid.ofRows
private theorem box27956_9_gram7_run64_eq : (box27956_9_gram7_run32.bind (run row27956Orientation.signs 32 0x92a5a395a5749273a253a062a790a740a395a574a253a043a062a790a7403210a395a574a253a043a062a352a790a740a395a574a253a043a062a790a740a395a574a253a043a062a3525271a790a74021303210a395a574a253a043a062a352a790a74021303210a395a574)) = box27956_9_gram7_run64 := by decide +kernel

private def box27956_9_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_9_gram7_run64.bind (run row27956Orientation.signs 22 0x92a5a395a5749273a253a062a790a740a395a574a253a043a062a790a7403210a395a574a253a043a062a352))).map Grid.toRows)
private def box27956_9_gram7_run96 : Option (Grid 12) := box27956_9_gram7_run96Rows.map Grid.ofRows
private theorem box27956_9_gram7_run96_eq : (box27956_9_gram7_run64.bind (run row27956Orientation.signs 22 0x92a5a395a5749273a253a062a790a740a395a574a253a043a062a790a7403210a395a574a253a043a062a352)) = box27956_9_gram7_run96 := by decide +kernel

private theorem box27956_9_gram7_run : box27956_9_gram5_right.bind (run row27956Orientation.signs 118 0x92a5a395a5749273a253a062a790a740a395a574a253a043a062a790a7403210a395a574a253a043a062a352a790a740a395a574a253a043a062a790a740a395a574a253a043a062a3525271a790a74021303210a395a574a253a043a062a352a790a74021303210a395a574a253a543a043a062a352a790a74021303210a395a253a543a043a062a352527121303210a3956084a253a543a35252712130321064a8a395a893a253a543a852a352a89152712130321064b8a395917390739753a25384718271534140313270213032105287a395978398738573817321738073985397535371437132717031) = box27956_9_gram7_run96 :=
  run_from_eq row27956Orientation.signs 32 86 0x92a5a395a5749273a253a062a790a740a395a574a253a043a062a790a7403210a395a574a253a043a062a352a790a740a395a574a253a043a062a790a740a395a574a253a043a062a3525271a790a74021303210a395a574a253a043a062a352a790a74021303210a395a574a253a543a043a062a352a790a74021303210a395a253a543a043a062a352527121303210a3956084a253a543a35252712130321064a8a395a893a253a543a852a352a89152712130321064b8a395917390739753a25384718271534140313270213032105287a395978398738573817321738073985397535371437132717031 box27956_9_gram7_run0_eq (run_from_eq row27956Orientation.signs 32 54 0x92a5a395a5749273a253a062a790a740a395a574a253a043a062a790a7403210a395a574a253a043a062a352a790a740a395a574a253a043a062a790a740a395a574a253a043a062a3525271a790a74021303210a395a574a253a043a062a352a790a74021303210a395a574a253a543a043a062a352a790a74021303210a395a253a543a043a062a352527121303210a3956084a253a543a35252712130321064a8a395a893a253a543a852 box27956_9_gram7_run32_eq (run_from_eq row27956Orientation.signs 32 22 0x92a5a395a5749273a253a062a790a740a395a574a253a043a062a790a7403210a395a574a253a043a062a352a790a740a395a574a253a043a062a790a740a395a574a253a043a062a3525271a790a74021303210a395a574a253a043a062a352a790a74021303210a395a574 box27956_9_gram7_run64_eq (box27956_9_gram7_run96_eq)))

private def box27956_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_9_gram7_run96 0 0 3 7 (93270368649903) false).map Grid.toRows)
private def box27956_9_gram7_left : Option (Grid 12) := box27956_9_gram7_leftRows.map Grid.ofRows
private theorem box27956_9_gram7_left_eq : splitChild? row27956Orientation.signs box27956_9_gram7_run96 0 0 3 7 (93270368649903) false = box27956_9_gram7_left := by decide +kernel

private def box27956_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_9_gram7_run96 0 0 3 7 (93270368649903) true).map Grid.toRows)
private def box27956_9_gram7_right : Option (Grid 12) := box27956_9_gram7_rightRows.map Grid.ofRows
private theorem box27956_9_gram7_right_eq : splitChild? row27956Orientation.signs box27956_9_gram7_run96 0 0 3 7 (93270368649903) true = box27956_9_gram7_right := by decide +kernel

private def box27956_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_9_gram7_left.bind (run row27956Orientation.signs 32 0xa084a893849380737092a072a35284715271403194a0a79092703270a740213092a532a5a3959783817390739753a5439543a043a072a35253714371703194a0))).map Grid.toRows)
private def box27956_9_gram8_run0 : Option (Grid 12) := box27956_9_gram8_run0Rows.map Grid.ofRows
private theorem box27956_9_gram8_run0_eq : (box27956_9_gram7_left.bind (run row27956Orientation.signs 32 0xa084a893849380737092a072a35284715271403194a0a79092703270a740213092a532a5a3959783817390739753a5439543a043a072a35253714371703194a0)) = box27956_9_gram8_run0 := by decide +kernel

private theorem box27956_9_gram8_run : box27956_9_gram7_left.bind (run row27956Orientation.signs 32 0xa084a893849380737092a072a35284715271403194a0a79092703270a740213092a532a5a3959783817390739753a5439543a043a072a35253714371703194a0) = box27956_9_gram8_run0 :=
  box27956_9_gram8_run0_eq

def box27956_9_gram8 : Tree 12 := .close 32 0xa084a893849380737092a072a35284715271403194a0a79092703270a740213092a532a5a3959783817390739753a5439543a043a072a35253714371703194a0
private theorem box27956_9_gram8_checked : box27956_9_gram8.checkToFrom row27956Orientation.signs (fun _ => false) box27956_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box27956_9_gram8_run (by decide +kernel)

private def box27956_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_9_gram7_right.bind (run row27956Orientation.signs 32 0xa4929472a28192718271427194a0a890a1902130321042973297219792a5a295a094a1749174a7939783948398739573927391738173907380739753a543a062a35253714371703194a0))).map Grid.toRows)
private def box27956_9_gram9_run0 : Option (Grid 12) := box27956_9_gram9_run0Rows.map Grid.ofRows
private theorem box27956_9_gram9_run0_eq : (box27956_9_gram7_right.bind (run row27956Orientation.signs 32 0xa4929472a28192718271427194a0a890a1902130321042973297219792a5a295a094a1749174a7939783948398739573927391738173907380739753a543a062a35253714371703194a0)) = box27956_9_gram9_run0 := by decide +kernel

private def box27956_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_9_gram9_run0.bind (run row27956Orientation.signs 5 0xa4929472a28192718271))).map Grid.toRows)
private def box27956_9_gram9_run32 : Option (Grid 12) := box27956_9_gram9_run32Rows.map Grid.ofRows
private theorem box27956_9_gram9_run32_eq : (box27956_9_gram9_run0.bind (run row27956Orientation.signs 5 0xa4929472a28192718271)) = box27956_9_gram9_run32 := by decide +kernel

private theorem box27956_9_gram9_run : box27956_9_gram7_right.bind (run row27956Orientation.signs 37 0xa4929472a28192718271427194a0a890a1902130321042973297219792a5a295a094a1749174a7939783948398739573927391738173907380739753a543a062a35253714371703194a0) = box27956_9_gram9_run32 :=
  run_from_eq row27956Orientation.signs 32 5 0xa4929472a28192718271427194a0a890a1902130321042973297219792a5a295a094a1749174a7939783948398739573927391738173907380739753a543a062a35253714371703194a0 box27956_9_gram9_run0_eq (box27956_9_gram9_run32_eq)

def box27956_9_gram9 : Tree 12 := .close 37 0xa4929472a28192718271427194a0a890a1902130321042973297219792a5a295a094a1749174a7939783948398739573927391738173907380739753a543a062a35253714371703194a0
private theorem box27956_9_gram9_checked : box27956_9_gram9.checkToFrom row27956Orientation.signs (fun _ => false) box27956_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box27956_9_gram9_run (by decide +kernel)

def box27956_9_gram7 : Tree 12 := .split 118 0x92a5a395a5749273a253a062a790a740a395a574a253a043a062a790a7403210a395a574a253a043a062a352a790a740a395a574a253a043a062a790a740a395a574a253a043a062a3525271a790a74021303210a395a574a253a043a062a352a790a74021303210a395a574a253a543a043a062a352a790a74021303210a395a253a543a043a062a352527121303210a3956084a253a543a35252712130321064a8a395a893a253a543a852a352a89152712130321064b8a395917390739753a25384718271534140313270213032105287a395978398738573817321738073985397535371437132717031 3 7 (93270368649903) box27956_9_gram8 box27956_9_gram9
private theorem box27956_9_gram7_checked : box27956_9_gram7.checkToFrom row27956Orientation.signs (fun _ => false) box27956_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box27956_9_gram7_run box27956_9_gram7_left_eq box27956_9_gram7_right_eq box27956_9_gram8_checked box27956_9_gram9_checked

def box27956_9_gram5 : Tree 12 := .split 9 0x85713210a395437597838173217398535371 3 7 (84057224879733) box27956_9_gram6 box27956_9_gram7
private theorem box27956_9_gram5_checked : box27956_9_gram5.checkToFrom row27956Orientation.signs (fun _ => false) box27956_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box27956_9_gram5_run box27956_9_gram5_left_eq box27956_9_gram5_right_eq box27956_9_gram6_checked box27956_9_gram7_checked

def box27956_9_gram1 : Tree 12 := .split 2 0x97b89853 3 7 (65630937339392) box27956_9_gram2 box27956_9_gram5
private theorem box27956_9_gram1_checked : box27956_9_gram1.checkToFrom row27956Orientation.signs (fun _ => false) box27956_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27956_9_gram1_run box27956_9_gram1_left_eq box27956_9_gram1_right_eq box27956_9_gram2_checked box27956_9_gram5_checked

private def box27956_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_9_gram0_right.bind (run row27956Orientation.signs 32 0x42a992a5a2959475a574a7939783928398739573827397539453a352a742537152714271732121303210a395a2959783928382714251732121305310321098759783217397539253504343713271))).map Grid.toRows)
private def box27956_9_gram10_run0 : Option (Grid 12) := box27956_9_gram10_run0Rows.map Grid.ofRows
private theorem box27956_9_gram10_run0_eq : (box27956_9_gram0_right.bind (run row27956Orientation.signs 32 0x42a992a5a2959475a574a7939783928398739573827397539453a352a742537152714271732121303210a395a2959783928382714251732121305310321098759783217397539253504343713271)) = box27956_9_gram10_run0 := by decide +kernel

private def box27956_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_9_gram10_run0.bind (run row27956Orientation.signs 7 0x42a992a5a2959475a574a7939783))).map Grid.toRows)
private def box27956_9_gram10_run32 : Option (Grid 12) := box27956_9_gram10_run32Rows.map Grid.ofRows
private theorem box27956_9_gram10_run32_eq : (box27956_9_gram10_run0.bind (run row27956Orientation.signs 7 0x42a992a5a2959475a574a7939783)) = box27956_9_gram10_run32 := by decide +kernel

private theorem box27956_9_gram10_run : box27956_9_gram0_right.bind (run row27956Orientation.signs 39 0x42a992a5a2959475a574a7939783928398739573827397539453a352a742537152714271732121303210a395a2959783928382714251732121305310321098759783217397539253504343713271) = box27956_9_gram10_run32 :=
  run_from_eq row27956Orientation.signs 32 7 0x42a992a5a2959475a574a7939783928398739573827397539453a352a742537152714271732121303210a395a2959783928382714251732121305310321098759783217397539253504343713271 box27956_9_gram10_run0_eq (box27956_9_gram10_run32_eq)

def box27956_9_gram10 : Tree 12 := .close 39 0x42a992a5a2959475a574a7939783928398739573827397539453a352a742537152714271732121303210a395a2959783928382714251732121305310321098759783217397539253504343713271
private theorem box27956_9_gram10_checked : box27956_9_gram10.checkToFrom row27956Orientation.signs (fun _ => false) box27956_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box27956_9_gram10_run (by decide +kernel)

def box27956_9_gram0 : Tree 12 := .split 11 0x735432105021215098b1b781857143718271b0518541 3 7 (102483512420074) box27956_9_gram1 box27956_9_gram10
private theorem box27956_9_gram0_checked : box27956_9_gram0.checkToFrom row27956Orientation.signs (fun _ => false) box27956_9_start = true :=
  Tree.checkToFrom_split_eq box27956_9_gram0_run box27956_9_gram0_left_eq box27956_9_gram0_right_eq box27956_9_gram1_checked box27956_9_gram10_checked

def box27956_9 : CoherenceTree 12 := .box box27956_9_gram0

theorem box27956_9_checked : box27956_9.withAngles row27956Pattern row27956Orientation.signs row27956Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27956Pattern) (s := row27956Orientation.signs) (cuts := row27956Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27956_9_gram0)
    box27956_9_start_eq box27956_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
