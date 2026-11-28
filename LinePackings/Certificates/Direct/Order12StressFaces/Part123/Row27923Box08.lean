module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27923 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27923_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27923Pattern row27923Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box27923_8_start : Option (Grid 12) := box27923_8_startRows.map Grid.ofRows
private theorem box27923_8_start_eq : (some (angleStart row27923Pattern row27923Cuts (206743370393976, 207112806300908))) = box27923_8_start := by decide +kernel

private def box27923_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_8_start.bind (run row27923Orientation.signs 5 0x321071902150b1527052))).map Grid.toRows)
private def box27923_8_gram0_run0 : Option (Grid 12) := box27923_8_gram0_run0Rows.map Grid.ofRows
private theorem box27923_8_gram0_run0_eq : (box27923_8_start.bind (run row27923Orientation.signs 5 0x321071902150b1527052)) = box27923_8_gram0_run0 := by decide +kernel

private theorem box27923_8_gram0_run : box27923_8_start.bind (run row27923Orientation.signs 5 0x321071902150b1527052) = box27923_8_gram0_run0 :=
  box27923_8_gram0_run0_eq

private def box27923_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_8_gram0_run0 0 0 1 7 (-113977779481369) false).map Grid.toRows)
private def box27923_8_gram0_left : Option (Grid 12) := box27923_8_gram0_leftRows.map Grid.ofRows
private theorem box27923_8_gram0_left_eq : splitChild? row27923Orientation.signs box27923_8_gram0_run0 0 0 1 7 (-113977779481369) false = box27923_8_gram0_left := by decide +kernel

private def box27923_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_8_gram0_run0 0 0 1 7 (-113977779481369) true).map Grid.toRows)
private def box27923_8_gram0_right : Option (Grid 12) := box27923_8_gram0_rightRows.map Grid.ofRows
private theorem box27923_8_gram0_right_eq : splitChild? row27923Orientation.signs box27923_8_gram0_run0 0 0 1 7 (-113977779481369) true = box27923_8_gram0_right := by decide +kernel

private def box27923_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_8_gram0_left.bind (run row27923Orientation.signs 20 0xb38282b1b281b23121303210b17521b3b15232b1b2312130321032b8b28771b521b5b175b7818271))).map Grid.toRows)
private def box27923_8_gram1_run0 : Option (Grid 12) := box27923_8_gram1_run0Rows.map Grid.ofRows
private theorem box27923_8_gram1_run0_eq : (box27923_8_gram0_left.bind (run row27923Orientation.signs 20 0xb38282b1b281b23121303210b17521b3b15232b1b2312130321032b8b28771b521b5b175b7818271)) = box27923_8_gram1_run0 := by decide +kernel

private theorem box27923_8_gram1_run : box27923_8_gram0_left.bind (run row27923Orientation.signs 20 0xb38282b1b281b23121303210b17521b3b15232b1b2312130321032b8b28771b521b5b175b7818271) = box27923_8_gram1_run0 :=
  box27923_8_gram1_run0_eq

def box27923_8_gram1 : Tree 12 := .close 20 0xb38282b1b281b23121303210b17521b3b15232b1b2312130321032b8b28771b521b5b175b7818271
private theorem box27923_8_gram1_checked : box27923_8_gram1.checkToFrom row27923Orientation.signs (fun _ => false) box27923_8_gram0_left = true :=
  Tree.checkToFrom_close_eq box27923_8_gram1_run (by decide +kernel)

private theorem box27923_8_gram2_run : box27923_8_gram0_right.bind (run row27923Orientation.signs 0 0x0) = box27923_8_gram0_right :=
  run_from_zero row27923Orientation.signs 0 box27923_8_gram0_right

private def box27923_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_8_gram0_right 0 0 3 7 (116833522949415) false).map Grid.toRows)
private def box27923_8_gram2_left : Option (Grid 12) := box27923_8_gram2_leftRows.map Grid.ofRows
private theorem box27923_8_gram2_left_eq : splitChild? row27923Orientation.signs box27923_8_gram0_right 0 0 3 7 (116833522949415) false = box27923_8_gram2_left := by decide +kernel

private def box27923_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_8_gram0_right 0 0 3 7 (116833522949415) true).map Grid.toRows)
private def box27923_8_gram2_right : Option (Grid 12) := box27923_8_gram2_rightRows.map Grid.ofRows
private theorem box27923_8_gram2_right_eq : splitChild? row27923Orientation.signs box27923_8_gram0_right 0 0 3 7 (116833522949415) true = box27923_8_gram2_right := by decide +kernel

private theorem box27923_8_gram3_run : box27923_8_gram2_left.bind (run row27923Orientation.signs 0 0x0) = box27923_8_gram2_left :=
  run_from_zero row27923Orientation.signs 0 box27923_8_gram2_left

private def box27923_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_8_gram2_left 0 0 1 7 (-68104406939731) false).map Grid.toRows)
private def box27923_8_gram3_left : Option (Grid 12) := box27923_8_gram3_leftRows.map Grid.ofRows
private theorem box27923_8_gram3_left_eq : splitChild? row27923Orientation.signs box27923_8_gram2_left 0 0 1 7 (-68104406939731) false = box27923_8_gram3_left := by decide +kernel

private def box27923_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_8_gram2_left 0 0 1 7 (-68104406939731) true).map Grid.toRows)
private def box27923_8_gram3_right : Option (Grid 12) := box27923_8_gram3_rightRows.map Grid.ofRows
private theorem box27923_8_gram3_right_eq : splitChild? row27923Orientation.signs box27923_8_gram2_left 0 0 1 7 (-68104406939731) true = box27923_8_gram3_right := by decide +kernel

private def box27923_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_8_gram3_left.bind (run row27923Orientation.signs 1 0x8271))).map Grid.toRows)
private def box27923_8_gram4_run0 : Option (Grid 12) := box27923_8_gram4_run0Rows.map Grid.ofRows
private theorem box27923_8_gram4_run0_eq : (box27923_8_gram3_left.bind (run row27923Orientation.signs 1 0x8271)) = box27923_8_gram4_run0 := by decide +kernel

private theorem box27923_8_gram4_run : box27923_8_gram3_left.bind (run row27923Orientation.signs 1 0x8271) = box27923_8_gram4_run0 :=
  box27923_8_gram4_run0_eq

private def box27923_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_8_gram4_run0 0 0 3 7 (71693881273668) false).map Grid.toRows)
private def box27923_8_gram4_left : Option (Grid 12) := box27923_8_gram4_leftRows.map Grid.ofRows
private theorem box27923_8_gram4_left_eq : splitChild? row27923Orientation.signs box27923_8_gram4_run0 0 0 3 7 (71693881273668) false = box27923_8_gram4_left := by decide +kernel

private def box27923_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_8_gram4_run0 0 0 3 7 (71693881273668) true).map Grid.toRows)
private def box27923_8_gram4_right : Option (Grid 12) := box27923_8_gram4_rightRows.map Grid.ofRows
private theorem box27923_8_gram4_right_eq : splitChild? row27923Orientation.signs box27923_8_gram4_run0 0 0 3 7 (71693881273668) true = box27923_8_gram4_right := by decide +kernel

private def box27923_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_8_gram4_left.bind (run row27923Orientation.signs 7 0xb73171b5b17373b8b175b783b753))).map Grid.toRows)
private def box27923_8_gram5_run0 : Option (Grid 12) := box27923_8_gram5_run0Rows.map Grid.ofRows
private theorem box27923_8_gram5_run0_eq : (box27923_8_gram4_left.bind (run row27923Orientation.signs 7 0xb73171b5b17373b8b175b783b753)) = box27923_8_gram5_run0 := by decide +kernel

private theorem box27923_8_gram5_run : box27923_8_gram4_left.bind (run row27923Orientation.signs 7 0xb73171b5b17373b8b175b783b753) = box27923_8_gram5_run0 :=
  box27923_8_gram5_run0_eq

def box27923_8_gram5 : Tree 12 := .close 7 0xb73171b5b17373b8b175b783b753
private theorem box27923_8_gram5_checked : box27923_8_gram5.checkToFrom row27923Orientation.signs (fun _ => false) box27923_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box27923_8_gram5_run (by decide +kernel)

private theorem box27923_8_gram6_run : box27923_8_gram4_right.bind (run row27923Orientation.signs 0 0x0) = box27923_8_gram4_right :=
  run_from_zero row27923Orientation.signs 0 box27923_8_gram4_right

private def box27923_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_8_gram4_right 0 0 1 7 (-91041093210550) false).map Grid.toRows)
private def box27923_8_gram6_left : Option (Grid 12) := box27923_8_gram6_leftRows.map Grid.ofRows
private theorem box27923_8_gram6_left_eq : splitChild? row27923Orientation.signs box27923_8_gram4_right 0 0 1 7 (-91041093210550) false = box27923_8_gram6_left := by decide +kernel

private def box27923_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_8_gram4_right 0 0 1 7 (-91041093210550) true).map Grid.toRows)
private def box27923_8_gram6_right : Option (Grid 12) := box27923_8_gram6_rightRows.map Grid.ofRows
private theorem box27923_8_gram6_right_eq : splitChild? row27923Orientation.signs box27923_8_gram4_right 0 0 1 7 (-91041093210550) true = box27923_8_gram6_right := by decide +kernel

private def box27923_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_8_gram6_left.bind (run row27923Orientation.signs 21 0x70324251b051852153215021321092838273504321303210213032102130321021305471437182713271))).map Grid.toRows)
private def box27923_8_gram7_run0 : Option (Grid 12) := box27923_8_gram7_run0Rows.map Grid.ofRows
private theorem box27923_8_gram7_run0_eq : (box27923_8_gram6_left.bind (run row27923Orientation.signs 21 0x70324251b051852153215021321092838273504321303210213032102130321021305471437182713271)) = box27923_8_gram7_run0 := by decide +kernel

private theorem box27923_8_gram7_run : box27923_8_gram6_left.bind (run row27923Orientation.signs 21 0x70324251b051852153215021321092838273504321303210213032102130321021305471437182713271) = box27923_8_gram7_run0 :=
  box27923_8_gram7_run0_eq

private def box27923_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_8_gram7_run0 0 0 3 7 (94263702111541) false).map Grid.toRows)
private def box27923_8_gram7_left : Option (Grid 12) := box27923_8_gram7_leftRows.map Grid.ofRows
private theorem box27923_8_gram7_left_eq : splitChild? row27923Orientation.signs box27923_8_gram7_run0 0 0 3 7 (94263702111541) false = box27923_8_gram7_left := by decide +kernel

private def box27923_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_8_gram7_run0 0 0 3 7 (94263702111541) true).map Grid.toRows)
private def box27923_8_gram7_right : Option (Grid 12) := box27923_8_gram7_rightRows.map Grid.ofRows
private theorem box27923_8_gram7_right_eq : splitChild? row27923Orientation.signs box27923_8_gram7_run0 0 0 3 7 (94263702111541) true = box27923_8_gram7_right := by decide +kernel

private def box27923_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_8_gram7_left.bind (run row27923Orientation.signs 31 0xb175b783b152605250b1b231b031b398b175b783b973b398b973b152b398b97365b29172b231b398b175b783b283b9739273b398b7839783b973b073b753))).map Grid.toRows)
private def box27923_8_gram8_run0 : Option (Grid 12) := box27923_8_gram8_run0Rows.map Grid.ofRows
private theorem box27923_8_gram8_run0_eq : (box27923_8_gram7_left.bind (run row27923Orientation.signs 31 0xb175b783b152605250b1b231b031b398b175b783b973b398b973b152b398b97365b29172b231b398b175b783b283b9739273b398b7839783b973b073b753)) = box27923_8_gram8_run0 := by decide +kernel

private theorem box27923_8_gram8_run : box27923_8_gram7_left.bind (run row27923Orientation.signs 31 0xb175b783b152605250b1b231b031b398b175b783b973b398b973b152b398b97365b29172b231b398b175b783b283b9739273b398b7839783b973b073b753) = box27923_8_gram8_run0 :=
  box27923_8_gram8_run0_eq

private def box27923_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_8_gram8_run0 0 0 1 7 (-102509436345960) false).map Grid.toRows)
private def box27923_8_gram8_left : Option (Grid 12) := box27923_8_gram8_leftRows.map Grid.ofRows
private theorem box27923_8_gram8_left_eq : splitChild? row27923Orientation.signs box27923_8_gram8_run0 0 0 1 7 (-102509436345960) false = box27923_8_gram8_left := by decide +kernel

private def box27923_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_8_gram8_run0 0 0 1 7 (-102509436345960) true).map Grid.toRows)
private def box27923_8_gram8_right : Option (Grid 12) := box27923_8_gram8_rightRows.map Grid.ofRows
private theorem box27923_8_gram8_right_eq : splitChild? row27923Orientation.signs box27923_8_gram8_run0 0 0 1 7 (-102509436345960) true = box27923_8_gram8_right := by decide +kernel

private def box27923_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_8_gram8_left.bind (run row27923Orientation.signs 32 0x926596a495b365b394b364b3b98363b2635232b1b4815271b231b3215321945043502130321095b843b8b475b17565b3b283928321736352857154718271527132716320))).map Grid.toRows)
private def box27923_8_gram9_run0 : Option (Grid 12) := box27923_8_gram9_run0Rows.map Grid.ofRows
private theorem box27923_8_gram9_run0_eq : (box27923_8_gram8_left.bind (run row27923Orientation.signs 32 0x926596a495b365b394b364b3b98363b2635232b1b4815271b231b3215321945043502130321095b843b8b475b17565b3b283928321736352857154718271527132716320)) = box27923_8_gram9_run0 := by decide +kernel

private def box27923_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_8_gram9_run0.bind (run row27923Orientation.signs 2 0x926596a4))).map Grid.toRows)
private def box27923_8_gram9_run32 : Option (Grid 12) := box27923_8_gram9_run32Rows.map Grid.ofRows
private theorem box27923_8_gram9_run32_eq : (box27923_8_gram9_run0.bind (run row27923Orientation.signs 2 0x926596a4)) = box27923_8_gram9_run32 := by decide +kernel

private theorem box27923_8_gram9_run : box27923_8_gram8_left.bind (run row27923Orientation.signs 34 0x926596a495b365b394b364b3b98363b2635232b1b4815271b231b3215321945043502130321095b843b8b475b17565b3b283928321736352857154718271527132716320) = box27923_8_gram9_run32 :=
  run_from_eq row27923Orientation.signs 32 2 0x926596a495b365b394b364b3b98363b2635232b1b4815271b231b3215321945043502130321095b843b8b475b17565b3b283928321736352857154718271527132716320 box27923_8_gram9_run0_eq (box27923_8_gram9_run32_eq)

def box27923_8_gram9 : Tree 12 := .close 34 0x926596a495b365b394b364b3b98363b2635232b1b4815271b231b3215321945043502130321095b843b8b475b17565b3b283928321736352857154718271527132716320
private theorem box27923_8_gram9_checked : box27923_8_gram9.checkToFrom row27923Orientation.signs (fun _ => false) box27923_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box27923_8_gram9_run (by decide +kernel)

private def box27923_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_8_gram8_right.bind (run row27923Orientation.signs 32 0x429792b694a6b296926596a465b364b3b973965263525341b23164a995b894b843b8b39892b694a6b475b17565b364b3b783b973b75396526352b152857184715341b23195b843b8b39892b6b475b17565b38193b783b283b9739573b753635285715341b231965095b843b891b8b3986095b475b17565b38193b783b97395738573b753635250b185715341b031965095b843b891b8b398b475b17565b38193b783b9738573b75385715341632091b8b3988193b97391739073b7536352605250b154715371437152714271b03170314350))).map Grid.toRows)
private def box27923_8_gram10_run0 : Option (Grid 12) := box27923_8_gram10_run0Rows.map Grid.ofRows
private theorem box27923_8_gram10_run0_eq : (box27923_8_gram8_right.bind (run row27923Orientation.signs 32 0x429792b694a6b296926596a465b364b3b973965263525341b23164a995b894b843b8b39892b694a6b475b17565b364b3b783b973b75396526352b152857184715341b23195b843b8b39892b6b475b17565b38193b783b283b9739573b753635285715341b231965095b843b891b8b3986095b475b17565b38193b783b97395738573b753635250b185715341b031965095b843b891b8b398b475b17565b38193b783b9738573b75385715341632091b8b3988193b97391739073b7536352605250b154715371437152714271b03170314350)) = box27923_8_gram10_run0 := by decide +kernel

private def box27923_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_8_gram10_run0.bind (run row27923Orientation.signs 32 0x429792b694a6b296926596a465b364b3b973965263525341b23164a995b894b843b8b39892b694a6b475b17565b364b3b783b973b75396526352b152857184715341b23195b843b8b39892b6b475b17565b38193b783b283b9739573b753635285715341b231965095b843b891b8b3986095b475b17565b38193b783b97395738573b753635250b185715341b031965095b8))).map Grid.toRows)
private def box27923_8_gram10_run32 : Option (Grid 12) := box27923_8_gram10_run32Rows.map Grid.ofRows
private theorem box27923_8_gram10_run32_eq : (box27923_8_gram10_run0.bind (run row27923Orientation.signs 32 0x429792b694a6b296926596a465b364b3b973965263525341b23164a995b894b843b8b39892b694a6b475b17565b364b3b783b973b75396526352b152857184715341b23195b843b8b39892b6b475b17565b38193b783b283b9739573b753635285715341b231965095b843b891b8b3986095b475b17565b38193b783b97395738573b753635250b185715341b031965095b8)) = box27923_8_gram10_run32 := by decide +kernel

private def box27923_8_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_8_gram10_run32.bind (run row27923Orientation.signs 32 0x429792b694a6b296926596a465b364b3b973965263525341b23164a995b894b843b8b39892b694a6b475b17565b364b3b783b973b75396526352b152857184715341b23195b843b8b39892b6b475b17565b3))).map Grid.toRows)
private def box27923_8_gram10_run64 : Option (Grid 12) := box27923_8_gram10_run64Rows.map Grid.ofRows
private theorem box27923_8_gram10_run64_eq : (box27923_8_gram10_run32.bind (run row27923Orientation.signs 32 0x429792b694a6b296926596a465b364b3b973965263525341b23164a995b894b843b8b39892b694a6b475b17565b364b3b783b973b75396526352b152857184715341b23195b843b8b39892b6b475b17565b3)) = box27923_8_gram10_run64 := by decide +kernel

private def box27923_8_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_8_gram10_run64.bind (run row27923Orientation.signs 9 0x429792b694a6b296926596a465b364b3b973))).map Grid.toRows)
private def box27923_8_gram10_run96 : Option (Grid 12) := box27923_8_gram10_run96Rows.map Grid.ofRows
private theorem box27923_8_gram10_run96_eq : (box27923_8_gram10_run64.bind (run row27923Orientation.signs 9 0x429792b694a6b296926596a465b364b3b973)) = box27923_8_gram10_run96 := by decide +kernel

private theorem box27923_8_gram10_run : box27923_8_gram8_right.bind (run row27923Orientation.signs 105 0x429792b694a6b296926596a465b364b3b973965263525341b23164a995b894b843b8b39892b694a6b475b17565b364b3b783b973b75396526352b152857184715341b23195b843b8b39892b6b475b17565b38193b783b283b9739573b753635285715341b231965095b843b891b8b3986095b475b17565b38193b783b97395738573b753635250b185715341b031965095b843b891b8b398b475b17565b38193b783b9738573b75385715341632091b8b3988193b97391739073b7536352605250b154715371437152714271b03170314350) = box27923_8_gram10_run96 :=
  run_from_eq row27923Orientation.signs 32 73 0x429792b694a6b296926596a465b364b3b973965263525341b23164a995b894b843b8b39892b694a6b475b17565b364b3b783b973b75396526352b152857184715341b23195b843b8b39892b6b475b17565b38193b783b283b9739573b753635285715341b231965095b843b891b8b3986095b475b17565b38193b783b97395738573b753635250b185715341b031965095b843b891b8b398b475b17565b38193b783b9738573b75385715341632091b8b3988193b97391739073b7536352605250b154715371437152714271b03170314350 box27923_8_gram10_run0_eq (run_from_eq row27923Orientation.signs 32 41 0x429792b694a6b296926596a465b364b3b973965263525341b23164a995b894b843b8b39892b694a6b475b17565b364b3b783b973b75396526352b152857184715341b23195b843b8b39892b6b475b17565b38193b783b283b9739573b753635285715341b231965095b843b891b8b3986095b475b17565b38193b783b97395738573b753635250b185715341b031965095b8 box27923_8_gram10_run32_eq (run_from_eq row27923Orientation.signs 32 9 0x429792b694a6b296926596a465b364b3b973965263525341b23164a995b894b843b8b39892b694a6b475b17565b364b3b783b973b75396526352b152857184715341b23195b843b8b39892b6b475b17565b3 box27923_8_gram10_run64_eq (box27923_8_gram10_run96_eq)))

def box27923_8_gram10 : Tree 12 := .close 105 0x429792b694a6b296926596a465b364b3b973965263525341b23164a995b894b843b8b39892b694a6b475b17565b364b3b783b973b75396526352b152857184715341b23195b843b8b39892b6b475b17565b38193b783b283b9739573b753635285715341b231965095b843b891b8b3986095b475b17565b38193b783b97395738573b753635250b185715341b031965095b843b891b8b398b475b17565b38193b783b9738573b75385715341632091b8b3988193b97391739073b7536352605250b154715371437152714271b03170314350
private theorem box27923_8_gram10_checked : box27923_8_gram10.checkToFrom row27923Orientation.signs (fun _ => false) box27923_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box27923_8_gram10_run (by decide +kernel)

def box27923_8_gram8 : Tree 12 := .split 31 0xb175b783b152605250b1b231b031b398b175b783b973b398b973b152b398b97365b29172b231b398b175b783b283b9739273b398b7839783b973b073b753 1 7 (-102509436345960) box27923_8_gram9 box27923_8_gram10
private theorem box27923_8_gram8_checked : box27923_8_gram8.checkToFrom row27923Orientation.signs (fun _ => false) box27923_8_gram7_left = true :=
  Tree.checkToFrom_split_eq box27923_8_gram8_run box27923_8_gram8_left_eq box27923_8_gram8_right_eq box27923_8_gram9_checked box27923_8_gram10_checked

private def box27923_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_8_gram7_right.bind (run row27923Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27923_8_gram11_run0 : Option (Grid 12) := box27923_8_gram11_run0Rows.map Grid.ofRows
private theorem box27923_8_gram11_run0_eq : (box27923_8_gram7_right.bind (run row27923Orientation.signs 2 0x31203271)) = box27923_8_gram11_run0 := by decide +kernel

private theorem box27923_8_gram11_run : box27923_8_gram7_right.bind (run row27923Orientation.signs 2 0x31203271) = box27923_8_gram11_run0 :=
  box27923_8_gram11_run0_eq

def box27923_8_gram11 : Tree 12 := .close 2 0x31203271
private theorem box27923_8_gram11_checked : box27923_8_gram11.checkToFrom row27923Orientation.signs (fun _ => false) box27923_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box27923_8_gram11_run (by decide +kernel)

def box27923_8_gram7 : Tree 12 := .split 21 0x70324251b051852153215021321092838273504321303210213032102130321021305471437182713271 3 7 (94263702111541) box27923_8_gram8 box27923_8_gram11
private theorem box27923_8_gram7_checked : box27923_8_gram7.checkToFrom row27923Orientation.signs (fun _ => false) box27923_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box27923_8_gram7_run box27923_8_gram7_left_eq box27923_8_gram7_right_eq box27923_8_gram8_checked box27923_8_gram11_checked

private def box27923_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_8_gram6_right.bind (run row27923Orientation.signs 2 0x85415471))).map Grid.toRows)
private def box27923_8_gram12_run0 : Option (Grid 12) := box27923_8_gram12_run0Rows.map Grid.ofRows
private theorem box27923_8_gram12_run0_eq : (box27923_8_gram6_right.bind (run row27923Orientation.signs 2 0x85415471)) = box27923_8_gram12_run0 := by decide +kernel

private theorem box27923_8_gram12_run : box27923_8_gram6_right.bind (run row27923Orientation.signs 2 0x85415471) = box27923_8_gram12_run0 :=
  box27923_8_gram12_run0_eq

private def box27923_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_8_gram12_run0 0 0 3 7 (94263702111541) false).map Grid.toRows)
private def box27923_8_gram12_left : Option (Grid 12) := box27923_8_gram12_leftRows.map Grid.ofRows
private theorem box27923_8_gram12_left_eq : splitChild? row27923Orientation.signs box27923_8_gram12_run0 0 0 3 7 (94263702111541) false = box27923_8_gram12_left := by decide +kernel

private def box27923_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_8_gram12_run0 0 0 3 7 (94263702111541) true).map Grid.toRows)
private def box27923_8_gram12_right : Option (Grid 12) := box27923_8_gram12_rightRows.map Grid.ofRows
private theorem box27923_8_gram12_right_eq : splitChild? row27923Orientation.signs box27923_8_gram12_run0 0 0 3 7 (94263702111541) true = box27923_8_gram12_right := by decide +kernel

private def box27923_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_8_gram12_left.bind (run row27923Orientation.signs 12 0xb398b973b398b783b973b39897839283b9738273b7535371))).map Grid.toRows)
private def box27923_8_gram13_run0 : Option (Grid 12) := box27923_8_gram13_run0Rows.map Grid.ofRows
private theorem box27923_8_gram13_run0_eq : (box27923_8_gram12_left.bind (run row27923Orientation.signs 12 0xb398b973b398b783b973b39897839283b9738273b7535371)) = box27923_8_gram13_run0 := by decide +kernel

private theorem box27923_8_gram13_run : box27923_8_gram12_left.bind (run row27923Orientation.signs 12 0xb398b973b398b783b973b39897839283b9738273b7535371) = box27923_8_gram13_run0 :=
  box27923_8_gram13_run0_eq

private def box27923_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_8_gram13_run0 0 0 1 7 (-79572750075141) false).map Grid.toRows)
private def box27923_8_gram13_left : Option (Grid 12) := box27923_8_gram13_leftRows.map Grid.ofRows
private theorem box27923_8_gram13_left_eq : splitChild? row27923Orientation.signs box27923_8_gram13_run0 0 0 1 7 (-79572750075141) false = box27923_8_gram13_left := by decide +kernel

private def box27923_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_8_gram13_run0 0 0 1 7 (-79572750075141) true).map Grid.toRows)
private def box27923_8_gram13_right : Option (Grid 12) := box27923_8_gram13_rightRows.map Grid.ofRows
private theorem box27923_8_gram13_right_eq : splitChild? row27923Orientation.signs box27923_8_gram13_run0 0 0 1 7 (-79572750075141) true = box27923_8_gram13_right := by decide +kernel

private def box27923_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_8_gram13_left.bind (run row27923Orientation.signs 32 0x21a991b832b7a2b6b2a6b175a184a1748193b783b27392739173ba43a35232b1a791a2818471437192712130321073b891b8b398a2b6b2a6a395a295a574a1748193b9739573b27392738273b753ba43a891a791a281927153412130321095b891b8b398a398b475b175a784a184a1748193b7839783b973a891a79185718471437132712130321073b891b8b398a897a184a1748193b753a791847153412130321091b8b175a184a1748193b783b973a7918471437121303210a174a791213091b8b398b175a194b7839783b973917381739471327194b873b891b8b398b475b175a184b783b973b75384715341b398b783b97391738173437173b8b398b783b973b75353414371b3984375b783b973b75354715371))).map Grid.toRows)
private def box27923_8_gram14_run0 : Option (Grid 12) := box27923_8_gram14_run0Rows.map Grid.ofRows
private theorem box27923_8_gram14_run0_eq : (box27923_8_gram13_left.bind (run row27923Orientation.signs 32 0x21a991b832b7a2b6b2a6b175a184a1748193b783b27392739173ba43a35232b1a791a2818471437192712130321073b891b8b398a2b6b2a6a395a295a574a1748193b9739573b27392738273b753ba43a891a791a281927153412130321095b891b8b398a398b475b175a784a184a1748193b7839783b973a891a79185718471437132712130321073b891b8b398a897a184a1748193b753a791847153412130321091b8b175a184a1748193b783b973a7918471437121303210a174a791213091b8b398b175a194b7839783b973917381739471327194b873b891b8b398b475b175a184b783b973b75384715341b398b783b97391738173437173b8b398b783b973b75353414371b3984375b783b973b75354715371)) = box27923_8_gram14_run0 := by decide +kernel

private def box27923_8_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_8_gram14_run0.bind (run row27923Orientation.signs 32 0x21a991b832b7a2b6b2a6b175a184a1748193b783b27392739173ba43a35232b1a791a2818471437192712130321073b891b8b398a2b6b2a6a395a295a574a1748193b9739573b27392738273b753ba43a891a791a281927153412130321095b891b8b398a398b475b175a784a184a1748193b7839783b973a891a79185718471437132712130321073b891b8b398a897a184a1748193b753a791847153412130321091b8b175a184a1748193b783b973a7918471437121303210a174a791213091b8b398b175a194b7839783b9739173817394713271))).map Grid.toRows)
private def box27923_8_gram14_run32 : Option (Grid 12) := box27923_8_gram14_run32Rows.map Grid.ofRows
private theorem box27923_8_gram14_run32_eq : (box27923_8_gram14_run0.bind (run row27923Orientation.signs 32 0x21a991b832b7a2b6b2a6b175a184a1748193b783b27392739173ba43a35232b1a791a2818471437192712130321073b891b8b398a2b6b2a6a395a295a574a1748193b9739573b27392738273b753ba43a891a791a281927153412130321095b891b8b398a398b475b175a784a184a1748193b7839783b973a891a79185718471437132712130321073b891b8b398a897a184a1748193b753a791847153412130321091b8b175a184a1748193b783b973a7918471437121303210a174a791213091b8b398b175a194b7839783b9739173817394713271)) = box27923_8_gram14_run32 := by decide +kernel

private def box27923_8_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_8_gram14_run32.bind (run row27923Orientation.signs 32 0x21a991b832b7a2b6b2a6b175a184a1748193b783b27392739173ba43a35232b1a791a2818471437192712130321073b891b8b398a2b6b2a6a395a295a574a1748193b9739573b27392738273b753ba43a891a791a281927153412130321095b891b8b398a398b475b175a784a184a1748193b7839783b973a891a79185718471437132712130321073b891b8b398a897a184a1748193))).map Grid.toRows)
private def box27923_8_gram14_run64 : Option (Grid 12) := box27923_8_gram14_run64Rows.map Grid.ofRows
private theorem box27923_8_gram14_run64_eq : (box27923_8_gram14_run32.bind (run row27923Orientation.signs 32 0x21a991b832b7a2b6b2a6b175a184a1748193b783b27392739173ba43a35232b1a791a2818471437192712130321073b891b8b398a2b6b2a6a395a295a574a1748193b9739573b27392738273b753ba43a891a791a281927153412130321095b891b8b398a398b475b175a784a184a1748193b7839783b973a891a79185718471437132712130321073b891b8b398a897a184a1748193)) = box27923_8_gram14_run64 := by decide +kernel

private def box27923_8_gram14_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_8_gram14_run64.bind (run row27923Orientation.signs 32 0x21a991b832b7a2b6b2a6b175a184a1748193b783b27392739173ba43a35232b1a791a2818471437192712130321073b891b8b398a2b6b2a6a395a295a574a1748193b9739573b27392738273b753ba43a891a791a281))).map Grid.toRows)
private def box27923_8_gram14_run96 : Option (Grid 12) := box27923_8_gram14_run96Rows.map Grid.ofRows
private theorem box27923_8_gram14_run96_eq : (box27923_8_gram14_run64.bind (run row27923Orientation.signs 32 0x21a991b832b7a2b6b2a6b175a184a1748193b783b27392739173ba43a35232b1a791a2818471437192712130321073b891b8b398a2b6b2a6a395a295a574a1748193b9739573b27392738273b753ba43a891a791a281)) = box27923_8_gram14_run96 := by decide +kernel

private def box27923_8_gram14_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_8_gram14_run96.bind (run row27923Orientation.signs 11 0x21a991b832b7a2b6b2a6b175a184a1748193b783b273))).map Grid.toRows)
private def box27923_8_gram14_run128 : Option (Grid 12) := box27923_8_gram14_run128Rows.map Grid.ofRows
private theorem box27923_8_gram14_run128_eq : (box27923_8_gram14_run96.bind (run row27923Orientation.signs 11 0x21a991b832b7a2b6b2a6b175a184a1748193b783b273)) = box27923_8_gram14_run128 := by decide +kernel

private theorem box27923_8_gram14_run : box27923_8_gram13_left.bind (run row27923Orientation.signs 139 0x21a991b832b7a2b6b2a6b175a184a1748193b783b27392739173ba43a35232b1a791a2818471437192712130321073b891b8b398a2b6b2a6a395a295a574a1748193b9739573b27392738273b753ba43a891a791a281927153412130321095b891b8b398a398b475b175a784a184a1748193b7839783b973a891a79185718471437132712130321073b891b8b398a897a184a1748193b753a791847153412130321091b8b175a184a1748193b783b973a7918471437121303210a174a791213091b8b398b175a194b7839783b973917381739471327194b873b891b8b398b475b175a184b783b973b75384715341b398b783b97391738173437173b8b398b783b973b75353414371b3984375b783b973b75354715371) = box27923_8_gram14_run128 :=
  run_from_eq row27923Orientation.signs 32 107 0x21a991b832b7a2b6b2a6b175a184a1748193b783b27392739173ba43a35232b1a791a2818471437192712130321073b891b8b398a2b6b2a6a395a295a574a1748193b9739573b27392738273b753ba43a891a791a281927153412130321095b891b8b398a398b475b175a784a184a1748193b7839783b973a891a79185718471437132712130321073b891b8b398a897a184a1748193b753a791847153412130321091b8b175a184a1748193b783b973a7918471437121303210a174a791213091b8b398b175a194b7839783b973917381739471327194b873b891b8b398b475b175a184b783b973b75384715341b398b783b97391738173437173b8b398b783b973b75353414371b3984375b783b973b75354715371 box27923_8_gram14_run0_eq (run_from_eq row27923Orientation.signs 32 75 0x21a991b832b7a2b6b2a6b175a184a1748193b783b27392739173ba43a35232b1a791a2818471437192712130321073b891b8b398a2b6b2a6a395a295a574a1748193b9739573b27392738273b753ba43a891a791a281927153412130321095b891b8b398a398b475b175a784a184a1748193b7839783b973a891a79185718471437132712130321073b891b8b398a897a184a1748193b753a791847153412130321091b8b175a184a1748193b783b973a7918471437121303210a174a791213091b8b398b175a194b7839783b9739173817394713271 box27923_8_gram14_run32_eq (run_from_eq row27923Orientation.signs 32 43 0x21a991b832b7a2b6b2a6b175a184a1748193b783b27392739173ba43a35232b1a791a2818471437192712130321073b891b8b398a2b6b2a6a395a295a574a1748193b9739573b27392738273b753ba43a891a791a281927153412130321095b891b8b398a398b475b175a784a184a1748193b7839783b973a891a79185718471437132712130321073b891b8b398a897a184a1748193 box27923_8_gram14_run64_eq (run_from_eq row27923Orientation.signs 32 11 0x21a991b832b7a2b6b2a6b175a184a1748193b783b27392739173ba43a35232b1a791a2818471437192712130321073b891b8b398a2b6b2a6a395a295a574a1748193b9739573b27392738273b753ba43a891a791a281 box27923_8_gram14_run96_eq (box27923_8_gram14_run128_eq))))

private def box27923_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_8_gram14_run128 0 0 3 7 (83641377295755) false).map Grid.toRows)
private def box27923_8_gram14_left : Option (Grid 12) := box27923_8_gram14_leftRows.map Grid.ofRows
private theorem box27923_8_gram14_left_eq : splitChild? row27923Orientation.signs box27923_8_gram14_run128 0 0 3 7 (83641377295755) false = box27923_8_gram14_left := by decide +kernel

private def box27923_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_8_gram14_run128 0 0 3 7 (83641377295755) true).map Grid.toRows)
private def box27923_8_gram14_right : Option (Grid 12) := box27923_8_gram14_rightRows.map Grid.ofRows
private theorem box27923_8_gram14_right_eq : splitChild? row27923Orientation.signs box27923_8_gram14_run128 0 0 3 7 (83641377295755) true = box27923_8_gram14_right := by decide +kernel

private def box27923_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_8_gram14_left.bind (run row27923Orientation.signs 1 0x3210))).map Grid.toRows)
private def box27923_8_gram15_run0 : Option (Grid 12) := box27923_8_gram15_run0Rows.map Grid.ofRows
private theorem box27923_8_gram15_run0_eq : (box27923_8_gram14_left.bind (run row27923Orientation.signs 1 0x3210)) = box27923_8_gram15_run0 := by decide +kernel

private theorem box27923_8_gram15_run : box27923_8_gram14_left.bind (run row27923Orientation.signs 1 0x3210) = box27923_8_gram15_run0 :=
  box27923_8_gram15_run0_eq

def box27923_8_gram15 : Tree 12 := .close 1 0x3210
private theorem box27923_8_gram15_checked : box27923_8_gram15.checkToFrom row27923Orientation.signs (fun _ => false) box27923_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box27923_8_gram15_run (by decide +kernel)

private def box27923_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_8_gram14_right.bind (run row27923Orientation.signs 1 0x3210))).map Grid.toRows)
private def box27923_8_gram16_run0 : Option (Grid 12) := box27923_8_gram16_run0Rows.map Grid.ofRows
private theorem box27923_8_gram16_run0_eq : (box27923_8_gram14_right.bind (run row27923Orientation.signs 1 0x3210)) = box27923_8_gram16_run0 := by decide +kernel

private theorem box27923_8_gram16_run : box27923_8_gram14_right.bind (run row27923Orientation.signs 1 0x3210) = box27923_8_gram16_run0 :=
  box27923_8_gram16_run0_eq

def box27923_8_gram16 : Tree 12 := .close 1 0x3210
private theorem box27923_8_gram16_checked : box27923_8_gram16.checkToFrom row27923Orientation.signs (fun _ => false) box27923_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box27923_8_gram16_run (by decide +kernel)

def box27923_8_gram14 : Tree 12 := .split 139 0x21a991b832b7a2b6b2a6b175a184a1748193b783b27392739173ba43a35232b1a791a2818471437192712130321073b891b8b398a2b6b2a6a395a295a574a1748193b9739573b27392738273b753ba43a891a791a281927153412130321095b891b8b398a398b475b175a784a184a1748193b7839783b973a891a79185718471437132712130321073b891b8b398a897a184a1748193b753a791847153412130321091b8b175a184a1748193b783b973a7918471437121303210a174a791213091b8b398b175a194b7839783b973917381739471327194b873b891b8b398b475b175a184b783b973b75384715341b398b783b97391738173437173b8b398b783b973b75353414371b3984375b783b973b75354715371 3 7 (83641377295755) box27923_8_gram15 box27923_8_gram16
private theorem box27923_8_gram14_checked : box27923_8_gram14.checkToFrom row27923Orientation.signs (fun _ => false) box27923_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box27923_8_gram14_run box27923_8_gram14_left_eq box27923_8_gram14_right_eq box27923_8_gram15_checked box27923_8_gram16_checked

private def box27923_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_8_gram13_right.bind (run row27923Orientation.signs 32 0x92a1a28192718271213032b7a2b6b2a6a174b7839783b273a253ba43a35232b1a791437121b073b8b398a2b6b2a6a395a295b475b175ba84a184b084a574a174b783b973b27392739173b753a253ba43a891a791809184715341b0313270b398a398b198b475b084a574a174b7839783b973917381738073a891a791437192713271b031703173b8b398a8979175a174b973b753a7915341403195b8b398a194a784a184b9719571857194718471437195b894b8b4754375b175b78391738173b753857154715371))).map Grid.toRows)
private def box27923_8_gram17_run0 : Option (Grid 12) := box27923_8_gram17_run0Rows.map Grid.ofRows
private theorem box27923_8_gram17_run0_eq : (box27923_8_gram13_right.bind (run row27923Orientation.signs 32 0x92a1a28192718271213032b7a2b6b2a6a174b7839783b273a253ba43a35232b1a791437121b073b8b398a2b6b2a6a395a295b475b175ba84a184b084a574a174b783b973b27392739173b753a253ba43a891a791809184715341b0313270b398a398b198b475b084a574a174b7839783b973917381738073a891a791437192713271b031703173b8b398a8979175a174b973b753a7915341403195b8b398a194a784a184b9719571857194718471437195b894b8b4754375b175b78391738173b753857154715371)) = box27923_8_gram17_run0 := by decide +kernel

private def box27923_8_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_8_gram17_run0.bind (run row27923Orientation.signs 32 0x92a1a28192718271213032b7a2b6b2a6a174b7839783b273a253ba43a35232b1a791437121b073b8b398a2b6b2a6a395a295b475b175ba84a184b084a574a174b783b973b27392739173b753a253ba43a891a791809184715341b0313270b398a398b198b475b084a574a174b7839783b973917381738073a891a791437192713271b031703173b8))).map Grid.toRows)
private def box27923_8_gram17_run32 : Option (Grid 12) := box27923_8_gram17_run32Rows.map Grid.ofRows
private theorem box27923_8_gram17_run32_eq : (box27923_8_gram17_run0.bind (run row27923Orientation.signs 32 0x92a1a28192718271213032b7a2b6b2a6a174b7839783b273a253ba43a35232b1a791437121b073b8b398a2b6b2a6a395a295b475b175ba84a184b084a574a174b783b973b27392739173b753a253ba43a891a791809184715341b0313270b398a398b198b475b084a574a174b7839783b973917381738073a891a791437192713271b031703173b8)) = box27923_8_gram17_run32 := by decide +kernel

private def box27923_8_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_8_gram17_run32.bind (run row27923Orientation.signs 32 0x92a1a28192718271213032b7a2b6b2a6a174b7839783b273a253ba43a35232b1a791437121b073b8b398a2b6b2a6a395a295b475b175ba84a184b084a574a174b783b973b2739273))).map Grid.toRows)
private def box27923_8_gram17_run64 : Option (Grid 12) := box27923_8_gram17_run64Rows.map Grid.ofRows
private theorem box27923_8_gram17_run64_eq : (box27923_8_gram17_run32.bind (run row27923Orientation.signs 32 0x92a1a28192718271213032b7a2b6b2a6a174b7839783b273a253ba43a35232b1a791437121b073b8b398a2b6b2a6a395a295b475b175ba84a184b084a574a174b783b973b2739273)) = box27923_8_gram17_run64 := by decide +kernel

private def box27923_8_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_8_gram17_run64.bind (run row27923Orientation.signs 4 0x92a1a28192718271))).map Grid.toRows)
private def box27923_8_gram17_run96 : Option (Grid 12) := box27923_8_gram17_run96Rows.map Grid.ofRows
private theorem box27923_8_gram17_run96_eq : (box27923_8_gram17_run64.bind (run row27923Orientation.signs 4 0x92a1a28192718271)) = box27923_8_gram17_run96 := by decide +kernel

private theorem box27923_8_gram17_run : box27923_8_gram13_right.bind (run row27923Orientation.signs 100 0x92a1a28192718271213032b7a2b6b2a6a174b7839783b273a253ba43a35232b1a791437121b073b8b398a2b6b2a6a395a295b475b175ba84a184b084a574a174b783b973b27392739173b753a253ba43a891a791809184715341b0313270b398a398b198b475b084a574a174b7839783b973917381738073a891a791437192713271b031703173b8b398a8979175a174b973b753a7915341403195b8b398a194a784a184b9719571857194718471437195b894b8b4754375b175b78391738173b753857154715371) = box27923_8_gram17_run96 :=
  run_from_eq row27923Orientation.signs 32 68 0x92a1a28192718271213032b7a2b6b2a6a174b7839783b273a253ba43a35232b1a791437121b073b8b398a2b6b2a6a395a295b475b175ba84a184b084a574a174b783b973b27392739173b753a253ba43a891a791809184715341b0313270b398a398b198b475b084a574a174b7839783b973917381738073a891a791437192713271b031703173b8b398a8979175a174b973b753a7915341403195b8b398a194a784a184b9719571857194718471437195b894b8b4754375b175b78391738173b753857154715371 box27923_8_gram17_run0_eq (run_from_eq row27923Orientation.signs 32 36 0x92a1a28192718271213032b7a2b6b2a6a174b7839783b273a253ba43a35232b1a791437121b073b8b398a2b6b2a6a395a295b475b175ba84a184b084a574a174b783b973b27392739173b753a253ba43a891a791809184715341b0313270b398a398b198b475b084a574a174b7839783b973917381738073a891a791437192713271b031703173b8 box27923_8_gram17_run32_eq (run_from_eq row27923Orientation.signs 32 4 0x92a1a28192718271213032b7a2b6b2a6a174b7839783b273a253ba43a35232b1a791437121b073b8b398a2b6b2a6a395a295b475b175ba84a184b084a574a174b783b973b2739273 box27923_8_gram17_run64_eq (box27923_8_gram17_run96_eq)))

def box27923_8_gram17 : Tree 12 := .close 100 0x92a1a28192718271213032b7a2b6b2a6a174b7839783b273a253ba43a35232b1a791437121b073b8b398a2b6b2a6a395a295b475b175ba84a184b084a574a174b783b973b27392739173b753a253ba43a891a791809184715341b0313270b398a398b198b475b084a574a174b7839783b973917381738073a891a791437192713271b031703173b8b398a8979175a174b973b753a7915341403195b8b398a194a784a184b9719571857194718471437195b894b8b4754375b175b78391738173b753857154715371
private theorem box27923_8_gram17_checked : box27923_8_gram17.checkToFrom row27923Orientation.signs (fun _ => false) box27923_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box27923_8_gram17_run (by decide +kernel)

def box27923_8_gram13 : Tree 12 := .split 12 0xb398b973b398b783b973b39897839283b9738273b7535371 1 7 (-79572750075141) box27923_8_gram14 box27923_8_gram17
private theorem box27923_8_gram13_checked : box27923_8_gram13.checkToFrom row27923Orientation.signs (fun _ => false) box27923_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box27923_8_gram13_run box27923_8_gram13_left_eq box27923_8_gram13_right_eq box27923_8_gram14_checked box27923_8_gram17_checked

private def box27923_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_8_gram12_right.bind (run row27923Orientation.signs 16 0x9572502121303210927392712130321091732130321097839283827321733271))).map Grid.toRows)
private def box27923_8_gram18_run0 : Option (Grid 12) := box27923_8_gram18_run0Rows.map Grid.ofRows
private theorem box27923_8_gram18_run0_eq : (box27923_8_gram12_right.bind (run row27923Orientation.signs 16 0x9572502121303210927392712130321091732130321097839283827321733271)) = box27923_8_gram18_run0 := by decide +kernel

private theorem box27923_8_gram18_run : box27923_8_gram12_right.bind (run row27923Orientation.signs 16 0x9572502121303210927392712130321091732130321097839283827321733271) = box27923_8_gram18_run0 :=
  box27923_8_gram18_run0_eq

private def box27923_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_8_gram18_run0 0 0 1 7 (-79572750075141) false).map Grid.toRows)
private def box27923_8_gram18_left : Option (Grid 12) := box27923_8_gram18_leftRows.map Grid.ofRows
private theorem box27923_8_gram18_left_eq : splitChild? row27923Orientation.signs box27923_8_gram18_run0 0 0 1 7 (-79572750075141) false = box27923_8_gram18_left := by decide +kernel

private def box27923_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_8_gram18_run0 0 0 1 7 (-79572750075141) true).map Grid.toRows)
private def box27923_8_gram18_right : Option (Grid 12) := box27923_8_gram18_rightRows.map Grid.ofRows
private theorem box27923_8_gram18_right_eq : splitChild? row27923Orientation.signs box27923_8_gram18_run0 0 0 1 7 (-79572750075141) true = box27923_8_gram18_right := by decide +kernel

private def box27923_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_8_gram18_left.bind (run row27923Orientation.signs 32 0x926596a465b364b39283957382739562965263525321948043502130321064a96395b47565b3965263528032b781405150219480965065b39283957382739073b75365b26352b1528471527140515321213063203210b253504360528132803270325271532143502130321021308273807350437032547143718271527132717031))).map Grid.toRows)
private def box27923_8_gram19_run0 : Option (Grid 12) := box27923_8_gram19_run0Rows.map Grid.ofRows
private theorem box27923_8_gram19_run0_eq : (box27923_8_gram18_left.bind (run row27923Orientation.signs 32 0x926596a465b364b39283957382739562965263525321948043502130321064a96395b47565b3965263528032b781405150219480965065b39283957382739073b75365b26352b1528471527140515321213063203210b253504360528132803270325271532143502130321021308273807350437032547143718271527132717031)) = box27923_8_gram19_run0 := by decide +kernel

private def box27923_8_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_8_gram19_run0.bind (run row27923Orientation.signs 32 0x926596a465b364b39283957382739562965263525321948043502130321064a96395b47565b3965263528032b781405150219480965065b39283957382739073b753))).map Grid.toRows)
private def box27923_8_gram19_run32 : Option (Grid 12) := box27923_8_gram19_run32Rows.map Grid.ofRows
private theorem box27923_8_gram19_run32_eq : (box27923_8_gram19_run0.bind (run row27923Orientation.signs 32 0x926596a465b364b39283957382739562965263525321948043502130321064a96395b47565b3965263528032b781405150219480965065b39283957382739073b753)) = box27923_8_gram19_run32 := by decide +kernel

private def box27923_8_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_8_gram19_run32.bind (run row27923Orientation.signs 1 0x9265))).map Grid.toRows)
private def box27923_8_gram19_run64 : Option (Grid 12) := box27923_8_gram19_run64Rows.map Grid.ofRows
private theorem box27923_8_gram19_run64_eq : (box27923_8_gram19_run32.bind (run row27923Orientation.signs 1 0x9265)) = box27923_8_gram19_run64 := by decide +kernel

private theorem box27923_8_gram19_run : box27923_8_gram18_left.bind (run row27923Orientation.signs 65 0x926596a465b364b39283957382739562965263525321948043502130321064a96395b47565b3965263528032b781405150219480965065b39283957382739073b75365b26352b1528471527140515321213063203210b253504360528132803270325271532143502130321021308273807350437032547143718271527132717031) = box27923_8_gram19_run64 :=
  run_from_eq row27923Orientation.signs 32 33 0x926596a465b364b39283957382739562965263525321948043502130321064a96395b47565b3965263528032b781405150219480965065b39283957382739073b75365b26352b1528471527140515321213063203210b253504360528132803270325271532143502130321021308273807350437032547143718271527132717031 box27923_8_gram19_run0_eq (run_from_eq row27923Orientation.signs 32 1 0x926596a465b364b39283957382739562965263525321948043502130321064a96395b47565b3965263528032b781405150219480965065b39283957382739073b753 box27923_8_gram19_run32_eq (box27923_8_gram19_run64_eq))

def box27923_8_gram19 : Tree 12 := .close 65 0x926596a465b364b39283957382739562965263525321948043502130321064a96395b47565b3965263528032b781405150219480965065b39283957382739073b75365b26352b1528471527140515321213063203210b253504360528132803270325271532143502130321021308273807350437032547143718271527132717031
private theorem box27923_8_gram19_checked : box27923_8_gram19.checkToFrom row27923Orientation.signs (fun _ => false) box27923_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box27923_8_gram19_run (by decide +kernel)

private def box27923_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_8_gram18_right.bind (run row27923Orientation.signs 3 0x435054715271))).map Grid.toRows)
private def box27923_8_gram20_run0 : Option (Grid 12) := box27923_8_gram20_run0Rows.map Grid.ofRows
private theorem box27923_8_gram20_run0_eq : (box27923_8_gram18_right.bind (run row27923Orientation.signs 3 0x435054715271)) = box27923_8_gram20_run0 := by decide +kernel

private theorem box27923_8_gram20_run : box27923_8_gram18_right.bind (run row27923Orientation.signs 3 0x435054715271) = box27923_8_gram20_run0 :=
  box27923_8_gram20_run0_eq

private def box27923_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_8_gram20_run0 0 0 3 7 (105548612530478) false).map Grid.toRows)
private def box27923_8_gram20_left : Option (Grid 12) := box27923_8_gram20_leftRows.map Grid.ofRows
private theorem box27923_8_gram20_left_eq : splitChild? row27923Orientation.signs box27923_8_gram20_run0 0 0 3 7 (105548612530478) false = box27923_8_gram20_left := by decide +kernel

private def box27923_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_8_gram20_run0 0 0 3 7 (105548612530478) true).map Grid.toRows)
private def box27923_8_gram20_right : Option (Grid 12) := box27923_8_gram20_rightRows.map Grid.ofRows
private theorem box27923_8_gram20_right_eq : splitChild? row27923Orientation.signs box27923_8_gram20_run0 0 0 3 7 (105548612530478) true = box27923_8_gram20_right := by decide +kernel

private def box27923_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_8_gram20_left.bind (run row27923Orientation.signs 32 0x21a8a2b6a174ba43a352a891a791a395b475a574a174b783b253a791a291a281b398a897a194a784a1848193b97395739173947184719271b3989783b973827391738173b75353714371))).map Grid.toRows)
private def box27923_8_gram21_run0 : Option (Grid 12) := box27923_8_gram21_run0Rows.map Grid.ofRows
private theorem box27923_8_gram21_run0_eq : (box27923_8_gram20_left.bind (run row27923Orientation.signs 32 0x21a8a2b6a174ba43a352a891a791a395b475a574a174b783b253a791a291a281b398a897a194a784a1848193b97395739173947184719271b3989783b973827391738173b75353714371)) = box27923_8_gram21_run0 := by decide +kernel

private def box27923_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_8_gram21_run0.bind (run row27923Orientation.signs 5 0x21a8a2b6a174ba43a352))).map Grid.toRows)
private def box27923_8_gram21_run32 : Option (Grid 12) := box27923_8_gram21_run32Rows.map Grid.ofRows
private theorem box27923_8_gram21_run32_eq : (box27923_8_gram21_run0.bind (run row27923Orientation.signs 5 0x21a8a2b6a174ba43a352)) = box27923_8_gram21_run32 := by decide +kernel

private theorem box27923_8_gram21_run : box27923_8_gram20_left.bind (run row27923Orientation.signs 37 0x21a8a2b6a174ba43a352a891a791a395b475a574a174b783b253a791a291a281b398a897a194a784a1848193b97395739173947184719271b3989783b973827391738173b75353714371) = box27923_8_gram21_run32 :=
  run_from_eq row27923Orientation.signs 32 5 0x21a8a2b6a174ba43a352a891a791a395b475a574a174b783b253a791a291a281b398a897a194a784a1848193b97395739173947184719271b3989783b973827391738173b75353714371 box27923_8_gram21_run0_eq (box27923_8_gram21_run32_eq)

def box27923_8_gram21 : Tree 12 := .close 37 0x21a8a2b6a174ba43a352a891a791a395b475a574a174b783b253a791a291a281b398a897a194a784a1848193b97395739173947184719271b3989783b973827391738173b75353714371
private theorem box27923_8_gram21_checked : box27923_8_gram21.checkToFrom row27923Orientation.signs (fun _ => false) box27923_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box27923_8_gram21_run (by decide +kernel)

private def box27923_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_8_gram20_right.bind (run row27923Orientation.signs 32 0x926596a465b364b3635264a96395b47565b3b75396526352965065b3657392739073635263203210947595736052537152715321213097835043703243713271))).map Grid.toRows)
private def box27923_8_gram22_run0 : Option (Grid 12) := box27923_8_gram22_run0Rows.map Grid.ofRows
private theorem box27923_8_gram22_run0_eq : (box27923_8_gram20_right.bind (run row27923Orientation.signs 32 0x926596a465b364b3635264a96395b47565b3b75396526352965065b3657392739073635263203210947595736052537152715321213097835043703243713271)) = box27923_8_gram22_run0 := by decide +kernel

private theorem box27923_8_gram22_run : box27923_8_gram20_right.bind (run row27923Orientation.signs 32 0x926596a465b364b3635264a96395b47565b3b75396526352965065b3657392739073635263203210947595736052537152715321213097835043703243713271) = box27923_8_gram22_run0 :=
  box27923_8_gram22_run0_eq

def box27923_8_gram22 : Tree 12 := .close 32 0x926596a465b364b3635264a96395b47565b3b75396526352965065b3657392739073635263203210947595736052537152715321213097835043703243713271
private theorem box27923_8_gram22_checked : box27923_8_gram22.checkToFrom row27923Orientation.signs (fun _ => false) box27923_8_gram20_right = true :=
  Tree.checkToFrom_close_eq box27923_8_gram22_run (by decide +kernel)

def box27923_8_gram20 : Tree 12 := .split 3 0x435054715271 3 7 (105548612530478) box27923_8_gram21 box27923_8_gram22
private theorem box27923_8_gram20_checked : box27923_8_gram20.checkToFrom row27923Orientation.signs (fun _ => false) box27923_8_gram18_right = true :=
  Tree.checkToFrom_split_eq box27923_8_gram20_run box27923_8_gram20_left_eq box27923_8_gram20_right_eq box27923_8_gram21_checked box27923_8_gram22_checked

def box27923_8_gram18 : Tree 12 := .split 16 0x9572502121303210927392712130321091732130321097839283827321733271 1 7 (-79572750075141) box27923_8_gram19 box27923_8_gram20
private theorem box27923_8_gram18_checked : box27923_8_gram18.checkToFrom row27923Orientation.signs (fun _ => false) box27923_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box27923_8_gram18_run box27923_8_gram18_left_eq box27923_8_gram18_right_eq box27923_8_gram19_checked box27923_8_gram20_checked

def box27923_8_gram12 : Tree 12 := .split 2 0x85415471 3 7 (94263702111541) box27923_8_gram13 box27923_8_gram18
private theorem box27923_8_gram12_checked : box27923_8_gram12.checkToFrom row27923Orientation.signs (fun _ => false) box27923_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box27923_8_gram12_run box27923_8_gram12_left_eq box27923_8_gram12_right_eq box27923_8_gram13_checked box27923_8_gram18_checked

def box27923_8_gram6 : Tree 12 := .split 0 0x0 1 7 (-91041093210550) box27923_8_gram7 box27923_8_gram12
private theorem box27923_8_gram6_checked : box27923_8_gram6.checkToFrom row27923Orientation.signs (fun _ => false) box27923_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box27923_8_gram6_run box27923_8_gram6_left_eq box27923_8_gram6_right_eq box27923_8_gram7_checked box27923_8_gram12_checked

def box27923_8_gram4 : Tree 12 := .split 1 0x8271 3 7 (71693881273668) box27923_8_gram5 box27923_8_gram6
private theorem box27923_8_gram4_checked : box27923_8_gram4.checkToFrom row27923Orientation.signs (fun _ => false) box27923_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box27923_8_gram4_run box27923_8_gram4_left_eq box27923_8_gram4_right_eq box27923_8_gram5_checked box27923_8_gram6_checked

private def box27923_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_8_gram3_right.bind (run row27923Orientation.signs 11 0x54717154547171545471715454717154547171545471))).map Grid.toRows)
private def box27923_8_gram23_run0 : Option (Grid 12) := box27923_8_gram23_run0Rows.map Grid.ofRows
private theorem box27923_8_gram23_run0_eq : (box27923_8_gram3_right.bind (run row27923Orientation.signs 11 0x54717154547171545471715454717154547171545471)) = box27923_8_gram23_run0 := by decide +kernel

private theorem box27923_8_gram23_run : box27923_8_gram3_right.bind (run row27923Orientation.signs 11 0x54717154547171545471715454717154547171545471) = box27923_8_gram23_run0 :=
  box27923_8_gram23_run0_eq

def box27923_8_gram23 : Tree 12 := .close 11 0x54717154547171545471715454717154547171545471
private theorem box27923_8_gram23_checked : box27923_8_gram23.checkToFrom row27923Orientation.signs (fun _ => false) box27923_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box27923_8_gram23_run (by decide +kernel)

def box27923_8_gram3 : Tree 12 := .split 0 0x0 1 7 (-68104406939731) box27923_8_gram4 box27923_8_gram23
private theorem box27923_8_gram3_checked : box27923_8_gram3.checkToFrom row27923Orientation.signs (fun _ => false) box27923_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box27923_8_gram3_run box27923_8_gram3_left_eq box27923_8_gram3_right_eq box27923_8_gram4_checked box27923_8_gram23_checked

private def box27923_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_8_gram2_right.bind (run row27923Orientation.signs 3 0x321021303275))).map Grid.toRows)
private def box27923_8_gram24_run0 : Option (Grid 12) := box27923_8_gram24_run0Rows.map Grid.ofRows
private theorem box27923_8_gram24_run0_eq : (box27923_8_gram2_right.bind (run row27923Orientation.signs 3 0x321021303275)) = box27923_8_gram24_run0 := by decide +kernel

private theorem box27923_8_gram24_run : box27923_8_gram2_right.bind (run row27923Orientation.signs 3 0x321021303275) = box27923_8_gram24_run0 :=
  box27923_8_gram24_run0_eq

private def box27923_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_8_gram24_run0 0 0 1 7 (-68104406939731) false).map Grid.toRows)
private def box27923_8_gram24_left : Option (Grid 12) := box27923_8_gram24_leftRows.map Grid.ofRows
private theorem box27923_8_gram24_left_eq : splitChild? row27923Orientation.signs box27923_8_gram24_run0 0 0 1 7 (-68104406939731) false = box27923_8_gram24_left := by decide +kernel

private def box27923_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_8_gram24_run0 0 0 1 7 (-68104406939731) true).map Grid.toRows)
private def box27923_8_gram24_right : Option (Grid 12) := box27923_8_gram24_rightRows.map Grid.ofRows
private theorem box27923_8_gram24_right_eq : splitChild? row27923Orientation.signs box27923_8_gram24_run0 0 0 1 7 (-68104406939731) true = box27923_8_gram24_right := by decide +kernel

private def box27923_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_8_gram24_left.bind (run row27923Orientation.signs 32 0xa174a154a793a592a192a562a1626152a342a29195715471437152714271732142809170435021303210509765b397839283957365738273917390738073957271327032732153212130632032109783928382737321213032102173635260525032827132717321))).map Grid.toRows)
private def box27923_8_gram25_run0 : Option (Grid 12) := box27923_8_gram25_run0Rows.map Grid.ofRows
private theorem box27923_8_gram25_run0_eq : (box27923_8_gram24_left.bind (run row27923Orientation.signs 32 0xa174a154a793a592a192a562a1626152a342a29195715471437152714271732142809170435021303210509765b397839283957365738273917390738073957271327032732153212130632032109783928382737321213032102173635260525032827132717321)) = box27923_8_gram25_run0 := by decide +kernel

private def box27923_8_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_8_gram25_run0.bind (run row27923Orientation.signs 20 0xa174a154a793a592a192a562a1626152a342a2919571547143715271427173214280917043502130))).map Grid.toRows)
private def box27923_8_gram25_run32 : Option (Grid 12) := box27923_8_gram25_run32Rows.map Grid.ofRows
private theorem box27923_8_gram25_run32_eq : (box27923_8_gram25_run0.bind (run row27923Orientation.signs 20 0xa174a154a793a592a192a562a1626152a342a2919571547143715271427173214280917043502130)) = box27923_8_gram25_run32 := by decide +kernel

private theorem box27923_8_gram25_run : box27923_8_gram24_left.bind (run row27923Orientation.signs 52 0xa174a154a793a592a192a562a1626152a342a29195715471437152714271732142809170435021303210509765b397839283957365738273917390738073957271327032732153212130632032109783928382737321213032102173635260525032827132717321) = box27923_8_gram25_run32 :=
  run_from_eq row27923Orientation.signs 32 20 0xa174a154a793a592a192a562a1626152a342a29195715471437152714271732142809170435021303210509765b397839283957365738273917390738073957271327032732153212130632032109783928382737321213032102173635260525032827132717321 box27923_8_gram25_run0_eq (box27923_8_gram25_run32_eq)

def box27923_8_gram25 : Tree 12 := .close 52 0xa174a154a793a592a192a562a1626152a342a29195715471437152714271732142809170435021303210509765b397839283957365738273917390738073957271327032732153212130632032109783928382737321213032102173635260525032827132717321
private theorem box27923_8_gram25_checked : box27923_8_gram25.checkToFrom row27923Orientation.signs (fun _ => false) box27923_8_gram24_left = true :=
  Tree.checkToFrom_close_eq box27923_8_gram25_run (by decide +kernel)

private def box27923_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_8_gram24_right.bind (run row27923Orientation.signs 32 0x92a4948392838273a253a5438471547143714271327173215321435021303210a5747154a7428132547182715271427132712130321071545471327142515021213071545471327171545471))).map Grid.toRows)
private def box27923_8_gram26_run0 : Option (Grid 12) := box27923_8_gram26_run0Rows.map Grid.ofRows
private theorem box27923_8_gram26_run0_eq : (box27923_8_gram24_right.bind (run row27923Orientation.signs 32 0x92a4948392838273a253a5438471547143714271327173215321435021303210a5747154a7428132547182715271427132712130321071545471327142515021213071545471327171545471)) = box27923_8_gram26_run0 := by decide +kernel

private def box27923_8_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_8_gram26_run0.bind (run row27923Orientation.signs 6 0x92a4948392838273a253a543))).map Grid.toRows)
private def box27923_8_gram26_run32 : Option (Grid 12) := box27923_8_gram26_run32Rows.map Grid.ofRows
private theorem box27923_8_gram26_run32_eq : (box27923_8_gram26_run0.bind (run row27923Orientation.signs 6 0x92a4948392838273a253a543)) = box27923_8_gram26_run32 := by decide +kernel

private theorem box27923_8_gram26_run : box27923_8_gram24_right.bind (run row27923Orientation.signs 38 0x92a4948392838273a253a5438471547143714271327173215321435021303210a5747154a7428132547182715271427132712130321071545471327142515021213071545471327171545471) = box27923_8_gram26_run32 :=
  run_from_eq row27923Orientation.signs 32 6 0x92a4948392838273a253a5438471547143714271327173215321435021303210a5747154a7428132547182715271427132712130321071545471327142515021213071545471327171545471 box27923_8_gram26_run0_eq (box27923_8_gram26_run32_eq)

def box27923_8_gram26 : Tree 12 := .close 38 0x92a4948392838273a253a5438471547143714271327173215321435021303210a5747154a7428132547182715271427132712130321071545471327142515021213071545471327171545471
private theorem box27923_8_gram26_checked : box27923_8_gram26.checkToFrom row27923Orientation.signs (fun _ => false) box27923_8_gram24_right = true :=
  Tree.checkToFrom_close_eq box27923_8_gram26_run (by decide +kernel)

def box27923_8_gram24 : Tree 12 := .split 3 0x321021303275 1 7 (-68104406939731) box27923_8_gram25 box27923_8_gram26
private theorem box27923_8_gram24_checked : box27923_8_gram24.checkToFrom row27923Orientation.signs (fun _ => false) box27923_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box27923_8_gram24_run box27923_8_gram24_left_eq box27923_8_gram24_right_eq box27923_8_gram25_checked box27923_8_gram26_checked

def box27923_8_gram2 : Tree 12 := .split 0 0x0 3 7 (116833522949415) box27923_8_gram3 box27923_8_gram24
private theorem box27923_8_gram2_checked : box27923_8_gram2.checkToFrom row27923Orientation.signs (fun _ => false) box27923_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27923_8_gram2_run box27923_8_gram2_left_eq box27923_8_gram2_right_eq box27923_8_gram3_checked box27923_8_gram24_checked

def box27923_8_gram0 : Tree 12 := .split 5 0x321071902150b1527052 1 7 (-113977779481369) box27923_8_gram1 box27923_8_gram2
private theorem box27923_8_gram0_checked : box27923_8_gram0.checkToFrom row27923Orientation.signs (fun _ => false) box27923_8_start = true :=
  Tree.checkToFrom_split_eq box27923_8_gram0_run box27923_8_gram0_left_eq box27923_8_gram0_right_eq box27923_8_gram1_checked box27923_8_gram2_checked

def box27923_8 : CoherenceTree 12 := .box box27923_8_gram0

theorem box27923_8_checked : box27923_8.withAngles row27923Pattern row27923Orientation.signs row27923Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27923Pattern) (s := row27923Orientation.signs) (cuts := row27923Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27923_8_gram0)
    box27923_8_start_eq box27923_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
