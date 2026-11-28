module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box15.Bounds

/-! # Gram checks for row 27688 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27688_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram52_left.bind (run row27688Orientation.signs 4 0x43a797b4a471a187))).map Grid.toRows)
private def box27688_15_gram53_run0 : Option (Grid 12) := box27688_15_gram53_run0Rows.map Grid.ofRows
private theorem box27688_15_gram53_run0_eq : (box27688_15_gram52_left.bind (run row27688Orientation.signs 4 0x43a797b4a471a187)) = box27688_15_gram53_run0 := by decide +kernel

private theorem box27688_15_gram53_run : box27688_15_gram52_left.bind (run row27688Orientation.signs 4 0x43a797b4a471a187) = box27688_15_gram53_run0 :=
  box27688_15_gram53_run0_eq

private def box27688_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram53_run0 0 0 3 7 (39229549071159) false).map Grid.toRows)
private def box27688_15_gram53_left : Option (Grid 12) := box27688_15_gram53_leftRows.map Grid.ofRows
private theorem box27688_15_gram53_left_eq : splitChild? row27688Orientation.signs box27688_15_gram53_run0 0 0 3 7 (39229549071159) false = box27688_15_gram53_left := by decide +kernel

private def box27688_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram53_run0 0 0 3 7 (39229549071159) true).map Grid.toRows)
private def box27688_15_gram53_right : Option (Grid 12) := box27688_15_gram53_rightRows.map Grid.ofRows
private theorem box27688_15_gram53_right_eq : splitChild? row27688Orientation.signs box27688_15_gram53_run0 0 0 3 7 (39229549071159) true = box27688_15_gram53_right := by decide +kernel

private def box27688_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram53_left.bind (run row27688Orientation.signs 9 0xb57375a14031a387a1878173b07243717031))).map Grid.toRows)
private def box27688_15_gram54_run0 : Option (Grid 12) := box27688_15_gram54_run0Rows.map Grid.ofRows
private theorem box27688_15_gram54_run0_eq : (box27688_15_gram53_left.bind (run row27688Orientation.signs 9 0xb57375a14031a387a1878173b07243717031)) = box27688_15_gram54_run0 := by decide +kernel

private theorem box27688_15_gram54_run : box27688_15_gram53_left.bind (run row27688Orientation.signs 9 0xb57375a14031a387a1878173b07243717031) = box27688_15_gram54_run0 :=
  box27688_15_gram54_run0_eq

private def box27688_15_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram54_run0 0 0 1 7 (-88635463576270) false).map Grid.toRows)
private def box27688_15_gram54_left : Option (Grid 12) := box27688_15_gram54_leftRows.map Grid.ofRows
private theorem box27688_15_gram54_left_eq : splitChild? row27688Orientation.signs box27688_15_gram54_run0 0 0 1 7 (-88635463576270) false = box27688_15_gram54_left := by decide +kernel

private def box27688_15_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram54_run0 0 0 1 7 (-88635463576270) true).map Grid.toRows)
private def box27688_15_gram54_right : Option (Grid 12) := box27688_15_gram54_rightRows.map Grid.ofRows
private theorem box27688_15_gram54_right_eq : splitChild? row27688Orientation.signs box27688_15_gram54_run0 0 0 1 7 (-88635463576270) true = box27688_15_gram54_right := by decide +kernel

private def box27688_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram54_left.bind (run row27688Orientation.signs 21 0xb193b371b397b1a5b57197409140b197b193904375a1b37140319740a187b1a5b193a173914343717031))).map Grid.toRows)
private def box27688_15_gram55_run0 : Option (Grid 12) := box27688_15_gram55_run0Rows.map Grid.ofRows
private theorem box27688_15_gram55_run0_eq : (box27688_15_gram54_left.bind (run row27688Orientation.signs 21 0xb193b371b397b1a5b57197409140b197b193904375a1b37140319740a187b1a5b193a173914343717031)) = box27688_15_gram55_run0 := by decide +kernel

private theorem box27688_15_gram55_run : box27688_15_gram54_left.bind (run row27688Orientation.signs 21 0xb193b371b397b1a5b57197409140b197b193904375a1b37140319740a187b1a5b193a173914343717031) = box27688_15_gram55_run0 :=
  box27688_15_gram55_run0_eq

private def box27688_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram55_run0 0 0 3 7 (34552960512380) false).map Grid.toRows)
private def box27688_15_gram55_left : Option (Grid 12) := box27688_15_gram55_leftRows.map Grid.ofRows
private theorem box27688_15_gram55_left_eq : splitChild? row27688Orientation.signs box27688_15_gram55_run0 0 0 3 7 (34552960512380) false = box27688_15_gram55_left := by decide +kernel

private def box27688_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram55_run0 0 0 3 7 (34552960512380) true).map Grid.toRows)
private def box27688_15_gram55_right : Option (Grid 12) := box27688_15_gram55_rightRows.map Grid.ofRows
private theorem box27688_15_gram55_right_eq : splitChild? row27688Orientation.signs box27688_15_gram55_run0 0 0 3 7 (34552960512380) true = box27688_15_gram55_right := by decide +kernel

private def box27688_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram55_left.bind (run row27688Orientation.signs 32 0xb753b5a2b73275a15371b26161b7b39752b6b276b17661a521a5b193a673b2736352a15276327532b571537163709740914063b760b7b39752b6b193b2735273b073907360737632753275a1b571b3715341974063b9b397a28752b6b1a5b1939673b27382735273a17390736372763275a175815481b571b371403132709740914063b996b7b397a387a187b1a5b1938473a1738173217391439043b3714371973170313270))).map Grid.toRows)
private def box27688_15_gram56_run0 : Option (Grid 12) := box27688_15_gram56_run0Rows.map Grid.ofRows
private theorem box27688_15_gram56_run0_eq : (box27688_15_gram55_left.bind (run row27688Orientation.signs 32 0xb753b5a2b73275a15371b26161b7b39752b6b276b17661a521a5b193a673b2736352a15276327532b571537163709740914063b760b7b39752b6b193b2735273b073907360737632753275a1b571b3715341974063b9b397a28752b6b1a5b1939673b27382735273a17390736372763275a175815481b571b371403132709740914063b996b7b397a387a187b1a5b1938473a1738173217391439043b3714371973170313270)) = box27688_15_gram56_run0 := by decide +kernel

private def box27688_15_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram56_run0.bind (run row27688Orientation.signs 32 0xb753b5a2b73275a15371b26161b7b39752b6b276b17661a521a5b193a673b2736352a15276327532b571537163709740914063b760b7b39752b6b193b2735273b073907360737632753275a1b571b3715341974063b9b397a28752b6b1a5b1939673b2738273))).map Grid.toRows)
private def box27688_15_gram56_run32 : Option (Grid 12) := box27688_15_gram56_run32Rows.map Grid.ofRows
private theorem box27688_15_gram56_run32_eq : (box27688_15_gram56_run0.bind (run row27688Orientation.signs 32 0xb753b5a2b73275a15371b26161b7b39752b6b276b17661a521a5b193a673b2736352a15276327532b571537163709740914063b760b7b39752b6b193b2735273b073907360737632753275a1b571b3715341974063b9b397a28752b6b1a5b1939673b2738273)) = box27688_15_gram56_run32 := by decide +kernel

private def box27688_15_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram56_run32.bind (run row27688Orientation.signs 19 0xb753b5a2b73275a15371b26161b7b39752b6b276b17661a521a5b193a673b2736352a1527632))).map Grid.toRows)
private def box27688_15_gram56_run64 : Option (Grid 12) := box27688_15_gram56_run64Rows.map Grid.ofRows
private theorem box27688_15_gram56_run64_eq : (box27688_15_gram56_run32.bind (run row27688Orientation.signs 19 0xb753b5a2b73275a15371b26161b7b39752b6b276b17661a521a5b193a673b2736352a1527632)) = box27688_15_gram56_run64 := by decide +kernel

private theorem box27688_15_gram56_run : box27688_15_gram55_left.bind (run row27688Orientation.signs 83 0xb753b5a2b73275a15371b26161b7b39752b6b276b17661a521a5b193a673b2736352a15276327532b571537163709740914063b760b7b39752b6b193b2735273b073907360737632753275a1b571b3715341974063b9b397a28752b6b1a5b1939673b27382735273a17390736372763275a175815481b571b371403132709740914063b996b7b397a387a187b1a5b1938473a1738173217391439043b3714371973170313270) = box27688_15_gram56_run64 :=
  run_from_eq row27688Orientation.signs 32 51 0xb753b5a2b73275a15371b26161b7b39752b6b276b17661a521a5b193a673b2736352a15276327532b571537163709740914063b760b7b39752b6b193b2735273b073907360737632753275a1b571b3715341974063b9b397a28752b6b1a5b1939673b27382735273a17390736372763275a175815481b571b371403132709740914063b996b7b397a387a187b1a5b1938473a1738173217391439043b3714371973170313270 box27688_15_gram56_run0_eq (run_from_eq row27688Orientation.signs 32 19 0xb753b5a2b73275a15371b26161b7b39752b6b276b17661a521a5b193a673b2736352a15276327532b571537163709740914063b760b7b39752b6b193b2735273b073907360737632753275a1b571b3715341974063b9b397a28752b6b1a5b1939673b2738273 box27688_15_gram56_run32_eq (box27688_15_gram56_run64_eq))

def box27688_15_gram56 : Tree 12 := .close 83 0xb753b5a2b73275a15371b26161b7b39752b6b276b17661a521a5b193a673b2736352a15276327532b571537163709740914063b760b7b39752b6b193b2735273b073907360737632753275a1b571b3715341974063b9b397a28752b6b1a5b1939673b27382735273a17390736372763275a175815481b571b371403132709740914063b996b7b397a387a187b1a5b1938473a1738173217391439043b3714371973170313270
private theorem box27688_15_gram56_checked : box27688_15_gram56.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram55_left = true :=
  Tree.checkToFrom_close_eq box27688_15_gram56_run (by decide +kernel)

private def box27688_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram55_right.bind (run row27688Orientation.signs 19 0x71a3a15252b6b573b273a27352732173b371b397b1a575a3a17332709740a387904343717031))).map Grid.toRows)
private def box27688_15_gram57_run0 : Option (Grid 12) := box27688_15_gram57_run0Rows.map Grid.ofRows
private theorem box27688_15_gram57_run0_eq : (box27688_15_gram55_right.bind (run row27688Orientation.signs 19 0x71a3a15252b6b573b273a27352732173b371b397b1a575a3a17332709740a387904343717031)) = box27688_15_gram57_run0 := by decide +kernel

private theorem box27688_15_gram57_run : box27688_15_gram55_right.bind (run row27688Orientation.signs 19 0x71a3a15252b6b573b273a27352732173b371b397b1a575a3a17332709740a387904343717031) = box27688_15_gram57_run0 :=
  box27688_15_gram57_run0_eq

def box27688_15_gram57 : Tree 12 := .close 19 0x71a3a15252b6b573b273a27352732173b371b397b1a575a3a17332709740a387904343717031
private theorem box27688_15_gram57_checked : box27688_15_gram57.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram55_right = true :=
  Tree.checkToFrom_close_eq box27688_15_gram57_run (by decide +kernel)

def box27688_15_gram55 : Tree 12 := .split 21 0xb193b371b397b1a5b57197409140b197b193904375a1b37140319740a187b1a5b193a173914343717031 3 7 (34552960512380) box27688_15_gram56 box27688_15_gram57
private theorem box27688_15_gram55_checked : box27688_15_gram55.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram54_left = true :=
  Tree.checkToFrom_split_eq box27688_15_gram55_run box27688_15_gram55_left_eq box27688_15_gram55_right_eq box27688_15_gram56_checked box27688_15_gram57_checked

private def box27688_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram54_right.bind (run row27688Orientation.signs 22 0xb490b073b371b1a5b571b197b097b193b0739740914075a1b3714031a187b1a5b493b1939143904343717031))).map Grid.toRows)
private def box27688_15_gram58_run0 : Option (Grid 12) := box27688_15_gram58_run0Rows.map Grid.ofRows
private theorem box27688_15_gram58_run0_eq : (box27688_15_gram54_right.bind (run row27688Orientation.signs 22 0xb490b073b371b1a5b571b197b097b193b0739740914075a1b3714031a187b1a5b493b1939143904343717031)) = box27688_15_gram58_run0 := by decide +kernel

private theorem box27688_15_gram58_run : box27688_15_gram54_right.bind (run row27688Orientation.signs 22 0xb490b073b371b1a5b571b197b097b193b0739740914075a1b3714031a187b1a5b493b1939143904343717031) = box27688_15_gram58_run0 :=
  box27688_15_gram58_run0_eq

private def box27688_15_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram58_run0 0 0 3 7 (34552960512380) false).map Grid.toRows)
private def box27688_15_gram58_left : Option (Grid 12) := box27688_15_gram58_leftRows.map Grid.ofRows
private theorem box27688_15_gram58_left_eq : splitChild? row27688Orientation.signs box27688_15_gram58_run0 0 0 3 7 (34552960512380) false = box27688_15_gram58_left := by decide +kernel

private def box27688_15_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram58_run0 0 0 3 7 (34552960512380) true).map Grid.toRows)
private def box27688_15_gram58_right : Option (Grid 12) := box27688_15_gram58_rightRows.map Grid.ofRows
private theorem box27688_15_gram58_right_eq : splitChild? row27688Orientation.signs box27688_15_gram58_run0 0 0 3 7 (34552960512380) true = box27688_15_gram58_right := by decide +kernel

private def box27688_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram58_left.bind (run row27688Orientation.signs 32 0xb174b493b753b5a2b3a2b1a2a1525371b261a25161b752b6b17661a521a5a175a673635276327532b571537163b952b6b265b1939673b2735273635276327532b571b3715371752163b9b39752b6b1939673b2735273763275a1b571b37153719740914063b996b7b397a287b1a575a3b1938273a17321739043637275a1b371974140318270327097409140b397b197a387a187b1a5b394a1738173807391439043437197317031))).map Grid.toRows)
private def box27688_15_gram59_run0 : Option (Grid 12) := box27688_15_gram59_run0Rows.map Grid.ofRows
private theorem box27688_15_gram59_run0_eq : (box27688_15_gram58_left.bind (run row27688Orientation.signs 32 0xb174b493b753b5a2b3a2b1a2a1525371b261a25161b752b6b17661a521a5a175a673635276327532b571537163b952b6b265b1939673b2735273635276327532b571b3715371752163b9b39752b6b1939673b2735273763275a1b571b37153719740914063b996b7b397a287b1a575a3b1938273a17321739043637275a1b371974140318270327097409140b397b197a387a187b1a5b394a1738173807391439043437197317031)) = box27688_15_gram59_run0 := by decide +kernel

private def box27688_15_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram59_run0.bind (run row27688Orientation.signs 32 0xb174b493b753b5a2b3a2b1a2a1525371b261a25161b752b6b17661a521a5a175a673635276327532b571537163b952b6b265b1939673b2735273635276327532b571b3715371752163b9b39752b6b1939673b2735273763275a1b571b37153719740914063b996b7))).map Grid.toRows)
private def box27688_15_gram59_run32 : Option (Grid 12) := box27688_15_gram59_run32Rows.map Grid.ofRows
private theorem box27688_15_gram59_run32_eq : (box27688_15_gram59_run0.bind (run row27688Orientation.signs 32 0xb174b493b753b5a2b3a2b1a2a1525371b261a25161b752b6b17661a521a5a175a673635276327532b571537163b952b6b265b1939673b2735273635276327532b571b3715371752163b9b39752b6b1939673b2735273763275a1b571b37153719740914063b996b7)) = box27688_15_gram59_run32 := by decide +kernel

private def box27688_15_gram59_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram59_run32.bind (run row27688Orientation.signs 20 0xb174b493b753b5a2b3a2b1a2a1525371b261a25161b752b6b17661a521a5a175a673635276327532))).map Grid.toRows)
private def box27688_15_gram59_run64 : Option (Grid 12) := box27688_15_gram59_run64Rows.map Grid.ofRows
private theorem box27688_15_gram59_run64_eq : (box27688_15_gram59_run32.bind (run row27688Orientation.signs 20 0xb174b493b753b5a2b3a2b1a2a1525371b261a25161b752b6b17661a521a5a175a673635276327532)) = box27688_15_gram59_run64 := by decide +kernel

private theorem box27688_15_gram59_run : box27688_15_gram58_left.bind (run row27688Orientation.signs 84 0xb174b493b753b5a2b3a2b1a2a1525371b261a25161b752b6b17661a521a5a175a673635276327532b571537163b952b6b265b1939673b2735273635276327532b571b3715371752163b9b39752b6b1939673b2735273763275a1b571b37153719740914063b996b7b397a287b1a575a3b1938273a17321739043637275a1b371974140318270327097409140b397b197a387a187b1a5b394a1738173807391439043437197317031) = box27688_15_gram59_run64 :=
  run_from_eq row27688Orientation.signs 32 52 0xb174b493b753b5a2b3a2b1a2a1525371b261a25161b752b6b17661a521a5a175a673635276327532b571537163b952b6b265b1939673b2735273635276327532b571b3715371752163b9b39752b6b1939673b2735273763275a1b571b37153719740914063b996b7b397a287b1a575a3b1938273a17321739043637275a1b371974140318270327097409140b397b197a387a187b1a5b394a1738173807391439043437197317031 box27688_15_gram59_run0_eq (run_from_eq row27688Orientation.signs 32 20 0xb174b493b753b5a2b3a2b1a2a1525371b261a25161b752b6b17661a521a5a175a673635276327532b571537163b952b6b265b1939673b2735273635276327532b571b3715371752163b9b39752b6b1939673b2735273763275a1b571b37153719740914063b996b7 box27688_15_gram59_run32_eq (box27688_15_gram59_run64_eq))

def box27688_15_gram59 : Tree 12 := .close 84 0xb174b493b753b5a2b3a2b1a2a1525371b261a25161b752b6b17661a521a5a175a673635276327532b571537163b952b6b265b1939673b2735273635276327532b571b3715371752163b9b39752b6b1939673b2735273763275a1b571b37153719740914063b996b7b397a287b1a575a3b1938273a17321739043637275a1b371974140318270327097409140b397b197a387a187b1a5b394a1738173807391439043437197317031
private theorem box27688_15_gram59_checked : box27688_15_gram59.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram58_left = true :=
  Tree.checkToFrom_close_eq box27688_15_gram59_run (by decide +kernel)

private def box27688_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram58_right.bind (run row27688Orientation.signs 28 0x71a3a15252b6b273b571b371b39775a3b193a27352732173b371537197409140b397b1a575a3a173403132709740a3879143904343717031))).map Grid.toRows)
private def box27688_15_gram60_run0 : Option (Grid 12) := box27688_15_gram60_run0Rows.map Grid.ofRows
private theorem box27688_15_gram60_run0_eq : (box27688_15_gram58_right.bind (run row27688Orientation.signs 28 0x71a3a15252b6b273b571b371b39775a3b193a27352732173b371537197409140b397b1a575a3a173403132709740a3879143904343717031)) = box27688_15_gram60_run0 := by decide +kernel

private theorem box27688_15_gram60_run : box27688_15_gram58_right.bind (run row27688Orientation.signs 28 0x71a3a15252b6b273b571b371b39775a3b193a27352732173b371537197409140b397b1a575a3a173403132709740a3879143904343717031) = box27688_15_gram60_run0 :=
  box27688_15_gram60_run0_eq

def box27688_15_gram60 : Tree 12 := .close 28 0x71a3a15252b6b273b571b371b39775a3b193a27352732173b371537197409140b397b1a575a3a173403132709740a3879143904343717031
private theorem box27688_15_gram60_checked : box27688_15_gram60.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram58_right = true :=
  Tree.checkToFrom_close_eq box27688_15_gram60_run (by decide +kernel)

def box27688_15_gram58 : Tree 12 := .split 22 0xb490b073b371b1a5b571b197b097b193b0739740914075a1b3714031a187b1a5b493b1939143904343717031 3 7 (34552960512380) box27688_15_gram59 box27688_15_gram60
private theorem box27688_15_gram58_checked : box27688_15_gram58.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram54_right = true :=
  Tree.checkToFrom_split_eq box27688_15_gram58_run box27688_15_gram58_left_eq box27688_15_gram58_right_eq box27688_15_gram59_checked box27688_15_gram60_checked

def box27688_15_gram54 : Tree 12 := .split 9 0xb57375a14031a387a1878173b07243717031 1 7 (-88635463576270) box27688_15_gram55 box27688_15_gram58
private theorem box27688_15_gram54_checked : box27688_15_gram54.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram53_left = true :=
  Tree.checkToFrom_split_eq box27688_15_gram54_run box27688_15_gram54_left_eq box27688_15_gram54_right_eq box27688_15_gram55_checked box27688_15_gram58_checked

private def box27688_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram53_right.bind (run row27688Orientation.signs 3 0xa387a0877031))).map Grid.toRows)
private def box27688_15_gram61_run0 : Option (Grid 12) := box27688_15_gram61_run0Rows.map Grid.ofRows
private theorem box27688_15_gram61_run0_eq : (box27688_15_gram53_right.bind (run row27688Orientation.signs 3 0xa387a0877031)) = box27688_15_gram61_run0 := by decide +kernel

private theorem box27688_15_gram61_run : box27688_15_gram53_right.bind (run row27688Orientation.signs 3 0xa387a0877031) = box27688_15_gram61_run0 :=
  box27688_15_gram61_run0_eq

private def box27688_15_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram61_run0 0 0 1 7 (-88635463576270) false).map Grid.toRows)
private def box27688_15_gram61_left : Option (Grid 12) := box27688_15_gram61_leftRows.map Grid.ofRows
private theorem box27688_15_gram61_left_eq : splitChild? row27688Orientation.signs box27688_15_gram61_run0 0 0 1 7 (-88635463576270) false = box27688_15_gram61_left := by decide +kernel

private def box27688_15_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram61_run0 0 0 1 7 (-88635463576270) true).map Grid.toRows)
private def box27688_15_gram61_right : Option (Grid 12) := box27688_15_gram61_rightRows.map Grid.ofRows
private theorem box27688_15_gram61_right_eq : splitChild? row27688Orientation.signs box27688_15_gram61_run0 0 0 1 7 (-88635463576270) true = box27688_15_gram61_right := by decide +kernel

private def box27688_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram61_left.bind (run row27688Orientation.signs 32 0x10636372607276b13261603163b996b761b7b17661a5b193a673b3a2763276b196716371b26163b7b17661a5b193a6737632632163b761757632753263b996736352763263b952b69673b5736352762152b6b27352736152b371537152b6b1a575a3b573b2735273b173b371537196b7b397b197b1a5b57397409140b39775a3a27321739043637253719741403132a03270a18775a3a1738173a0739143637143717031))).map Grid.toRows)
private def box27688_15_gram62_run0 : Option (Grid 12) := box27688_15_gram62_run0Rows.map Grid.ofRows
private theorem box27688_15_gram62_run0_eq : (box27688_15_gram61_left.bind (run row27688Orientation.signs 32 0x10636372607276b13261603163b996b761b7b17661a5b193a673b3a2763276b196716371b26163b7b17661a5b193a6737632632163b761757632753263b996736352763263b952b69673b5736352762152b6b27352736152b371537152b6b1a575a3b573b2735273b173b371537196b7b397b197b1a5b57397409140b39775a3a27321739043637253719741403132a03270a18775a3a1738173a0739143637143717031)) = box27688_15_gram62_run0 := by decide +kernel

private def box27688_15_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram62_run0.bind (run row27688Orientation.signs 32 0x10636372607276b13261603163b996b761b7b17661a5b193a673b3a2763276b196716371b26163b7b17661a5b193a6737632632163b761757632753263b996736352763263b952b69673b5736352762152b6b27352736152b371537152b6b1a575a3b573))).map Grid.toRows)
private def box27688_15_gram62_run32 : Option (Grid 12) := box27688_15_gram62_run32Rows.map Grid.ofRows
private theorem box27688_15_gram62_run32_eq : (box27688_15_gram62_run0.bind (run row27688Orientation.signs 32 0x10636372607276b13261603163b996b761b7b17661a5b193a673b3a2763276b196716371b26163b7b17661a5b193a6737632632163b761757632753263b996736352763263b952b69673b5736352762152b6b27352736152b371537152b6b1a575a3b573)) = box27688_15_gram62_run32 := by decide +kernel

private def box27688_15_gram62_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram62_run32.bind (run row27688Orientation.signs 18 0x10636372607276b13261603163b996b761b7b17661a5b193a673b3a2763276b196716371))).map Grid.toRows)
private def box27688_15_gram62_run64 : Option (Grid 12) := box27688_15_gram62_run64Rows.map Grid.ofRows
private theorem box27688_15_gram62_run64_eq : (box27688_15_gram62_run32.bind (run row27688Orientation.signs 18 0x10636372607276b13261603163b996b761b7b17661a5b193a673b3a2763276b196716371)) = box27688_15_gram62_run64 := by decide +kernel

private theorem box27688_15_gram62_run : box27688_15_gram61_left.bind (run row27688Orientation.signs 82 0x10636372607276b13261603163b996b761b7b17661a5b193a673b3a2763276b196716371b26163b7b17661a5b193a6737632632163b761757632753263b996736352763263b952b69673b5736352762152b6b27352736152b371537152b6b1a575a3b573b2735273b173b371537196b7b397b197b1a5b57397409140b39775a3a27321739043637253719741403132a03270a18775a3a1738173a0739143637143717031) = box27688_15_gram62_run64 :=
  run_from_eq row27688Orientation.signs 32 50 0x10636372607276b13261603163b996b761b7b17661a5b193a673b3a2763276b196716371b26163b7b17661a5b193a6737632632163b761757632753263b996736352763263b952b69673b5736352762152b6b27352736152b371537152b6b1a575a3b573b2735273b173b371537196b7b397b197b1a5b57397409140b39775a3a27321739043637253719741403132a03270a18775a3a1738173a0739143637143717031 box27688_15_gram62_run0_eq (run_from_eq row27688Orientation.signs 32 18 0x10636372607276b13261603163b996b761b7b17661a5b193a673b3a2763276b196716371b26163b7b17661a5b193a6737632632163b761757632753263b996736352763263b952b69673b5736352762152b6b27352736152b371537152b6b1a575a3b573 box27688_15_gram62_run32_eq (box27688_15_gram62_run64_eq))

def box27688_15_gram62 : Tree 12 := .close 82 0x10636372607276b13261603163b996b761b7b17661a5b193a673b3a2763276b196716371b26163b7b17661a5b193a6737632632163b761757632753263b996736352763263b952b69673b5736352762152b6b27352736152b371537152b6b1a575a3b573b2735273b173b371537196b7b397b197b1a5b57397409140b39775a3a27321739043637253719741403132a03270a18775a3a1738173a0739143637143717031
private theorem box27688_15_gram62_checked : box27688_15_gram62.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram61_left = true :=
  Tree.checkToFrom_close_eq box27688_15_gram62_run (by decide +kernel)

private def box27688_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram61_right.bind (run row27688Orientation.signs 20 0xb571b1a5b193b571b371b1a5b571b397b19775a3b1939740914090434031a1739143637143717031))).map Grid.toRows)
private def box27688_15_gram63_run0 : Option (Grid 12) := box27688_15_gram63_run0Rows.map Grid.ofRows
private theorem box27688_15_gram63_run0_eq : (box27688_15_gram61_right.bind (run row27688Orientation.signs 20 0xb571b1a5b193b571b371b1a5b571b397b19775a3b1939740914090434031a1739143637143717031)) = box27688_15_gram63_run0 := by decide +kernel

private theorem box27688_15_gram63_run : box27688_15_gram61_right.bind (run row27688Orientation.signs 20 0xb571b1a5b193b571b371b1a5b571b397b19775a3b1939740914090434031a1739143637143717031) = box27688_15_gram63_run0 :=
  box27688_15_gram63_run0_eq

private def box27688_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram63_run0 0 0 3 7 (43906137629937) false).map Grid.toRows)
private def box27688_15_gram63_left : Option (Grid 12) := box27688_15_gram63_leftRows.map Grid.ofRows
private theorem box27688_15_gram63_left_eq : splitChild? row27688Orientation.signs box27688_15_gram63_run0 0 0 3 7 (43906137629937) false = box27688_15_gram63_left := by decide +kernel

private def box27688_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram63_run0 0 0 3 7 (43906137629937) true).map Grid.toRows)
private def box27688_15_gram63_right : Option (Grid 12) := box27688_15_gram63_rightRows.map Grid.ofRows
private theorem box27688_15_gram63_right_eq : splitChild? row27688Orientation.signs box27688_15_gram63_run0 0 0 3 7 (43906137629937) true = box27688_15_gram63_right := by decide +kernel

private def box27688_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram63_left.bind (run row27688Orientation.signs 32 0x21b661a5a67575a3b193a673b273635276327532b3715371752132a0914063b9b39752b6b1a59673b2735273a1732173a07363527632b571b3715371403132a03270974096b7b397a387a08752b6b1a575a3b193b2735273a173a0738073914390436372b3715371437170313270))).map Grid.toRows)
private def box27688_15_gram64_run0 : Option (Grid 12) := box27688_15_gram64_run0Rows.map Grid.ofRows
private theorem box27688_15_gram64_run0_eq : (box27688_15_gram63_left.bind (run row27688Orientation.signs 32 0x21b661a5a67575a3b193a673b273635276327532b3715371752132a0914063b9b39752b6b1a59673b2735273a1732173a07363527632b571b3715371403132a03270974096b7b397a387a08752b6b1a575a3b193b2735273a173a0738073914390436372b3715371437170313270)) = box27688_15_gram64_run0 := by decide +kernel

private def box27688_15_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram64_run0.bind (run row27688Orientation.signs 23 0x21b661a5a67575a3b193a673b273635276327532b3715371752132a0914063b9b39752b6b1a59673b2735273a173))).map Grid.toRows)
private def box27688_15_gram64_run32 : Option (Grid 12) := box27688_15_gram64_run32Rows.map Grid.ofRows
private theorem box27688_15_gram64_run32_eq : (box27688_15_gram64_run0.bind (run row27688Orientation.signs 23 0x21b661a5a67575a3b193a673b273635276327532b3715371752132a0914063b9b39752b6b1a59673b2735273a173)) = box27688_15_gram64_run32 := by decide +kernel

private theorem box27688_15_gram64_run : box27688_15_gram63_left.bind (run row27688Orientation.signs 55 0x21b661a5a67575a3b193a673b273635276327532b3715371752132a0914063b9b39752b6b1a59673b2735273a1732173a07363527632b571b3715371403132a03270974096b7b397a387a08752b6b1a575a3b193b2735273a173a0738073914390436372b3715371437170313270) = box27688_15_gram64_run32 :=
  run_from_eq row27688Orientation.signs 32 23 0x21b661a5a67575a3b193a673b273635276327532b3715371752132a0914063b9b39752b6b1a59673b2735273a1732173a07363527632b571b3715371403132a03270974096b7b397a387a08752b6b1a575a3b193b2735273a173a0738073914390436372b3715371437170313270 box27688_15_gram64_run0_eq (box27688_15_gram64_run32_eq)

def box27688_15_gram64 : Tree 12 := .close 55 0x21b661a5a67575a3b193a673b273635276327532b3715371752132a0914063b9b39752b6b1a59673b2735273a1732173a07363527632b571b3715371403132a03270974096b7b397a387a08752b6b1a575a3b193b2735273a173a0738073914390436372b3715371437170313270
private theorem box27688_15_gram64_checked : box27688_15_gram64.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram63_left = true :=
  Tree.checkToFrom_close_eq box27688_15_gram64_run (by decide +kernel)

private def box27688_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram63_right.bind (run row27688Orientation.signs 16 0x7152753252b6b5a375a3b27352732173b3715371b39775a332709740a3877031))).map Grid.toRows)
private def box27688_15_gram65_run0 : Option (Grid 12) := box27688_15_gram65_run0Rows.map Grid.ofRows
private theorem box27688_15_gram65_run0_eq : (box27688_15_gram63_right.bind (run row27688Orientation.signs 16 0x7152753252b6b5a375a3b27352732173b3715371b39775a332709740a3877031)) = box27688_15_gram65_run0 := by decide +kernel

private theorem box27688_15_gram65_run : box27688_15_gram63_right.bind (run row27688Orientation.signs 16 0x7152753252b6b5a375a3b27352732173b3715371b39775a332709740a3877031) = box27688_15_gram65_run0 :=
  box27688_15_gram65_run0_eq

def box27688_15_gram65 : Tree 12 := .close 16 0x7152753252b6b5a375a3b27352732173b3715371b39775a332709740a3877031
private theorem box27688_15_gram65_checked : box27688_15_gram65.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram63_right = true :=
  Tree.checkToFrom_close_eq box27688_15_gram65_run (by decide +kernel)

def box27688_15_gram63 : Tree 12 := .split 20 0xb571b1a5b193b571b371b1a5b571b397b19775a3b1939740914090434031a1739143637143717031 3 7 (43906137629937) box27688_15_gram64 box27688_15_gram65
private theorem box27688_15_gram63_checked : box27688_15_gram63.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram61_right = true :=
  Tree.checkToFrom_split_eq box27688_15_gram63_run box27688_15_gram63_left_eq box27688_15_gram63_right_eq box27688_15_gram64_checked box27688_15_gram65_checked

def box27688_15_gram61 : Tree 12 := .split 3 0xa387a0877031 1 7 (-88635463576270) box27688_15_gram62 box27688_15_gram63
private theorem box27688_15_gram61_checked : box27688_15_gram61.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram53_right = true :=
  Tree.checkToFrom_split_eq box27688_15_gram61_run box27688_15_gram61_left_eq box27688_15_gram61_right_eq box27688_15_gram62_checked box27688_15_gram63_checked

def box27688_15_gram53 : Tree 12 := .split 4 0x43a797b4a471a187 3 7 (39229549071159) box27688_15_gram54 box27688_15_gram61
theorem box27688_15_gram53_checked : box27688_15_gram53.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram52_left = true :=
  Tree.checkToFrom_split_eq box27688_15_gram53_run box27688_15_gram53_left_eq box27688_15_gram53_right_eq box27688_15_gram54_checked box27688_15_gram61_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
