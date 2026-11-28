module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram166_right.bind (run row27686Orientation.signs 3 0x75a3a351a931))).map Grid.toRows)
private def box27686_26_gram270_run0 : Option (Grid 12) := box27686_26_gram270_run0Rows.map Grid.ofRows
private theorem box27686_26_gram270_run0_eq : (box27686_26_gram166_right.bind (run row27686Orientation.signs 3 0x75a3a351a931)) = box27686_26_gram270_run0 := by decide +kernel

private theorem box27686_26_gram270_run : box27686_26_gram166_right.bind (run row27686Orientation.signs 3 0x75a3a351a931) = box27686_26_gram270_run0 :=
  box27686_26_gram270_run0_eq

private def box27686_26_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram270_run0 0 0 1 7 (-160859968683999) false).map Grid.toRows)
private def box27686_26_gram270_left : Option (Grid 12) := box27686_26_gram270_leftRows.map Grid.ofRows
private theorem box27686_26_gram270_left_eq : splitChild? row27686Orientation.signs box27686_26_gram270_run0 0 0 1 7 (-160859968683999) false = box27686_26_gram270_left := by decide +kernel

private def box27686_26_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram270_run0 0 0 1 7 (-160859968683999) true).map Grid.toRows)
private def box27686_26_gram270_right : Option (Grid 12) := box27686_26_gram270_rightRows.map Grid.ofRows
private theorem box27686_26_gram270_right_eq : splitChild? row27686Orientation.signs box27686_26_gram270_run0 0 0 1 7 (-160859968683999) true = box27686_26_gram270_right := by decide +kernel

private def box27686_26_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram270_left.bind (run row27686Orientation.signs 19 0x21a771a5a17575a3a2733271a351735175317130321053a771a5a17521733271735170517531))).map Grid.toRows)
private def box27686_26_gram271_run0 : Option (Grid 12) := box27686_26_gram271_run0Rows.map Grid.ofRows
private theorem box27686_26_gram271_run0_eq : (box27686_26_gram270_left.bind (run row27686Orientation.signs 19 0x21a771a5a17575a3a2733271a351735175317130321053a771a5a17521733271735170517531)) = box27686_26_gram271_run0 := by decide +kernel

private theorem box27686_26_gram271_run : box27686_26_gram270_left.bind (run row27686Orientation.signs 19 0x21a771a5a17575a3a2733271a351735175317130321053a771a5a17521733271735170517531) = box27686_26_gram271_run0 :=
  box27686_26_gram271_run0_eq

def box27686_26_gram271 : Tree 12 := .close 19 0x21a771a5a17575a3a2733271a351735175317130321053a771a5a17521733271735170517531
private theorem box27686_26_gram271_checked : box27686_26_gram271.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram270_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram271_run (by decide +kernel)

private def box27686_26_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram270_right.bind (run row27686Orientation.signs 2 0x43755471))).map Grid.toRows)
private def box27686_26_gram272_run0 : Option (Grid 12) := box27686_26_gram272_run0Rows.map Grid.ofRows
private theorem box27686_26_gram272_run0_eq : (box27686_26_gram270_right.bind (run row27686Orientation.signs 2 0x43755471)) = box27686_26_gram272_run0 := by decide +kernel

private theorem box27686_26_gram272_run : box27686_26_gram270_right.bind (run row27686Orientation.signs 2 0x43755471) = box27686_26_gram272_run0 :=
  box27686_26_gram272_run0_eq

private def box27686_26_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram272_run0 0 0 3 7 (-3476440849032) false).map Grid.toRows)
private def box27686_26_gram272_left : Option (Grid 12) := box27686_26_gram272_leftRows.map Grid.ofRows
private theorem box27686_26_gram272_left_eq : splitChild? row27686Orientation.signs box27686_26_gram272_run0 0 0 3 7 (-3476440849032) false = box27686_26_gram272_left := by decide +kernel

private def box27686_26_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram272_run0 0 0 3 7 (-3476440849032) true).map Grid.toRows)
private def box27686_26_gram272_right : Option (Grid 12) := box27686_26_gram272_rightRows.map Grid.ofRows
private theorem box27686_26_gram272_right_eq : splitChild? row27686Orientation.signs box27686_26_gram272_run0 0 0 3 7 (-3476440849032) true = box27686_26_gram272_right := by decide +kernel

private theorem box27686_26_gram273_run : box27686_26_gram272_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram272_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram272_left

private def box27686_26_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram272_left 0 0 1 10 (186138645909633) false).map Grid.toRows)
private def box27686_26_gram273_left : Option (Grid 12) := box27686_26_gram273_leftRows.map Grid.ofRows
private theorem box27686_26_gram273_left_eq : splitChild? row27686Orientation.signs box27686_26_gram272_left 0 0 1 10 (186138645909633) false = box27686_26_gram273_left := by decide +kernel

private def box27686_26_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram272_left 0 0 1 10 (186138645909633) true).map Grid.toRows)
private def box27686_26_gram273_right : Option (Grid 12) := box27686_26_gram273_rightRows.map Grid.ofRows
private theorem box27686_26_gram273_right_eq : splitChild? row27686Orientation.signs box27686_26_gram272_left 0 0 1 10 (186138645909633) true = box27686_26_gram273_right := by decide +kernel

private def box27686_26_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram273_left.bind (run row27686Orientation.signs 4 0x80a3a03187a381a3))).map Grid.toRows)
private def box27686_26_gram274_run0 : Option (Grid 12) := box27686_26_gram274_run0Rows.map Grid.ofRows
private theorem box27686_26_gram274_run0_eq : (box27686_26_gram273_left.bind (run row27686Orientation.signs 4 0x80a3a03187a381a3)) = box27686_26_gram274_run0 := by decide +kernel

private theorem box27686_26_gram274_run : box27686_26_gram273_left.bind (run row27686Orientation.signs 4 0x80a3a03187a381a3) = box27686_26_gram274_run0 :=
  box27686_26_gram274_run0_eq

private def box27686_26_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram274_run0 0 0 1 7 (-139544374338108) false).map Grid.toRows)
private def box27686_26_gram274_left : Option (Grid 12) := box27686_26_gram274_leftRows.map Grid.ofRows
private theorem box27686_26_gram274_left_eq : splitChild? row27686Orientation.signs box27686_26_gram274_run0 0 0 1 7 (-139544374338108) false = box27686_26_gram274_left := by decide +kernel

private def box27686_26_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram274_run0 0 0 1 7 (-139544374338108) true).map Grid.toRows)
private def box27686_26_gram274_right : Option (Grid 12) := box27686_26_gram274_rightRows.map Grid.ofRows
private theorem box27686_26_gram274_right_eq : splitChild? row27686Orientation.signs box27686_26_gram274_run0 0 0 1 7 (-139544374338108) true = box27686_26_gram274_right := by decide +kernel

private def box27686_26_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram274_left.bind (run row27686Orientation.signs 16 0xa3519840974084938471537140319870a940974075a184a1a471437197417031))).map Grid.toRows)
private def box27686_26_gram275_run0 : Option (Grid 12) := box27686_26_gram275_run0Rows.map Grid.ofRows
private theorem box27686_26_gram275_run0_eq : (box27686_26_gram274_left.bind (run row27686Orientation.signs 16 0xa3519840974084938471537140319870a940974075a184a1a471437197417031)) = box27686_26_gram275_run0 := by decide +kernel

private theorem box27686_26_gram275_run : box27686_26_gram274_left.bind (run row27686Orientation.signs 16 0xa3519840974084938471537140319870a940974075a184a1a471437197417031) = box27686_26_gram275_run0 :=
  box27686_26_gram275_run0_eq

private def box27686_26_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram275_run0 0 0 3 7 (-15268202445207) false).map Grid.toRows)
private def box27686_26_gram275_left : Option (Grid 12) := box27686_26_gram275_leftRows.map Grid.ofRows
private theorem box27686_26_gram275_left_eq : splitChild? row27686Orientation.signs box27686_26_gram275_run0 0 0 3 7 (-15268202445207) false = box27686_26_gram275_left := by decide +kernel

private def box27686_26_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram275_run0 0 0 3 7 (-15268202445207) true).map Grid.toRows)
private def box27686_26_gram275_right : Option (Grid 12) := box27686_26_gram275_rightRows.map Grid.ofRows
private theorem box27686_26_gram275_right_eq : splitChild? row27686Orientation.signs box27686_26_gram275_run0 0 0 3 7 (-15268202445207) true = box27686_26_gram275_right := by decide +kernel

private def box27686_26_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram275_left.bind (run row27686Orientation.signs 27 0xb197b1757194917475b397a391a3b783b573b173b753b3a9a9b8b7a8ba81b1988793b193a973987391739740b39887a3987390737031))).map Grid.toRows)
private def box27686_26_gram276_run0 : Option (Grid 12) := box27686_26_gram276_run0Rows.map Grid.ofRows
private theorem box27686_26_gram276_run0_eq : (box27686_26_gram275_left.bind (run row27686Orientation.signs 27 0xb197b1757194917475b397a391a3b783b573b173b753b3a9a9b8b7a8ba81b1988793b193a973987391739740b39887a3987390737031)) = box27686_26_gram276_run0 := by decide +kernel

private theorem box27686_26_gram276_run : box27686_26_gram275_left.bind (run row27686Orientation.signs 27 0xb197b1757194917475b397a391a3b783b573b173b753b3a9a9b8b7a8ba81b1988793b193a973987391739740b39887a3987390737031) = box27686_26_gram276_run0 :=
  box27686_26_gram276_run0_eq

def box27686_26_gram276 : Tree 12 := .close 27 0xb197b1757194917475b397a391a3b783b573b173b753b3a9a9b8b7a8ba81b1988793b193a973987391739740b39887a3987390737031
private theorem box27686_26_gram276_checked : box27686_26_gram276.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram275_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram276_run (by decide +kernel)

private def box27686_26_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram275_right.bind (run row27686Orientation.signs 32 0x97b575b3b793b5739573b753b3a9a9b895b8b7a8ba98b37575a3b783a9739873b573857385a1ba81a351b3a9b7a8b398b19887a375a38793b193ba83a983a973987391735371a3519740b39887a375a398739073537175317031))).map Grid.toRows)
private def box27686_26_gram277_run0 : Option (Grid 12) := box27686_26_gram277_run0Rows.map Grid.ofRows
private theorem box27686_26_gram277_run0_eq : (box27686_26_gram275_right.bind (run row27686Orientation.signs 32 0x97b575b3b793b5739573b753b3a9a9b895b8b7a8ba98b37575a3b783a9739873b573857385a1ba81a351b3a9b7a8b398b19887a375a38793b193ba83a983a973987391735371a3519740b39887a375a398739073537175317031)) = box27686_26_gram277_run0 := by decide +kernel

private def box27686_26_gram277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram277_run0.bind (run row27686Orientation.signs 13 0x97b575b3b793b5739573b753b3a9a9b895b8b7a8ba98b37575a3))).map Grid.toRows)
private def box27686_26_gram277_run32 : Option (Grid 12) := box27686_26_gram277_run32Rows.map Grid.ofRows
private theorem box27686_26_gram277_run32_eq : (box27686_26_gram277_run0.bind (run row27686Orientation.signs 13 0x97b575b3b793b5739573b753b3a9a9b895b8b7a8ba98b37575a3)) = box27686_26_gram277_run32 := by decide +kernel

private theorem box27686_26_gram277_run : box27686_26_gram275_right.bind (run row27686Orientation.signs 45 0x97b575b3b793b5739573b753b3a9a9b895b8b7a8ba98b37575a3b783a9739873b573857385a1ba81a351b3a9b7a8b398b19887a375a38793b193ba83a983a973987391735371a3519740b39887a375a398739073537175317031) = box27686_26_gram277_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x97b575b3b793b5739573b753b3a9a9b895b8b7a8ba98b37575a3b783a9739873b573857385a1ba81a351b3a9b7a8b398b19887a375a38793b193ba83a983a973987391735371a3519740b39887a375a398739073537175317031 box27686_26_gram277_run0_eq (box27686_26_gram277_run32_eq)

def box27686_26_gram277 : Tree 12 := .close 45 0x97b575b3b793b5739573b753b3a9a9b895b8b7a8ba98b37575a3b783a9739873b573857385a1ba81a351b3a9b7a8b398b19887a375a38793b193ba83a983a973987391735371a3519740b39887a375a398739073537175317031
private theorem box27686_26_gram277_checked : box27686_26_gram277.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram275_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram277_run (by decide +kernel)

def box27686_26_gram275 : Tree 12 := .split 16 0xa3519840974084938471537140319870a940974075a184a1a471437197417031 3 7 (-15268202445207) box27686_26_gram276 box27686_26_gram277
private theorem box27686_26_gram275_checked : box27686_26_gram275.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram274_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram275_run box27686_26_gram275_left_eq box27686_26_gram275_right_eq box27686_26_gram276_checked box27686_26_gram277_checked

private def box27686_26_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram274_right.bind (run row27686Orientation.signs 11 0x984084938471974140319810914387a184a1a4714371))).map Grid.toRows)
private def box27686_26_gram278_run0 : Option (Grid 12) := box27686_26_gram278_run0Rows.map Grid.ofRows
private theorem box27686_26_gram278_run0_eq : (box27686_26_gram274_right.bind (run row27686Orientation.signs 11 0x984084938471974140319810914387a184a1a4714371)) = box27686_26_gram278_run0 := by decide +kernel

private theorem box27686_26_gram278_run : box27686_26_gram274_right.bind (run row27686Orientation.signs 11 0x984084938471974140319810914387a184a1a4714371) = box27686_26_gram278_run0 :=
  box27686_26_gram278_run0_eq

private def box27686_26_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram278_run0 0 0 3 7 (-15268202445207) false).map Grid.toRows)
private def box27686_26_gram278_left : Option (Grid 12) := box27686_26_gram278_leftRows.map Grid.ofRows
private theorem box27686_26_gram278_left_eq : splitChild? row27686Orientation.signs box27686_26_gram278_run0 0 0 3 7 (-15268202445207) false = box27686_26_gram278_left := by decide +kernel

private def box27686_26_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram278_run0 0 0 3 7 (-15268202445207) true).map Grid.toRows)
private def box27686_26_gram278_right : Option (Grid 12) := box27686_26_gram278_rightRows.map Grid.ofRows
private theorem box27686_26_gram278_right_eq : splitChild? row27686Orientation.signs box27686_26_gram278_run0 0 0 3 7 (-15268202445207) true = box27686_26_gram278_right := by decide +kernel

private def box27686_26_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram278_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b753b3a9a9b8b7a8a9739873b573ba81b78153719740b7a8b398b19875a38793b193ba839873917375a15371403132709740b39887a3a9839873a173907375a1a371437170314031974087a381a371a3a37143717031))).map Grid.toRows)
private def box27686_26_gram279_run0 : Option (Grid 12) := box27686_26_gram279_run0Rows.map Grid.ofRows
private theorem box27686_26_gram279_run0_eq : (box27686_26_gram278_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b753b3a9a9b8b7a8a9739873b573ba81b78153719740b7a8b398b19875a38793b193ba839873917375a15371403132709740b39887a3a9839873a173907375a1a371437170314031974087a381a371a3a37143717031)) = box27686_26_gram279_run0 := by decide +kernel

private def box27686_26_gram279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram279_run0.bind (run row27686Orientation.signs 16 0x52b6b265b573b2735273b753b3a9a9b8b7a8a9739873b573ba81b78153719740))).map Grid.toRows)
private def box27686_26_gram279_run32 : Option (Grid 12) := box27686_26_gram279_run32Rows.map Grid.ofRows
private theorem box27686_26_gram279_run32_eq : (box27686_26_gram279_run0.bind (run row27686Orientation.signs 16 0x52b6b265b573b2735273b753b3a9a9b8b7a8a9739873b573ba81b78153719740)) = box27686_26_gram279_run32 := by decide +kernel

private theorem box27686_26_gram279_run : box27686_26_gram278_left.bind (run row27686Orientation.signs 48 0x52b6b265b573b2735273b753b3a9a9b8b7a8a9739873b573ba81b78153719740b7a8b398b19875a38793b193ba839873917375a15371403132709740b39887a3a9839873a173907375a1a371437170314031974087a381a371a3a37143717031) = box27686_26_gram279_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x52b6b265b573b2735273b753b3a9a9b8b7a8a9739873b573ba81b78153719740b7a8b398b19875a38793b193ba839873917375a15371403132709740b39887a3a9839873a173907375a1a371437170314031974087a381a371a3a37143717031 box27686_26_gram279_run0_eq (box27686_26_gram279_run32_eq)

def box27686_26_gram279 : Tree 12 := .close 48 0x52b6b265b573b2735273b753b3a9a9b8b7a8a9739873b573ba81b78153719740b7a8b398b19875a38793b193ba839873917375a15371403132709740b39887a3a9839873a173907375a1a371437170314031974087a381a371a3a37143717031
private theorem box27686_26_gram279_checked : box27686_26_gram279.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram278_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram279_run (by decide +kernel)

private def box27686_26_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram278_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_26_gram280_run0 : Option (Grid 12) := box27686_26_gram280_run0Rows.map Grid.ofRows
private theorem box27686_26_gram280_run0_eq : (box27686_26_gram278_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_26_gram280_run0 := by decide +kernel

private theorem box27686_26_gram280_run : box27686_26_gram278_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_26_gram280_run0 :=
  box27686_26_gram280_run0_eq

private def box27686_26_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram280_run0 0 0 1 10 (174820334923397) false).map Grid.toRows)
private def box27686_26_gram280_left : Option (Grid 12) := box27686_26_gram280_leftRows.map Grid.ofRows
private theorem box27686_26_gram280_left_eq : splitChild? row27686Orientation.signs box27686_26_gram280_run0 0 0 1 10 (174820334923397) false = box27686_26_gram280_left := by decide +kernel

private def box27686_26_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram280_run0 0 0 1 10 (174820334923397) true).map Grid.toRows)
private def box27686_26_gram280_right : Option (Grid 12) := box27686_26_gram280_rightRows.map Grid.ofRows
private theorem box27686_26_gram280_right_eq : splitChild? row27686Orientation.signs box27686_26_gram280_run0 0 0 1 10 (174820334923397) true = box27686_26_gram280_right := by decide +kernel

private def box27686_26_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram280_left.bind (run row27686Orientation.signs 5 0xb3989873974087a3a341))).map Grid.toRows)
private def box27686_26_gram281_run0 : Option (Grid 12) := box27686_26_gram281_run0Rows.map Grid.ofRows
private theorem box27686_26_gram281_run0_eq : (box27686_26_gram280_left.bind (run row27686Orientation.signs 5 0xb3989873974087a3a341)) = box27686_26_gram281_run0 := by decide +kernel

private theorem box27686_26_gram281_run : box27686_26_gram280_left.bind (run row27686Orientation.signs 5 0xb3989873974087a3a341) = box27686_26_gram281_run0 :=
  box27686_26_gram281_run0_eq

private def box27686_26_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram281_run0 0 0 1 7 (-128886577165163) false).map Grid.toRows)
private def box27686_26_gram281_left : Option (Grid 12) := box27686_26_gram281_leftRows.map Grid.ofRows
private theorem box27686_26_gram281_left_eq : splitChild? row27686Orientation.signs box27686_26_gram281_run0 0 0 1 7 (-128886577165163) false = box27686_26_gram281_left := by decide +kernel

private def box27686_26_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram281_run0 0 0 1 7 (-128886577165163) true).map Grid.toRows)
private def box27686_26_gram281_right : Option (Grid 12) := box27686_26_gram281_rightRows.map Grid.ofRows
private theorem box27686_26_gram281_right_eq : splitChild? row27686Orientation.signs box27686_26_gram281_run0 0 0 1 7 (-128886577165163) true = box27686_26_gram281_right := by decide +kernel

private def box27686_26_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram281_left.bind (run row27686Orientation.signs 29 0xb793b753b3a9a9b8b7a8b375a973ba81b781a9409740b7a8b19875a381a38793b193987391739073ba815371a34140319740b19375a143717031))).map Grid.toRows)
private def box27686_26_gram282_run0 : Option (Grid 12) := box27686_26_gram282_run0Rows.map Grid.ofRows
private theorem box27686_26_gram282_run0_eq : (box27686_26_gram281_left.bind (run row27686Orientation.signs 29 0xb793b753b3a9a9b8b7a8b375a973ba81b781a9409740b7a8b19875a381a38793b193987391739073ba815371a34140319740b19375a143717031)) = box27686_26_gram282_run0 := by decide +kernel

private theorem box27686_26_gram282_run : box27686_26_gram281_left.bind (run row27686Orientation.signs 29 0xb793b753b3a9a9b8b7a8b375a973ba81b781a9409740b7a8b19875a381a38793b193987391739073ba815371a34140319740b19375a143717031) = box27686_26_gram282_run0 :=
  box27686_26_gram282_run0_eq

def box27686_26_gram282 : Tree 12 := .close 29 0xb793b753b3a9a9b8b7a8b375a973ba81b781a9409740b7a8b19875a381a38793b193987391739073ba815371a34140319740b19375a143717031
private theorem box27686_26_gram282_checked : box27686_26_gram282.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram281_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram282_run (by decide +kernel)

private def box27686_26_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram281_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b3a9a9b8b7a887a1ba81a940b398b19881a390a3b1939873a341a03140313270a9409740b3a8a0739073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_26_gram283_run0 : Option (Grid 12) := box27686_26_gram283_run0Rows.map Grid.ofRows
private theorem box27686_26_gram283_run0_eq : (box27686_26_gram281_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b3a9a9b8b7a887a1ba81a940b398b19881a390a3b1939873a341a03140313270a9409740b3a8a0739073914375a1a471a37143717031)) = box27686_26_gram283_run0 := by decide +kernel

private theorem box27686_26_gram283_run : box27686_26_gram281_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b3a9a9b8b7a887a1ba81a940b398b19881a390a3b1939873a341a03140313270a9409740b3a8a0739073914375a1a471a37143717031) = box27686_26_gram283_run0 :=
  box27686_26_gram283_run0_eq

def box27686_26_gram283 : Tree 12 := .close 32 0x52b6b265b573b2735273b3a9a9b8b7a887a1ba81a940b398b19881a390a3b1939873a341a03140313270a9409740b3a8a0739073914375a1a471a37143717031
private theorem box27686_26_gram283_checked : box27686_26_gram283.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram281_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram283_run (by decide +kernel)

def box27686_26_gram281 : Tree 12 := .split 5 0xb3989873974087a3a341 1 7 (-128886577165163) box27686_26_gram282 box27686_26_gram283
private theorem box27686_26_gram281_checked : box27686_26_gram281.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram280_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram281_run box27686_26_gram281_left_eq box27686_26_gram281_right_eq box27686_26_gram282_checked box27686_26_gram283_checked

private def box27686_26_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram280_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_26_gram284_run0 : Option (Grid 12) := box27686_26_gram284_run0Rows.map Grid.ofRows
private theorem box27686_26_gram284_run0_eq : (box27686_26_gram280_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_26_gram284_run0 := by decide +kernel

private theorem box27686_26_gram284_run : box27686_26_gram280_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_26_gram284_run0 :=
  box27686_26_gram284_run0_eq

def box27686_26_gram284 : Tree 12 := .close 1 0xa031
private theorem box27686_26_gram284_checked : box27686_26_gram284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram280_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram284_run (by decide +kernel)

def box27686_26_gram280 : Tree 12 := .split 1 0x7031 1 10 (174820334923397) box27686_26_gram281 box27686_26_gram284
private theorem box27686_26_gram280_checked : box27686_26_gram280.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram278_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram280_run box27686_26_gram280_left_eq box27686_26_gram280_right_eq box27686_26_gram281_checked box27686_26_gram284_checked

def box27686_26_gram278 : Tree 12 := .split 11 0x984084938471974140319810914387a184a1a4714371 3 7 (-15268202445207) box27686_26_gram279 box27686_26_gram280
private theorem box27686_26_gram278_checked : box27686_26_gram278.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram274_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram278_run box27686_26_gram278_left_eq box27686_26_gram278_right_eq box27686_26_gram279_checked box27686_26_gram280_checked

def box27686_26_gram274 : Tree 12 := .split 4 0x80a3a03187a381a3 1 7 (-139544374338108) box27686_26_gram275 box27686_26_gram278
private theorem box27686_26_gram274_checked : box27686_26_gram274.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram273_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram274_run box27686_26_gram274_left_eq box27686_26_gram274_right_eq box27686_26_gram275_checked box27686_26_gram278_checked

private def box27686_26_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram273_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_26_gram285_run0 : Option (Grid 12) := box27686_26_gram285_run0Rows.map Grid.ofRows
private theorem box27686_26_gram285_run0_eq : (box27686_26_gram273_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_26_gram285_run0 := by decide +kernel

private theorem box27686_26_gram285_run : box27686_26_gram273_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_26_gram285_run0 :=
  box27686_26_gram285_run0_eq

def box27686_26_gram285 : Tree 12 := .close 1 0xa031
private theorem box27686_26_gram285_checked : box27686_26_gram285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram273_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram285_run (by decide +kernel)

def box27686_26_gram273 : Tree 12 := .split 0 0x0 1 10 (186138645909633) box27686_26_gram274 box27686_26_gram285
private theorem box27686_26_gram273_checked : box27686_26_gram273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram272_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram273_run box27686_26_gram273_left_eq box27686_26_gram273_right_eq box27686_26_gram274_checked box27686_26_gram285_checked

private def box27686_26_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram272_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_26_gram286_run0 : Option (Grid 12) := box27686_26_gram286_run0Rows.map Grid.ofRows
private theorem box27686_26_gram286_run0_eq : (box27686_26_gram272_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_26_gram286_run0 := by decide +kernel

private theorem box27686_26_gram286_run : box27686_26_gram272_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_26_gram286_run0 :=
  box27686_26_gram286_run0_eq

private def box27686_26_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram286_run0 0 0 1 10 (186138645909633) false).map Grid.toRows)
private def box27686_26_gram286_left : Option (Grid 12) := box27686_26_gram286_leftRows.map Grid.ofRows
private theorem box27686_26_gram286_left_eq : splitChild? row27686Orientation.signs box27686_26_gram286_run0 0 0 1 10 (186138645909633) false = box27686_26_gram286_left := by decide +kernel

private def box27686_26_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram286_run0 0 0 1 10 (186138645909633) true).map Grid.toRows)
private def box27686_26_gram286_right : Option (Grid 12) := box27686_26_gram286_rightRows.map Grid.ofRows
private theorem box27686_26_gram286_right_eq : splitChild? row27686Orientation.signs box27686_26_gram286_run0 0 0 1 10 (186138645909633) true = box27686_26_gram286_right := by decide +kernel

private def box27686_26_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram286_left.bind (run row27686Orientation.signs 2 0xa03175a3))).map Grid.toRows)
private def box27686_26_gram287_run0 : Option (Grid 12) := box27686_26_gram287_run0Rows.map Grid.ofRows
private theorem box27686_26_gram287_run0_eq : (box27686_26_gram286_left.bind (run row27686Orientation.signs 2 0xa03175a3)) = box27686_26_gram287_run0 := by decide +kernel

private theorem box27686_26_gram287_run : box27686_26_gram286_left.bind (run row27686Orientation.signs 2 0xa03175a3) = box27686_26_gram287_run0 :=
  box27686_26_gram287_run0_eq

private def box27686_26_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram287_run0 0 0 1 7 (-139544374338108) false).map Grid.toRows)
private def box27686_26_gram287_left : Option (Grid 12) := box27686_26_gram287_leftRows.map Grid.ofRows
private theorem box27686_26_gram287_left_eq : splitChild? row27686Orientation.signs box27686_26_gram287_run0 0 0 1 7 (-139544374338108) false = box27686_26_gram287_left := by decide +kernel

private def box27686_26_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram287_run0 0 0 1 7 (-139544374338108) true).map Grid.toRows)
private def box27686_26_gram287_right : Option (Grid 12) := box27686_26_gram287_rightRows.map Grid.ofRows
private theorem box27686_26_gram287_right_eq : splitChild? row27686Orientation.signs box27686_26_gram287_run0 0 0 1 7 (-139544374338108) true = box27686_26_gram287_right := by decide +kernel

private def box27686_26_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram287_left.bind (run row27686Orientation.signs 7 0xa573a3517351753171a553717531))).map Grid.toRows)
private def box27686_26_gram288_run0 : Option (Grid 12) := box27686_26_gram288_run0Rows.map Grid.ofRows
private theorem box27686_26_gram288_run0_eq : (box27686_26_gram287_left.bind (run row27686Orientation.signs 7 0xa573a3517351753171a553717531)) = box27686_26_gram288_run0 := by decide +kernel

private theorem box27686_26_gram288_run : box27686_26_gram287_left.bind (run row27686Orientation.signs 7 0xa573a3517351753171a553717531) = box27686_26_gram288_run0 :=
  box27686_26_gram288_run0_eq

def box27686_26_gram288 : Tree 12 := .close 7 0xa573a3517351753171a553717531
private theorem box27686_26_gram288_checked : box27686_26_gram288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram287_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram288_run (by decide +kernel)

private def box27686_26_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram287_right.bind (run row27686Orientation.signs 14 0x847180a3849387a198a387a381a3a3414031a94084a1a47143719741))).map Grid.toRows)
private def box27686_26_gram289_run0 : Option (Grid 12) := box27686_26_gram289_run0Rows.map Grid.ofRows
private theorem box27686_26_gram289_run0_eq : (box27686_26_gram287_right.bind (run row27686Orientation.signs 14 0x847180a3849387a198a387a381a3a3414031a94084a1a47143719741)) = box27686_26_gram289_run0 := by decide +kernel

private theorem box27686_26_gram289_run : box27686_26_gram287_right.bind (run row27686Orientation.signs 14 0x847180a3849387a198a387a381a3a3414031a94084a1a47143719741) = box27686_26_gram289_run0 :=
  box27686_26_gram289_run0_eq

private def box27686_26_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram289_run0 0 0 3 7 (8315320747142) false).map Grid.toRows)
private def box27686_26_gram289_left : Option (Grid 12) := box27686_26_gram289_leftRows.map Grid.ofRows
private theorem box27686_26_gram289_left_eq : splitChild? row27686Orientation.signs box27686_26_gram289_run0 0 0 3 7 (8315320747142) false = box27686_26_gram289_left := by decide +kernel

private def box27686_26_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram289_run0 0 0 3 7 (8315320747142) true).map Grid.toRows)
private def box27686_26_gram289_right : Option (Grid 12) := box27686_26_gram289_rightRows.map Grid.ofRows
private theorem box27686_26_gram289_right_eq : splitChild? row27686Orientation.signs box27686_26_gram289_run0 0 0 3 7 (8315320747142) true = box27686_26_gram289_right := by decide +kernel

private def box27686_26_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram289_left.bind (run row27686Orientation.signs 3 0x403143719840))).map Grid.toRows)
private def box27686_26_gram290_run0 : Option (Grid 12) := box27686_26_gram290_run0Rows.map Grid.ofRows
private theorem box27686_26_gram290_run0_eq : (box27686_26_gram289_left.bind (run row27686Orientation.signs 3 0x403143719840)) = box27686_26_gram290_run0 := by decide +kernel

private theorem box27686_26_gram290_run : box27686_26_gram289_left.bind (run row27686Orientation.signs 3 0x403143719840) = box27686_26_gram290_run0 :=
  box27686_26_gram290_run0_eq

private def box27686_26_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram290_run0 0 0 1 10 (174820334923397) false).map Grid.toRows)
private def box27686_26_gram290_left : Option (Grid 12) := box27686_26_gram290_leftRows.map Grid.ofRows
private theorem box27686_26_gram290_left_eq : splitChild? row27686Orientation.signs box27686_26_gram290_run0 0 0 1 10 (174820334923397) false = box27686_26_gram290_left := by decide +kernel

private def box27686_26_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram290_run0 0 0 1 10 (174820334923397) true).map Grid.toRows)
private def box27686_26_gram290_right : Option (Grid 12) := box27686_26_gram290_rightRows.map Grid.ofRows
private theorem box27686_26_gram290_right_eq : splitChild? row27686Orientation.signs box27686_26_gram290_run0 0 0 1 10 (174820334923397) true = box27686_26_gram290_right := by decide +kernel

private theorem box27686_26_gram291_run : box27686_26_gram290_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram290_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram290_left

private def box27686_26_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram290_left 0 0 1 7 (-128886577165163) false).map Grid.toRows)
private def box27686_26_gram291_left : Option (Grid 12) := box27686_26_gram291_leftRows.map Grid.ofRows
private theorem box27686_26_gram291_left_eq : splitChild? row27686Orientation.signs box27686_26_gram290_left 0 0 1 7 (-128886577165163) false = box27686_26_gram291_left := by decide +kernel

private def box27686_26_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram290_left 0 0 1 7 (-128886577165163) true).map Grid.toRows)
private def box27686_26_gram291_right : Option (Grid 12) := box27686_26_gram291_rightRows.map Grid.ofRows
private theorem box27686_26_gram291_right_eq : splitChild? row27686Orientation.signs box27686_26_gram290_left 0 0 1 7 (-128886577165163) true = box27686_26_gram291_right := by decide +kernel

private def box27686_26_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram291_left.bind (run row27686Orientation.signs 32 0xb79597a3b7839573b753875385b9b3a9a9b895b8b7a8b59875a38793ba83a9739873b5739573857385a15371a351974095b8b39887a375a381a38793b78398738573907385a15371a3414031974087a381a375a1a471a371437175317031))).map Grid.toRows)
private def box27686_26_gram292_run0 : Option (Grid 12) := box27686_26_gram292_run0Rows.map Grid.ofRows
private theorem box27686_26_gram292_run0_eq : (box27686_26_gram291_left.bind (run row27686Orientation.signs 32 0xb79597a3b7839573b753875385b9b3a9a9b895b8b7a8b59875a38793ba83a9739873b5739573857385a15371a351974095b8b39887a375a381a38793b78398738573907385a15371a3414031974087a381a375a1a471a371437175317031)) = box27686_26_gram292_run0 := by decide +kernel

private def box27686_26_gram292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram292_run0.bind (run row27686Orientation.signs 15 0xb79597a3b7839573b753875385b9b3a9a9b895b8b7a8b59875a38793ba83))).map Grid.toRows)
private def box27686_26_gram292_run32 : Option (Grid 12) := box27686_26_gram292_run32Rows.map Grid.ofRows
private theorem box27686_26_gram292_run32_eq : (box27686_26_gram292_run0.bind (run row27686Orientation.signs 15 0xb79597a3b7839573b753875385b9b3a9a9b895b8b7a8b59875a38793ba83)) = box27686_26_gram292_run32 := by decide +kernel

private theorem box27686_26_gram292_run : box27686_26_gram291_left.bind (run row27686Orientation.signs 47 0xb79597a3b7839573b753875385b9b3a9a9b895b8b7a8b59875a38793ba83a9739873b5739573857385a15371a351974095b8b39887a375a381a38793b78398738573907385a15371a3414031974087a381a375a1a471a371437175317031) = box27686_26_gram292_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xb79597a3b7839573b753875385b9b3a9a9b895b8b7a8b59875a38793ba83a9739873b5739573857385a15371a351974095b8b39887a375a381a38793b78398738573907385a15371a3414031974087a381a375a1a471a371437175317031 box27686_26_gram292_run0_eq (box27686_26_gram292_run32_eq)

def box27686_26_gram292 : Tree 12 := .close 47 0xb79597a3b7839573b753875385b9b3a9a9b895b8b7a8b59875a38793ba83a9739873b5739573857385a15371a351974095b8b39887a375a381a38793b78398738573907385a15371a3414031974087a381a375a1a471a371437175317031
private theorem box27686_26_gram292_checked : box27686_26_gram292.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram291_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram292_run (by decide +kernel)

private def box27686_26_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram291_right.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a2735273b3a9a9b8b7a8ba81b398b198b193a97398739740b3a8b39898739173907387a1a34140313270974087a375a3a471a37143717031))).map Grid.toRows)
private def box27686_26_gram293_run0 : Option (Grid 12) := box27686_26_gram293_run0Rows.map Grid.ofRows
private theorem box27686_26_gram293_run0_eq : (box27686_26_gram291_right.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a2735273b3a9a9b8b7a8ba81b398b198b193a97398739740b3a8b39898739173907387a1a34140313270974087a375a3a471a37143717031)) = box27686_26_gram293_run0 := by decide +kernel

private theorem box27686_26_gram293_run : box27686_26_gram291_right.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a2735273b3a9a9b8b7a8ba81b398b198b193a97398739740b3a8b39898739173907387a1a34140313270974087a375a3a471a37143717031) = box27686_26_gram293_run0 :=
  box27686_26_gram293_run0_eq

def box27686_26_gram293 : Tree 12 := .close 32 0x52b6b265b2a3b573a2735273b3a9a9b8b7a8ba81b398b198b193a97398739740b3a8b39898739173907387a1a34140313270974087a375a3a471a37143717031
private theorem box27686_26_gram293_checked : box27686_26_gram293.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram291_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram293_run (by decide +kernel)

def box27686_26_gram291 : Tree 12 := .split 0 0x0 1 7 (-128886577165163) box27686_26_gram292 box27686_26_gram293
private theorem box27686_26_gram291_checked : box27686_26_gram291.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram290_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram291_run box27686_26_gram291_left_eq box27686_26_gram291_right_eq box27686_26_gram292_checked box27686_26_gram293_checked

private def box27686_26_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram290_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_26_gram294_run0 : Option (Grid 12) := box27686_26_gram294_run0Rows.map Grid.ofRows
private theorem box27686_26_gram294_run0_eq : (box27686_26_gram290_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_26_gram294_run0 := by decide +kernel

private theorem box27686_26_gram294_run : box27686_26_gram290_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_26_gram294_run0 :=
  box27686_26_gram294_run0_eq

def box27686_26_gram294 : Tree 12 := .close 1 0xa031
private theorem box27686_26_gram294_checked : box27686_26_gram294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram290_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram294_run (by decide +kernel)

def box27686_26_gram290 : Tree 12 := .split 3 0x403143719840 1 10 (174820334923397) box27686_26_gram291 box27686_26_gram294
private theorem box27686_26_gram290_checked : box27686_26_gram290.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram289_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram290_run box27686_26_gram290_left_eq box27686_26_gram290_right_eq box27686_26_gram291_checked box27686_26_gram294_checked

private def box27686_26_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram289_right.bind (run row27686Orientation.signs 3 0x437170319840))).map Grid.toRows)
private def box27686_26_gram295_run0 : Option (Grid 12) := box27686_26_gram295_run0Rows.map Grid.ofRows
private theorem box27686_26_gram295_run0_eq : (box27686_26_gram289_right.bind (run row27686Orientation.signs 3 0x437170319840)) = box27686_26_gram295_run0 := by decide +kernel

private theorem box27686_26_gram295_run : box27686_26_gram289_right.bind (run row27686Orientation.signs 3 0x437170319840) = box27686_26_gram295_run0 :=
  box27686_26_gram295_run0_eq

private def box27686_26_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram295_run0 0 0 1 10 (174820334923397) false).map Grid.toRows)
private def box27686_26_gram295_left : Option (Grid 12) := box27686_26_gram295_leftRows.map Grid.ofRows
private theorem box27686_26_gram295_left_eq : splitChild? row27686Orientation.signs box27686_26_gram295_run0 0 0 1 10 (174820334923397) false = box27686_26_gram295_left := by decide +kernel

private def box27686_26_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram295_run0 0 0 1 10 (174820334923397) true).map Grid.toRows)
private def box27686_26_gram295_right : Option (Grid 12) := box27686_26_gram295_rightRows.map Grid.ofRows
private theorem box27686_26_gram295_right_eq : splitChild? row27686Orientation.signs box27686_26_gram295_run0 0 0 1 10 (174820334923397) true = box27686_26_gram295_right := by decide +kernel

private def box27686_26_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram295_left.bind (run row27686Orientation.signs 19 0x4375537175a390735371a35175a35371a351974075a35371a3514031327075a354a1a4715371))).map Grid.toRows)
private def box27686_26_gram296_run0 : Option (Grid 12) := box27686_26_gram296_run0Rows.map Grid.ofRows
private theorem box27686_26_gram296_run0_eq : (box27686_26_gram295_left.bind (run row27686Orientation.signs 19 0x4375537175a390735371a35175a35371a351974075a35371a3514031327075a354a1a4715371)) = box27686_26_gram296_run0 := by decide +kernel

private theorem box27686_26_gram296_run : box27686_26_gram295_left.bind (run row27686Orientation.signs 19 0x4375537175a390735371a35175a35371a351974075a35371a3514031327075a354a1a4715371) = box27686_26_gram296_run0 :=
  box27686_26_gram296_run0_eq

private def box27686_26_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram296_run0 0 0 1 7 (-128886577165163) false).map Grid.toRows)
private def box27686_26_gram296_left : Option (Grid 12) := box27686_26_gram296_leftRows.map Grid.ofRows
private theorem box27686_26_gram296_left_eq : splitChild? row27686Orientation.signs box27686_26_gram296_run0 0 0 1 7 (-128886577165163) false = box27686_26_gram296_left := by decide +kernel

private def box27686_26_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram296_run0 0 0 1 7 (-128886577165163) true).map Grid.toRows)
private def box27686_26_gram296_right : Option (Grid 12) := box27686_26_gram296_rightRows.map Grid.ofRows
private theorem box27686_26_gram296_right_eq : splitChild? row27686Orientation.signs box27686_26_gram296_run0 0 0 1 7 (-128886577165163) true = box27686_26_gram296_right := by decide +kernel

private def box27686_26_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram296_left.bind (run row27686Orientation.signs 5 0xa031a37575a3a3517531))).map Grid.toRows)
private def box27686_26_gram297_run0 : Option (Grid 12) := box27686_26_gram297_run0Rows.map Grid.ofRows
private theorem box27686_26_gram297_run0_eq : (box27686_26_gram296_left.bind (run row27686Orientation.signs 5 0xa031a37575a3a3517531)) = box27686_26_gram297_run0 := by decide +kernel

private theorem box27686_26_gram297_run : box27686_26_gram296_left.bind (run row27686Orientation.signs 5 0xa031a37575a3a3517531) = box27686_26_gram297_run0 :=
  box27686_26_gram297_run0_eq

def box27686_26_gram297 : Tree 12 := .close 5 0xa031a37575a3a3517531
private theorem box27686_26_gram297_checked : box27686_26_gram297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram296_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram297_run (by decide +kernel)

private def box27686_26_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram296_right.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a2735273ba81b781537132a0b3a9a9b8b7a8b398b1988793b193ba83a9739873a273917332a09740b3a8b39887a375a381a390a3a9839873a273a073a051a3414031a940974087a3a07390735073a4714371a351703140319740))).map Grid.toRows)
private def box27686_26_gram298_run0 : Option (Grid 12) := box27686_26_gram298_run0Rows.map Grid.ofRows
private theorem box27686_26_gram298_run0_eq : (box27686_26_gram296_right.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a2735273ba81b781537132a0b3a9a9b8b7a8b398b1988793b193ba83a9739873a273917332a09740b3a8b39887a375a381a390a3a9839873a273a073a051a3414031a940974087a3a07390735073a4714371a351703140319740)) = box27686_26_gram298_run0 := by decide +kernel

private def box27686_26_gram298_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram298_run0.bind (run row27686Orientation.signs 17 0x52b6b265b2a3b573a2735273ba81b781537132a0b3a9a9b8b7a8b398b1988793b193))).map Grid.toRows)
private def box27686_26_gram298_run32 : Option (Grid 12) := box27686_26_gram298_run32Rows.map Grid.ofRows
private theorem box27686_26_gram298_run32_eq : (box27686_26_gram298_run0.bind (run row27686Orientation.signs 17 0x52b6b265b2a3b573a2735273ba81b781537132a0b3a9a9b8b7a8b398b1988793b193)) = box27686_26_gram298_run32 := by decide +kernel

private theorem box27686_26_gram298_run : box27686_26_gram296_right.bind (run row27686Orientation.signs 49 0x52b6b265b2a3b573a2735273ba81b781537132a0b3a9a9b8b7a8b398b1988793b193ba83a9739873a273917332a09740b3a8b39887a375a381a390a3a9839873a273a073a051a3414031a940974087a3a07390735073a4714371a351703140319740) = box27686_26_gram298_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x52b6b265b2a3b573a2735273ba81b781537132a0b3a9a9b8b7a8b398b1988793b193ba83a9739873a273917332a09740b3a8b39887a375a381a390a3a9839873a273a073a051a3414031a940974087a3a07390735073a4714371a351703140319740 box27686_26_gram298_run0_eq (box27686_26_gram298_run32_eq)

def box27686_26_gram298 : Tree 12 := .close 49 0x52b6b265b2a3b573a2735273ba81b781537132a0b3a9a9b8b7a8b398b1988793b193ba83a9739873a273917332a09740b3a8b39887a375a381a390a3a9839873a273a073a051a3414031a940974087a3a07390735073a4714371a351703140319740
private theorem box27686_26_gram298_checked : box27686_26_gram298.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram296_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram298_run (by decide +kernel)

def box27686_26_gram296 : Tree 12 := .split 19 0x4375537175a390735371a35175a35371a351974075a35371a3514031327075a354a1a4715371 1 7 (-128886577165163) box27686_26_gram297 box27686_26_gram298
private theorem box27686_26_gram296_checked : box27686_26_gram296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram295_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram296_run box27686_26_gram296_left_eq box27686_26_gram296_right_eq box27686_26_gram297_checked box27686_26_gram298_checked

private def box27686_26_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram295_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_26_gram299_run0 : Option (Grid 12) := box27686_26_gram299_run0Rows.map Grid.ofRows
private theorem box27686_26_gram299_run0_eq : (box27686_26_gram295_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_26_gram299_run0 := by decide +kernel

private theorem box27686_26_gram299_run : box27686_26_gram295_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_26_gram299_run0 :=
  box27686_26_gram299_run0_eq

def box27686_26_gram299 : Tree 12 := .close 1 0xa031
private theorem box27686_26_gram299_checked : box27686_26_gram299.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram295_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram299_run (by decide +kernel)

def box27686_26_gram295 : Tree 12 := .split 3 0x437170319840 1 10 (174820334923397) box27686_26_gram296 box27686_26_gram299
private theorem box27686_26_gram295_checked : box27686_26_gram295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram289_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram295_run box27686_26_gram295_left_eq box27686_26_gram295_right_eq box27686_26_gram296_checked box27686_26_gram299_checked

def box27686_26_gram289 : Tree 12 := .split 14 0x847180a3849387a198a387a381a3a3414031a94084a1a47143719741 3 7 (8315320747142) box27686_26_gram290 box27686_26_gram295
private theorem box27686_26_gram289_checked : box27686_26_gram289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram287_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram289_run box27686_26_gram289_left_eq box27686_26_gram289_right_eq box27686_26_gram290_checked box27686_26_gram295_checked

def box27686_26_gram287 : Tree 12 := .split 2 0xa03175a3 1 7 (-139544374338108) box27686_26_gram288 box27686_26_gram289
private theorem box27686_26_gram287_checked : box27686_26_gram287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram286_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram287_run box27686_26_gram287_left_eq box27686_26_gram287_right_eq box27686_26_gram288_checked box27686_26_gram289_checked

private def box27686_26_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram286_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_26_gram300_run0 : Option (Grid 12) := box27686_26_gram300_run0Rows.map Grid.ofRows
private theorem box27686_26_gram300_run0_eq : (box27686_26_gram286_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_26_gram300_run0 := by decide +kernel

private theorem box27686_26_gram300_run : box27686_26_gram286_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_26_gram300_run0 :=
  box27686_26_gram300_run0_eq

def box27686_26_gram300 : Tree 12 := .close 1 0xa031
private theorem box27686_26_gram300_checked : box27686_26_gram300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram286_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram300_run (by decide +kernel)

def box27686_26_gram286 : Tree 12 := .split 1 0x9173 1 10 (186138645909633) box27686_26_gram287 box27686_26_gram300
private theorem box27686_26_gram286_checked : box27686_26_gram286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram272_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram286_run box27686_26_gram286_left_eq box27686_26_gram286_right_eq box27686_26_gram287_checked box27686_26_gram300_checked

def box27686_26_gram272 : Tree 12 := .split 2 0x43755471 3 7 (-3476440849032) box27686_26_gram273 box27686_26_gram286
private theorem box27686_26_gram272_checked : box27686_26_gram272.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram270_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram272_run box27686_26_gram272_left_eq box27686_26_gram272_right_eq box27686_26_gram273_checked box27686_26_gram286_checked

def box27686_26_gram270 : Tree 12 := .split 3 0x75a3a351a931 1 7 (-160859968683999) box27686_26_gram271 box27686_26_gram272
theorem box27686_26_gram270_checked : box27686_26_gram270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram166_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram270_run box27686_26_gram270_left_eq box27686_26_gram270_right_eq box27686_26_gram271_checked box27686_26_gram272_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
