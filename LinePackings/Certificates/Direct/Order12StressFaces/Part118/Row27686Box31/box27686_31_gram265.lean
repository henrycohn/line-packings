module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram247_right.bind (run row27686Orientation.signs 3 0x437575a154a1))).map Grid.toRows)
private def box27686_31_gram265_run0 : Option (Grid 12) := box27686_31_gram265_run0Rows.map Grid.ofRows
private theorem box27686_31_gram265_run0_eq : (box27686_31_gram247_right.bind (run row27686Orientation.signs 3 0x437575a154a1)) = box27686_31_gram265_run0 := by decide +kernel

private theorem box27686_31_gram265_run : box27686_31_gram247_right.bind (run row27686Orientation.signs 3 0x437575a154a1) = box27686_31_gram265_run0 :=
  box27686_31_gram265_run0_eq

private def box27686_31_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram265_run0 0 0 1 7 (-139492846566683) false).map Grid.toRows)
private def box27686_31_gram265_left : Option (Grid 12) := box27686_31_gram265_leftRows.map Grid.ofRows
private theorem box27686_31_gram265_left_eq : splitChild? row27686Orientation.signs box27686_31_gram265_run0 0 0 1 7 (-139492846566683) false = box27686_31_gram265_left := by decide +kernel

private def box27686_31_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram265_run0 0 0 1 7 (-139492846566683) true).map Grid.toRows)
private def box27686_31_gram265_right : Option (Grid 12) := box27686_31_gram265_rightRows.map Grid.ofRows
private theorem box27686_31_gram265_right_eq : splitChild? row27686Orientation.signs box27686_31_gram265_run0 0 0 1 7 (-139492846566683) true = box27686_31_gram265_right := by decide +kernel

private def box27686_31_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram265_left.bind (run row27686Orientation.signs 22 0x807397402130321087939073987097402130321087a380a3a341a0414031213075a1a4714371327175317031))).map Grid.toRows)
private def box27686_31_gram266_run0 : Option (Grid 12) := box27686_31_gram266_run0Rows.map Grid.ofRows
private theorem box27686_31_gram266_run0_eq : (box27686_31_gram265_left.bind (run row27686Orientation.signs 22 0x807397402130321087939073987097402130321087a380a3a341a0414031213075a1a4714371327175317031)) = box27686_31_gram266_run0 := by decide +kernel

private theorem box27686_31_gram266_run : box27686_31_gram265_left.bind (run row27686Orientation.signs 22 0x807397402130321087939073987097402130321087a380a3a341a0414031213075a1a4714371327175317031) = box27686_31_gram266_run0 :=
  box27686_31_gram266_run0_eq

private def box27686_31_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram266_run0 0 0 3 7 (10520234941155) false).map Grid.toRows)
private def box27686_31_gram266_left : Option (Grid 12) := box27686_31_gram266_leftRows.map Grid.ofRows
private theorem box27686_31_gram266_left_eq : splitChild? row27686Orientation.signs box27686_31_gram266_run0 0 0 3 7 (10520234941155) false = box27686_31_gram266_left := by decide +kernel

private def box27686_31_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram266_run0 0 0 3 7 (10520234941155) true).map Grid.toRows)
private def box27686_31_gram266_right : Option (Grid 12) := box27686_31_gram266_rightRows.map Grid.ofRows
private theorem box27686_31_gram266_right_eq : splitChild? row27686Orientation.signs box27686_31_gram266_run0 0 0 3 7 (10520234941155) true = box27686_31_gram266_right := by decide +kernel

private def box27686_31_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram266_left.bind (run row27686Orientation.signs 27 0x95b687939673b573b0739073b783b083807397406320b3989873607376534031632198709740632087a3879390735073537143717031))).map Grid.toRows)
private def box27686_31_gram267_run0 : Option (Grid 12) := box27686_31_gram267_run0Rows.map Grid.ofRows
private theorem box27686_31_gram267_run0_eq : (box27686_31_gram266_left.bind (run row27686Orientation.signs 27 0x95b687939673b573b0739073b783b083807397406320b3989873607376534031632198709740632087a3879390735073537143717031)) = box27686_31_gram267_run0 := by decide +kernel

private theorem box27686_31_gram267_run : box27686_31_gram266_left.bind (run row27686Orientation.signs 27 0x95b687939673b573b0739073b783b083807397406320b3989873607376534031632198709740632087a3879390735073537143717031) = box27686_31_gram267_run0 :=
  box27686_31_gram267_run0_eq

private def box27686_31_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram267_run0 0 0 1 10 (153676122173985) false).map Grid.toRows)
private def box27686_31_gram267_left : Option (Grid 12) := box27686_31_gram267_leftRows.map Grid.ofRows
private theorem box27686_31_gram267_left_eq : splitChild? row27686Orientation.signs box27686_31_gram267_run0 0 0 1 10 (153676122173985) false = box27686_31_gram267_left := by decide +kernel

private def box27686_31_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram267_run0 0 0 1 10 (153676122173985) true).map Grid.toRows)
private def box27686_31_gram267_right : Option (Grid 12) := box27686_31_gram267_rightRows.map Grid.ofRows
private theorem box27686_31_gram267_right_eq : splitChild? row27686Orientation.signs box27686_31_gram267_run0 0 0 1 10 (153676122173985) true = box27686_31_gram267_right := by decide +kernel

private def box27686_31_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram267_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b763b753765352a153716320b3a9a9b8b7a875a3ba73a27360737653a3416321a490a9406320b3a9a9b8b7a8b783ba73b7a8b3988793b7839873617390736073ba809740b0a9b398b098b0848493987380734031a940437587a3a983a0735371a34180a775a154a1a471a051))).map Grid.toRows)
private def box27686_31_gram268_run0 : Option (Grid 12) := box27686_31_gram268_run0Rows.map Grid.ofRows
private theorem box27686_31_gram268_run0_eq : (box27686_31_gram267_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b763b753765352a153716320b3a9a9b8b7a875a3ba73a27360737653a3416321a490a9406320b3a9a9b8b7a8b783ba73b7a8b3988793b7839873617390736073ba809740b0a9b398b098b0848493987380734031a940437587a3a983a0735371a34180a775a154a1a471a051)) = box27686_31_gram268_run0 := by decide +kernel

private def box27686_31_gram268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram268_run0.bind (run row27686Orientation.signs 27 0x52b6b265b573b2735273b763b753765352a153716320b3a9a9b8b7a875a3ba73a27360737653a3416321a490a9406320b3a9a9b8b7a8))).map Grid.toRows)
private def box27686_31_gram268_run32 : Option (Grid 12) := box27686_31_gram268_run32Rows.map Grid.ofRows
private theorem box27686_31_gram268_run32_eq : (box27686_31_gram268_run0.bind (run row27686Orientation.signs 27 0x52b6b265b573b2735273b763b753765352a153716320b3a9a9b8b7a875a3ba73a27360737653a3416321a490a9406320b3a9a9b8b7a8)) = box27686_31_gram268_run32 := by decide +kernel

private theorem box27686_31_gram268_run : box27686_31_gram267_left.bind (run row27686Orientation.signs 59 0x52b6b265b573b2735273b763b753765352a153716320b3a9a9b8b7a875a3ba73a27360737653a3416321a490a9406320b3a9a9b8b7a8b783ba73b7a8b3988793b7839873617390736073ba809740b0a9b398b098b0848493987380734031a940437587a3a983a0735371a34180a775a154a1a471a051) = box27686_31_gram268_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x52b6b265b573b2735273b763b753765352a153716320b3a9a9b8b7a875a3ba73a27360737653a3416321a490a9406320b3a9a9b8b7a8b783ba73b7a8b3988793b7839873617390736073ba809740b0a9b398b098b0848493987380734031a940437587a3a983a0735371a34180a775a154a1a471a051 box27686_31_gram268_run0_eq (box27686_31_gram268_run32_eq)

def box27686_31_gram268 : Tree 12 := .close 59 0x52b6b265b573b2735273b763b753765352a153716320b3a9a9b8b7a875a3ba73a27360737653a3416321a490a9406320b3a9a9b8b7a8b783ba73b7a8b3988793b7839873617390736073ba809740b0a9b398b098b0848493987380734031a940437587a3a983a0735371a34180a775a154a1a471a051
private theorem box27686_31_gram268_checked : box27686_31_gram268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram267_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram268_run (by decide +kernel)

private def box27686_31_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram267_right.bind (run row27686Orientation.signs 28 0x917497a39173a34197a0a490a9b871a5ba817531b19891a571a5b193819398739173a0737531a94091a571a587a3a983957375a1a051a341))).map Grid.toRows)
private def box27686_31_gram269_run0 : Option (Grid 12) := box27686_31_gram269_run0Rows.map Grid.ofRows
private theorem box27686_31_gram269_run0_eq : (box27686_31_gram267_right.bind (run row27686Orientation.signs 28 0x917497a39173a34197a0a490a9b871a5ba817531b19891a571a5b193819398739173a0737531a94091a571a587a3a983957375a1a051a341)) = box27686_31_gram269_run0 := by decide +kernel

private theorem box27686_31_gram269_run : box27686_31_gram267_right.bind (run row27686Orientation.signs 28 0x917497a39173a34197a0a490a9b871a5ba817531b19891a571a5b193819398739173a0737531a94091a571a587a3a983957375a1a051a341) = box27686_31_gram269_run0 :=
  box27686_31_gram269_run0_eq

def box27686_31_gram269 : Tree 12 := .close 28 0x917497a39173a34197a0a490a9b871a5ba817531b19891a571a5b193819398739173a0737531a94091a571a587a3a983957375a1a051a341
private theorem box27686_31_gram269_checked : box27686_31_gram269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram267_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram269_run (by decide +kernel)

def box27686_31_gram267 : Tree 12 := .split 27 0x95b687939673b573b0739073b783b083807397406320b3989873607376534031632198709740632087a3879390735073537143717031 1 10 (153676122173985) box27686_31_gram268 box27686_31_gram269
private theorem box27686_31_gram267_checked : box27686_31_gram267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram266_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram267_run box27686_31_gram267_left_eq box27686_31_gram267_right_eq box27686_31_gram268_checked box27686_31_gram269_checked

private def box27686_31_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram266_right.bind (run row27686Orientation.signs 8 0x73a8a37575a387939873537175319870))).map Grid.toRows)
private def box27686_31_gram270_run0 : Option (Grid 12) := box27686_31_gram270_run0Rows.map Grid.ofRows
private theorem box27686_31_gram270_run0_eq : (box27686_31_gram266_right.bind (run row27686Orientation.signs 8 0x73a8a37575a387939873537175319870)) = box27686_31_gram270_run0 := by decide +kernel

private theorem box27686_31_gram270_run : box27686_31_gram266_right.bind (run row27686Orientation.signs 8 0x73a8a37575a387939873537175319870) = box27686_31_gram270_run0 :=
  box27686_31_gram270_run0_eq

def box27686_31_gram270 : Tree 12 := .close 8 0x73a8a37575a387939873537175319870
private theorem box27686_31_gram270_checked : box27686_31_gram270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram266_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram270_run (by decide +kernel)

def box27686_31_gram266 : Tree 12 := .split 22 0x807397402130321087939073987097402130321087a380a3a341a0414031213075a1a4714371327175317031 3 7 (10520234941155) box27686_31_gram267 box27686_31_gram270
private theorem box27686_31_gram266_checked : box27686_31_gram266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram265_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram266_run box27686_31_gram266_left_eq box27686_31_gram266_right_eq box27686_31_gram267_checked box27686_31_gram270_checked

private def box27686_31_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram265_right.bind (run row27686Orientation.signs 5 0x9541a341a47143719741))).map Grid.toRows)
private def box27686_31_gram271_run0 : Option (Grid 12) := box27686_31_gram271_run0Rows.map Grid.ofRows
private theorem box27686_31_gram271_run0_eq : (box27686_31_gram265_right.bind (run row27686Orientation.signs 5 0x9541a341a47143719741)) = box27686_31_gram271_run0 := by decide +kernel

private theorem box27686_31_gram271_run : box27686_31_gram265_right.bind (run row27686Orientation.signs 5 0x9541a341a47143719741) = box27686_31_gram271_run0 :=
  box27686_31_gram271_run0_eq

private def box27686_31_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram271_run0 0 0 3 7 (10520234941155) false).map Grid.toRows)
private def box27686_31_gram271_left : Option (Grid 12) := box27686_31_gram271_leftRows.map Grid.ofRows
private theorem box27686_31_gram271_left_eq : splitChild? row27686Orientation.signs box27686_31_gram271_run0 0 0 3 7 (10520234941155) false = box27686_31_gram271_left := by decide +kernel

private def box27686_31_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram271_run0 0 0 3 7 (10520234941155) true).map Grid.toRows)
private def box27686_31_gram271_right : Option (Grid 12) := box27686_31_gram271_rightRows.map Grid.ofRows
private theorem box27686_31_gram271_right_eq : splitChild? row27686Orientation.signs box27686_31_gram271_run0 0 0 3 7 (10520234941155) true = box27686_31_gram271_right := by decide +kernel

private def box27686_31_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram271_left.bind (run row27686Orientation.signs 32 0x87939840847184a78793984084a7879384938073984084a787938493984084a7879384938073984084a7879384939870974087939073987097408073403187a3507343717031))).map Grid.toRows)
private def box27686_31_gram272_run0 : Option (Grid 12) := box27686_31_gram272_run0Rows.map Grid.ofRows
private theorem box27686_31_gram272_run0_eq : (box27686_31_gram271_left.bind (run row27686Orientation.signs 32 0x87939840847184a78793984084a7879384938073984084a787938493984084a7879384938073984084a7879384939870974087939073987097408073403187a3507343717031)) = box27686_31_gram272_run0 := by decide +kernel

private def box27686_31_gram272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram272_run0.bind (run row27686Orientation.signs 3 0x879398408471))).map Grid.toRows)
private def box27686_31_gram272_run32 : Option (Grid 12) := box27686_31_gram272_run32Rows.map Grid.ofRows
private theorem box27686_31_gram272_run32_eq : (box27686_31_gram272_run0.bind (run row27686Orientation.signs 3 0x879398408471)) = box27686_31_gram272_run32 := by decide +kernel

private theorem box27686_31_gram272_run : box27686_31_gram271_left.bind (run row27686Orientation.signs 35 0x87939840847184a78793984084a7879384938073984084a787938493984084a7879384938073984084a7879384939870974087939073987097408073403187a3507343717031) = box27686_31_gram272_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x87939840847184a78793984084a7879384938073984084a787938493984084a7879384938073984084a7879384939870974087939073987097408073403187a3507343717031 box27686_31_gram272_run0_eq (box27686_31_gram272_run32_eq)

private def box27686_31_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram272_run32 0 0 1 10 (153676122173985) false).map Grid.toRows)
private def box27686_31_gram272_left : Option (Grid 12) := box27686_31_gram272_leftRows.map Grid.ofRows
private theorem box27686_31_gram272_left_eq : splitChild? row27686Orientation.signs box27686_31_gram272_run32 0 0 1 10 (153676122173985) false = box27686_31_gram272_left := by decide +kernel

private def box27686_31_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram272_run32 0 0 1 10 (153676122173985) true).map Grid.toRows)
private def box27686_31_gram272_right : Option (Grid 12) := box27686_31_gram272_rightRows.map Grid.ofRows
private theorem box27686_31_gram272_right_eq : splitChild? row27686Orientation.signs box27686_31_gram272_run32 0 0 1 10 (153676122173985) true = box27686_31_gram272_right := by decide +kernel

private def box27686_31_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram272_left.bind (run row27686Orientation.signs 3 0x87a3a051a341))).map Grid.toRows)
private def box27686_31_gram273_run0 : Option (Grid 12) := box27686_31_gram273_run0Rows.map Grid.ofRows
private theorem box27686_31_gram273_run0_eq : (box27686_31_gram272_left.bind (run row27686Orientation.signs 3 0x87a3a051a341)) = box27686_31_gram273_run0 := by decide +kernel

private theorem box27686_31_gram273_run : box27686_31_gram272_left.bind (run row27686Orientation.signs 3 0x87a3a051a341) = box27686_31_gram273_run0 :=
  box27686_31_gram273_run0_eq

private def box27686_31_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram273_run0 0 0 1 7 (-129777663727699) false).map Grid.toRows)
private def box27686_31_gram273_left : Option (Grid 12) := box27686_31_gram273_leftRows.map Grid.ofRows
private theorem box27686_31_gram273_left_eq : splitChild? row27686Orientation.signs box27686_31_gram273_run0 0 0 1 7 (-129777663727699) false = box27686_31_gram273_left := by decide +kernel

private def box27686_31_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram273_run0 0 0 1 7 (-129777663727699) true).map Grid.toRows)
private def box27686_31_gram273_right : Option (Grid 12) := box27686_31_gram273_rightRows.map Grid.ofRows
private theorem box27686_31_gram273_right_eq : splitChild? row27686Orientation.signs box27686_31_gram273_run0 0 0 1 7 (-129777663727699) true = box27686_31_gram273_right := by decide +kernel

private def box27686_31_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram273_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b7533210b3a9a9b8b7a8ba81b781a94021303210b1988793b1938193987391739073974021303210b39887a39873a07390735371a341403197402173907375a1a471437132717031))).map Grid.toRows)
private def box27686_31_gram274_run0 : Option (Grid 12) := box27686_31_gram274_run0Rows.map Grid.ofRows
private theorem box27686_31_gram274_run0_eq : (box27686_31_gram273_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b7533210b3a9a9b8b7a8ba81b781a94021303210b1988793b1938193987391739073974021303210b39887a39873a07390735371a341403197402173907375a1a471437132717031)) = box27686_31_gram274_run0 := by decide +kernel

private def box27686_31_gram274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram274_run0.bind (run row27686Orientation.signs 9 0x52b6b265b573b2735273b7533210b3a9a9b8))).map Grid.toRows)
private def box27686_31_gram274_run32 : Option (Grid 12) := box27686_31_gram274_run32Rows.map Grid.ofRows
private theorem box27686_31_gram274_run32_eq : (box27686_31_gram274_run0.bind (run row27686Orientation.signs 9 0x52b6b265b573b2735273b7533210b3a9a9b8)) = box27686_31_gram274_run32 := by decide +kernel

private theorem box27686_31_gram274_run : box27686_31_gram273_left.bind (run row27686Orientation.signs 41 0x52b6b265b573b2735273b7533210b3a9a9b8b7a8ba81b781a94021303210b1988793b1938193987391739073974021303210b39887a39873a07390735371a341403197402173907375a1a471437132717031) = box27686_31_gram274_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x52b6b265b573b2735273b7533210b3a9a9b8b7a8ba81b781a94021303210b1988793b1938193987391739073974021303210b39887a39873a07390735371a341403197402173907375a1a471437132717031 box27686_31_gram274_run0_eq (box27686_31_gram274_run32_eq)

def box27686_31_gram274 : Tree 12 := .close 41 0x52b6b265b573b2735273b7533210b3a9a9b8b7a8ba81b781a94021303210b1988793b1938193987391739073974021303210b39887a39873a07390735371a341403197402173907375a1a471437132717031
private theorem box27686_31_gram274_checked : box27686_31_gram274.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram273_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram274_run (by decide +kernel)

private def box27686_31_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram273_right.bind (run row27686Orientation.signs 11 0xb39887939873974087a3a341403175a1a47143717031))).map Grid.toRows)
private def box27686_31_gram275_run0 : Option (Grid 12) := box27686_31_gram275_run0Rows.map Grid.ofRows
private theorem box27686_31_gram275_run0_eq : (box27686_31_gram273_right.bind (run row27686Orientation.signs 11 0xb39887939873974087a3a341403175a1a47143717031)) = box27686_31_gram275_run0 := by decide +kernel

private theorem box27686_31_gram275_run : box27686_31_gram273_right.bind (run row27686Orientation.signs 11 0xb39887939873974087a3a341403175a1a47143717031) = box27686_31_gram275_run0 :=
  box27686_31_gram275_run0_eq

private def box27686_31_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram275_run0 0 0 3 7 (4662040155617) false).map Grid.toRows)
private def box27686_31_gram275_left : Option (Grid 12) := box27686_31_gram275_leftRows.map Grid.ofRows
private theorem box27686_31_gram275_left_eq : splitChild? row27686Orientation.signs box27686_31_gram275_run0 0 0 3 7 (4662040155617) false = box27686_31_gram275_left := by decide +kernel

private def box27686_31_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram275_run0 0 0 3 7 (4662040155617) true).map Grid.toRows)
private def box27686_31_gram275_right : Option (Grid 12) := box27686_31_gram275_rightRows.map Grid.ofRows
private theorem box27686_31_gram275_right_eq : splitChild? row27686Orientation.signs box27686_31_gram275_run0 0 0 3 7 (4662040155617) true = box27686_31_gram275_right := by decide +kernel

private def box27686_31_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram275_left.bind (run row27686Orientation.signs 26 0x52b6b265b573b273b781b3a9a9b8b7a8b198987352739173ba813270a9409740b19887a38793b193987391738173a07390737031))).map Grid.toRows)
private def box27686_31_gram276_run0 : Option (Grid 12) := box27686_31_gram276_run0Rows.map Grid.ofRows
private theorem box27686_31_gram276_run0_eq : (box27686_31_gram275_left.bind (run row27686Orientation.signs 26 0x52b6b265b573b273b781b3a9a9b8b7a8b198987352739173ba813270a9409740b19887a38793b193987391738173a07390737031)) = box27686_31_gram276_run0 := by decide +kernel

private theorem box27686_31_gram276_run : box27686_31_gram275_left.bind (run row27686Orientation.signs 26 0x52b6b265b573b273b781b3a9a9b8b7a8b198987352739173ba813270a9409740b19887a38793b193987391738173a07390737031) = box27686_31_gram276_run0 :=
  box27686_31_gram276_run0_eq

def box27686_31_gram276 : Tree 12 := .close 26 0x52b6b265b573b273b781b3a9a9b8b7a8b198987352739173ba813270a9409740b19887a38793b193987391738173a07390737031
private theorem box27686_31_gram276_checked : box27686_31_gram276.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram275_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram276_run (by decide +kernel)

private def box27686_31_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram275_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8b19887939873527391738173ba81a3413270a9409740b19887a38793b193987391738173a07390735371437132717031))).map Grid.toRows)
private def box27686_31_gram277_run0 : Option (Grid 12) := box27686_31_gram277_run0Rows.map Grid.ofRows
private theorem box27686_31_gram277_run0_eq : (box27686_31_gram275_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8b19887939873527391738173ba81a3413270a9409740b19887a38793b193987391738173a07390735371437132717031)) = box27686_31_gram277_run0 := by decide +kernel

private theorem box27686_31_gram277_run : box27686_31_gram275_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8b19887939873527391738173ba81a3413270a9409740b19887a38793b193987391738173a07390735371437132717031) = box27686_31_gram277_run0 :=
  box27686_31_gram277_run0_eq

def box27686_31_gram277 : Tree 12 := .close 32 0x52b6b265b573b273b781b3a9a9b8b7a8b19887939873527391738173ba81a3413270a9409740b19887a38793b193987391738173a07390735371437132717031
private theorem box27686_31_gram277_checked : box27686_31_gram277.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram275_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram277_run (by decide +kernel)

def box27686_31_gram275 : Tree 12 := .split 11 0xb39887939873974087a3a341403175a1a47143717031 3 7 (4662040155617) box27686_31_gram276 box27686_31_gram277
private theorem box27686_31_gram275_checked : box27686_31_gram275.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram273_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram275_run box27686_31_gram275_left_eq box27686_31_gram275_right_eq box27686_31_gram276_checked box27686_31_gram277_checked

def box27686_31_gram273 : Tree 12 := .split 3 0x87a3a051a341 1 7 (-129777663727699) box27686_31_gram274 box27686_31_gram275
private theorem box27686_31_gram273_checked : box27686_31_gram273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram272_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram273_run box27686_31_gram273_left_eq box27686_31_gram273_right_eq box27686_31_gram274_checked box27686_31_gram275_checked

private def box27686_31_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram272_right.bind (run row27686Orientation.signs 4 0x87a3a341a471a051))).map Grid.toRows)
private def box27686_31_gram278_run0 : Option (Grid 12) := box27686_31_gram278_run0Rows.map Grid.ofRows
private theorem box27686_31_gram278_run0_eq : (box27686_31_gram272_right.bind (run row27686Orientation.signs 4 0x87a3a341a471a051)) = box27686_31_gram278_run0 := by decide +kernel

private theorem box27686_31_gram278_run : box27686_31_gram272_right.bind (run row27686Orientation.signs 4 0x87a3a341a471a051) = box27686_31_gram278_run0 :=
  box27686_31_gram278_run0_eq

private def box27686_31_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram278_run0 0 0 1 7 (-129777663727699) false).map Grid.toRows)
private def box27686_31_gram278_left : Option (Grid 12) := box27686_31_gram278_leftRows.map Grid.ofRows
private theorem box27686_31_gram278_left_eq : splitChild? row27686Orientation.signs box27686_31_gram278_run0 0 0 1 7 (-129777663727699) false = box27686_31_gram278_left := by decide +kernel

private def box27686_31_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram278_run0 0 0 1 7 (-129777663727699) true).map Grid.toRows)
private def box27686_31_gram278_right : Option (Grid 12) := box27686_31_gram278_rightRows.map Grid.ofRows
private theorem box27686_31_gram278_right_eq : splitChild? row27686Orientation.signs box27686_31_gram278_run0 0 0 1 7 (-129777663727699) true = box27686_31_gram278_right := by decide +kernel

private def box27686_31_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram278_left.bind (run row27686Orientation.signs 32 0xb79575b397a395a375a3b793b5739573b753a341a490b3a9a9b8b7a8b375b783ba81a9409740b3a9b7a8b398b1988793b193ba83987391739073a9409740b39887a3a9839873a07390735371a34140319740907375a1a471437175317031))).map Grid.toRows)
private def box27686_31_gram279_run0 : Option (Grid 12) := box27686_31_gram279_run0Rows.map Grid.ofRows
private theorem box27686_31_gram279_run0_eq : (box27686_31_gram278_left.bind (run row27686Orientation.signs 32 0xb79575b397a395a375a3b793b5739573b753a341a490b3a9a9b8b7a8b375b783ba81a9409740b3a9b7a8b398b1988793b193ba83987391739073a9409740b39887a3a9839873a07390735371a34140319740907375a1a471437175317031)) = box27686_31_gram279_run0 := by decide +kernel

private def box27686_31_gram279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram279_run0.bind (run row27686Orientation.signs 15 0xb79575b397a395a375a3b793b5739573b753a341a490b3a9a9b8b7a8b375))).map Grid.toRows)
private def box27686_31_gram279_run32 : Option (Grid 12) := box27686_31_gram279_run32Rows.map Grid.ofRows
private theorem box27686_31_gram279_run32_eq : (box27686_31_gram279_run0.bind (run row27686Orientation.signs 15 0xb79575b397a395a375a3b793b5739573b753a341a490b3a9a9b8b7a8b375)) = box27686_31_gram279_run32 := by decide +kernel

private theorem box27686_31_gram279_run : box27686_31_gram278_left.bind (run row27686Orientation.signs 47 0xb79575b397a395a375a3b793b5739573b753a341a490b3a9a9b8b7a8b375b783ba81a9409740b3a9b7a8b398b1988793b193ba83987391739073a9409740b39887a3a9839873a07390735371a34140319740907375a1a471437175317031) = box27686_31_gram279_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xb79575b397a395a375a3b793b5739573b753a341a490b3a9a9b8b7a8b375b783ba81a9409740b3a9b7a8b398b1988793b193ba83987391739073a9409740b39887a3a9839873a07390735371a34140319740907375a1a471437175317031 box27686_31_gram279_run0_eq (box27686_31_gram279_run32_eq)

def box27686_31_gram279 : Tree 12 := .close 47 0xb79575b397a395a375a3b793b5739573b753a341a490b3a9a9b8b7a8b375b783ba81a9409740b3a9b7a8b398b1988793b193ba83987391739073a9409740b39887a3a9839873a07390735371a34140319740907375a1a471437175317031
private theorem box27686_31_gram279_checked : box27686_31_gram279.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram278_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram279_run (by decide +kernel)

private def box27686_31_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram278_right.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b573b273a273b39752b6b265b7a3b783b573b273b3a9a9b8b7a8b375ba81b781a940b7a8b1988793b193ba839740b39898735273917321739073a0515031974087a381a35371a3414031327075a1a47143717031))).map Grid.toRows)
private def box27686_31_gram280_run0 : Option (Grid 12) := box27686_31_gram280_run0Rows.map Grid.ofRows
private theorem box27686_31_gram280_run0_eq : (box27686_31_gram278_right.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b573b273a273b39752b6b265b7a3b783b573b273b3a9a9b8b7a8b375ba81b781a940b7a8b1988793b193ba839740b39898735273917321739073a0515031974087a381a35371a3414031327075a1a47143717031)) = box27686_31_gram280_run0 := by decide +kernel

private def box27686_31_gram280_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram280_run0.bind (run row27686Orientation.signs 14 0xa152a25152b6b265b573b273a273b39752b6b265b7a3b783b573b273))).map Grid.toRows)
private def box27686_31_gram280_run32 : Option (Grid 12) := box27686_31_gram280_run32Rows.map Grid.ofRows
private theorem box27686_31_gram280_run32_eq : (box27686_31_gram280_run0.bind (run row27686Orientation.signs 14 0xa152a25152b6b265b573b273a273b39752b6b265b7a3b783b573b273)) = box27686_31_gram280_run32 := by decide +kernel

private theorem box27686_31_gram280_run : box27686_31_gram278_right.bind (run row27686Orientation.signs 46 0xa152a25152b6b265b573b273a273b39752b6b265b7a3b783b573b273b3a9a9b8b7a8b375ba81b781a940b7a8b1988793b193ba839740b39898735273917321739073a0515031974087a381a35371a3414031327075a1a47143717031) = box27686_31_gram280_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0xa152a25152b6b265b573b273a273b39752b6b265b7a3b783b573b273b3a9a9b8b7a8b375ba81b781a940b7a8b1988793b193ba839740b39898735273917321739073a0515031974087a381a35371a3414031327075a1a47143717031 box27686_31_gram280_run0_eq (box27686_31_gram280_run32_eq)

def box27686_31_gram280 : Tree 12 := .close 46 0xa152a25152b6b265b573b273a273b39752b6b265b7a3b783b573b273b3a9a9b8b7a8b375ba81b781a940b7a8b1988793b193ba839740b39898735273917321739073a0515031974087a381a35371a3414031327075a1a47143717031
private theorem box27686_31_gram280_checked : box27686_31_gram280.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram278_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram280_run (by decide +kernel)

def box27686_31_gram278 : Tree 12 := .split 4 0x87a3a341a471a051 1 7 (-129777663727699) box27686_31_gram279 box27686_31_gram280
private theorem box27686_31_gram278_checked : box27686_31_gram278.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram272_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram278_run box27686_31_gram278_left_eq box27686_31_gram278_right_eq box27686_31_gram279_checked box27686_31_gram280_checked

def box27686_31_gram272 : Tree 12 := .split 35 0x87939840847184a78793984084a7879384938073984084a787938493984084a7879384938073984084a7879384939870974087939073987097408073403187a3507343717031 1 10 (153676122173985) box27686_31_gram273 box27686_31_gram278
private theorem box27686_31_gram272_checked : box27686_31_gram272.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram271_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram272_run box27686_31_gram272_left_eq box27686_31_gram272_right_eq box27686_31_gram273_checked box27686_31_gram278_checked

private def box27686_31_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram271_right.bind (run row27686Orientation.signs 18 0x9840321084a787939840213084a78793849390735073987097408073403187a343717031))).map Grid.toRows)
private def box27686_31_gram281_run0 : Option (Grid 12) := box27686_31_gram281_run0Rows.map Grid.ofRows
private theorem box27686_31_gram281_run0_eq : (box27686_31_gram271_right.bind (run row27686Orientation.signs 18 0x9840321084a787939840213084a78793849390735073987097408073403187a343717031)) = box27686_31_gram281_run0 := by decide +kernel

private theorem box27686_31_gram281_run : box27686_31_gram271_right.bind (run row27686Orientation.signs 18 0x9840321084a787939840213084a78793849390735073987097408073403187a343717031) = box27686_31_gram281_run0 :=
  box27686_31_gram281_run0_eq

private def box27686_31_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram281_run0 0 0 1 10 (153676122173985) false).map Grid.toRows)
private def box27686_31_gram281_left : Option (Grid 12) := box27686_31_gram281_leftRows.map Grid.ofRows
private theorem box27686_31_gram281_left_eq : splitChild? row27686Orientation.signs box27686_31_gram281_run0 0 0 1 10 (153676122173985) false = box27686_31_gram281_left := by decide +kernel

private def box27686_31_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram281_run0 0 0 1 10 (153676122173985) true).map Grid.toRows)
private def box27686_31_gram281_right : Option (Grid 12) := box27686_31_gram281_rightRows.map Grid.ofRows
private theorem box27686_31_gram281_right_eq : splitChild? row27686Orientation.signs box27686_31_gram281_run0 0 0 1 10 (153676122173985) true = box27686_31_gram281_right := by decide +kernel

private def box27686_31_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram281_left.bind (run row27686Orientation.signs 5 0x8793974087a3a051a341))).map Grid.toRows)
private def box27686_31_gram282_run0 : Option (Grid 12) := box27686_31_gram282_run0Rows.map Grid.ofRows
private theorem box27686_31_gram282_run0_eq : (box27686_31_gram281_left.bind (run row27686Orientation.signs 5 0x8793974087a3a051a341)) = box27686_31_gram282_run0 := by decide +kernel

private theorem box27686_31_gram282_run : box27686_31_gram281_left.bind (run row27686Orientation.signs 5 0x8793974087a3a051a341) = box27686_31_gram282_run0 :=
  box27686_31_gram282_run0_eq

private def box27686_31_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram282_run0 0 0 1 7 (-129777663727699) false).map Grid.toRows)
private def box27686_31_gram282_left : Option (Grid 12) := box27686_31_gram282_leftRows.map Grid.ofRows
private theorem box27686_31_gram282_left_eq : splitChild? row27686Orientation.signs box27686_31_gram282_run0 0 0 1 7 (-129777663727699) false = box27686_31_gram282_left := by decide +kernel

private def box27686_31_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram282_run0 0 0 1 7 (-129777663727699) true).map Grid.toRows)
private def box27686_31_gram282_right : Option (Grid 12) := box27686_31_gram282_rightRows.map Grid.ofRows
private theorem box27686_31_gram282_right_eq : splitChild? row27686Orientation.signs box27686_31_gram282_run0 0 0 1 7 (-129777663727699) true = box27686_31_gram282_right := by decide +kernel

private def box27686_31_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram282_left.bind (run row27686Orientation.signs 32 0xb265b573b2735273b7535371b79097403210b3a9a9b8b7a8b375b065b573907360737653ba81b781705150316321a940213063203210b3a9b7a8b198b09880a791a575a38793b1938193ba83b0839873957391739073807353716021a940974021303210b39887a375a3a9839873a07390737051a3415031403197402130907375a1a47153714371327175317031))).map Grid.toRows)
private def box27686_31_gram283_run0 : Option (Grid 12) := box27686_31_gram283_run0Rows.map Grid.ofRows
private theorem box27686_31_gram283_run0_eq : (box27686_31_gram282_left.bind (run row27686Orientation.signs 32 0xb265b573b2735273b7535371b79097403210b3a9a9b8b7a8b375b065b573907360737653ba81b781705150316321a940213063203210b3a9b7a8b198b09880a791a575a38793b1938193ba83b0839873957391739073807353716021a940974021303210b39887a375a3a9839873a07390737051a3415031403197402130907375a1a47153714371327175317031)) = box27686_31_gram283_run0 := by decide +kernel

private def box27686_31_gram283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram283_run0.bind (run row27686Orientation.signs 32 0xb265b573b2735273b7535371b79097403210b3a9a9b8b7a8b375b065b573907360737653ba81b781705150316321a940213063203210b3a9b7a8b198b09880a791a575a38793b1938193ba83b083))).map Grid.toRows)
private def box27686_31_gram283_run32 : Option (Grid 12) := box27686_31_gram283_run32Rows.map Grid.ofRows
private theorem box27686_31_gram283_run32_eq : (box27686_31_gram283_run0.bind (run row27686Orientation.signs 32 0xb265b573b2735273b7535371b79097403210b3a9a9b8b7a8b375b065b573907360737653ba81b781705150316321a940213063203210b3a9b7a8b198b09880a791a575a38793b1938193ba83b083)) = box27686_31_gram283_run32 := by decide +kernel

private def box27686_31_gram283_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram283_run32.bind (run row27686Orientation.signs 7 0xb265b573b2735273b7535371b790))).map Grid.toRows)
private def box27686_31_gram283_run64 : Option (Grid 12) := box27686_31_gram283_run64Rows.map Grid.ofRows
private theorem box27686_31_gram283_run64_eq : (box27686_31_gram283_run32.bind (run row27686Orientation.signs 7 0xb265b573b2735273b7535371b790)) = box27686_31_gram283_run64 := by decide +kernel

private theorem box27686_31_gram283_run : box27686_31_gram282_left.bind (run row27686Orientation.signs 71 0xb265b573b2735273b7535371b79097403210b3a9a9b8b7a8b375b065b573907360737653ba81b781705150316321a940213063203210b3a9b7a8b198b09880a791a575a38793b1938193ba83b0839873957391739073807353716021a940974021303210b39887a375a3a9839873a07390737051a3415031403197402130907375a1a47153714371327175317031) = box27686_31_gram283_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0xb265b573b2735273b7535371b79097403210b3a9a9b8b7a8b375b065b573907360737653ba81b781705150316321a940213063203210b3a9b7a8b198b09880a791a575a38793b1938193ba83b0839873957391739073807353716021a940974021303210b39887a375a3a9839873a07390737051a3415031403197402130907375a1a47153714371327175317031 box27686_31_gram283_run0_eq (run_from_eq row27686Orientation.signs 32 7 0xb265b573b2735273b7535371b79097403210b3a9a9b8b7a8b375b065b573907360737653ba81b781705150316321a940213063203210b3a9b7a8b198b09880a791a575a38793b1938193ba83b083 box27686_31_gram283_run32_eq (box27686_31_gram283_run64_eq))

def box27686_31_gram283 : Tree 12 := .close 71 0xb265b573b2735273b7535371b79097403210b3a9a9b8b7a8b375b065b573907360737653ba81b781705150316321a940213063203210b3a9b7a8b198b09880a791a575a38793b1938193ba83b0839873957391739073807353716021a940974021303210b39887a375a3a9839873a07390737051a3415031403197402130907375a1a47153714371327175317031
private theorem box27686_31_gram283_checked : box27686_31_gram283.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram282_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram283_run (by decide +kernel)

private def box27686_31_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram282_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b852b6b265ba73b573a940b7a8ba83b783b3a9b398879398739073a940974087a3a9835273a073a3414031327075a1a47143717031))).map Grid.toRows)
private def box27686_31_gram284_run0 : Option (Grid 12) := box27686_31_gram284_run0Rows.map Grid.ofRows
private theorem box27686_31_gram284_run0_eq : (box27686_31_gram282_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b852b6b265ba73b573a940b7a8ba83b783b3a9b398879398739073a940974087a3a9835273a073a3414031327075a1a47143717031)) = box27686_31_gram284_run0 := by decide +kernel

private def box27686_31_gram284_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram284_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_31_gram284_run32 : Option (Grid 12) := box27686_31_gram284_run32Rows.map Grid.ofRows
private theorem box27686_31_gram284_run32_eq : (box27686_31_gram284_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_31_gram284_run32 := by decide +kernel

private theorem box27686_31_gram284_run : box27686_31_gram282_right.bind (run row27686Orientation.signs 33 0x52b6b265b573b273b753b3a9a9b852b6b265ba73b573a940b7a8ba83b783b3a9b398879398739073a940974087a3a9835273a073a3414031327075a1a47143717031) = box27686_31_gram284_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b265b573b273b753b3a9a9b852b6b265ba73b573a940b7a8ba83b783b3a9b398879398739073a940974087a3a9835273a073a3414031327075a1a47143717031 box27686_31_gram284_run0_eq (box27686_31_gram284_run32_eq)

def box27686_31_gram284 : Tree 12 := .close 33 0x52b6b265b573b273b753b3a9a9b852b6b265ba73b573a940b7a8ba83b783b3a9b398879398739073a940974087a3a9835273a073a3414031327075a1a47143717031
private theorem box27686_31_gram284_checked : box27686_31_gram284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram282_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram284_run (by decide +kernel)

def box27686_31_gram282 : Tree 12 := .split 5 0x8793974087a3a051a341 1 7 (-129777663727699) box27686_31_gram283 box27686_31_gram284
private theorem box27686_31_gram282_checked : box27686_31_gram282.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram281_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram282_run box27686_31_gram282_left_eq box27686_31_gram282_right_eq box27686_31_gram283_checked box27686_31_gram284_checked

private def box27686_31_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram281_right.bind (run row27686Orientation.signs 5 0x87a38793a341a471a051))).map Grid.toRows)
private def box27686_31_gram285_run0 : Option (Grid 12) := box27686_31_gram285_run0Rows.map Grid.ofRows
private theorem box27686_31_gram285_run0_eq : (box27686_31_gram281_right.bind (run row27686Orientation.signs 5 0x87a38793a341a471a051)) = box27686_31_gram285_run0 := by decide +kernel

private theorem box27686_31_gram285_run : box27686_31_gram281_right.bind (run row27686Orientation.signs 5 0x87a38793a341a471a051) = box27686_31_gram285_run0 :=
  box27686_31_gram285_run0_eq

private def box27686_31_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram285_run0 0 0 1 7 (-129777663727699) false).map Grid.toRows)
private def box27686_31_gram285_left : Option (Grid 12) := box27686_31_gram285_leftRows.map Grid.ofRows
private theorem box27686_31_gram285_left_eq : splitChild? row27686Orientation.signs box27686_31_gram285_run0 0 0 1 7 (-129777663727699) false = box27686_31_gram285_left := by decide +kernel

private def box27686_31_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram285_run0 0 0 1 7 (-129777663727699) true).map Grid.toRows)
private def box27686_31_gram285_right : Option (Grid 12) := box27686_31_gram285_rightRows.map Grid.ofRows
private theorem box27686_31_gram285_right_eq : splitChild? row27686Orientation.signs box27686_31_gram285_run0 0 0 1 7 (-129777663727699) true = box27686_31_gram285_right := by decide +kernel

private def box27686_31_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram285_left.bind (run row27686Orientation.signs 17 0x73a8a37575a38793987353717351a3417531974071a575a3a4715371437175317031))).map Grid.toRows)
private def box27686_31_gram286_run0 : Option (Grid 12) := box27686_31_gram286_run0Rows.map Grid.ofRows
private theorem box27686_31_gram286_run0_eq : (box27686_31_gram285_left.bind (run row27686Orientation.signs 17 0x73a8a37575a38793987353717351a3417531974071a575a3a4715371437175317031)) = box27686_31_gram286_run0 := by decide +kernel

private theorem box27686_31_gram286_run : box27686_31_gram285_left.bind (run row27686Orientation.signs 17 0x73a8a37575a38793987353717351a3417531974071a575a3a4715371437175317031) = box27686_31_gram286_run0 :=
  box27686_31_gram286_run0_eq

def box27686_31_gram286 : Tree 12 := .close 17 0x73a8a37575a38793987353717351a3417531974071a575a3a4715371437175317031
private theorem box27686_31_gram286_checked : box27686_31_gram286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram285_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram286_run (by decide +kernel)

private def box27686_31_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram285_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b753537132a0b3a9a9b8b7a875a387939873b573a273ba81b781537132a0a9409740b7a8b398b198b1938193ba839873a2739173907332a097409140b3a8b39887a375a387939873a273a073a34140319740a47143717031))).map Grid.toRows)
private def box27686_31_gram287_run0 : Option (Grid 12) := box27686_31_gram287_run0Rows.map Grid.ofRows
private theorem box27686_31_gram287_run0_eq : (box27686_31_gram285_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b753537132a0b3a9a9b8b7a875a387939873b573a273ba81b781537132a0a9409740b7a8b398b198b1938193ba839873a2739173907332a097409140b3a8b39887a375a387939873a273a073a34140319740a47143717031)) = box27686_31_gram287_run0 := by decide +kernel

private def box27686_31_gram287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram287_run0.bind (run row27686Orientation.signs 17 0x52b6b265b573b2735273b753537132a0b3a9a9b8b7a875a387939873b573a273ba81))).map Grid.toRows)
private def box27686_31_gram287_run32 : Option (Grid 12) := box27686_31_gram287_run32Rows.map Grid.ofRows
private theorem box27686_31_gram287_run32_eq : (box27686_31_gram287_run0.bind (run row27686Orientation.signs 17 0x52b6b265b573b2735273b753537132a0b3a9a9b8b7a875a387939873b573a273ba81)) = box27686_31_gram287_run32 := by decide +kernel

private theorem box27686_31_gram287_run : box27686_31_gram285_right.bind (run row27686Orientation.signs 49 0x52b6b265b573b2735273b753537132a0b3a9a9b8b7a875a387939873b573a273ba81b781537132a0a9409740b7a8b398b198b1938193ba839873a2739173907332a097409140b3a8b39887a375a387939873a273a073a34140319740a47143717031) = box27686_31_gram287_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x52b6b265b573b2735273b753537132a0b3a9a9b8b7a875a387939873b573a273ba81b781537132a0a9409740b7a8b398b198b1938193ba839873a2739173907332a097409140b3a8b39887a375a387939873a273a073a34140319740a47143717031 box27686_31_gram287_run0_eq (box27686_31_gram287_run32_eq)

def box27686_31_gram287 : Tree 12 := .close 49 0x52b6b265b573b2735273b753537132a0b3a9a9b8b7a875a387939873b573a273ba81b781537132a0a9409740b7a8b398b198b1938193ba839873a2739173907332a097409140b3a8b39887a375a387939873a273a073a34140319740a47143717031
private theorem box27686_31_gram287_checked : box27686_31_gram287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram285_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram287_run (by decide +kernel)

def box27686_31_gram285 : Tree 12 := .split 5 0x87a38793a341a471a051 1 7 (-129777663727699) box27686_31_gram286 box27686_31_gram287
private theorem box27686_31_gram285_checked : box27686_31_gram285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram281_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram285_run box27686_31_gram285_left_eq box27686_31_gram285_right_eq box27686_31_gram286_checked box27686_31_gram287_checked

def box27686_31_gram281 : Tree 12 := .split 18 0x9840321084a787939840213084a78793849390735073987097408073403187a343717031 1 10 (153676122173985) box27686_31_gram282 box27686_31_gram285
private theorem box27686_31_gram281_checked : box27686_31_gram281.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram271_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram281_run box27686_31_gram281_left_eq box27686_31_gram281_right_eq box27686_31_gram282_checked box27686_31_gram285_checked

def box27686_31_gram271 : Tree 12 := .split 5 0x9541a341a47143719741 3 7 (10520234941155) box27686_31_gram272 box27686_31_gram281
private theorem box27686_31_gram271_checked : box27686_31_gram271.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram265_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram271_run box27686_31_gram271_left_eq box27686_31_gram271_right_eq box27686_31_gram272_checked box27686_31_gram281_checked

def box27686_31_gram265 : Tree 12 := .split 3 0x437575a154a1 1 7 (-139492846566683) box27686_31_gram266 box27686_31_gram271
theorem box27686_31_gram265_checked : box27686_31_gram265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram247_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram265_run box27686_31_gram265_left_eq box27686_31_gram265_right_eq box27686_31_gram266_checked box27686_31_gram271_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
