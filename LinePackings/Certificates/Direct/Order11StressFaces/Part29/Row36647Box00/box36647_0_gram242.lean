module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.Bounds

/-! # Gram checks for row 36647 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_0_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram210_right.bind (run row36647Orientation.signs 6 0x2150915495415041a4514051))).map Grid.toRows)
private def box36647_0_gram242_run0 : Option (Grid 11) := box36647_0_gram242_run0Rows.map Grid.ofRows
private theorem box36647_0_gram242_run0_eq : (box36647_0_gram210_right.bind (run row36647Orientation.signs 6 0x2150915495415041a4514051)) = box36647_0_gram242_run0 := by decide +kernel

private theorem box36647_0_gram242_run : box36647_0_gram210_right.bind (run row36647Orientation.signs 6 0x2150915495415041a4514051) = box36647_0_gram242_run0 :=
  box36647_0_gram242_run0_eq

private def box36647_0_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram242_run0 0 0 4 6 (-142622073275568) false).map Grid.toRows)
private def box36647_0_gram242_left : Option (Grid 11) := box36647_0_gram242_leftRows.map Grid.ofRows
private theorem box36647_0_gram242_left_eq : splitChild? row36647Orientation.signs box36647_0_gram242_run0 0 0 4 6 (-142622073275568) false = box36647_0_gram242_left := by decide +kernel

private def box36647_0_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram242_run0 0 0 4 6 (-142622073275568) true).map Grid.toRows)
private def box36647_0_gram242_right : Option (Grid 11) := box36647_0_gram242_rightRows.map Grid.ofRows
private theorem box36647_0_gram242_right_eq : splitChild? row36647Orientation.signs box36647_0_gram242_run0 0 0 4 6 (-142622073275568) true = box36647_0_gram242_right := by decide +kernel

private def box36647_0_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram242_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
private def box36647_0_gram243_run0 : Option (Grid 11) := box36647_0_gram243_run0Rows.map Grid.ofRows
private theorem box36647_0_gram243_run0_eq : (box36647_0_gram242_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_0_gram243_run0 := by decide +kernel

private theorem box36647_0_gram243_run : box36647_0_gram242_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_0_gram243_run0 :=
  box36647_0_gram243_run0_eq

private def box36647_0_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram243_run0 0 0 5 6 (38571021834007) false).map Grid.toRows)
private def box36647_0_gram243_left : Option (Grid 11) := box36647_0_gram243_leftRows.map Grid.ofRows
private theorem box36647_0_gram243_left_eq : splitChild? row36647Orientation.signs box36647_0_gram243_run0 0 0 5 6 (38571021834007) false = box36647_0_gram243_left := by decide +kernel

private def box36647_0_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram243_run0 0 0 5 6 (38571021834007) true).map Grid.toRows)
private def box36647_0_gram243_right : Option (Grid 11) := box36647_0_gram243_rightRows.map Grid.ofRows
private theorem box36647_0_gram243_right_eq : splitChild? row36647Orientation.signs box36647_0_gram243_run0 0 0 5 6 (38571021834007) true = box36647_0_gram243_right := by decide +kernel

private def box36647_0_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram243_left.bind (run row36647Orientation.signs 8 0x74967694749676947154745174967694715465a27496a265769474967694745174967694715474967694745161a57652))).map Grid.toRows)
private def box36647_0_gram244_run0 : Option (Grid 11) := box36647_0_gram244_run0Rows.map Grid.ofRows
private theorem box36647_0_gram244_run0_eq : (box36647_0_gram243_left.bind (run row36647Orientation.signs 8 0x74967694749676947154745174967694715465a27496a265769474967694745174967694715474967694745161a57652)) = box36647_0_gram244_run0 := by decide +kernel

private def box36647_0_gram244_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram244_run0.bind (run row36647Orientation.signs 8 0x74967694749676947154745174967694715465a27496a2657694749676947451))).map Grid.toRows)
private def box36647_0_gram244_run8 : Option (Grid 11) := box36647_0_gram244_run8Rows.map Grid.ofRows
private theorem box36647_0_gram244_run8_eq : (box36647_0_gram244_run0.bind (run row36647Orientation.signs 8 0x74967694749676947154745174967694715465a27496a2657694749676947451)) = box36647_0_gram244_run8 := by decide +kernel

private def box36647_0_gram244_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram244_run8.bind (run row36647Orientation.signs 8 0x74967694749676947154745174967694))).map Grid.toRows)
private def box36647_0_gram244_run16 : Option (Grid 11) := box36647_0_gram244_run16Rows.map Grid.ofRows
private theorem box36647_0_gram244_run16_eq : (box36647_0_gram244_run8.bind (run row36647Orientation.signs 8 0x74967694749676947154745174967694)) = box36647_0_gram244_run16 := by decide +kernel

private theorem box36647_0_gram244_run : box36647_0_gram243_left.bind (run row36647Orientation.signs 24 0x74967694749676947154745174967694715465a27496a265769474967694745174967694715474967694745161a57652) = box36647_0_gram244_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x74967694749676947154745174967694715465a27496a265769474967694745174967694715474967694745161a57652 box36647_0_gram244_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x74967694749676947154745174967694715465a27496a2657694749676947451 box36647_0_gram244_run8_eq (box36647_0_gram244_run16_eq))

private def box36647_0_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram244_run16 0 0 4 5 (168634836135957) false).map Grid.toRows)
private def box36647_0_gram244_left : Option (Grid 11) := box36647_0_gram244_leftRows.map Grid.ofRows
private theorem box36647_0_gram244_left_eq : splitChild? row36647Orientation.signs box36647_0_gram244_run16 0 0 4 5 (168634836135957) false = box36647_0_gram244_left := by decide +kernel

private def box36647_0_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram244_run16 0 0 4 5 (168634836135957) true).map Grid.toRows)
private def box36647_0_gram244_right : Option (Grid 11) := box36647_0_gram244_rightRows.map Grid.ofRows
private theorem box36647_0_gram244_right_eq : splitChild? row36647Orientation.signs box36647_0_gram244_run16 0 0 4 5 (168634836135957) true = box36647_0_gram244_right := by decide +kernel

private def box36647_0_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram244_left.bind (run row36647Orientation.signs 8 0x40a8a496a08480738742a042704240a1a4516451425182a94297619792a682a672a5a475a765a1657165216591a461747492a762a06260527691a9614251504121a9619792a691a47694a9616174a964986440a1745174967694619491547154a062605274517496a47586a476947154745195417496a475769491547154a7627451954174967694915471547451))).map Grid.toRows)
private def box36647_0_gram245_run0 : Option (Grid 11) := box36647_0_gram245_run0Rows.map Grid.ofRows
private theorem box36647_0_gram245_run0_eq : (box36647_0_gram244_left.bind (run row36647Orientation.signs 8 0x40a8a496a08480738742a042704240a1a4516451425182a94297619792a682a672a5a475a765a1657165216591a461747492a762a06260527691a9614251504121a9619792a691a47694a9616174a964986440a1745174967694619491547154a062605274517496a47586a476947154745195417496a475769491547154a7627451954174967694915471547451)) = box36647_0_gram245_run0 := by decide +kernel

private def box36647_0_gram245_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram245_run0.bind (run row36647Orientation.signs 8 0x40a8a496a08480738742a042704240a1a4516451425182a94297619792a682a672a5a475a765a1657165216591a461747492a762a06260527691a9614251504121a9619792a691a47694a9616174a964986440a1745174967694619491547154a062605274517496a47586a476947154745195417496a475769491547154))).map Grid.toRows)
private def box36647_0_gram245_run8 : Option (Grid 11) := box36647_0_gram245_run8Rows.map Grid.ofRows
private theorem box36647_0_gram245_run8_eq : (box36647_0_gram245_run0.bind (run row36647Orientation.signs 8 0x40a8a496a08480738742a042704240a1a4516451425182a94297619792a682a672a5a475a765a1657165216591a461747492a762a06260527691a9614251504121a9619792a691a47694a9616174a964986440a1745174967694619491547154a062605274517496a47586a476947154745195417496a475769491547154)) = box36647_0_gram245_run8 := by decide +kernel

private def box36647_0_gram245_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram245_run8.bind (run row36647Orientation.signs 8 0x40a8a496a08480738742a042704240a1a4516451425182a94297619792a682a672a5a475a765a1657165216591a461747492a762a06260527691a9614251504121a9619792a691a47694a9616174a964986440a1745174967694619491547154a062605274517496a47586a47694))).map Grid.toRows)
private def box36647_0_gram245_run16 : Option (Grid 11) := box36647_0_gram245_run16Rows.map Grid.ofRows
private theorem box36647_0_gram245_run16_eq : (box36647_0_gram245_run8.bind (run row36647Orientation.signs 8 0x40a8a496a08480738742a042704240a1a4516451425182a94297619792a682a672a5a475a765a1657165216591a461747492a762a06260527691a9614251504121a9619792a691a47694a9616174a964986440a1745174967694619491547154a062605274517496a47586a47694)) = box36647_0_gram245_run16 := by decide +kernel

private def box36647_0_gram245_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram245_run16.bind (run row36647Orientation.signs 8 0x40a8a496a08480738742a042704240a1a4516451425182a94297619792a682a672a5a475a765a1657165216591a461747492a762a06260527691a9614251504121a9619792a691a47694a9616174a964986440a174517496769461949154))).map Grid.toRows)
private def box36647_0_gram245_run24 : Option (Grid 11) := box36647_0_gram245_run24Rows.map Grid.ofRows
private theorem box36647_0_gram245_run24_eq : (box36647_0_gram245_run16.bind (run row36647Orientation.signs 8 0x40a8a496a08480738742a042704240a1a4516451425182a94297619792a682a672a5a475a765a1657165216591a461747492a762a06260527691a9614251504121a9619792a691a47694a9616174a964986440a174517496769461949154)) = box36647_0_gram245_run24 := by decide +kernel

private def box36647_0_gram245_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram245_run24.bind (run row36647Orientation.signs 8 0x40a8a496a08480738742a042704240a1a4516451425182a94297619792a682a672a5a475a765a1657165216591a461747492a762a06260527691a9614251504121a9619792a691a47694a9616174))).map Grid.toRows)
private def box36647_0_gram245_run32 : Option (Grid 11) := box36647_0_gram245_run32Rows.map Grid.ofRows
private theorem box36647_0_gram245_run32_eq : (box36647_0_gram245_run24.bind (run row36647Orientation.signs 8 0x40a8a496a08480738742a042704240a1a4516451425182a94297619792a682a672a5a475a765a1657165216591a461747492a762a06260527691a9614251504121a9619792a691a47694a9616174)) = box36647_0_gram245_run32 := by decide +kernel

private def box36647_0_gram245_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram245_run32.bind (run row36647Orientation.signs 8 0x40a8a496a08480738742a042704240a1a4516451425182a94297619792a682a672a5a475a765a1657165216591a461747492a762a06260527691a9614251))).map Grid.toRows)
private def box36647_0_gram245_run40 : Option (Grid 11) := box36647_0_gram245_run40Rows.map Grid.ofRows
private theorem box36647_0_gram245_run40_eq : (box36647_0_gram245_run32.bind (run row36647Orientation.signs 8 0x40a8a496a08480738742a042704240a1a4516451425182a94297619792a682a672a5a475a765a1657165216591a461747492a762a06260527691a9614251)) = box36647_0_gram245_run40 := by decide +kernel

private def box36647_0_gram245_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram245_run40.bind (run row36647Orientation.signs 8 0x40a8a496a08480738742a042704240a1a4516451425182a94297619792a682a672a5a475a765a1657165216591a4))).map Grid.toRows)
private def box36647_0_gram245_run48 : Option (Grid 11) := box36647_0_gram245_run48Rows.map Grid.ofRows
private theorem box36647_0_gram245_run48_eq : (box36647_0_gram245_run40.bind (run row36647Orientation.signs 8 0x40a8a496a08480738742a042704240a1a4516451425182a94297619792a682a672a5a475a765a1657165216591a4)) = box36647_0_gram245_run48 := by decide +kernel

private def box36647_0_gram245_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram245_run48.bind (run row36647Orientation.signs 8 0x40a8a496a08480738742a042704240a1a4516451425182a94297619792a6))).map Grid.toRows)
private def box36647_0_gram245_run56 : Option (Grid 11) := box36647_0_gram245_run56Rows.map Grid.ofRows
private theorem box36647_0_gram245_run56_eq : (box36647_0_gram245_run48.bind (run row36647Orientation.signs 8 0x40a8a496a08480738742a042704240a1a4516451425182a94297619792a6)) = box36647_0_gram245_run56 := by decide +kernel

private def box36647_0_gram245_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram245_run56.bind (run row36647Orientation.signs 7 0x40a8a496a08480738742a0427042))).map Grid.toRows)
private def box36647_0_gram245_run64 : Option (Grid 11) := box36647_0_gram245_run64Rows.map Grid.ofRows
private theorem box36647_0_gram245_run64_eq : (box36647_0_gram245_run56.bind (run row36647Orientation.signs 7 0x40a8a496a08480738742a0427042)) = box36647_0_gram245_run64 := by decide +kernel

private theorem box36647_0_gram245_run : box36647_0_gram244_left.bind (run row36647Orientation.signs 71 0x40a8a496a08480738742a042704240a1a4516451425182a94297619792a682a672a5a475a765a1657165216591a461747492a762a06260527691a9614251504121a9619792a691a47694a9616174a964986440a1745174967694619491547154a062605274517496a47586a476947154745195417496a475769491547154a7627451954174967694915471547451) = box36647_0_gram245_run64 :=
  run_from_eq row36647Orientation.signs 8 63 0x40a8a496a08480738742a042704240a1a4516451425182a94297619792a682a672a5a475a765a1657165216591a461747492a762a06260527691a9614251504121a9619792a691a47694a9616174a964986440a1745174967694619491547154a062605274517496a47586a476947154745195417496a475769491547154a7627451954174967694915471547451 box36647_0_gram245_run0_eq (run_from_eq row36647Orientation.signs 8 55 0x40a8a496a08480738742a042704240a1a4516451425182a94297619792a682a672a5a475a765a1657165216591a461747492a762a06260527691a9614251504121a9619792a691a47694a9616174a964986440a1745174967694619491547154a062605274517496a47586a476947154745195417496a475769491547154 box36647_0_gram245_run8_eq (run_from_eq row36647Orientation.signs 8 47 0x40a8a496a08480738742a042704240a1a4516451425182a94297619792a682a672a5a475a765a1657165216591a461747492a762a06260527691a9614251504121a9619792a691a47694a9616174a964986440a1745174967694619491547154a062605274517496a47586a47694 box36647_0_gram245_run16_eq (run_from_eq row36647Orientation.signs 8 39 0x40a8a496a08480738742a042704240a1a4516451425182a94297619792a682a672a5a475a765a1657165216591a461747492a762a06260527691a9614251504121a9619792a691a47694a9616174a964986440a174517496769461949154 box36647_0_gram245_run24_eq (run_from_eq row36647Orientation.signs 8 31 0x40a8a496a08480738742a042704240a1a4516451425182a94297619792a682a672a5a475a765a1657165216591a461747492a762a06260527691a9614251504121a9619792a691a47694a9616174 box36647_0_gram245_run32_eq (run_from_eq row36647Orientation.signs 8 23 0x40a8a496a08480738742a042704240a1a4516451425182a94297619792a682a672a5a475a765a1657165216591a461747492a762a06260527691a9614251 box36647_0_gram245_run40_eq (run_from_eq row36647Orientation.signs 8 15 0x40a8a496a08480738742a042704240a1a4516451425182a94297619792a682a672a5a475a765a1657165216591a4 box36647_0_gram245_run48_eq (run_from_eq row36647Orientation.signs 8 7 0x40a8a496a08480738742a042704240a1a4516451425182a94297619792a6 box36647_0_gram245_run56_eq (box36647_0_gram245_run64_eq))))))))

def box36647_0_gram245 : Tree 11 := .close 71 0x40a8a496a08480738742a042704240a1a4516451425182a94297619792a682a672a5a475a765a1657165216591a461747492a762a06260527691a9614251504121a9619792a691a47694a9616174a964986440a1745174967694619491547154a062605274517496a47586a476947154745195417496a475769491547154a7627451954174967694915471547451
private theorem box36647_0_gram245_checked : box36647_0_gram245.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram244_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram245_run (by decide +kernel)

private def box36647_0_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram244_right.bind (run row36647Orientation.signs 8 0x6197716591a47691a961619791a47694a9647154a4517451))).map Grid.toRows)
private def box36647_0_gram246_run0 : Option (Grid 11) := box36647_0_gram246_run0Rows.map Grid.ofRows
private theorem box36647_0_gram246_run0_eq : (box36647_0_gram244_right.bind (run row36647Orientation.signs 8 0x6197716591a47691a961619791a47694a9647154a4517451)) = box36647_0_gram246_run0 := by decide +kernel

private def box36647_0_gram246_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram246_run0.bind (run row36647Orientation.signs 4 0x6197716591a47691))).map Grid.toRows)
private def box36647_0_gram246_run8 : Option (Grid 11) := box36647_0_gram246_run8Rows.map Grid.ofRows
private theorem box36647_0_gram246_run8_eq : (box36647_0_gram246_run0.bind (run row36647Orientation.signs 4 0x6197716591a47691)) = box36647_0_gram246_run8 := by decide +kernel

private theorem box36647_0_gram246_run : box36647_0_gram244_right.bind (run row36647Orientation.signs 12 0x6197716591a47691a961619791a47694a9647154a4517451) = box36647_0_gram246_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x6197716591a47691a961619791a47694a9647154a4517451 box36647_0_gram246_run0_eq (box36647_0_gram246_run8_eq)

def box36647_0_gram246 : Tree 11 := .close 12 0x6197716591a47691a961619791a47694a9647154a4517451
private theorem box36647_0_gram246_checked : box36647_0_gram246.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram244_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram246_run (by decide +kernel)

def box36647_0_gram244 : Tree 11 := .split 24 0x74967694749676947154745174967694715465a27496a265769474967694745174967694715474967694745161a57652 4 5 (168634836135957) box36647_0_gram245 box36647_0_gram246
private theorem box36647_0_gram244_checked : box36647_0_gram244.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram243_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram244_run box36647_0_gram244_left_eq box36647_0_gram244_right_eq box36647_0_gram245_checked box36647_0_gram246_checked

private theorem box36647_0_gram247_run : box36647_0_gram243_right.bind (run row36647Orientation.signs 0 0x0) = box36647_0_gram243_right :=
  run_from_zero row36647Orientation.signs 0 box36647_0_gram243_right

private def box36647_0_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram243_right 0 0 4 5 (168634836135957) false).map Grid.toRows)
private def box36647_0_gram247_left : Option (Grid 11) := box36647_0_gram247_leftRows.map Grid.ofRows
private theorem box36647_0_gram247_left_eq : splitChild? row36647Orientation.signs box36647_0_gram243_right 0 0 4 5 (168634836135957) false = box36647_0_gram247_left := by decide +kernel

private def box36647_0_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram243_right 0 0 4 5 (168634836135957) true).map Grid.toRows)
private def box36647_0_gram247_right : Option (Grid 11) := box36647_0_gram247_rightRows.map Grid.ofRows
private theorem box36647_0_gram247_right_eq : splitChild? row36647Orientation.signs box36647_0_gram243_right 0 0 4 5 (168634836135957) true = box36647_0_gram247_right := by decide +kernel

private def box36647_0_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram247_left.bind (run row36647Orientation.signs 8 0x215074515041619491547154745140515041))).map Grid.toRows)
private def box36647_0_gram248_run0 : Option (Grid 11) := box36647_0_gram248_run0Rows.map Grid.ofRows
private theorem box36647_0_gram248_run0_eq : (box36647_0_gram247_left.bind (run row36647Orientation.signs 8 0x215074515041619491547154745140515041)) = box36647_0_gram248_run0 := by decide +kernel

private def box36647_0_gram248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram248_run0.bind (run row36647Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36647_0_gram248_run8 : Option (Grid 11) := box36647_0_gram248_run8Rows.map Grid.ofRows
private theorem box36647_0_gram248_run8_eq : (box36647_0_gram248_run0.bind (run row36647Orientation.signs 1 0x2150)) = box36647_0_gram248_run8 := by decide +kernel

private theorem box36647_0_gram248_run : box36647_0_gram247_left.bind (run row36647Orientation.signs 9 0x215074515041619491547154745140515041) = box36647_0_gram248_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x215074515041619491547154745140515041 box36647_0_gram248_run0_eq (box36647_0_gram248_run8_eq)

private def box36647_0_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram248_run8 0 0 5 6 (64583784694397) false).map Grid.toRows)
private def box36647_0_gram248_left : Option (Grid 11) := box36647_0_gram248_leftRows.map Grid.ofRows
private theorem box36647_0_gram248_left_eq : splitChild? row36647Orientation.signs box36647_0_gram248_run8 0 0 5 6 (64583784694397) false = box36647_0_gram248_left := by decide +kernel

private def box36647_0_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram248_run8 0 0 5 6 (64583784694397) true).map Grid.toRows)
private def box36647_0_gram248_right : Option (Grid 11) := box36647_0_gram248_rightRows.map Grid.ofRows
private theorem box36647_0_gram248_right_eq : splitChild? row36647Orientation.signs box36647_0_gram248_run8 0 0 5 6 (64583784694397) true = box36647_0_gram248_right := by decide +kernel

private def box36647_0_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram248_left.bind (run row36647Orientation.signs 2 0xa2656152))).map Grid.toRows)
private def box36647_0_gram249_run0 : Option (Grid 11) := box36647_0_gram249_run0Rows.map Grid.ofRows
private theorem box36647_0_gram249_run0_eq : (box36647_0_gram248_left.bind (run row36647Orientation.signs 2 0xa2656152)) = box36647_0_gram249_run0 := by decide +kernel

private theorem box36647_0_gram249_run : box36647_0_gram248_left.bind (run row36647Orientation.signs 2 0xa2656152) = box36647_0_gram249_run0 :=
  box36647_0_gram249_run0_eq

private def box36647_0_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram249_run0 0 0 4 6 (-168634836135958) false).map Grid.toRows)
private def box36647_0_gram249_left : Option (Grid 11) := box36647_0_gram249_leftRows.map Grid.ofRows
private theorem box36647_0_gram249_left_eq : splitChild? row36647Orientation.signs box36647_0_gram249_run0 0 0 4 6 (-168634836135958) false = box36647_0_gram249_left := by decide +kernel

private def box36647_0_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram249_run0 0 0 4 6 (-168634836135958) true).map Grid.toRows)
private def box36647_0_gram249_right : Option (Grid 11) := box36647_0_gram249_rightRows.map Grid.ofRows
private theorem box36647_0_gram249_right_eq : splitChild? row36647Orientation.signs box36647_0_gram249_run0 0 0 4 6 (-168634836135958) true = box36647_0_gram249_right := by decide +kernel

private def box36647_0_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram249_left.bind (run row36647Orientation.signs 8 0x724374924382321082a9319792a682a642a67496716561849864825493a186917691a96142513120321071652165618461527691312081a921a686a491a46184a964715481a9a496749691a47694a96498648654))).map Grid.toRows)
private def box36647_0_gram250_run0 : Option (Grid 11) := box36647_0_gram250_run0Rows.map Grid.ofRows
private theorem box36647_0_gram250_run0_eq : (box36647_0_gram249_left.bind (run row36647Orientation.signs 8 0x724374924382321082a9319792a682a642a67496716561849864825493a186917691a96142513120321071652165618461527691312081a921a686a491a46184a964715481a9a496749691a47694a96498648654)) = box36647_0_gram250_run0 := by decide +kernel

private def box36647_0_gram250_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram250_run0.bind (run row36647Orientation.signs 8 0x724374924382321082a9319792a682a642a67496716561849864825493a186917691a96142513120321071652165618461527691312081a921a686a491a46184a9647154))).map Grid.toRows)
private def box36647_0_gram250_run8 : Option (Grid 11) := box36647_0_gram250_run8Rows.map Grid.ofRows
private theorem box36647_0_gram250_run8_eq : (box36647_0_gram250_run0.bind (run row36647Orientation.signs 8 0x724374924382321082a9319792a682a642a67496716561849864825493a186917691a96142513120321071652165618461527691312081a921a686a491a46184a9647154)) = box36647_0_gram250_run8 := by decide +kernel

private def box36647_0_gram250_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram250_run8.bind (run row36647Orientation.signs 8 0x724374924382321082a9319792a682a642a67496716561849864825493a186917691a96142513120321071652165618461527691))).map Grid.toRows)
private def box36647_0_gram250_run16 : Option (Grid 11) := box36647_0_gram250_run16Rows.map Grid.ofRows
private theorem box36647_0_gram250_run16_eq : (box36647_0_gram250_run8.bind (run row36647Orientation.signs 8 0x724374924382321082a9319792a682a642a67496716561849864825493a186917691a96142513120321071652165618461527691)) = box36647_0_gram250_run16 := by decide +kernel

private def box36647_0_gram250_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram250_run16.bind (run row36647Orientation.signs 8 0x724374924382321082a9319792a682a642a67496716561849864825493a186917691a961))).map Grid.toRows)
private def box36647_0_gram250_run24 : Option (Grid 11) := box36647_0_gram250_run24Rows.map Grid.ofRows
private theorem box36647_0_gram250_run24_eq : (box36647_0_gram250_run16.bind (run row36647Orientation.signs 8 0x724374924382321082a9319792a682a642a67496716561849864825493a186917691a961)) = box36647_0_gram250_run24 := by decide +kernel

private def box36647_0_gram250_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram250_run24.bind (run row36647Orientation.signs 8 0x724374924382321082a9319792a682a642a67496))).map Grid.toRows)
private def box36647_0_gram250_run32 : Option (Grid 11) := box36647_0_gram250_run32Rows.map Grid.ofRows
private theorem box36647_0_gram250_run32_eq : (box36647_0_gram250_run24.bind (run row36647Orientation.signs 8 0x724374924382321082a9319792a682a642a67496)) = box36647_0_gram250_run32 := by decide +kernel

private def box36647_0_gram250_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram250_run32.bind (run row36647Orientation.signs 2 0x72437492))).map Grid.toRows)
private def box36647_0_gram250_run40 : Option (Grid 11) := box36647_0_gram250_run40Rows.map Grid.ofRows
private theorem box36647_0_gram250_run40_eq : (box36647_0_gram250_run32.bind (run row36647Orientation.signs 2 0x72437492)) = box36647_0_gram250_run40 := by decide +kernel

private theorem box36647_0_gram250_run : box36647_0_gram249_left.bind (run row36647Orientation.signs 42 0x724374924382321082a9319792a682a642a67496716561849864825493a186917691a96142513120321071652165618461527691312081a921a686a491a46184a964715481a9a496749691a47694a96498648654) = box36647_0_gram250_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x724374924382321082a9319792a682a642a67496716561849864825493a186917691a96142513120321071652165618461527691312081a921a686a491a46184a964715481a9a496749691a47694a96498648654 box36647_0_gram250_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x724374924382321082a9319792a682a642a67496716561849864825493a186917691a96142513120321071652165618461527691312081a921a686a491a46184a9647154 box36647_0_gram250_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x724374924382321082a9319792a682a642a67496716561849864825493a186917691a96142513120321071652165618461527691 box36647_0_gram250_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x724374924382321082a9319792a682a642a67496716561849864825493a186917691a961 box36647_0_gram250_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x724374924382321082a9319792a682a642a67496 box36647_0_gram250_run32_eq (box36647_0_gram250_run40_eq)))))

def box36647_0_gram250 : Tree 11 := .close 42 0x724374924382321082a9319792a682a642a67496716561849864825493a186917691a96142513120321071652165618461527691312081a921a686a491a46184a964715481a9a496749691a47694a96498648654
private theorem box36647_0_gram250_checked : box36647_0_gram250.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram249_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram250_run (by decide +kernel)

private def box36647_0_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram249_right.bind (run row36647Orientation.signs 8 0x312032103297319792a6716593a17691a961312032107165216561849164615281a921a686a491a476946194a96498649164))).map Grid.toRows)
private def box36647_0_gram251_run0 : Option (Grid 11) := box36647_0_gram251_run0Rows.map Grid.ofRows
private theorem box36647_0_gram251_run0_eq : (box36647_0_gram249_right.bind (run row36647Orientation.signs 8 0x312032103297319792a6716593a17691a961312032107165216561849164615281a921a686a491a476946194a96498649164)) = box36647_0_gram251_run0 := by decide +kernel

private def box36647_0_gram251_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram251_run0.bind (run row36647Orientation.signs 8 0x312032103297319792a6716593a17691a961312032107165216561849164615281a9))).map Grid.toRows)
private def box36647_0_gram251_run8 : Option (Grid 11) := box36647_0_gram251_run8Rows.map Grid.ofRows
private theorem box36647_0_gram251_run8_eq : (box36647_0_gram251_run0.bind (run row36647Orientation.signs 8 0x312032103297319792a6716593a17691a961312032107165216561849164615281a9)) = box36647_0_gram251_run8 := by decide +kernel

private def box36647_0_gram251_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram251_run8.bind (run row36647Orientation.signs 8 0x312032103297319792a6716593a17691a961))).map Grid.toRows)
private def box36647_0_gram251_run16 : Option (Grid 11) := box36647_0_gram251_run16Rows.map Grid.ofRows
private theorem box36647_0_gram251_run16_eq : (box36647_0_gram251_run8.bind (run row36647Orientation.signs 8 0x312032103297319792a6716593a17691a961)) = box36647_0_gram251_run16 := by decide +kernel

private def box36647_0_gram251_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram251_run16.bind (run row36647Orientation.signs 1 0x3120))).map Grid.toRows)
private def box36647_0_gram251_run24 : Option (Grid 11) := box36647_0_gram251_run24Rows.map Grid.ofRows
private theorem box36647_0_gram251_run24_eq : (box36647_0_gram251_run16.bind (run row36647Orientation.signs 1 0x3120)) = box36647_0_gram251_run24 := by decide +kernel

private theorem box36647_0_gram251_run : box36647_0_gram249_right.bind (run row36647Orientation.signs 25 0x312032103297319792a6716593a17691a961312032107165216561849164615281a921a686a491a476946194a96498649164) = box36647_0_gram251_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x312032103297319792a6716593a17691a961312032107165216561849164615281a921a686a491a476946194a96498649164 box36647_0_gram251_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x312032103297319792a6716593a17691a961312032107165216561849164615281a9 box36647_0_gram251_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x312032103297319792a6716593a17691a961 box36647_0_gram251_run16_eq (box36647_0_gram251_run24_eq)))

def box36647_0_gram251 : Tree 11 := .close 25 0x312032103297319792a6716593a17691a961312032107165216561849164615281a921a686a491a476946194a96498649164
private theorem box36647_0_gram251_checked : box36647_0_gram251.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram249_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram251_run (by decide +kernel)

def box36647_0_gram249 : Tree 11 := .split 2 0xa2656152 4 6 (-168634836135958) box36647_0_gram250 box36647_0_gram251
private theorem box36647_0_gram249_checked : box36647_0_gram249.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram248_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram249_run box36647_0_gram249_left_eq box36647_0_gram249_right_eq box36647_0_gram250_checked box36647_0_gram251_checked

private def box36647_0_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram248_right.bind (run row36647Orientation.signs 3 0xa26586546152))).map Grid.toRows)
private def box36647_0_gram252_run0 : Option (Grid 11) := box36647_0_gram252_run0Rows.map Grid.ofRows
private theorem box36647_0_gram252_run0_eq : (box36647_0_gram248_right.bind (run row36647Orientation.signs 3 0xa26586546152)) = box36647_0_gram252_run0 := by decide +kernel

private theorem box36647_0_gram252_run : box36647_0_gram248_right.bind (run row36647Orientation.signs 3 0xa26586546152) = box36647_0_gram252_run0 :=
  box36647_0_gram252_run0_eq

private def box36647_0_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram252_run0 0 0 4 6 (-168634836135958) false).map Grid.toRows)
private def box36647_0_gram252_left : Option (Grid 11) := box36647_0_gram252_leftRows.map Grid.ofRows
private theorem box36647_0_gram252_left_eq : splitChild? row36647Orientation.signs box36647_0_gram252_run0 0 0 4 6 (-168634836135958) false = box36647_0_gram252_left := by decide +kernel

private def box36647_0_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram252_run0 0 0 4 6 (-168634836135958) true).map Grid.toRows)
private def box36647_0_gram252_right : Option (Grid 11) := box36647_0_gram252_rightRows.map Grid.ofRows
private theorem box36647_0_gram252_right_eq : splitChild? row36647Orientation.signs box36647_0_gram252_run0 0 0 4 6 (-168634836135958) true = box36647_0_gram252_right := by decide +kernel

private def box36647_0_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram252_left.bind (run row36647Orientation.signs 8 0x93719361635131203210639753973297319795a6927676949164715493726372745293a17691a9614251312032107496927676a572a52165618491646152a7917691a961312081a921a691a46184a964715481a9a496749691a47694a96498648654))).map Grid.toRows)
private def box36647_0_gram253_run0 : Option (Grid 11) := box36647_0_gram253_run0Rows.map Grid.ofRows
private theorem box36647_0_gram253_run0_eq : (box36647_0_gram252_left.bind (run row36647Orientation.signs 8 0x93719361635131203210639753973297319795a6927676949164715493726372745293a17691a9614251312032107496927676a572a52165618491646152a7917691a961312081a921a691a46184a964715481a9a496749691a47694a96498648654)) = box36647_0_gram253_run0 := by decide +kernel

private def box36647_0_gram253_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram253_run0.bind (run row36647Orientation.signs 8 0x93719361635131203210639753973297319795a6927676949164715493726372745293a17691a9614251312032107496927676a572a52165618491646152a7917691a961312081a921a691a46184a9647154))).map Grid.toRows)
private def box36647_0_gram253_run8 : Option (Grid 11) := box36647_0_gram253_run8Rows.map Grid.ofRows
private theorem box36647_0_gram253_run8_eq : (box36647_0_gram253_run0.bind (run row36647Orientation.signs 8 0x93719361635131203210639753973297319795a6927676949164715493726372745293a17691a9614251312032107496927676a572a52165618491646152a7917691a961312081a921a691a46184a9647154)) = box36647_0_gram253_run8 := by decide +kernel

private def box36647_0_gram253_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram253_run8.bind (run row36647Orientation.signs 8 0x93719361635131203210639753973297319795a6927676949164715493726372745293a17691a9614251312032107496927676a572a52165618491646152a7917691))).map Grid.toRows)
private def box36647_0_gram253_run16 : Option (Grid 11) := box36647_0_gram253_run16Rows.map Grid.ofRows
private theorem box36647_0_gram253_run16_eq : (box36647_0_gram253_run8.bind (run row36647Orientation.signs 8 0x93719361635131203210639753973297319795a6927676949164715493726372745293a17691a9614251312032107496927676a572a52165618491646152a7917691)) = box36647_0_gram253_run16 := by decide +kernel

private def box36647_0_gram253_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram253_run16.bind (run row36647Orientation.signs 8 0x93719361635131203210639753973297319795a6927676949164715493726372745293a17691a96142513120321074969276))).map Grid.toRows)
private def box36647_0_gram253_run24 : Option (Grid 11) := box36647_0_gram253_run24Rows.map Grid.ofRows
private theorem box36647_0_gram253_run24_eq : (box36647_0_gram253_run16.bind (run row36647Orientation.signs 8 0x93719361635131203210639753973297319795a6927676949164715493726372745293a17691a96142513120321074969276)) = box36647_0_gram253_run24 := by decide +kernel

private def box36647_0_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram253_run24.bind (run row36647Orientation.signs 8 0x93719361635131203210639753973297319795a69276769491647154937263727452))).map Grid.toRows)
private def box36647_0_gram253_run32 : Option (Grid 11) := box36647_0_gram253_run32Rows.map Grid.ofRows
private theorem box36647_0_gram253_run32_eq : (box36647_0_gram253_run24.bind (run row36647Orientation.signs 8 0x93719361635131203210639753973297319795a69276769491647154937263727452)) = box36647_0_gram253_run32 := by decide +kernel

private def box36647_0_gram253_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram253_run32.bind (run row36647Orientation.signs 8 0x937193616351312032106397539732973197))).map Grid.toRows)
private def box36647_0_gram253_run40 : Option (Grid 11) := box36647_0_gram253_run40Rows.map Grid.ofRows
private theorem box36647_0_gram253_run40_eq : (box36647_0_gram253_run32.bind (run row36647Orientation.signs 8 0x937193616351312032106397539732973197)) = box36647_0_gram253_run40 := by decide +kernel

private def box36647_0_gram253_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram253_run40.bind (run row36647Orientation.signs 1 0x9371))).map Grid.toRows)
private def box36647_0_gram253_run48 : Option (Grid 11) := box36647_0_gram253_run48Rows.map Grid.ofRows
private theorem box36647_0_gram253_run48_eq : (box36647_0_gram253_run40.bind (run row36647Orientation.signs 1 0x9371)) = box36647_0_gram253_run48 := by decide +kernel

private theorem box36647_0_gram253_run : box36647_0_gram252_left.bind (run row36647Orientation.signs 49 0x93719361635131203210639753973297319795a6927676949164715493726372745293a17691a9614251312032107496927676a572a52165618491646152a7917691a961312081a921a691a46184a964715481a9a496749691a47694a96498648654) = box36647_0_gram253_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0x93719361635131203210639753973297319795a6927676949164715493726372745293a17691a9614251312032107496927676a572a52165618491646152a7917691a961312081a921a691a46184a964715481a9a496749691a47694a96498648654 box36647_0_gram253_run0_eq (run_from_eq row36647Orientation.signs 8 33 0x93719361635131203210639753973297319795a6927676949164715493726372745293a17691a9614251312032107496927676a572a52165618491646152a7917691a961312081a921a691a46184a9647154 box36647_0_gram253_run8_eq (run_from_eq row36647Orientation.signs 8 25 0x93719361635131203210639753973297319795a6927676949164715493726372745293a17691a9614251312032107496927676a572a52165618491646152a7917691 box36647_0_gram253_run16_eq (run_from_eq row36647Orientation.signs 8 17 0x93719361635131203210639753973297319795a6927676949164715493726372745293a17691a96142513120321074969276 box36647_0_gram253_run24_eq (run_from_eq row36647Orientation.signs 8 9 0x93719361635131203210639753973297319795a69276769491647154937263727452 box36647_0_gram253_run32_eq (run_from_eq row36647Orientation.signs 8 1 0x937193616351312032106397539732973197 box36647_0_gram253_run40_eq (box36647_0_gram253_run48_eq))))))

def box36647_0_gram253 : Tree 11 := .close 49 0x93719361635131203210639753973297319795a6927676949164715493726372745293a17691a9614251312032107496927676a572a52165618491646152a7917691a961312081a921a691a46184a964715481a9a496749691a47694a96498648654
private theorem box36647_0_gram253_checked : box36647_0_gram253.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram252_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram253_run (by decide +kernel)

private def box36647_0_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram252_right.bind (run row36647Orientation.signs 8 0x21303297319772962196927676a5716592a491a4a79493a17691a961a46142513120321021a6618491646152312081a921a66194a96498649164))).map Grid.toRows)
private def box36647_0_gram254_run0 : Option (Grid 11) := box36647_0_gram254_run0Rows.map Grid.ofRows
private theorem box36647_0_gram254_run0_eq : (box36647_0_gram252_right.bind (run row36647Orientation.signs 8 0x21303297319772962196927676a5716592a491a4a79493a17691a961a46142513120321021a6618491646152312081a921a66194a96498649164)) = box36647_0_gram254_run0 := by decide +kernel

private def box36647_0_gram254_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram254_run0.bind (run row36647Orientation.signs 8 0x21303297319772962196927676a5716592a491a4a79493a17691a961a46142513120321021a661849164))).map Grid.toRows)
private def box36647_0_gram254_run8 : Option (Grid 11) := box36647_0_gram254_run8Rows.map Grid.ofRows
private theorem box36647_0_gram254_run8_eq : (box36647_0_gram254_run0.bind (run row36647Orientation.signs 8 0x21303297319772962196927676a5716592a491a4a79493a17691a961a46142513120321021a661849164)) = box36647_0_gram254_run8 := by decide +kernel

private def box36647_0_gram254_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram254_run8.bind (run row36647Orientation.signs 8 0x21303297319772962196927676a5716592a491a4a79493a17691))).map Grid.toRows)
private def box36647_0_gram254_run16 : Option (Grid 11) := box36647_0_gram254_run16Rows.map Grid.ofRows
private theorem box36647_0_gram254_run16_eq : (box36647_0_gram254_run8.bind (run row36647Orientation.signs 8 0x21303297319772962196927676a5716592a491a4a79493a17691)) = box36647_0_gram254_run16 := by decide +kernel

private def box36647_0_gram254_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram254_run16.bind (run row36647Orientation.signs 5 0x21303297319772962196))).map Grid.toRows)
private def box36647_0_gram254_run24 : Option (Grid 11) := box36647_0_gram254_run24Rows.map Grid.ofRows
private theorem box36647_0_gram254_run24_eq : (box36647_0_gram254_run16.bind (run row36647Orientation.signs 5 0x21303297319772962196)) = box36647_0_gram254_run24 := by decide +kernel

private theorem box36647_0_gram254_run : box36647_0_gram252_right.bind (run row36647Orientation.signs 29 0x21303297319772962196927676a5716592a491a4a79493a17691a961a46142513120321021a6618491646152312081a921a66194a96498649164) = box36647_0_gram254_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x21303297319772962196927676a5716592a491a4a79493a17691a961a46142513120321021a6618491646152312081a921a66194a96498649164 box36647_0_gram254_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x21303297319772962196927676a5716592a491a4a79493a17691a961a46142513120321021a661849164 box36647_0_gram254_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x21303297319772962196927676a5716592a491a4a79493a17691 box36647_0_gram254_run16_eq (box36647_0_gram254_run24_eq)))

def box36647_0_gram254 : Tree 11 := .close 29 0x21303297319772962196927676a5716592a491a4a79493a17691a961a46142513120321021a6618491646152312081a921a66194a96498649164
private theorem box36647_0_gram254_checked : box36647_0_gram254.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram252_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram254_run (by decide +kernel)

def box36647_0_gram252 : Tree 11 := .split 3 0xa26586546152 4 6 (-168634836135958) box36647_0_gram253 box36647_0_gram254
private theorem box36647_0_gram252_checked : box36647_0_gram252.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram248_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram252_run box36647_0_gram252_left_eq box36647_0_gram252_right_eq box36647_0_gram253_checked box36647_0_gram254_checked

def box36647_0_gram248 : Tree 11 := .split 9 0x215074515041619491547154745140515041 5 6 (64583784694397) box36647_0_gram249 box36647_0_gram252
private theorem box36647_0_gram248_checked : box36647_0_gram248.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram247_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram248_run box36647_0_gram248_left_eq box36647_0_gram248_right_eq box36647_0_gram249_checked box36647_0_gram252_checked

private def box36647_0_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram247_right.bind (run row36647Orientation.signs 8 0xa47591a4715474517496a4757154a79176917451749691a47154769174517154745174967691a9616184715481a921a691a46152a961745121a66184715481a986a491a4a96498648654a4517451))).map Grid.toRows)
private def box36647_0_gram255_run0 : Option (Grid 11) := box36647_0_gram255_run0Rows.map Grid.ofRows
private theorem box36647_0_gram255_run0_eq : (box36647_0_gram247_right.bind (run row36647Orientation.signs 8 0xa47591a4715474517496a4757154a79176917451749691a47154769174517154745174967691a9616184715481a921a691a46152a961745121a66184715481a986a491a4a96498648654a4517451)) = box36647_0_gram255_run0 := by decide +kernel

private def box36647_0_gram255_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram255_run0.bind (run row36647Orientation.signs 8 0xa47591a4715474517496a4757154a79176917451749691a47154769174517154745174967691a9616184715481a921a691a46152a961745121a661847154))).map Grid.toRows)
private def box36647_0_gram255_run8 : Option (Grid 11) := box36647_0_gram255_run8Rows.map Grid.ofRows
private theorem box36647_0_gram255_run8_eq : (box36647_0_gram255_run0.bind (run row36647Orientation.signs 8 0xa47591a4715474517496a4757154a79176917451749691a47154769174517154745174967691a9616184715481a921a691a46152a961745121a661847154)) = box36647_0_gram255_run8 := by decide +kernel

private def box36647_0_gram255_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram255_run8.bind (run row36647Orientation.signs 8 0xa47591a4715474517496a4757154a79176917451749691a47154769174517154745174967691a9616184715481a9))).map Grid.toRows)
private def box36647_0_gram255_run16 : Option (Grid 11) := box36647_0_gram255_run16Rows.map Grid.ofRows
private theorem box36647_0_gram255_run16_eq : (box36647_0_gram255_run8.bind (run row36647Orientation.signs 8 0xa47591a4715474517496a4757154a79176917451749691a47154769174517154745174967691a9616184715481a9)) = box36647_0_gram255_run16 := by decide +kernel

private def box36647_0_gram255_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram255_run16.bind (run row36647Orientation.signs 8 0xa47591a4715474517496a4757154a79176917451749691a4715476917451))).map Grid.toRows)
private def box36647_0_gram255_run24 : Option (Grid 11) := box36647_0_gram255_run24Rows.map Grid.ofRows
private theorem box36647_0_gram255_run24_eq : (box36647_0_gram255_run16.bind (run row36647Orientation.signs 8 0xa47591a4715474517496a4757154a79176917451749691a4715476917451)) = box36647_0_gram255_run24 := by decide +kernel

private def box36647_0_gram255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram255_run24.bind (run row36647Orientation.signs 7 0xa47591a4715474517496a4757154))).map Grid.toRows)
private def box36647_0_gram255_run32 : Option (Grid 11) := box36647_0_gram255_run32Rows.map Grid.ofRows
private theorem box36647_0_gram255_run32_eq : (box36647_0_gram255_run24.bind (run row36647Orientation.signs 7 0xa47591a4715474517496a4757154)) = box36647_0_gram255_run32 := by decide +kernel

private theorem box36647_0_gram255_run : box36647_0_gram247_right.bind (run row36647Orientation.signs 39 0xa47591a4715474517496a4757154a79176917451749691a47154769174517154745174967691a9616184715481a921a691a46152a961745121a66184715481a986a491a4a96498648654a4517451) = box36647_0_gram255_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0xa47591a4715474517496a4757154a79176917451749691a47154769174517154745174967691a9616184715481a921a691a46152a961745121a66184715481a986a491a4a96498648654a4517451 box36647_0_gram255_run0_eq (run_from_eq row36647Orientation.signs 8 23 0xa47591a4715474517496a4757154a79176917451749691a47154769174517154745174967691a9616184715481a921a691a46152a961745121a661847154 box36647_0_gram255_run8_eq (run_from_eq row36647Orientation.signs 8 15 0xa47591a4715474517496a4757154a79176917451749691a47154769174517154745174967691a9616184715481a9 box36647_0_gram255_run16_eq (run_from_eq row36647Orientation.signs 8 7 0xa47591a4715474517496a4757154a79176917451749691a4715476917451 box36647_0_gram255_run24_eq (box36647_0_gram255_run32_eq))))

private def box36647_0_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram255_run32 0 0 5 6 (64583784694397) false).map Grid.toRows)
private def box36647_0_gram255_left : Option (Grid 11) := box36647_0_gram255_leftRows.map Grid.ofRows
private theorem box36647_0_gram255_left_eq : splitChild? row36647Orientation.signs box36647_0_gram255_run32 0 0 5 6 (64583784694397) false = box36647_0_gram255_left := by decide +kernel

private def box36647_0_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram255_run32 0 0 5 6 (64583784694397) true).map Grid.toRows)
private def box36647_0_gram255_right : Option (Grid 11) := box36647_0_gram255_rightRows.map Grid.ofRows
private theorem box36647_0_gram255_right_eq : splitChild? row36647Orientation.signs box36647_0_gram255_run32 0 0 5 6 (64583784694397) true = box36647_0_gram255_right := by decide +kernel

private def box36647_0_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram255_left.bind (run row36647Orientation.signs 8 0x3251213031203210539732973197716593a17691a9613120321095a692a6a2657165216591a47691a961))).map Grid.toRows)
private def box36647_0_gram256_run0 : Option (Grid 11) := box36647_0_gram256_run0Rows.map Grid.ofRows
private theorem box36647_0_gram256_run0_eq : (box36647_0_gram255_left.bind (run row36647Orientation.signs 8 0x3251213031203210539732973197716593a17691a9613120321095a692a6a2657165216591a47691a961)) = box36647_0_gram256_run0 := by decide +kernel

private def box36647_0_gram256_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram256_run0.bind (run row36647Orientation.signs 8 0x3251213031203210539732973197716593a17691a96131203210))).map Grid.toRows)
private def box36647_0_gram256_run8 : Option (Grid 11) := box36647_0_gram256_run8Rows.map Grid.ofRows
private theorem box36647_0_gram256_run8_eq : (box36647_0_gram256_run0.bind (run row36647Orientation.signs 8 0x3251213031203210539732973197716593a17691a96131203210)) = box36647_0_gram256_run8 := by decide +kernel

private def box36647_0_gram256_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram256_run8.bind (run row36647Orientation.signs 5 0x32512130312032105397))).map Grid.toRows)
private def box36647_0_gram256_run16 : Option (Grid 11) := box36647_0_gram256_run16Rows.map Grid.ofRows
private theorem box36647_0_gram256_run16_eq : (box36647_0_gram256_run8.bind (run row36647Orientation.signs 5 0x32512130312032105397)) = box36647_0_gram256_run16 := by decide +kernel

private theorem box36647_0_gram256_run : box36647_0_gram255_left.bind (run row36647Orientation.signs 21 0x3251213031203210539732973197716593a17691a9613120321095a692a6a2657165216591a47691a961) = box36647_0_gram256_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x3251213031203210539732973197716593a17691a9613120321095a692a6a2657165216591a47691a961 box36647_0_gram256_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x3251213031203210539732973197716593a17691a96131203210 box36647_0_gram256_run8_eq (box36647_0_gram256_run16_eq))

def box36647_0_gram256 : Tree 11 := .close 21 0x3251213031203210539732973197716593a17691a9613120321095a692a6a2657165216591a47691a961
private theorem box36647_0_gram256_checked : box36647_0_gram256.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram255_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram256_run (by decide +kernel)

private def box36647_0_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram255_right.bind (run row36647Orientation.signs 8 0x321032973197715493a1a9613120321021a961977496927676a572a5a265))).map Grid.toRows)
private def box36647_0_gram257_run0 : Option (Grid 11) := box36647_0_gram257_run0Rows.map Grid.ofRows
private theorem box36647_0_gram257_run0_eq : (box36647_0_gram255_right.bind (run row36647Orientation.signs 8 0x321032973197715493a1a9613120321021a961977496927676a572a5a265)) = box36647_0_gram257_run0 := by decide +kernel

private def box36647_0_gram257_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram257_run0.bind (run row36647Orientation.signs 7 0x321032973197715493a1a9613120))).map Grid.toRows)
private def box36647_0_gram257_run8 : Option (Grid 11) := box36647_0_gram257_run8Rows.map Grid.ofRows
private theorem box36647_0_gram257_run8_eq : (box36647_0_gram257_run0.bind (run row36647Orientation.signs 7 0x321032973197715493a1a9613120)) = box36647_0_gram257_run8 := by decide +kernel

private theorem box36647_0_gram257_run : box36647_0_gram255_right.bind (run row36647Orientation.signs 15 0x321032973197715493a1a9613120321021a961977496927676a572a5a265) = box36647_0_gram257_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x321032973197715493a1a9613120321021a961977496927676a572a5a265 box36647_0_gram257_run0_eq (box36647_0_gram257_run8_eq)

def box36647_0_gram257 : Tree 11 := .close 15 0x321032973197715493a1a9613120321021a961977496927676a572a5a265
private theorem box36647_0_gram257_checked : box36647_0_gram257.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram255_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram257_run (by decide +kernel)

def box36647_0_gram255 : Tree 11 := .split 39 0xa47591a4715474517496a4757154a79176917451749691a47154769174517154745174967691a9616184715481a921a691a46152a961745121a66184715481a986a491a4a96498648654a4517451 5 6 (64583784694397) box36647_0_gram256 box36647_0_gram257
private theorem box36647_0_gram255_checked : box36647_0_gram255.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram247_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram255_run box36647_0_gram255_left_eq box36647_0_gram255_right_eq box36647_0_gram256_checked box36647_0_gram257_checked

def box36647_0_gram247 : Tree 11 := .split 0 0x0 4 5 (168634836135957) box36647_0_gram248 box36647_0_gram255
private theorem box36647_0_gram247_checked : box36647_0_gram247.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram243_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram247_run box36647_0_gram247_left_eq box36647_0_gram247_right_eq box36647_0_gram248_checked box36647_0_gram255_checked

def box36647_0_gram243 : Tree 11 := .split 1 0xa496 5 6 (38571021834007) box36647_0_gram244 box36647_0_gram247
private theorem box36647_0_gram243_checked : box36647_0_gram243.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram242_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram243_run box36647_0_gram243_left_eq box36647_0_gram243_right_eq box36647_0_gram244_checked box36647_0_gram247_checked

private def box36647_0_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram242_right.bind (run row36647Orientation.signs 1 0x6194))).map Grid.toRows)
private def box36647_0_gram258_run0 : Option (Grid 11) := box36647_0_gram258_run0Rows.map Grid.ofRows
private theorem box36647_0_gram258_run0_eq : (box36647_0_gram242_right.bind (run row36647Orientation.signs 1 0x6194)) = box36647_0_gram258_run0 := by decide +kernel

private theorem box36647_0_gram258_run : box36647_0_gram242_right.bind (run row36647Orientation.signs 1 0x6194) = box36647_0_gram258_run0 :=
  box36647_0_gram258_run0_eq

private def box36647_0_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram258_run0 0 0 5 6 (38571021834007) false).map Grid.toRows)
private def box36647_0_gram258_left : Option (Grid 11) := box36647_0_gram258_leftRows.map Grid.ofRows
private theorem box36647_0_gram258_left_eq : splitChild? row36647Orientation.signs box36647_0_gram258_run0 0 0 5 6 (38571021834007) false = box36647_0_gram258_left := by decide +kernel

private def box36647_0_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram258_run0 0 0 5 6 (38571021834007) true).map Grid.toRows)
private def box36647_0_gram258_right : Option (Grid 11) := box36647_0_gram258_rightRows.map Grid.ofRows
private theorem box36647_0_gram258_right_eq : splitChild? row36647Orientation.signs box36647_0_gram258_run0 0 0 5 6 (38571021834007) true = box36647_0_gram258_right := by decide +kernel

private def box36647_0_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram258_left.bind (run row36647Orientation.signs 3 0x65a261a5a265))).map Grid.toRows)
private def box36647_0_gram259_run0 : Option (Grid 11) := box36647_0_gram259_run0Rows.map Grid.ofRows
private theorem box36647_0_gram259_run0_eq : (box36647_0_gram258_left.bind (run row36647Orientation.signs 3 0x65a261a5a265)) = box36647_0_gram259_run0 := by decide +kernel

private theorem box36647_0_gram259_run : box36647_0_gram258_left.bind (run row36647Orientation.signs 3 0x65a261a5a265) = box36647_0_gram259_run0 :=
  box36647_0_gram259_run0_eq

private def box36647_0_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram259_run0 0 0 4 5 (168634836135957) false).map Grid.toRows)
private def box36647_0_gram259_left : Option (Grid 11) := box36647_0_gram259_leftRows.map Grid.ofRows
private theorem box36647_0_gram259_left_eq : splitChild? row36647Orientation.signs box36647_0_gram259_run0 0 0 4 5 (168634836135957) false = box36647_0_gram259_left := by decide +kernel

private def box36647_0_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram259_run0 0 0 4 5 (168634836135957) true).map Grid.toRows)
private def box36647_0_gram259_right : Option (Grid 11) := box36647_0_gram259_rightRows.map Grid.ofRows
private theorem box36647_0_gram259_right_eq : splitChild? row36647Orientation.signs box36647_0_gram259_run0 0 0 4 5 (168634836135957) true = box36647_0_gram259_right := by decide +kernel

private def box36647_0_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram259_left.bind (run row36647Orientation.signs 3 0x619491646154))).map Grid.toRows)
private def box36647_0_gram260_run0 : Option (Grid 11) := box36647_0_gram260_run0Rows.map Grid.ofRows
private theorem box36647_0_gram260_run0_eq : (box36647_0_gram259_left.bind (run row36647Orientation.signs 3 0x619491646154)) = box36647_0_gram260_run0 := by decide +kernel

private theorem box36647_0_gram260_run : box36647_0_gram259_left.bind (run row36647Orientation.signs 3 0x619491646154) = box36647_0_gram260_run0 :=
  box36647_0_gram260_run0_eq

def box36647_0_gram260 : Tree 11 := .close 3 0x619491646154
private theorem box36647_0_gram260_checked : box36647_0_gram260.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram259_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram260_run (by decide +kernel)

private def box36647_0_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram259_right.bind (run row36647Orientation.signs 3 0x619491646154))).map Grid.toRows)
private def box36647_0_gram261_run0 : Option (Grid 11) := box36647_0_gram261_run0Rows.map Grid.ofRows
private theorem box36647_0_gram261_run0_eq : (box36647_0_gram259_right.bind (run row36647Orientation.signs 3 0x619491646154)) = box36647_0_gram261_run0 := by decide +kernel

private theorem box36647_0_gram261_run : box36647_0_gram259_right.bind (run row36647Orientation.signs 3 0x619491646154) = box36647_0_gram261_run0 :=
  box36647_0_gram261_run0_eq

def box36647_0_gram261 : Tree 11 := .close 3 0x619491646154
private theorem box36647_0_gram261_checked : box36647_0_gram261.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram259_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram261_run (by decide +kernel)

def box36647_0_gram259 : Tree 11 := .split 3 0x65a261a5a265 4 5 (168634836135957) box36647_0_gram260 box36647_0_gram261
private theorem box36647_0_gram259_checked : box36647_0_gram259.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram258_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram259_run box36647_0_gram259_left_eq box36647_0_gram259_right_eq box36647_0_gram260_checked box36647_0_gram261_checked

private def box36647_0_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram258_right.bind (run row36647Orientation.signs 2 0x42a66152))).map Grid.toRows)
private def box36647_0_gram262_run0 : Option (Grid 11) := box36647_0_gram262_run0Rows.map Grid.ofRows
private theorem box36647_0_gram262_run0_eq : (box36647_0_gram258_right.bind (run row36647Orientation.signs 2 0x42a66152)) = box36647_0_gram262_run0 := by decide +kernel

private theorem box36647_0_gram262_run : box36647_0_gram258_right.bind (run row36647Orientation.signs 2 0x42a66152) = box36647_0_gram262_run0 :=
  box36647_0_gram262_run0_eq

private def box36647_0_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram262_run0 0 0 4 5 (168634836135957) false).map Grid.toRows)
private def box36647_0_gram262_left : Option (Grid 11) := box36647_0_gram262_leftRows.map Grid.ofRows
private theorem box36647_0_gram262_left_eq : splitChild? row36647Orientation.signs box36647_0_gram262_run0 0 0 4 5 (168634836135957) false = box36647_0_gram262_left := by decide +kernel

private def box36647_0_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram262_run0 0 0 4 5 (168634836135957) true).map Grid.toRows)
private def box36647_0_gram262_right : Option (Grid 11) := box36647_0_gram262_rightRows.map Grid.ofRows
private theorem box36647_0_gram262_right_eq : splitChild? row36647Orientation.signs box36647_0_gram262_run0 0 0 4 5 (168634836135957) true = box36647_0_gram262_right := by decide +kernel

private def box36647_0_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram262_left.bind (run row36647Orientation.signs 8 0x65425461425142962196927692a491a461a47694a964a462645261527451425121a661949154))).map Grid.toRows)
private def box36647_0_gram263_run0 : Option (Grid 11) := box36647_0_gram263_run0Rows.map Grid.ofRows
private theorem box36647_0_gram263_run0_eq : (box36647_0_gram262_left.bind (run row36647Orientation.signs 8 0x65425461425142962196927692a491a461a47694a964a462645261527451425121a661949154)) = box36647_0_gram263_run0 := by decide +kernel

private def box36647_0_gram263_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram263_run0.bind (run row36647Orientation.signs 8 0x65425461425142962196927692a491a461a47694a964))).map Grid.toRows)
private def box36647_0_gram263_run8 : Option (Grid 11) := box36647_0_gram263_run8Rows.map Grid.ofRows
private theorem box36647_0_gram263_run8_eq : (box36647_0_gram263_run0.bind (run row36647Orientation.signs 8 0x65425461425142962196927692a491a461a47694a964)) = box36647_0_gram263_run8 := by decide +kernel

private def box36647_0_gram263_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram263_run8.bind (run row36647Orientation.signs 3 0x654254614251))).map Grid.toRows)
private def box36647_0_gram263_run16 : Option (Grid 11) := box36647_0_gram263_run16Rows.map Grid.ofRows
private theorem box36647_0_gram263_run16_eq : (box36647_0_gram263_run8.bind (run row36647Orientation.signs 3 0x654254614251)) = box36647_0_gram263_run16 := by decide +kernel

private theorem box36647_0_gram263_run : box36647_0_gram262_left.bind (run row36647Orientation.signs 19 0x65425461425142962196927692a491a461a47694a964a462645261527451425121a661949154) = box36647_0_gram263_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x65425461425142962196927692a491a461a47694a964a462645261527451425121a661949154 box36647_0_gram263_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x65425461425142962196927692a491a461a47694a964 box36647_0_gram263_run8_eq (box36647_0_gram263_run16_eq))

def box36647_0_gram263 : Tree 11 := .close 19 0x65425461425142962196927692a491a461a47694a964a462645261527451425121a661949154
private theorem box36647_0_gram263_checked : box36647_0_gram263.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram262_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram263_run (by decide +kernel)

private def box36647_0_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram262_right.bind (run row36647Orientation.signs 8 0x5431432121303120321053974397319795a6429692762176716592a461a493a17691a961a461746142513120321021a691a461a46194715461527691a961745121a691a476946194a96491547154a45174519541))).map Grid.toRows)
private def box36647_0_gram264_run0 : Option (Grid 11) := box36647_0_gram264_run0Rows.map Grid.ofRows
private theorem box36647_0_gram264_run0_eq : (box36647_0_gram262_right.bind (run row36647Orientation.signs 8 0x5431432121303120321053974397319795a6429692762176716592a461a493a17691a961a461746142513120321021a691a461a46194715461527691a961745121a691a476946194a96491547154a45174519541)) = box36647_0_gram264_run0 := by decide +kernel

private def box36647_0_gram264_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram264_run0.bind (run row36647Orientation.signs 8 0x5431432121303120321053974397319795a6429692762176716592a461a493a17691a961a461746142513120321021a691a461a46194715461527691a961745121a691a4))).map Grid.toRows)
private def box36647_0_gram264_run8 : Option (Grid 11) := box36647_0_gram264_run8Rows.map Grid.ofRows
private theorem box36647_0_gram264_run8_eq : (box36647_0_gram264_run0.bind (run row36647Orientation.signs 8 0x5431432121303120321053974397319795a6429692762176716592a461a493a17691a961a461746142513120321021a691a461a46194715461527691a961745121a691a4)) = box36647_0_gram264_run8 := by decide +kernel

private def box36647_0_gram264_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram264_run8.bind (run row36647Orientation.signs 8 0x5431432121303120321053974397319795a6429692762176716592a461a493a17691a961a461746142513120321021a691a461a4))).map Grid.toRows)
private def box36647_0_gram264_run16 : Option (Grid 11) := box36647_0_gram264_run16Rows.map Grid.ofRows
private theorem box36647_0_gram264_run16_eq : (box36647_0_gram264_run8.bind (run row36647Orientation.signs 8 0x5431432121303120321053974397319795a6429692762176716592a461a493a17691a961a461746142513120321021a691a461a4)) = box36647_0_gram264_run16 := by decide +kernel

private def box36647_0_gram264_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram264_run16.bind (run row36647Orientation.signs 8 0x5431432121303120321053974397319795a6429692762176716592a461a493a17691a961))).map Grid.toRows)
private def box36647_0_gram264_run24 : Option (Grid 11) := box36647_0_gram264_run24Rows.map Grid.ofRows
private theorem box36647_0_gram264_run24_eq : (box36647_0_gram264_run16.bind (run row36647Orientation.signs 8 0x5431432121303120321053974397319795a6429692762176716592a461a493a17691a961)) = box36647_0_gram264_run24 := by decide +kernel

private def box36647_0_gram264_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram264_run24.bind (run row36647Orientation.signs 8 0x5431432121303120321053974397319795a64296))).map Grid.toRows)
private def box36647_0_gram264_run32 : Option (Grid 11) := box36647_0_gram264_run32Rows.map Grid.ofRows
private theorem box36647_0_gram264_run32_eq : (box36647_0_gram264_run24.bind (run row36647Orientation.signs 8 0x5431432121303120321053974397319795a64296)) = box36647_0_gram264_run32 := by decide +kernel

private def box36647_0_gram264_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram264_run32.bind (run row36647Orientation.signs 2 0x54314321))).map Grid.toRows)
private def box36647_0_gram264_run40 : Option (Grid 11) := box36647_0_gram264_run40Rows.map Grid.ofRows
private theorem box36647_0_gram264_run40_eq : (box36647_0_gram264_run32.bind (run row36647Orientation.signs 2 0x54314321)) = box36647_0_gram264_run40 := by decide +kernel

private theorem box36647_0_gram264_run : box36647_0_gram262_right.bind (run row36647Orientation.signs 42 0x5431432121303120321053974397319795a6429692762176716592a461a493a17691a961a461746142513120321021a691a461a46194715461527691a961745121a691a476946194a96491547154a45174519541) = box36647_0_gram264_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x5431432121303120321053974397319795a6429692762176716592a461a493a17691a961a461746142513120321021a691a461a46194715461527691a961745121a691a476946194a96491547154a45174519541 box36647_0_gram264_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x5431432121303120321053974397319795a6429692762176716592a461a493a17691a961a461746142513120321021a691a461a46194715461527691a961745121a691a4 box36647_0_gram264_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x5431432121303120321053974397319795a6429692762176716592a461a493a17691a961a461746142513120321021a691a461a4 box36647_0_gram264_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x5431432121303120321053974397319795a6429692762176716592a461a493a17691a961 box36647_0_gram264_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x5431432121303120321053974397319795a64296 box36647_0_gram264_run32_eq (box36647_0_gram264_run40_eq)))))

def box36647_0_gram264 : Tree 11 := .close 42 0x5431432121303120321053974397319795a6429692762176716592a461a493a17691a961a461746142513120321021a691a461a46194715461527691a961745121a691a476946194a96491547154a45174519541
private theorem box36647_0_gram264_checked : box36647_0_gram264.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram262_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram264_run (by decide +kernel)

def box36647_0_gram262 : Tree 11 := .split 2 0x42a66152 4 5 (168634836135957) box36647_0_gram263 box36647_0_gram264
private theorem box36647_0_gram262_checked : box36647_0_gram262.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram258_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram262_run box36647_0_gram262_left_eq box36647_0_gram262_right_eq box36647_0_gram263_checked box36647_0_gram264_checked

def box36647_0_gram258 : Tree 11 := .split 1 0x6194 5 6 (38571021834007) box36647_0_gram259 box36647_0_gram262
private theorem box36647_0_gram258_checked : box36647_0_gram258.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram242_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram258_run box36647_0_gram258_left_eq box36647_0_gram258_right_eq box36647_0_gram259_checked box36647_0_gram262_checked

def box36647_0_gram242 : Tree 11 := .split 6 0x2150915495415041a4514051 4 6 (-142622073275568) box36647_0_gram243 box36647_0_gram258
theorem box36647_0_gram242_checked : box36647_0_gram242.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram210_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram242_run box36647_0_gram242_left_eq box36647_0_gram242_right_eq box36647_0_gram243_checked box36647_0_gram258_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
