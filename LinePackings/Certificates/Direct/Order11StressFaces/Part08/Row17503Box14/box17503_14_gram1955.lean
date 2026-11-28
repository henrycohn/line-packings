module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram1955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1954_left.bind (run row17503Orientation.signs 4 0x904140a1a0818031))).map Grid.toRows)
private def box17503_14_gram1955_run0 : Option (Grid 11) := box17503_14_gram1955_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1955_run0_eq : (box17503_14_gram1954_left.bind (run row17503Orientation.signs 4 0x904140a1a0818031)) = box17503_14_gram1955_run0 := by decide +kernel

private theorem box17503_14_gram1955_run : box17503_14_gram1954_left.bind (run row17503Orientation.signs 4 0x904140a1a0818031) = box17503_14_gram1955_run0 :=
  box17503_14_gram1955_run0_eq

private def box17503_14_gram1955_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1955_run0 0 0 1 10 (114367572421611) false).map Grid.toRows)
private def box17503_14_gram1955_left : Option (Grid 11) := box17503_14_gram1955_leftRows.map Grid.ofRows
private theorem box17503_14_gram1955_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1955_run0 0 0 1 10 (114367572421611) false = box17503_14_gram1955_left := by decide +kernel

private def box17503_14_gram1955_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1955_run0 0 0 1 10 (114367572421611) true).map Grid.toRows)
private def box17503_14_gram1955_right : Option (Grid 11) := box17503_14_gram1955_rightRows.map Grid.ofRows
private theorem box17503_14_gram1955_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1955_run0 0 0 1 10 (114367572421611) true = box17503_14_gram1955_right := by decide +kernel

private def box17503_14_gram1956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1955_left.bind (run row17503Orientation.signs 4 0x918387a3a381a081))).map Grid.toRows)
private def box17503_14_gram1956_run0 : Option (Grid 11) := box17503_14_gram1956_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1956_run0_eq : (box17503_14_gram1955_left.bind (run row17503Orientation.signs 4 0x918387a3a381a081)) = box17503_14_gram1956_run0 := by decide +kernel

private theorem box17503_14_gram1956_run : box17503_14_gram1955_left.bind (run row17503Orientation.signs 4 0x918387a3a381a081) = box17503_14_gram1956_run0 :=
  box17503_14_gram1956_run0_eq

private def box17503_14_gram1956_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1956_run0 0 0 8 10 (-15741129565987) false).map Grid.toRows)
private def box17503_14_gram1956_left : Option (Grid 11) := box17503_14_gram1956_leftRows.map Grid.ofRows
private theorem box17503_14_gram1956_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1956_run0 0 0 8 10 (-15741129565987) false = box17503_14_gram1956_left := by decide +kernel

private def box17503_14_gram1956_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1956_run0 0 0 8 10 (-15741129565987) true).map Grid.toRows)
private def box17503_14_gram1956_right : Option (Grid 11) := box17503_14_gram1956_rightRows.map Grid.ofRows
private theorem box17503_14_gram1956_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1956_run0 0 0 8 10 (-15741129565987) true = box17503_14_gram1956_right := by decide +kernel

private def box17503_14_gram1957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1956_left.bind (run row17503Orientation.signs 8 0x409890768094607297629062923197213240213042982197729692763285607292714251972182a072969276a25192319721213072969276328597819381923182a091839381a251213032859183938182a0918491839381a25184a02130918454a140a184a03270723053a851a843a75187a087728574a140a17481a371703175a871a8a087a285708387a1))).map Grid.toRows)
private def box17503_14_gram1957_run0 : Option (Grid 11) := box17503_14_gram1957_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1957_run0_eq : (box17503_14_gram1956_left.bind (run row17503Orientation.signs 8 0x409890768094607297629062923197213240213042982197729692763285607292714251972182a072969276a25192319721213072969276328597819381923182a091839381a251213032859183938182a0918491839381a25184a02130918454a140a184a03270723053a851a843a75187a087728574a140a17481a371703175a871a8a087a285708387a1)) = box17503_14_gram1957_run0 := by decide +kernel

private def box17503_14_gram1957_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1957_run0.bind (run row17503Orientation.signs 8 0x409890768094607297629062923197213240213042982197729692763285607292714251972182a072969276a25192319721213072969276328597819381923182a091839381a251213032859183938182a0918491839381a25184a02130918454a140a184a03270723053a851a843a75187a087728574a140a17481))).map Grid.toRows)
private def box17503_14_gram1957_run8 : Option (Grid 11) := box17503_14_gram1957_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1957_run8_eq : (box17503_14_gram1957_run0.bind (run row17503Orientation.signs 8 0x409890768094607297629062923197213240213042982197729692763285607292714251972182a072969276a25192319721213072969276328597819381923182a091839381a251213032859183938182a0918491839381a25184a02130918454a140a184a03270723053a851a843a75187a087728574a140a17481)) = box17503_14_gram1957_run8 := by decide +kernel

private def box17503_14_gram1957_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1957_run8.bind (run row17503Orientation.signs 8 0x409890768094607297629062923197213240213042982197729692763285607292714251972182a072969276a25192319721213072969276328597819381923182a091839381a251213032859183938182a0918491839381a25184a02130918454a140a184a03270723053a8))).map Grid.toRows)
private def box17503_14_gram1957_run16 : Option (Grid 11) := box17503_14_gram1957_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1957_run16_eq : (box17503_14_gram1957_run8.bind (run row17503Orientation.signs 8 0x409890768094607297629062923197213240213042982197729692763285607292714251972182a072969276a25192319721213072969276328597819381923182a091839381a251213032859183938182a0918491839381a25184a02130918454a140a184a03270723053a8)) = box17503_14_gram1957_run16 := by decide +kernel

private def box17503_14_gram1957_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1957_run16.bind (run row17503Orientation.signs 8 0x409890768094607297629062923197213240213042982197729692763285607292714251972182a072969276a25192319721213072969276328597819381923182a091839381a251213032859183938182a0918491839381a25184a0))).map Grid.toRows)
private def box17503_14_gram1957_run24 : Option (Grid 11) := box17503_14_gram1957_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1957_run24_eq : (box17503_14_gram1957_run16.bind (run row17503Orientation.signs 8 0x409890768094607297629062923197213240213042982197729692763285607292714251972182a072969276a25192319721213072969276328597819381923182a091839381a251213032859183938182a0918491839381a25184a0)) = box17503_14_gram1957_run24 := by decide +kernel

private def box17503_14_gram1957_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1957_run24.bind (run row17503Orientation.signs 8 0x409890768094607297629062923197213240213042982197729692763285607292714251972182a072969276a25192319721213072969276328597819381923182a091839381a25121303285))).map Grid.toRows)
private def box17503_14_gram1957_run32 : Option (Grid 11) := box17503_14_gram1957_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1957_run32_eq : (box17503_14_gram1957_run24.bind (run row17503Orientation.signs 8 0x409890768094607297629062923197213240213042982197729692763285607292714251972182a072969276a25192319721213072969276328597819381923182a091839381a25121303285)) = box17503_14_gram1957_run32 := by decide +kernel

private def box17503_14_gram1957_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1957_run32.bind (run row17503Orientation.signs 8 0x409890768094607297629062923197213240213042982197729692763285607292714251972182a072969276a2519231972121307296927632859781))).map Grid.toRows)
private def box17503_14_gram1957_run40 : Option (Grid 11) := box17503_14_gram1957_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1957_run40_eq : (box17503_14_gram1957_run32.bind (run row17503Orientation.signs 8 0x409890768094607297629062923197213240213042982197729692763285607292714251972182a072969276a2519231972121307296927632859781)) = box17503_14_gram1957_run40 := by decide +kernel

private def box17503_14_gram1957_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1957_run40.bind (run row17503Orientation.signs 8 0x409890768094607297629062923197213240213042982197729692763285607292714251972182a072969276))).map Grid.toRows)
private def box17503_14_gram1957_run48 : Option (Grid 11) := box17503_14_gram1957_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1957_run48_eq : (box17503_14_gram1957_run40.bind (run row17503Orientation.signs 8 0x409890768094607297629062923197213240213042982197729692763285607292714251972182a072969276)) = box17503_14_gram1957_run48 := by decide +kernel

private def box17503_14_gram1957_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1957_run48.bind (run row17503Orientation.signs 8 0x40989076809460729762906292319721324021304298219772969276))).map Grid.toRows)
private def box17503_14_gram1957_run56 : Option (Grid 11) := box17503_14_gram1957_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1957_run56_eq : (box17503_14_gram1957_run48.bind (run row17503Orientation.signs 8 0x40989076809460729762906292319721324021304298219772969276)) = box17503_14_gram1957_run56 := by decide +kernel

private def box17503_14_gram1957_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1957_run56.bind (run row17503Orientation.signs 6 0x409890768094607297629062))).map Grid.toRows)
private def box17503_14_gram1957_run64 : Option (Grid 11) := box17503_14_gram1957_run64Rows.map Grid.ofRows
private theorem box17503_14_gram1957_run64_eq : (box17503_14_gram1957_run56.bind (run row17503Orientation.signs 6 0x409890768094607297629062)) = box17503_14_gram1957_run64 := by decide +kernel

private theorem box17503_14_gram1957_run : box17503_14_gram1956_left.bind (run row17503Orientation.signs 70 0x409890768094607297629062923197213240213042982197729692763285607292714251972182a072969276a25192319721213072969276328597819381923182a091839381a251213032859183938182a0918491839381a25184a02130918454a140a184a03270723053a851a843a75187a087728574a140a17481a371703175a871a8a087a285708387a1) = box17503_14_gram1957_run64 :=
  run_from_eq row17503Orientation.signs 8 62 0x409890768094607297629062923197213240213042982197729692763285607292714251972182a072969276a25192319721213072969276328597819381923182a091839381a251213032859183938182a0918491839381a25184a02130918454a140a184a03270723053a851a843a75187a087728574a140a17481a371703175a871a8a087a285708387a1 box17503_14_gram1957_run0_eq (run_from_eq row17503Orientation.signs 8 54 0x409890768094607297629062923197213240213042982197729692763285607292714251972182a072969276a25192319721213072969276328597819381923182a091839381a251213032859183938182a0918491839381a25184a02130918454a140a184a03270723053a851a843a75187a087728574a140a17481 box17503_14_gram1957_run8_eq (run_from_eq row17503Orientation.signs 8 46 0x409890768094607297629062923197213240213042982197729692763285607292714251972182a072969276a25192319721213072969276328597819381923182a091839381a251213032859183938182a0918491839381a25184a02130918454a140a184a03270723053a8 box17503_14_gram1957_run16_eq (run_from_eq row17503Orientation.signs 8 38 0x409890768094607297629062923197213240213042982197729692763285607292714251972182a072969276a25192319721213072969276328597819381923182a091839381a251213032859183938182a0918491839381a25184a0 box17503_14_gram1957_run24_eq (run_from_eq row17503Orientation.signs 8 30 0x409890768094607297629062923197213240213042982197729692763285607292714251972182a072969276a25192319721213072969276328597819381923182a091839381a25121303285 box17503_14_gram1957_run32_eq (run_from_eq row17503Orientation.signs 8 22 0x409890768094607297629062923197213240213042982197729692763285607292714251972182a072969276a2519231972121307296927632859781 box17503_14_gram1957_run40_eq (run_from_eq row17503Orientation.signs 8 14 0x409890768094607297629062923197213240213042982197729692763285607292714251972182a072969276 box17503_14_gram1957_run48_eq (run_from_eq row17503Orientation.signs 8 6 0x40989076809460729762906292319721324021304298219772969276 box17503_14_gram1957_run56_eq (box17503_14_gram1957_run64_eq))))))))

def box17503_14_gram1957 : Tree 11 := .close 70 0x409890768094607297629062923197213240213042982197729692763285607292714251972182a072969276a25192319721213072969276328597819381923182a091839381a251213032859183938182a0918491839381a25184a02130918454a140a184a03270723053a851a843a75187a087728574a140a17481a371703175a871a8a087a285708387a1
private theorem box17503_14_gram1957_checked : box17503_14_gram1957.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1956_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1957_run (by decide +kernel)

private def box17503_14_gram1958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1956_right.bind (run row17503Orientation.signs 8 0x312021a9a287729692769184a97484a174a1a98197817481923121a08270327072302130321071a8a187a08791837083817387a1938121a0a285918487a384a1a081))).map Grid.toRows)
private def box17503_14_gram1958_run0 : Option (Grid 11) := box17503_14_gram1958_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1958_run0_eq : (box17503_14_gram1956_right.bind (run row17503Orientation.signs 8 0x312021a9a287729692769184a97484a174a1a98197817481923121a08270327072302130321071a8a187a08791837083817387a1938121a0a285918487a384a1a081)) = box17503_14_gram1958_run0 := by decide +kernel

private def box17503_14_gram1958_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1958_run0.bind (run row17503Orientation.signs 8 0x312021a9a287729692769184a97484a174a1a98197817481923121a08270327072302130321071a8a187a087918370838173))).map Grid.toRows)
private def box17503_14_gram1958_run8 : Option (Grid 11) := box17503_14_gram1958_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1958_run8_eq : (box17503_14_gram1958_run0.bind (run row17503Orientation.signs 8 0x312021a9a287729692769184a97484a174a1a98197817481923121a08270327072302130321071a8a187a087918370838173)) = box17503_14_gram1958_run8 := by decide +kernel

private def box17503_14_gram1958_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1958_run8.bind (run row17503Orientation.signs 8 0x312021a9a287729692769184a97484a174a1a98197817481923121a0827032707230))).map Grid.toRows)
private def box17503_14_gram1958_run16 : Option (Grid 11) := box17503_14_gram1958_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1958_run16_eq : (box17503_14_gram1958_run8.bind (run row17503Orientation.signs 8 0x312021a9a287729692769184a97484a174a1a98197817481923121a0827032707230)) = box17503_14_gram1958_run16 := by decide +kernel

private def box17503_14_gram1958_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1958_run16.bind (run row17503Orientation.signs 8 0x312021a9a287729692769184a97484a174a1))).map Grid.toRows)
private def box17503_14_gram1958_run24 : Option (Grid 11) := box17503_14_gram1958_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1958_run24_eq : (box17503_14_gram1958_run16.bind (run row17503Orientation.signs 8 0x312021a9a287729692769184a97484a174a1)) = box17503_14_gram1958_run24 := by decide +kernel

private def box17503_14_gram1958_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1958_run24.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_14_gram1958_run32 : Option (Grid 11) := box17503_14_gram1958_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1958_run32_eq : (box17503_14_gram1958_run24.bind (run row17503Orientation.signs 1 0x3120)) = box17503_14_gram1958_run32 := by decide +kernel

private theorem box17503_14_gram1958_run : box17503_14_gram1956_right.bind (run row17503Orientation.signs 33 0x312021a9a287729692769184a97484a174a1a98197817481923121a08270327072302130321071a8a187a08791837083817387a1938121a0a285918487a384a1a081) = box17503_14_gram1958_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x312021a9a287729692769184a97484a174a1a98197817481923121a08270327072302130321071a8a187a08791837083817387a1938121a0a285918487a384a1a081 box17503_14_gram1958_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x312021a9a287729692769184a97484a174a1a98197817481923121a08270327072302130321071a8a187a087918370838173 box17503_14_gram1958_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x312021a9a287729692769184a97484a174a1a98197817481923121a0827032707230 box17503_14_gram1958_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x312021a9a287729692769184a97484a174a1 box17503_14_gram1958_run24_eq (box17503_14_gram1958_run32_eq))))

def box17503_14_gram1958 : Tree 11 := .close 33 0x312021a9a287729692769184a97484a174a1a98197817481923121a08270327072302130321071a8a187a08791837083817387a1938121a0a285918487a384a1a081
private theorem box17503_14_gram1958_checked : box17503_14_gram1958.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1956_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1958_run (by decide +kernel)

def box17503_14_gram1956 : Tree 11 := .split 4 0x918387a3a381a081 8 10 (-15741129565987) box17503_14_gram1957 box17503_14_gram1958
private theorem box17503_14_gram1956_checked : box17503_14_gram1956.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1955_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1956_run box17503_14_gram1956_left_eq box17503_14_gram1956_right_eq box17503_14_gram1957_checked box17503_14_gram1958_checked

private def box17503_14_gram1959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1955_right.bind (run row17503Orientation.signs 7 0x918393819183938151a4918484a1))).map Grid.toRows)
private def box17503_14_gram1959_run0 : Option (Grid 11) := box17503_14_gram1959_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1959_run0_eq : (box17503_14_gram1955_right.bind (run row17503Orientation.signs 7 0x918393819183938151a4918484a1)) = box17503_14_gram1959_run0 := by decide +kernel

private theorem box17503_14_gram1959_run : box17503_14_gram1955_right.bind (run row17503Orientation.signs 7 0x918393819183938151a4918484a1) = box17503_14_gram1959_run0 :=
  box17503_14_gram1959_run0_eq

private def box17503_14_gram1959_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1959_run0 0 0 8 10 (-15741129565987) false).map Grid.toRows)
private def box17503_14_gram1959_left : Option (Grid 11) := box17503_14_gram1959_leftRows.map Grid.ofRows
private theorem box17503_14_gram1959_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1959_run0 0 0 8 10 (-15741129565987) false = box17503_14_gram1959_left := by decide +kernel

private def box17503_14_gram1959_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1959_run0 0 0 8 10 (-15741129565987) true).map Grid.toRows)
private def box17503_14_gram1959_right : Option (Grid 11) := box17503_14_gram1959_rightRows.map Grid.ofRows
private theorem box17503_14_gram1959_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1959_run0 0 0 8 10 (-15741129565987) true = box17503_14_gram1959_right := by decide +kernel

private def box17503_14_gram1960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1959_left.bind (run row17503Orientation.signs 8 0x725175a8a08787a1745187a575a154a151a8a285))).map Grid.toRows)
private def box17503_14_gram1960_run0 : Option (Grid 11) := box17503_14_gram1960_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1960_run0_eq : (box17503_14_gram1959_left.bind (run row17503Orientation.signs 8 0x725175a8a08787a1745187a575a154a151a8a285)) = box17503_14_gram1960_run0 := by decide +kernel

private def box17503_14_gram1960_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1960_run0.bind (run row17503Orientation.signs 2 0x725175a8))).map Grid.toRows)
private def box17503_14_gram1960_run8 : Option (Grid 11) := box17503_14_gram1960_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1960_run8_eq : (box17503_14_gram1960_run0.bind (run row17503Orientation.signs 2 0x725175a8)) = box17503_14_gram1960_run8 := by decide +kernel

private theorem box17503_14_gram1960_run : box17503_14_gram1959_left.bind (run row17503Orientation.signs 10 0x725175a8a08787a1745187a575a154a151a8a285) = box17503_14_gram1960_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x725175a8a08787a1745187a575a154a151a8a285 box17503_14_gram1960_run0_eq (box17503_14_gram1960_run8_eq)

private def box17503_14_gram1960_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1960_run8 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram1960_left : Option (Grid 11) := box17503_14_gram1960_leftRows.map Grid.ofRows
private theorem box17503_14_gram1960_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1960_run8 0 0 1 8 (164730420639040) false = box17503_14_gram1960_left := by decide +kernel

private def box17503_14_gram1960_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1960_run8 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram1960_right : Option (Grid 11) := box17503_14_gram1960_rightRows.map Grid.ofRows
private theorem box17503_14_gram1960_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1960_run8 0 0 1 8 (164730420639040) true = box17503_14_gram1960_right := by decide +kernel

private def box17503_14_gram1961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1960_left.bind (run row17503Orientation.signs 8 0x1073706363927192609297629052938192319721958032402130321095a821977296429692769184908440a19781938143814251923184a054a021a03270723071a851a870a850a8a08791849183708387a184a140a19381a0818031))).map Grid.toRows)
private def box17503_14_gram1961_run0 : Option (Grid 11) := box17503_14_gram1961_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1961_run0_eq : (box17503_14_gram1960_left.bind (run row17503Orientation.signs 8 0x1073706363927192609297629052938192319721958032402130321095a821977296429692769184908440a19781938143814251923184a054a021a03270723071a851a870a850a8a08791849183708387a184a140a19381a0818031)) = box17503_14_gram1961_run0 := by decide +kernel

private def box17503_14_gram1961_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1961_run0.bind (run row17503Orientation.signs 8 0x1073706363927192609297629052938192319721958032402130321095a821977296429692769184908440a19781938143814251923184a054a021a03270723071a851a870a850a8a0879184))).map Grid.toRows)
private def box17503_14_gram1961_run8 : Option (Grid 11) := box17503_14_gram1961_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1961_run8_eq : (box17503_14_gram1961_run0.bind (run row17503Orientation.signs 8 0x1073706363927192609297629052938192319721958032402130321095a821977296429692769184908440a19781938143814251923184a054a021a03270723071a851a870a850a8a0879184)) = box17503_14_gram1961_run8 := by decide +kernel

private def box17503_14_gram1961_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1961_run8.bind (run row17503Orientation.signs 8 0x1073706363927192609297629052938192319721958032402130321095a821977296429692769184908440a19781938143814251923184a054a021a0))).map Grid.toRows)
private def box17503_14_gram1961_run16 : Option (Grid 11) := box17503_14_gram1961_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1961_run16_eq : (box17503_14_gram1961_run8.bind (run row17503Orientation.signs 8 0x1073706363927192609297629052938192319721958032402130321095a821977296429692769184908440a19781938143814251923184a054a021a0)) = box17503_14_gram1961_run16 := by decide +kernel

private def box17503_14_gram1961_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1961_run16.bind (run row17503Orientation.signs 8 0x1073706363927192609297629052938192319721958032402130321095a821977296429692769184908440a1))).map Grid.toRows)
private def box17503_14_gram1961_run24 : Option (Grid 11) := box17503_14_gram1961_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1961_run24_eq : (box17503_14_gram1961_run16.bind (run row17503Orientation.signs 8 0x1073706363927192609297629052938192319721958032402130321095a821977296429692769184908440a1)) = box17503_14_gram1961_run24 := by decide +kernel

private def box17503_14_gram1961_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1961_run24.bind (run row17503Orientation.signs 8 0x10737063639271926092976290529381923197219580324021303210))).map Grid.toRows)
private def box17503_14_gram1961_run32 : Option (Grid 11) := box17503_14_gram1961_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1961_run32_eq : (box17503_14_gram1961_run24.bind (run row17503Orientation.signs 8 0x10737063639271926092976290529381923197219580324021303210)) = box17503_14_gram1961_run32 := by decide +kernel

private def box17503_14_gram1961_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1961_run32.bind (run row17503Orientation.signs 6 0x107370636392719260929762))).map Grid.toRows)
private def box17503_14_gram1961_run40 : Option (Grid 11) := box17503_14_gram1961_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1961_run40_eq : (box17503_14_gram1961_run32.bind (run row17503Orientation.signs 6 0x107370636392719260929762)) = box17503_14_gram1961_run40 := by decide +kernel

private theorem box17503_14_gram1961_run : box17503_14_gram1960_left.bind (run row17503Orientation.signs 46 0x1073706363927192609297629052938192319721958032402130321095a821977296429692769184908440a19781938143814251923184a054a021a03270723071a851a870a850a8a08791849183708387a184a140a19381a0818031) = box17503_14_gram1961_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x1073706363927192609297629052938192319721958032402130321095a821977296429692769184908440a19781938143814251923184a054a021a03270723071a851a870a850a8a08791849183708387a184a140a19381a0818031 box17503_14_gram1961_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x1073706363927192609297629052938192319721958032402130321095a821977296429692769184908440a19781938143814251923184a054a021a03270723071a851a870a850a8a0879184 box17503_14_gram1961_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x1073706363927192609297629052938192319721958032402130321095a821977296429692769184908440a19781938143814251923184a054a021a0 box17503_14_gram1961_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x1073706363927192609297629052938192319721958032402130321095a821977296429692769184908440a1 box17503_14_gram1961_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x10737063639271926092976290529381923197219580324021303210 box17503_14_gram1961_run32_eq (box17503_14_gram1961_run40_eq)))))

def box17503_14_gram1961 : Tree 11 := .close 46 0x1073706363927192609297629052938192319721958032402130321095a821977296429692769184908440a19781938143814251923184a054a021a03270723071a851a870a850a8a08791849183708387a184a140a19381a0818031
private theorem box17503_14_gram1961_checked : box17503_14_gram1961.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1960_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1961_run (by decide +kernel)

private def box17503_14_gram1962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1960_right.bind (run row17503Orientation.signs 8 0x325491834251213093a832544251a941918393a8a941918354a193814381723053a871a851a870a850a89184918384a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram1962_run0 : Option (Grid 11) := box17503_14_gram1962_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1962_run0_eq : (box17503_14_gram1960_right.bind (run row17503Orientation.signs 8 0x325491834251213093a832544251a941918393a8a941918354a193814381723053a871a851a870a850a89184918384a1a381a0818031)) = box17503_14_gram1962_run0 := by decide +kernel

private def box17503_14_gram1962_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1962_run0.bind (run row17503Orientation.signs 8 0x325491834251213093a832544251a941918393a8a941918354a193814381723053a871a851a8))).map Grid.toRows)
private def box17503_14_gram1962_run8 : Option (Grid 11) := box17503_14_gram1962_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1962_run8_eq : (box17503_14_gram1962_run0.bind (run row17503Orientation.signs 8 0x325491834251213093a832544251a941918393a8a941918354a193814381723053a871a851a8)) = box17503_14_gram1962_run8 := by decide +kernel

private def box17503_14_gram1962_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1962_run8.bind (run row17503Orientation.signs 8 0x325491834251213093a832544251a941918393a8a941))).map Grid.toRows)
private def box17503_14_gram1962_run16 : Option (Grid 11) := box17503_14_gram1962_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1962_run16_eq : (box17503_14_gram1962_run8.bind (run row17503Orientation.signs 8 0x325491834251213093a832544251a941918393a8a941)) = box17503_14_gram1962_run16 := by decide +kernel

private def box17503_14_gram1962_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1962_run16.bind (run row17503Orientation.signs 3 0x325491834251))).map Grid.toRows)
private def box17503_14_gram1962_run24 : Option (Grid 11) := box17503_14_gram1962_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1962_run24_eq : (box17503_14_gram1962_run16.bind (run row17503Orientation.signs 3 0x325491834251)) = box17503_14_gram1962_run24 := by decide +kernel

private theorem box17503_14_gram1962_run : box17503_14_gram1960_right.bind (run row17503Orientation.signs 27 0x325491834251213093a832544251a941918393a8a941918354a193814381723053a871a851a870a850a89184918384a1a381a0818031) = box17503_14_gram1962_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x325491834251213093a832544251a941918393a8a941918354a193814381723053a871a851a870a850a89184918384a1a381a0818031 box17503_14_gram1962_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x325491834251213093a832544251a941918393a8a941918354a193814381723053a871a851a8 box17503_14_gram1962_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x325491834251213093a832544251a941918393a8a941 box17503_14_gram1962_run16_eq (box17503_14_gram1962_run24_eq)))

private def box17503_14_gram1962_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1962_run24 0 0 1 10 (120531725100087) false).map Grid.toRows)
private def box17503_14_gram1962_left : Option (Grid 11) := box17503_14_gram1962_leftRows.map Grid.ofRows
private theorem box17503_14_gram1962_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1962_run24 0 0 1 10 (120531725100087) false = box17503_14_gram1962_left := by decide +kernel

private def box17503_14_gram1962_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1962_run24 0 0 1 10 (120531725100087) true).map Grid.toRows)
private def box17503_14_gram1962_right : Option (Grid 11) := box17503_14_gram1962_rightRows.map Grid.ofRows
private theorem box17503_14_gram1962_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1962_run24 0 0 1 10 (120531725100087) true = box17503_14_gram1962_right := by decide +kernel

private def box17503_14_gram1963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1962_left.bind (run row17503Orientation.signs 8 0x4098907660736392976292313240213093a84298729692763285918440a1a9819781923184a082a021a07230213071a870a8a0879184325487a184a154a140a1a381a081a251a941))).map Grid.toRows)
private def box17503_14_gram1963_run0 : Option (Grid 11) := box17503_14_gram1963_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1963_run0_eq : (box17503_14_gram1962_left.bind (run row17503Orientation.signs 8 0x4098907660736392976292313240213093a84298729692763285918440a1a9819781923184a082a021a07230213071a870a8a0879184325487a184a154a140a1a381a081a251a941)) = box17503_14_gram1963_run0 := by decide +kernel

private def box17503_14_gram1963_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1963_run0.bind (run row17503Orientation.signs 8 0x4098907660736392976292313240213093a84298729692763285918440a1a9819781923184a082a021a07230213071a870a8a08791843254))).map Grid.toRows)
private def box17503_14_gram1963_run8 : Option (Grid 11) := box17503_14_gram1963_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1963_run8_eq : (box17503_14_gram1963_run0.bind (run row17503Orientation.signs 8 0x4098907660736392976292313240213093a84298729692763285918440a1a9819781923184a082a021a07230213071a870a8a08791843254)) = box17503_14_gram1963_run8 := by decide +kernel

private def box17503_14_gram1963_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1963_run8.bind (run row17503Orientation.signs 8 0x4098907660736392976292313240213093a84298729692763285918440a1a9819781923184a082a0))).map Grid.toRows)
private def box17503_14_gram1963_run16 : Option (Grid 11) := box17503_14_gram1963_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1963_run16_eq : (box17503_14_gram1963_run8.bind (run row17503Orientation.signs 8 0x4098907660736392976292313240213093a84298729692763285918440a1a9819781923184a082a0)) = box17503_14_gram1963_run16 := by decide +kernel

private def box17503_14_gram1963_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1963_run16.bind (run row17503Orientation.signs 8 0x4098907660736392976292313240213093a8429872969276))).map Grid.toRows)
private def box17503_14_gram1963_run24 : Option (Grid 11) := box17503_14_gram1963_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1963_run24_eq : (box17503_14_gram1963_run16.bind (run row17503Orientation.signs 8 0x4098907660736392976292313240213093a8429872969276)) = box17503_14_gram1963_run24 := by decide +kernel

private def box17503_14_gram1963_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1963_run24.bind (run row17503Orientation.signs 4 0x4098907660736392))).map Grid.toRows)
private def box17503_14_gram1963_run32 : Option (Grid 11) := box17503_14_gram1963_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1963_run32_eq : (box17503_14_gram1963_run24.bind (run row17503Orientation.signs 4 0x4098907660736392)) = box17503_14_gram1963_run32 := by decide +kernel

private theorem box17503_14_gram1963_run : box17503_14_gram1962_left.bind (run row17503Orientation.signs 36 0x4098907660736392976292313240213093a84298729692763285918440a1a9819781923184a082a021a07230213071a870a8a0879184325487a184a154a140a1a381a081a251a941) = box17503_14_gram1963_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x4098907660736392976292313240213093a84298729692763285918440a1a9819781923184a082a021a07230213071a870a8a0879184325487a184a154a140a1a381a081a251a941 box17503_14_gram1963_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x4098907660736392976292313240213093a84298729692763285918440a1a9819781923184a082a021a07230213071a870a8a08791843254 box17503_14_gram1963_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x4098907660736392976292313240213093a84298729692763285918440a1a9819781923184a082a0 box17503_14_gram1963_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x4098907660736392976292313240213093a8429872969276 box17503_14_gram1963_run24_eq (box17503_14_gram1963_run32_eq))))

def box17503_14_gram1963 : Tree 11 := .close 36 0x4098907660736392976292313240213093a84298729692763285918440a1a9819781923184a082a021a07230213071a870a8a0879184325487a184a154a140a1a381a081a251a941
private theorem box17503_14_gram1963_checked : box17503_14_gram1963.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1962_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1963_run (by decide +kernel)

private def box17503_14_gram1964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1962_right.bind (run row17503Orientation.signs 8 0x40988094906240a19251a0419580954090a84098907697a491a46072a9807296907660729231213097a872963254a9814251a9419231213097a832549183a98197814251a941213093a83254918354a143814251a941213093a853a851a89184325484a174a154a140a1a981a3814251a9412130))).map Grid.toRows)
private def box17503_14_gram1964_run0 : Option (Grid 11) := box17503_14_gram1964_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1964_run0_eq : (box17503_14_gram1962_right.bind (run row17503Orientation.signs 8 0x40988094906240a19251a0419580954090a84098907697a491a46072a9807296907660729231213097a872963254a9814251a9419231213097a832549183a98197814251a941213093a83254918354a143814251a941213093a853a851a89184325484a174a154a140a1a981a3814251a9412130)) = box17503_14_gram1964_run0 := by decide +kernel

private def box17503_14_gram1964_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1964_run0.bind (run row17503Orientation.signs 8 0x40988094906240a19251a0419580954090a84098907697a491a46072a9807296907660729231213097a872963254a9814251a9419231213097a832549183a98197814251a941213093a83254918354a143814251a941213093a853a851a89184325484a1))).map Grid.toRows)
private def box17503_14_gram1964_run8 : Option (Grid 11) := box17503_14_gram1964_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1964_run8_eq : (box17503_14_gram1964_run0.bind (run row17503Orientation.signs 8 0x40988094906240a19251a0419580954090a84098907697a491a46072a9807296907660729231213097a872963254a9814251a9419231213097a832549183a98197814251a941213093a83254918354a143814251a941213093a853a851a89184325484a1)) = box17503_14_gram1964_run8 := by decide +kernel

private def box17503_14_gram1964_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1964_run8.bind (run row17503Orientation.signs 8 0x40988094906240a19251a0419580954090a84098907697a491a46072a9807296907660729231213097a872963254a9814251a9419231213097a832549183a98197814251a941213093a83254918354a143814251))).map Grid.toRows)
private def box17503_14_gram1964_run16 : Option (Grid 11) := box17503_14_gram1964_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1964_run16_eq : (box17503_14_gram1964_run8.bind (run row17503Orientation.signs 8 0x40988094906240a19251a0419580954090a84098907697a491a46072a9807296907660729231213097a872963254a9814251a9419231213097a832549183a98197814251a941213093a83254918354a143814251)) = box17503_14_gram1964_run16 := by decide +kernel

private def box17503_14_gram1964_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1964_run16.bind (run row17503Orientation.signs 8 0x40988094906240a19251a0419580954090a84098907697a491a46072a9807296907660729231213097a872963254a9814251a9419231213097a832549183a98197814251))).map Grid.toRows)
private def box17503_14_gram1964_run24 : Option (Grid 11) := box17503_14_gram1964_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1964_run24_eq : (box17503_14_gram1964_run16.bind (run row17503Orientation.signs 8 0x40988094906240a19251a0419580954090a84098907697a491a46072a9807296907660729231213097a872963254a9814251a9419231213097a832549183a98197814251)) = box17503_14_gram1964_run24 := by decide +kernel

private def box17503_14_gram1964_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1964_run24.bind (run row17503Orientation.signs 8 0x40988094906240a19251a0419580954090a84098907697a491a46072a9807296907660729231213097a872963254a9814251a941))).map Grid.toRows)
private def box17503_14_gram1964_run32 : Option (Grid 11) := box17503_14_gram1964_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1964_run32_eq : (box17503_14_gram1964_run24.bind (run row17503Orientation.signs 8 0x40988094906240a19251a0419580954090a84098907697a491a46072a9807296907660729231213097a872963254a9814251a941)) = box17503_14_gram1964_run32 := by decide +kernel

private def box17503_14_gram1964_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1964_run32.bind (run row17503Orientation.signs 8 0x40988094906240a19251a0419580954090a84098907697a491a46072a980729690766072))).map Grid.toRows)
private def box17503_14_gram1964_run40 : Option (Grid 11) := box17503_14_gram1964_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1964_run40_eq : (box17503_14_gram1964_run32.bind (run row17503Orientation.signs 8 0x40988094906240a19251a0419580954090a84098907697a491a46072a980729690766072)) = box17503_14_gram1964_run40 := by decide +kernel

private def box17503_14_gram1964_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1964_run40.bind (run row17503Orientation.signs 8 0x40988094906240a19251a0419580954090a84098))).map Grid.toRows)
private def box17503_14_gram1964_run48 : Option (Grid 11) := box17503_14_gram1964_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1964_run48_eq : (box17503_14_gram1964_run40.bind (run row17503Orientation.signs 8 0x40988094906240a19251a0419580954090a84098)) = box17503_14_gram1964_run48 := by decide +kernel

private def box17503_14_gram1964_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1964_run48.bind (run row17503Orientation.signs 2 0x40988094))).map Grid.toRows)
private def box17503_14_gram1964_run56 : Option (Grid 11) := box17503_14_gram1964_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1964_run56_eq : (box17503_14_gram1964_run48.bind (run row17503Orientation.signs 2 0x40988094)) = box17503_14_gram1964_run56 := by decide +kernel

private theorem box17503_14_gram1964_run : box17503_14_gram1962_right.bind (run row17503Orientation.signs 58 0x40988094906240a19251a0419580954090a84098907697a491a46072a9807296907660729231213097a872963254a9814251a9419231213097a832549183a98197814251a941213093a83254918354a143814251a941213093a853a851a89184325484a174a154a140a1a981a3814251a9412130) = box17503_14_gram1964_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x40988094906240a19251a0419580954090a84098907697a491a46072a9807296907660729231213097a872963254a9814251a9419231213097a832549183a98197814251a941213093a83254918354a143814251a941213093a853a851a89184325484a174a154a140a1a981a3814251a9412130 box17503_14_gram1964_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x40988094906240a19251a0419580954090a84098907697a491a46072a9807296907660729231213097a872963254a9814251a9419231213097a832549183a98197814251a941213093a83254918354a143814251a941213093a853a851a89184325484a1 box17503_14_gram1964_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x40988094906240a19251a0419580954090a84098907697a491a46072a9807296907660729231213097a872963254a9814251a9419231213097a832549183a98197814251a941213093a83254918354a143814251 box17503_14_gram1964_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x40988094906240a19251a0419580954090a84098907697a491a46072a9807296907660729231213097a872963254a9814251a9419231213097a832549183a98197814251 box17503_14_gram1964_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x40988094906240a19251a0419580954090a84098907697a491a46072a9807296907660729231213097a872963254a9814251a941 box17503_14_gram1964_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x40988094906240a19251a0419580954090a84098907697a491a46072a980729690766072 box17503_14_gram1964_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x40988094906240a19251a0419580954090a84098 box17503_14_gram1964_run48_eq (box17503_14_gram1964_run56_eq)))))))

def box17503_14_gram1964 : Tree 11 := .close 58 0x40988094906240a19251a0419580954090a84098907697a491a46072a9807296907660729231213097a872963254a9814251a9419231213097a832549183a98197814251a941213093a83254918354a143814251a941213093a853a851a89184325484a174a154a140a1a981a3814251a9412130
private theorem box17503_14_gram1964_checked : box17503_14_gram1964.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1962_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1964_run (by decide +kernel)

def box17503_14_gram1962 : Tree 11 := .split 27 0x325491834251213093a832544251a941918393a8a941918354a193814381723053a871a851a870a850a89184918384a1a381a0818031 1 10 (120531725100087) box17503_14_gram1963 box17503_14_gram1964
private theorem box17503_14_gram1962_checked : box17503_14_gram1962.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1960_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1962_run box17503_14_gram1962_left_eq box17503_14_gram1962_right_eq box17503_14_gram1963_checked box17503_14_gram1964_checked

def box17503_14_gram1960 : Tree 11 := .split 10 0x725175a8a08787a1745187a575a154a151a8a285 1 8 (164730420639040) box17503_14_gram1961 box17503_14_gram1962
private theorem box17503_14_gram1960_checked : box17503_14_gram1960.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1959_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1960_run box17503_14_gram1960_left_eq box17503_14_gram1960_right_eq box17503_14_gram1961_checked box17503_14_gram1962_checked

private def box17503_14_gram1965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1959_right.bind (run row17503Orientation.signs 8 0x6450657154a861949184725184a06450723040a16571703175a853a871a8a08787a170a887a575a154a851a850a884a1a381a081))).map Grid.toRows)
private def box17503_14_gram1965_run0 : Option (Grid 11) := box17503_14_gram1965_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1965_run0_eq : (box17503_14_gram1959_right.bind (run row17503Orientation.signs 8 0x6450657154a861949184725184a06450723040a16571703175a853a871a8a08787a170a887a575a154a851a850a884a1a381a081)) = box17503_14_gram1965_run0 := by decide +kernel

private def box17503_14_gram1965_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1965_run0.bind (run row17503Orientation.signs 8 0x6450657154a861949184725184a06450723040a16571703175a853a871a8a08787a170a8))).map Grid.toRows)
private def box17503_14_gram1965_run8 : Option (Grid 11) := box17503_14_gram1965_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1965_run8_eq : (box17503_14_gram1965_run0.bind (run row17503Orientation.signs 8 0x6450657154a861949184725184a06450723040a16571703175a853a871a8a08787a170a8)) = box17503_14_gram1965_run8 := by decide +kernel

private def box17503_14_gram1965_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1965_run8.bind (run row17503Orientation.signs 8 0x6450657154a861949184725184a06450723040a1))).map Grid.toRows)
private def box17503_14_gram1965_run16 : Option (Grid 11) := box17503_14_gram1965_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1965_run16_eq : (box17503_14_gram1965_run8.bind (run row17503Orientation.signs 8 0x6450657154a861949184725184a06450723040a1)) = box17503_14_gram1965_run16 := by decide +kernel

private def box17503_14_gram1965_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1965_run16.bind (run row17503Orientation.signs 2 0x64506571))).map Grid.toRows)
private def box17503_14_gram1965_run24 : Option (Grid 11) := box17503_14_gram1965_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1965_run24_eq : (box17503_14_gram1965_run16.bind (run row17503Orientation.signs 2 0x64506571)) = box17503_14_gram1965_run24 := by decide +kernel

private theorem box17503_14_gram1965_run : box17503_14_gram1959_right.bind (run row17503Orientation.signs 26 0x6450657154a861949184725184a06450723040a16571703175a853a871a8a08787a170a887a575a154a851a850a884a1a381a081) = box17503_14_gram1965_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x6450657154a861949184725184a06450723040a16571703175a853a871a8a08787a170a887a575a154a851a850a884a1a381a081 box17503_14_gram1965_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x6450657154a861949184725184a06450723040a16571703175a853a871a8a08787a170a8 box17503_14_gram1965_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x6450657154a861949184725184a06450723040a1 box17503_14_gram1965_run16_eq (box17503_14_gram1965_run24_eq)))

private def box17503_14_gram1965_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1965_run24 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram1965_left : Option (Grid 11) := box17503_14_gram1965_leftRows.map Grid.ofRows
private theorem box17503_14_gram1965_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1965_run24 0 0 1 8 (164730420639040) false = box17503_14_gram1965_left := by decide +kernel

private def box17503_14_gram1965_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1965_run24 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram1965_right : Option (Grid 11) := box17503_14_gram1965_rightRows.map Grid.ofRows
private theorem box17503_14_gram1965_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1965_run24 0 0 1 8 (164730420639040) true = box17503_14_gram1965_right := by decide +kernel

private def box17503_14_gram1966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1965_left.bind (run row17503Orientation.signs 8 0x8094906240a1923184a021a03270a2507230213070a860a850a8a087927632a58694918487a184a140a19781a3819381a0818031))).map Grid.toRows)
private def box17503_14_gram1966_run0 : Option (Grid 11) := box17503_14_gram1966_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1966_run0_eq : (box17503_14_gram1965_left.bind (run row17503Orientation.signs 8 0x8094906240a1923184a021a03270a2507230213070a860a850a8a087927632a58694918487a184a140a19781a3819381a0818031)) = box17503_14_gram1966_run0 := by decide +kernel

private def box17503_14_gram1966_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1966_run0.bind (run row17503Orientation.signs 8 0x8094906240a1923184a021a03270a2507230213070a860a850a8a087927632a586949184))).map Grid.toRows)
private def box17503_14_gram1966_run8 : Option (Grid 11) := box17503_14_gram1966_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1966_run8_eq : (box17503_14_gram1966_run0.bind (run row17503Orientation.signs 8 0x8094906240a1923184a021a03270a2507230213070a860a850a8a087927632a586949184)) = box17503_14_gram1966_run8 := by decide +kernel

private def box17503_14_gram1966_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1966_run8.bind (run row17503Orientation.signs 8 0x8094906240a1923184a021a03270a25072302130))).map Grid.toRows)
private def box17503_14_gram1966_run16 : Option (Grid 11) := box17503_14_gram1966_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1966_run16_eq : (box17503_14_gram1966_run8.bind (run row17503Orientation.signs 8 0x8094906240a1923184a021a03270a25072302130)) = box17503_14_gram1966_run16 := by decide +kernel

private def box17503_14_gram1966_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1966_run16.bind (run row17503Orientation.signs 2 0x80949062))).map Grid.toRows)
private def box17503_14_gram1966_run24 : Option (Grid 11) := box17503_14_gram1966_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1966_run24_eq : (box17503_14_gram1966_run16.bind (run row17503Orientation.signs 2 0x80949062)) = box17503_14_gram1966_run24 := by decide +kernel

private theorem box17503_14_gram1966_run : box17503_14_gram1965_left.bind (run row17503Orientation.signs 26 0x8094906240a1923184a021a03270a2507230213070a860a850a8a087927632a58694918487a184a140a19781a3819381a0818031) = box17503_14_gram1966_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x8094906240a1923184a021a03270a2507230213070a860a850a8a087927632a58694918487a184a140a19781a3819381a0818031 box17503_14_gram1966_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x8094906240a1923184a021a03270a2507230213070a860a850a8a087927632a586949184 box17503_14_gram1966_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x8094906240a1923184a021a03270a25072302130 box17503_14_gram1966_run16_eq (box17503_14_gram1966_run24_eq)))

def box17503_14_gram1966 : Tree 11 := .close 26 0x8094906240a1923184a021a03270a2507230213070a860a850a8a087927632a58694918487a184a140a19781a3819381a0818031
private theorem box17503_14_gram1966_checked : box17503_14_gram1966.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1965_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1966_run (by decide +kernel)

private def box17503_14_gram1967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1965_right.bind (run row17503Orientation.signs 8 0x4310439840989076605440a19781657184a054a051a870a850a8a0876194918340a1a0818031))).map Grid.toRows)
private def box17503_14_gram1967_run0 : Option (Grid 11) := box17503_14_gram1967_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1967_run0_eq : (box17503_14_gram1965_right.bind (run row17503Orientation.signs 8 0x4310439840989076605440a19781657184a054a051a870a850a8a0876194918340a1a0818031)) = box17503_14_gram1967_run0 := by decide +kernel

private def box17503_14_gram1967_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1967_run0.bind (run row17503Orientation.signs 8 0x4310439840989076605440a19781657184a054a051a8))).map Grid.toRows)
private def box17503_14_gram1967_run8 : Option (Grid 11) := box17503_14_gram1967_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1967_run8_eq : (box17503_14_gram1967_run0.bind (run row17503Orientation.signs 8 0x4310439840989076605440a19781657184a054a051a8)) = box17503_14_gram1967_run8 := by decide +kernel

private def box17503_14_gram1967_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1967_run8.bind (run row17503Orientation.signs 3 0x431043984098))).map Grid.toRows)
private def box17503_14_gram1967_run16 : Option (Grid 11) := box17503_14_gram1967_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1967_run16_eq : (box17503_14_gram1967_run8.bind (run row17503Orientation.signs 3 0x431043984098)) = box17503_14_gram1967_run16 := by decide +kernel

private theorem box17503_14_gram1967_run : box17503_14_gram1965_right.bind (run row17503Orientation.signs 19 0x4310439840989076605440a19781657184a054a051a870a850a8a0876194918340a1a0818031) = box17503_14_gram1967_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x4310439840989076605440a19781657184a054a051a870a850a8a0876194918340a1a0818031 box17503_14_gram1967_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x4310439840989076605440a19781657184a054a051a8 box17503_14_gram1967_run8_eq (box17503_14_gram1967_run16_eq))

def box17503_14_gram1967 : Tree 11 := .close 19 0x4310439840989076605440a19781657184a054a051a870a850a8a0876194918340a1a0818031
private theorem box17503_14_gram1967_checked : box17503_14_gram1967.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1965_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1967_run (by decide +kernel)

def box17503_14_gram1965 : Tree 11 := .split 26 0x6450657154a861949184725184a06450723040a16571703175a853a871a8a08787a170a887a575a154a851a850a884a1a381a081 1 8 (164730420639040) box17503_14_gram1966 box17503_14_gram1967
private theorem box17503_14_gram1965_checked : box17503_14_gram1965.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1959_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1965_run box17503_14_gram1965_left_eq box17503_14_gram1965_right_eq box17503_14_gram1966_checked box17503_14_gram1967_checked

def box17503_14_gram1959 : Tree 11 := .split 7 0x918393819183938151a4918484a1 8 10 (-15741129565987) box17503_14_gram1960 box17503_14_gram1965
private theorem box17503_14_gram1959_checked : box17503_14_gram1959.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1955_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1959_run box17503_14_gram1959_left_eq box17503_14_gram1959_right_eq box17503_14_gram1960_checked box17503_14_gram1965_checked

def box17503_14_gram1955 : Tree 11 := .split 4 0x904140a1a0818031 1 10 (114367572421611) box17503_14_gram1956 box17503_14_gram1959
theorem box17503_14_gram1955_checked : box17503_14_gram1955.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1954_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1955_run box17503_14_gram1955_left_eq box17503_14_gram1955_right_eq box17503_14_gram1956_checked box17503_14_gram1959_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
