module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.Bounds

/-! # Gram checks for row 21995 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_12_gram303_run : box21995_12_gram279_right.bind (run row21995Orientation.signs 0 0x0) = box21995_12_gram279_right :=
  run_from_zero row21995Orientation.signs 0 box21995_12_gram279_right

private def box21995_12_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram279_right 0 0 0 5 (176368198323610) false).map Grid.toRows)
private def box21995_12_gram303_left : Option (Grid 12) := box21995_12_gram303_leftRows.map Grid.ofRows
private theorem box21995_12_gram303_left_eq : splitChild? row21995Orientation.signs box21995_12_gram279_right 0 0 0 5 (176368198323610) false = box21995_12_gram303_left := by decide +kernel

private def box21995_12_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram279_right 0 0 0 5 (176368198323610) true).map Grid.toRows)
private def box21995_12_gram303_right : Option (Grid 12) := box21995_12_gram303_rightRows.map Grid.ofRows
private theorem box21995_12_gram303_right_eq : splitChild? row21995Orientation.signs box21995_12_gram279_right 0 0 0 5 (176368198323610) true = box21995_12_gram303_right := by decide +kernel

private def box21995_12_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram303_left.bind (run row21995Orientation.signs 32 0xb690213071203210a197a09798b38253705360b271329781b251b321b69021307120321097b8738598b360b275327132b251b69021303210738560b2b6902130321091b021308053703290b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_12_gram304_run0 : Option (Grid 12) := box21995_12_gram304_run0Rows.map Grid.ofRows
private theorem box21995_12_gram304_run0_eq : (box21995_12_gram303_left.bind (run row21995Orientation.signs 32 0xb690213071203210a197a09798b38253705360b271329781b251b321b69021307120321097b8738598b360b275327132b251b69021303210738560b2b6902130321091b021308053703290b1b351b251b051325021505310)) = box21995_12_gram304_run0 := by decide +kernel

private def box21995_12_gram304_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram304_run0.bind (run row21995Orientation.signs 12 0xb690213071203210a197a09798b38253705360b271329781))).map Grid.toRows)
private def box21995_12_gram304_run32 : Option (Grid 12) := box21995_12_gram304_run32Rows.map Grid.ofRows
private theorem box21995_12_gram304_run32_eq : (box21995_12_gram304_run0.bind (run row21995Orientation.signs 12 0xb690213071203210a197a09798b38253705360b271329781)) = box21995_12_gram304_run32 := by decide +kernel

private theorem box21995_12_gram304_run : box21995_12_gram303_left.bind (run row21995Orientation.signs 44 0xb690213071203210a197a09798b38253705360b271329781b251b321b69021307120321097b8738598b360b275327132b251b69021303210738560b2b6902130321091b021308053703290b1b351b251b051325021505310) = box21995_12_gram304_run32 :=
  run_from_eq row21995Orientation.signs 32 12 0xb690213071203210a197a09798b38253705360b271329781b251b321b69021307120321097b8738598b360b275327132b251b69021303210738560b2b6902130321091b021308053703290b1b351b251b051325021505310 box21995_12_gram304_run0_eq (box21995_12_gram304_run32_eq)

private def box21995_12_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram304_run32 0 0 1 11 (131736628715466) false).map Grid.toRows)
private def box21995_12_gram304_left : Option (Grid 12) := box21995_12_gram304_leftRows.map Grid.ofRows
private theorem box21995_12_gram304_left_eq : splitChild? row21995Orientation.signs box21995_12_gram304_run32 0 0 1 11 (131736628715466) false = box21995_12_gram304_left := by decide +kernel

private def box21995_12_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram304_run32 0 0 1 11 (131736628715466) true).map Grid.toRows)
private def box21995_12_gram304_right : Option (Grid 12) := box21995_12_gram304_rightRows.map Grid.ofRows
private theorem box21995_12_gram304_right_eq : splitChild? row21995Orientation.signs box21995_12_gram304_run32 0 0 1 11 (131736628715466) true = box21995_12_gram304_right := by decide +kernel

private def box21995_12_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram304_left.bind (run row21995Orientation.signs 32 0x74baa097a064a6b0b690b460946097b8a097a06460b2b7327532a6b0b69097b8a0977385a06460b2b73275329781a6b0b690a09798b360b2a0919781b32191b0b6908130b720b310921098b3809390b1b351b251b051))).map Grid.toRows)
private def box21995_12_gram305_run0 : Option (Grid 12) := box21995_12_gram305_run0Rows.map Grid.ofRows
private theorem box21995_12_gram305_run0_eq : (box21995_12_gram304_left.bind (run row21995Orientation.signs 32 0x74baa097a064a6b0b690b460946097b8a097a06460b2b7327532a6b0b69097b8a0977385a06460b2b73275329781a6b0b690a09798b360b2a0919781b32191b0b6908130b720b310921098b3809390b1b351b251b051)) = box21995_12_gram305_run0 := by decide +kernel

private def box21995_12_gram305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram305_run0.bind (run row21995Orientation.signs 11 0x74baa097a064a6b0b690b460946097b8a097a06460b2))).map Grid.toRows)
private def box21995_12_gram305_run32 : Option (Grid 12) := box21995_12_gram305_run32Rows.map Grid.ofRows
private theorem box21995_12_gram305_run32_eq : (box21995_12_gram305_run0.bind (run row21995Orientation.signs 11 0x74baa097a064a6b0b690b460946097b8a097a06460b2)) = box21995_12_gram305_run32 := by decide +kernel

private theorem box21995_12_gram305_run : box21995_12_gram304_left.bind (run row21995Orientation.signs 43 0x74baa097a064a6b0b690b460946097b8a097a06460b2b7327532a6b0b69097b8a0977385a06460b2b73275329781a6b0b690a09798b360b2a0919781b32191b0b6908130b720b310921098b3809390b1b351b251b051) = box21995_12_gram305_run32 :=
  run_from_eq row21995Orientation.signs 32 11 0x74baa097a064a6b0b690b460946097b8a097a06460b2b7327532a6b0b69097b8a0977385a06460b2b73275329781a6b0b690a09798b360b2a0919781b32191b0b6908130b720b310921098b3809390b1b351b251b051 box21995_12_gram305_run0_eq (box21995_12_gram305_run32_eq)

private def box21995_12_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram305_run32 0 0 0 5 (170997806389438) false).map Grid.toRows)
private def box21995_12_gram305_left : Option (Grid 12) := box21995_12_gram305_leftRows.map Grid.ofRows
private theorem box21995_12_gram305_left_eq : splitChild? row21995Orientation.signs box21995_12_gram305_run32 0 0 0 5 (170997806389438) false = box21995_12_gram305_left := by decide +kernel

private def box21995_12_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram305_run32 0 0 0 5 (170997806389438) true).map Grid.toRows)
private def box21995_12_gram305_right : Option (Grid 12) := box21995_12_gram305_rightRows.map Grid.ofRows
private theorem box21995_12_gram305_right_eq : splitChild? row21995Orientation.signs box21995_12_gram305_run32 0 0 0 5 (170997806389438) true = box21995_12_gram305_right := by decide +kernel

private def box21995_12_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram305_left.bind (run row21995Orientation.signs 32 0xa7647462764242b17691b49197819471b251a6b091b061b0b690b460813021307120321074ba71ba97b8a197a097a164a06498b3809361b260b29742b732713292b142b190b1b351b251b051b321a6b0735021505310))).map Grid.toRows)
private def box21995_12_gram306_run0 : Option (Grid 12) := box21995_12_gram306_run0Rows.map Grid.ofRows
private theorem box21995_12_gram306_run0_eq : (box21995_12_gram305_left.bind (run row21995Orientation.signs 32 0xa7647462764242b17691b49197819471b251a6b091b061b0b690b460813021307120321074ba71ba97b8a197a097a164a06498b3809361b260b29742b732713292b142b190b1b351b251b051b321a6b0735021505310)) = box21995_12_gram306_run0 := by decide +kernel

private def box21995_12_gram306_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram306_run0.bind (run row21995Orientation.signs 11 0xa7647462764242b17691b49197819471b251a6b091b0))).map Grid.toRows)
private def box21995_12_gram306_run32 : Option (Grid 12) := box21995_12_gram306_run32Rows.map Grid.ofRows
private theorem box21995_12_gram306_run32_eq : (box21995_12_gram306_run0.bind (run row21995Orientation.signs 11 0xa7647462764242b17691b49197819471b251a6b091b0)) = box21995_12_gram306_run32 := by decide +kernel

private theorem box21995_12_gram306_run : box21995_12_gram305_left.bind (run row21995Orientation.signs 43 0xa7647462764242b17691b49197819471b251a6b091b061b0b690b460813021307120321074ba71ba97b8a197a097a164a06498b3809361b260b29742b732713292b142b190b1b351b251b051b321a6b0735021505310) = box21995_12_gram306_run32 :=
  run_from_eq row21995Orientation.signs 32 11 0xa7647462764242b17691b49197819471b251a6b091b061b0b690b460813021307120321074ba71ba97b8a197a097a164a06498b3809361b260b29742b732713292b142b190b1b351b251b051b321a6b0735021505310 box21995_12_gram306_run0_eq (box21995_12_gram306_run32_eq)

def box21995_12_gram306 : Tree 12 := .close 43 0xa7647462764242b17691b49197819471b251a6b091b061b0b690b460813021307120321074ba71ba97b8a197a097a164a06498b3809361b260b29742b732713292b142b190b1b351b251b051b321a6b0735021505310
private theorem box21995_12_gram306_checked : box21995_12_gram306.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram305_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram306_run (by decide +kernel)

private def box21995_12_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram305_right.bind (run row21995Orientation.signs 32 0x987197419460712074ba71ba97b8a197b7a4a194a16461b260b2b732b4917491409197819471b2519741b321732191b0b690b460946021307120321074ba738560b2b7327132b351b251b051732121505310))).map Grid.toRows)
private def box21995_12_gram307_run0 : Option (Grid 12) := box21995_12_gram307_run0Rows.map Grid.ofRows
private theorem box21995_12_gram307_run0_eq : (box21995_12_gram305_right.bind (run row21995Orientation.signs 32 0x987197419460712074ba71ba97b8a197b7a4a194a16461b260b2b732b4917491409197819471b2519741b321732191b0b690b460946021307120321074ba738560b2b7327132b351b251b051732121505310)) = box21995_12_gram307_run0 := by decide +kernel

private def box21995_12_gram307_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram307_run0.bind (run row21995Orientation.signs 9 0x987197419460712074ba71ba97b8a197b7a4))).map Grid.toRows)
private def box21995_12_gram307_run32 : Option (Grid 12) := box21995_12_gram307_run32Rows.map Grid.ofRows
private theorem box21995_12_gram307_run32_eq : (box21995_12_gram307_run0.bind (run row21995Orientation.signs 9 0x987197419460712074ba71ba97b8a197b7a4)) = box21995_12_gram307_run32 := by decide +kernel

private theorem box21995_12_gram307_run : box21995_12_gram305_right.bind (run row21995Orientation.signs 41 0x987197419460712074ba71ba97b8a197b7a4a194a16461b260b2b732b4917491409197819471b2519741b321732191b0b690b460946021307120321074ba738560b2b7327132b351b251b051732121505310) = box21995_12_gram307_run32 :=
  run_from_eq row21995Orientation.signs 32 9 0x987197419460712074ba71ba97b8a197b7a4a194a16461b260b2b732b4917491409197819471b2519741b321732191b0b690b460946021307120321074ba738560b2b7327132b351b251b051732121505310 box21995_12_gram307_run0_eq (box21995_12_gram307_run32_eq)

def box21995_12_gram307 : Tree 12 := .close 41 0x987197419460712074ba71ba97b8a197b7a4a194a16461b260b2b732b4917491409197819471b2519741b321732191b0b690b460946021307120321074ba738560b2b7327132b351b251b051732121505310
private theorem box21995_12_gram307_checked : box21995_12_gram307.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram305_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram307_run (by decide +kernel)

def box21995_12_gram305 : Tree 12 := .split 43 0x74baa097a064a6b0b690b460946097b8a097a06460b2b7327532a6b0b69097b8a0977385a06460b2b73275329781a6b0b690a09798b360b2a0919781b32191b0b6908130b720b310921098b3809390b1b351b251b051 0 5 (170997806389438) box21995_12_gram306 box21995_12_gram307
private theorem box21995_12_gram305_checked : box21995_12_gram305.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram304_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram305_run box21995_12_gram305_left_eq box21995_12_gram305_right_eq box21995_12_gram306_checked box21995_12_gram307_checked

private def box21995_12_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram304_right.bind (run row21995Orientation.signs 32 0x76a47462764242b1769197819741a6b061b0b4a0b6906190b460946074ba71ba81b9a197a097b7a47194a164a064b25360b297627642b73242b17691749140919781a6b091b061b0b4a0b6906190b4609460b310921074ba81b9b398a097a064b25360b2738298b1b091b7819781a6b091b0b690b390b46082308130b310a09798b3809360b290b1a0919781b351b251b051b32191b0))).map Grid.toRows)
private def box21995_12_gram308_run0 : Option (Grid 12) := box21995_12_gram308_run0Rows.map Grid.ofRows
private theorem box21995_12_gram308_run0_eq : (box21995_12_gram304_right.bind (run row21995Orientation.signs 32 0x76a47462764242b1769197819741a6b061b0b4a0b6906190b460946074ba71ba81b9a197a097b7a47194a164a064b25360b297627642b73242b17691749140919781a6b091b061b0b4a0b6906190b4609460b310921074ba81b9b398a097a064b25360b2738298b1b091b7819781a6b091b0b690b390b46082308130b310a09798b3809360b290b1a0919781b351b251b051b32191b0)) = box21995_12_gram308_run0 := by decide +kernel

private def box21995_12_gram308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram308_run0.bind (run row21995Orientation.signs 32 0x76a47462764242b1769197819741a6b061b0b4a0b6906190b460946074ba71ba81b9a197a097b7a47194a164a064b25360b297627642b73242b17691749140919781a6b091b061b0b4a0b6906190b4609460b3109210))).map Grid.toRows)
private def box21995_12_gram308_run32 : Option (Grid 12) := box21995_12_gram308_run32Rows.map Grid.ofRows
private theorem box21995_12_gram308_run32_eq : (box21995_12_gram308_run0.bind (run row21995Orientation.signs 32 0x76a47462764242b1769197819741a6b061b0b4a0b6906190b460946074ba71ba81b9a197a097b7a47194a164a064b25360b297627642b73242b17691749140919781a6b091b061b0b4a0b6906190b4609460b3109210)) = box21995_12_gram308_run32 := by decide +kernel

private def box21995_12_gram308_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram308_run32.bind (run row21995Orientation.signs 11 0x76a47462764242b1769197819741a6b061b0b4a0b690))).map Grid.toRows)
private def box21995_12_gram308_run64 : Option (Grid 12) := box21995_12_gram308_run64Rows.map Grid.ofRows
private theorem box21995_12_gram308_run64_eq : (box21995_12_gram308_run32.bind (run row21995Orientation.signs 11 0x76a47462764242b1769197819741a6b061b0b4a0b690)) = box21995_12_gram308_run64 := by decide +kernel

private theorem box21995_12_gram308_run : box21995_12_gram304_right.bind (run row21995Orientation.signs 75 0x76a47462764242b1769197819741a6b061b0b4a0b6906190b460946074ba71ba81b9a197a097b7a47194a164a064b25360b297627642b73242b17691749140919781a6b091b061b0b4a0b6906190b4609460b310921074ba81b9b398a097a064b25360b2738298b1b091b7819781a6b091b0b690b390b46082308130b310a09798b3809360b290b1a0919781b351b251b051b32191b0) = box21995_12_gram308_run64 :=
  run_from_eq row21995Orientation.signs 32 43 0x76a47462764242b1769197819741a6b061b0b4a0b6906190b460946074ba71ba81b9a197a097b7a47194a164a064b25360b297627642b73242b17691749140919781a6b091b061b0b4a0b6906190b4609460b310921074ba81b9b398a097a064b25360b2738298b1b091b7819781a6b091b0b690b390b46082308130b310a09798b3809360b290b1a0919781b351b251b051b32191b0 box21995_12_gram308_run0_eq (run_from_eq row21995Orientation.signs 32 11 0x76a47462764242b1769197819741a6b061b0b4a0b6906190b460946074ba71ba81b9a197a097b7a47194a164a064b25360b297627642b73242b17691749140919781a6b091b061b0b4a0b6906190b4609460b3109210 box21995_12_gram308_run32_eq (box21995_12_gram308_run64_eq))

def box21995_12_gram308 : Tree 12 := .close 75 0x76a47462764242b1769197819741a6b061b0b4a0b6906190b460946074ba71ba81b9a197a097b7a47194a164a064b25360b297627642b73242b17691749140919781a6b091b061b0b4a0b6906190b4609460b310921074ba81b9b398a097a064b25360b2738298b1b091b7819781a6b091b0b690b390b46082308130b310a09798b3809360b290b1a0919781b351b251b051b32191b0
private theorem box21995_12_gram308_checked : box21995_12_gram308.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram304_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram308_run (by decide +kernel)

def box21995_12_gram304 : Tree 12 := .split 44 0xb690213071203210a197a09798b38253705360b271329781b251b321b69021307120321097b8738598b360b275327132b251b69021303210738560b2b6902130321091b021308053703290b1b351b251b051325021505310 1 11 (131736628715466) box21995_12_gram305 box21995_12_gram308
private theorem box21995_12_gram304_checked : box21995_12_gram304.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram303_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram304_run box21995_12_gram304_left_eq box21995_12_gram304_right_eq box21995_12_gram305_checked box21995_12_gram308_checked

private def box21995_12_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram303_right.bind (run row21995Orientation.signs 5 0xa0b2b251b05121505310))).map Grid.toRows)
private def box21995_12_gram309_run0 : Option (Grid 12) := box21995_12_gram309_run0Rows.map Grid.ofRows
private theorem box21995_12_gram309_run0_eq : (box21995_12_gram303_right.bind (run row21995Orientation.signs 5 0xa0b2b251b05121505310)) = box21995_12_gram309_run0 := by decide +kernel

private theorem box21995_12_gram309_run : box21995_12_gram303_right.bind (run row21995Orientation.signs 5 0xa0b2b251b05121505310) = box21995_12_gram309_run0 :=
  box21995_12_gram309_run0_eq

private def box21995_12_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram309_run0 0 0 1 11 (131736628715466) false).map Grid.toRows)
private def box21995_12_gram309_left : Option (Grid 12) := box21995_12_gram309_leftRows.map Grid.ofRows
private theorem box21995_12_gram309_left_eq : splitChild? row21995Orientation.signs box21995_12_gram309_run0 0 0 1 11 (131736628715466) false = box21995_12_gram309_left := by decide +kernel

private def box21995_12_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram309_run0 0 0 1 11 (131736628715466) true).map Grid.toRows)
private def box21995_12_gram309_right : Option (Grid 12) := box21995_12_gram309_rightRows.map Grid.ofRows
private theorem box21995_12_gram309_right_eq : splitChild? row21995Orientation.signs box21995_12_gram309_run0 0 0 1 11 (131736628715466) true = box21995_12_gram309_right := by decide +kernel

private def box21995_12_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram309_left.bind (run row21995Orientation.signs 12 0x60b2b69060b2a1b998b3b25391b0b690b31090b1b251b051))).map Grid.toRows)
private def box21995_12_gram310_run0 : Option (Grid 12) := box21995_12_gram310_run0Rows.map Grid.ofRows
private theorem box21995_12_gram310_run0_eq : (box21995_12_gram309_left.bind (run row21995Orientation.signs 12 0x60b2b69060b2a1b998b3b25391b0b690b31090b1b251b051)) = box21995_12_gram310_run0 := by decide +kernel

private theorem box21995_12_gram310_run : box21995_12_gram309_left.bind (run row21995Orientation.signs 12 0x60b2b69060b2a1b998b3b25391b0b690b31090b1b251b051) = box21995_12_gram310_run0 :=
  box21995_12_gram310_run0_eq

private def box21995_12_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram310_run0 0 0 0 5 (181738590257781) false).map Grid.toRows)
private def box21995_12_gram310_left : Option (Grid 12) := box21995_12_gram310_leftRows.map Grid.ofRows
private theorem box21995_12_gram310_left_eq : splitChild? row21995Orientation.signs box21995_12_gram310_run0 0 0 0 5 (181738590257781) false = box21995_12_gram310_left := by decide +kernel

private def box21995_12_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram310_run0 0 0 0 5 (181738590257781) true).map Grid.toRows)
private def box21995_12_gram310_right : Option (Grid 12) := box21995_12_gram310_rightRows.map Grid.ofRows
private theorem box21995_12_gram310_right_eq : splitChild? row21995Orientation.signs box21995_12_gram310_run0 0 0 0 5 (181738590257781) true = box21995_12_gram310_right := by decide +kernel

private def box21995_12_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram310_left.bind (run row21995Orientation.signs 32 0xa7647462764242b1769197819741a6b061b0b6a0b4a0a64074ba71baa197a0974296b7a4a194a164a06461b294719741a6b0b4a0b690b460946074baa097a06460b27132749140919781a6b0b690b4609460b72097b8a097738560b27052b732753271327032a0919781732191b0b69071209210321097b8738598b3b25360b27132703290b1b351b251b051b690325021505310))).map Grid.toRows)
private def box21995_12_gram311_run0 : Option (Grid 12) := box21995_12_gram311_run0Rows.map Grid.ofRows
private theorem box21995_12_gram311_run0_eq : (box21995_12_gram310_left.bind (run row21995Orientation.signs 32 0xa7647462764242b1769197819741a6b061b0b6a0b4a0a64074ba71baa197a0974296b7a4a194a164a06461b294719741a6b0b4a0b690b460946074baa097a06460b27132749140919781a6b0b690b4609460b72097b8a097738560b27052b732753271327032a0919781732191b0b69071209210321097b8738598b3b25360b27132703290b1b351b251b051b690325021505310)) = box21995_12_gram311_run0 := by decide +kernel

private def box21995_12_gram311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram311_run0.bind (run row21995Orientation.signs 32 0xa7647462764242b1769197819741a6b061b0b6a0b4a0a64074ba71baa197a0974296b7a4a194a164a06461b294719741a6b0b4a0b690b460946074baa097a06460b27132749140919781a6b0b690b4609460b720))).map Grid.toRows)
private def box21995_12_gram311_run32 : Option (Grid 12) := box21995_12_gram311_run32Rows.map Grid.ofRows
private theorem box21995_12_gram311_run32_eq : (box21995_12_gram311_run0.bind (run row21995Orientation.signs 32 0xa7647462764242b1769197819741a6b061b0b6a0b4a0a64074ba71baa197a0974296b7a4a194a164a06461b294719741a6b0b4a0b690b460946074baa097a06460b27132749140919781a6b0b690b4609460b720)) = box21995_12_gram311_run32 := by decide +kernel

private def box21995_12_gram311_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram311_run32.bind (run row21995Orientation.signs 10 0xa7647462764242b1769197819741a6b061b0b6a0))).map Grid.toRows)
private def box21995_12_gram311_run64 : Option (Grid 12) := box21995_12_gram311_run64Rows.map Grid.ofRows
private theorem box21995_12_gram311_run64_eq : (box21995_12_gram311_run32.bind (run row21995Orientation.signs 10 0xa7647462764242b1769197819741a6b061b0b6a0)) = box21995_12_gram311_run64 := by decide +kernel

private theorem box21995_12_gram311_run : box21995_12_gram310_left.bind (run row21995Orientation.signs 74 0xa7647462764242b1769197819741a6b061b0b6a0b4a0a64074ba71baa197a0974296b7a4a194a164a06461b294719741a6b0b4a0b690b460946074baa097a06460b27132749140919781a6b0b690b4609460b72097b8a097738560b27052b732753271327032a0919781732191b0b69071209210321097b8738598b3b25360b27132703290b1b351b251b051b690325021505310) = box21995_12_gram311_run64 :=
  run_from_eq row21995Orientation.signs 32 42 0xa7647462764242b1769197819741a6b061b0b6a0b4a0a64074ba71baa197a0974296b7a4a194a164a06461b294719741a6b0b4a0b690b460946074baa097a06460b27132749140919781a6b0b690b4609460b72097b8a097738560b27052b732753271327032a0919781732191b0b69071209210321097b8738598b3b25360b27132703290b1b351b251b051b690325021505310 box21995_12_gram311_run0_eq (run_from_eq row21995Orientation.signs 32 10 0xa7647462764242b1769197819741a6b061b0b6a0b4a0a64074ba71baa197a0974296b7a4a194a164a06461b294719741a6b0b4a0b690b460946074baa097a06460b27132749140919781a6b0b690b4609460b720 box21995_12_gram311_run32_eq (box21995_12_gram311_run64_eq))

def box21995_12_gram311 : Tree 12 := .close 74 0xa7647462764242b1769197819741a6b061b0b6a0b4a0a64074ba71baa197a0974296b7a4a194a164a06461b294719741a6b0b4a0b690b460946074baa097a06460b27132749140919781a6b0b690b4609460b72097b8a097738560b27052b732753271327032a0919781732191b0b69071209210321097b8738598b3b25360b27132703290b1b351b251b051b690325021505310
private theorem box21995_12_gram311_checked : box21995_12_gram311.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram310_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram311_run (by decide +kernel)

private def box21995_12_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram310_right.bind (run row21995Orientation.signs 32 0x97617621712071ba97b82196b7a461a4a194a174a16474919781b7419741a6b0b4a0b460946074baa197a0977194a094a064409194719741a6b0b690b4609460b72074ba97b8a097a06461b260b270527532713240919781a6b0b690b4609460b720a09773859283825360b27052753271327032a091978191b0b6907120321097b8738598b39083b253805360b271327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_12_gram312_run0 : Option (Grid 12) := box21995_12_gram312_run0Rows.map Grid.ofRows
private theorem box21995_12_gram312_run0_eq : (box21995_12_gram310_right.bind (run row21995Orientation.signs 32 0x97617621712071ba97b82196b7a461a4a194a174a16474919781b7419741a6b0b4a0b460946074baa197a0977194a094a064409194719741a6b0b690b4609460b72074ba97b8a097a06461b260b270527532713240919781a6b0b690b4609460b720a09773859283825360b27052753271327032a091978191b0b6907120321097b8738598b39083b253805360b271327032b351b251b051325021505310)) = box21995_12_gram312_run0 := by decide +kernel

private def box21995_12_gram312_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram312_run0.bind (run row21995Orientation.signs 32 0x97617621712071ba97b82196b7a461a4a194a174a16474919781b7419741a6b0b4a0b460946074baa197a0977194a094a064409194719741a6b0b690b4609460b72074ba97b8a097a06461b260b270527532713240919781a6b0b690b460))).map Grid.toRows)
private def box21995_12_gram312_run32 : Option (Grid 12) := box21995_12_gram312_run32Rows.map Grid.ofRows
private theorem box21995_12_gram312_run32_eq : (box21995_12_gram312_run0.bind (run row21995Orientation.signs 32 0x97617621712071ba97b82196b7a461a4a194a174a16474919781b7419741a6b0b4a0b460946074baa197a0977194a094a064409194719741a6b0b690b4609460b72074ba97b8a097a06461b260b270527532713240919781a6b0b690b460)) = box21995_12_gram312_run32 := by decide +kernel

private def box21995_12_gram312_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram312_run32.bind (run row21995Orientation.signs 15 0x97617621712071ba97b82196b7a461a4a194a174a16474919781b7419741))).map Grid.toRows)
private def box21995_12_gram312_run64 : Option (Grid 12) := box21995_12_gram312_run64Rows.map Grid.ofRows
private theorem box21995_12_gram312_run64_eq : (box21995_12_gram312_run32.bind (run row21995Orientation.signs 15 0x97617621712071ba97b82196b7a461a4a194a174a16474919781b7419741)) = box21995_12_gram312_run64 := by decide +kernel

private theorem box21995_12_gram312_run : box21995_12_gram310_right.bind (run row21995Orientation.signs 79 0x97617621712071ba97b82196b7a461a4a194a174a16474919781b7419741a6b0b4a0b460946074baa197a0977194a094a064409194719741a6b0b690b4609460b72074ba97b8a097a06461b260b270527532713240919781a6b0b690b4609460b720a09773859283825360b27052753271327032a091978191b0b6907120321097b8738598b39083b253805360b271327032b351b251b051325021505310) = box21995_12_gram312_run64 :=
  run_from_eq row21995Orientation.signs 32 47 0x97617621712071ba97b82196b7a461a4a194a174a16474919781b7419741a6b0b4a0b460946074baa197a0977194a094a064409194719741a6b0b690b4609460b72074ba97b8a097a06461b260b270527532713240919781a6b0b690b4609460b720a09773859283825360b27052753271327032a091978191b0b6907120321097b8738598b39083b253805360b271327032b351b251b051325021505310 box21995_12_gram312_run0_eq (run_from_eq row21995Orientation.signs 32 15 0x97617621712071ba97b82196b7a461a4a194a174a16474919781b7419741a6b0b4a0b460946074baa197a0977194a094a064409194719741a6b0b690b4609460b72074ba97b8a097a06461b260b270527532713240919781a6b0b690b460 box21995_12_gram312_run32_eq (box21995_12_gram312_run64_eq))

def box21995_12_gram312 : Tree 12 := .close 79 0x97617621712071ba97b82196b7a461a4a194a174a16474919781b7419741a6b0b4a0b460946074baa197a0977194a094a064409194719741a6b0b690b4609460b72074ba97b8a097a06461b260b270527532713240919781a6b0b690b4609460b720a09773859283825360b27052753271327032a091978191b0b6907120321097b8738598b39083b253805360b271327032b351b251b051325021505310
private theorem box21995_12_gram312_checked : box21995_12_gram312.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram310_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram312_run (by decide +kernel)

def box21995_12_gram310 : Tree 12 := .split 12 0x60b2b69060b2a1b998b3b25391b0b690b31090b1b251b051 0 5 (181738590257781) box21995_12_gram311 box21995_12_gram312
private theorem box21995_12_gram310_checked : box21995_12_gram310.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram309_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram310_run box21995_12_gram310_left_eq box21995_12_gram310_right_eq box21995_12_gram311_checked box21995_12_gram312_checked

private def box21995_12_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram309_right.bind (run row21995Orientation.signs 14 0xb69060b2b690a1b998b3b25360b2b690b310b25390b1b351b05191b0))).map Grid.toRows)
private def box21995_12_gram313_run0 : Option (Grid 12) := box21995_12_gram313_run0Rows.map Grid.ofRows
private theorem box21995_12_gram313_run0_eq : (box21995_12_gram309_right.bind (run row21995Orientation.signs 14 0xb69060b2b690a1b998b3b25360b2b690b310b25390b1b351b05191b0)) = box21995_12_gram313_run0 := by decide +kernel

private theorem box21995_12_gram313_run : box21995_12_gram309_right.bind (run row21995Orientation.signs 14 0xb69060b2b690a1b998b3b25360b2b690b310b25390b1b351b05191b0) = box21995_12_gram313_run0 :=
  box21995_12_gram313_run0_eq

private def box21995_12_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram313_run0 0 0 0 5 (181738590257781) false).map Grid.toRows)
private def box21995_12_gram313_left : Option (Grid 12) := box21995_12_gram313_leftRows.map Grid.ofRows
private theorem box21995_12_gram313_left_eq : splitChild? row21995Orientation.signs box21995_12_gram313_run0 0 0 0 5 (181738590257781) false = box21995_12_gram313_left := by decide +kernel

private def box21995_12_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram313_run0 0 0 0 5 (181738590257781) true).map Grid.toRows)
private def box21995_12_gram313_right : Option (Grid 12) := box21995_12_gram313_rightRows.map Grid.ofRows
private theorem box21995_12_gram313_right_eq : splitChild? row21995Orientation.signs box21995_12_gram313_run0 0 0 0 5 (181738590257781) true = box21995_12_gram313_right := by decide +kernel

private def box21995_12_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram313_left.bind (run row21995Orientation.signs 32 0xb1a7a197b7a471a4a194a1647491978194719741a6b061b0b4a0b690b4609460b72074ba97b8a197a09760b27052b732753271327032a09140919781732191b0b690b460946081307120321097b8738598b38093b25360b27132703290b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_12_gram314_run0 : Option (Grid 12) := box21995_12_gram314_run0Rows.map Grid.ofRows
private theorem box21995_12_gram314_run0_eq : (box21995_12_gram313_left.bind (run row21995Orientation.signs 32 0xb1a7a197b7a471a4a194a1647491978194719741a6b061b0b4a0b690b4609460b72074ba97b8a197a09760b27052b732753271327032a09140919781732191b0b690b460946081307120321097b8738598b38093b25360b27132703290b1b351b251b051325021505310)) = box21995_12_gram314_run0 := by decide +kernel

private def box21995_12_gram314_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram314_run0.bind (run row21995Orientation.signs 21 0xb1a7a197b7a471a4a194a1647491978194719741a6b061b0b4a0b690b4609460b72074ba97b8a197a097))).map Grid.toRows)
private def box21995_12_gram314_run32 : Option (Grid 12) := box21995_12_gram314_run32Rows.map Grid.ofRows
private theorem box21995_12_gram314_run32_eq : (box21995_12_gram314_run0.bind (run row21995Orientation.signs 21 0xb1a7a197b7a471a4a194a1647491978194719741a6b061b0b4a0b690b4609460b72074ba97b8a197a097)) = box21995_12_gram314_run32 := by decide +kernel

private theorem box21995_12_gram314_run : box21995_12_gram313_left.bind (run row21995Orientation.signs 53 0xb1a7a197b7a471a4a194a1647491978194719741a6b061b0b4a0b690b4609460b72074ba97b8a197a09760b27052b732753271327032a09140919781732191b0b690b460946081307120321097b8738598b38093b25360b27132703290b1b351b251b051325021505310) = box21995_12_gram314_run32 :=
  run_from_eq row21995Orientation.signs 32 21 0xb1a7a197b7a471a4a194a1647491978194719741a6b061b0b4a0b690b4609460b72074ba97b8a197a09760b27052b732753271327032a09140919781732191b0b690b460946081307120321097b8738598b38093b25360b27132703290b1b351b251b051325021505310 box21995_12_gram314_run0_eq (box21995_12_gram314_run32_eq)

def box21995_12_gram314 : Tree 12 := .close 53 0xb1a7a197b7a471a4a194a1647491978194719741a6b061b0b4a0b690b4609460b72074ba97b8a197a09760b27052b732753271327032a09140919781732191b0b690b460946081307120321097b8738598b38093b25360b27132703290b1b351b251b051325021505310
private theorem box21995_12_gram314_checked : box21995_12_gram314.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram313_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram314_run (by decide +kernel)

private def box21995_12_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram313_right.bind (run row21995Orientation.signs 32 0x9741946074ba71ba97b8b7a4a194a16474914091a6b06190b4609460b72074ba97b8a09760b27052b732753271327032a0914091978191b0b690b4609460b7207120321097b8738598b39083b253805360b271327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_12_gram315_run0 : Option (Grid 12) := box21995_12_gram315_run0Rows.map Grid.ofRows
private theorem box21995_12_gram315_run0_eq : (box21995_12_gram313_right.bind (run row21995Orientation.signs 32 0x9741946074ba71ba97b8b7a4a194a16474914091a6b06190b4609460b72074ba97b8a09760b27052b732753271327032a0914091978191b0b690b4609460b7207120321097b8738598b39083b253805360b271327032b351b251b051325021505310)) = box21995_12_gram315_run0 := by decide +kernel

private def box21995_12_gram315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram315_run0.bind (run row21995Orientation.signs 17 0x9741946074ba71ba97b8b7a4a194a16474914091a6b06190b4609460b72074ba97b8))).map Grid.toRows)
private def box21995_12_gram315_run32 : Option (Grid 12) := box21995_12_gram315_run32Rows.map Grid.ofRows
private theorem box21995_12_gram315_run32_eq : (box21995_12_gram315_run0.bind (run row21995Orientation.signs 17 0x9741946074ba71ba97b8b7a4a194a16474914091a6b06190b4609460b72074ba97b8)) = box21995_12_gram315_run32 := by decide +kernel

private theorem box21995_12_gram315_run : box21995_12_gram313_right.bind (run row21995Orientation.signs 49 0x9741946074ba71ba97b8b7a4a194a16474914091a6b06190b4609460b72074ba97b8a09760b27052b732753271327032a0914091978191b0b690b4609460b7207120321097b8738598b39083b253805360b271327032b351b251b051325021505310) = box21995_12_gram315_run32 :=
  run_from_eq row21995Orientation.signs 32 17 0x9741946074ba71ba97b8b7a4a194a16474914091a6b06190b4609460b72074ba97b8a09760b27052b732753271327032a0914091978191b0b690b4609460b7207120321097b8738598b39083b253805360b271327032b351b251b051325021505310 box21995_12_gram315_run0_eq (box21995_12_gram315_run32_eq)

def box21995_12_gram315 : Tree 12 := .close 49 0x9741946074ba71ba97b8b7a4a194a16474914091a6b06190b4609460b72074ba97b8a09760b27052b732753271327032a0914091978191b0b690b4609460b7207120321097b8738598b39083b253805360b271327032b351b251b051325021505310
private theorem box21995_12_gram315_checked : box21995_12_gram315.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram313_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram315_run (by decide +kernel)

def box21995_12_gram313 : Tree 12 := .split 14 0xb69060b2b690a1b998b3b25360b2b690b310b25390b1b351b05191b0 0 5 (181738590257781) box21995_12_gram314 box21995_12_gram315
private theorem box21995_12_gram313_checked : box21995_12_gram313.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram309_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram313_run box21995_12_gram313_left_eq box21995_12_gram313_right_eq box21995_12_gram314_checked box21995_12_gram315_checked

def box21995_12_gram309 : Tree 12 := .split 5 0xa0b2b251b05121505310 1 11 (131736628715466) box21995_12_gram310 box21995_12_gram313
private theorem box21995_12_gram309_checked : box21995_12_gram309.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram303_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram309_run box21995_12_gram309_left_eq box21995_12_gram309_right_eq box21995_12_gram310_checked box21995_12_gram313_checked

def box21995_12_gram303 : Tree 12 := .split 0 0x0 0 5 (176368198323610) box21995_12_gram304 box21995_12_gram309
theorem box21995_12_gram303_checked : box21995_12_gram303.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram279_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram303_run box21995_12_gram303_left_eq box21995_12_gram303_right_eq box21995_12_gram304_checked box21995_12_gram309_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
