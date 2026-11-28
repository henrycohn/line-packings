module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box04.Bounds

/-! # Gram checks for row 22706 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22706_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram0_left.bind (run row22706Orientation.signs 7 0x5021213032102153213032102153))).map Grid.toRows)
private def box22706_4_gram1_run0 : Option (Grid 12) := box22706_4_gram1_run0Rows.map Grid.ofRows
private theorem box22706_4_gram1_run0_eq : (box22706_4_gram0_left.bind (run row22706Orientation.signs 7 0x5021213032102153213032102153)) = box22706_4_gram1_run0 := by decide +kernel

private theorem box22706_4_gram1_run : box22706_4_gram0_left.bind (run row22706Orientation.signs 7 0x5021213032102153213032102153) = box22706_4_gram1_run0 :=
  box22706_4_gram1_run0_eq

private def box22706_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_4_gram1_run0 0 0 4 5 (68282247473649) false).map Grid.toRows)
private def box22706_4_gram1_left : Option (Grid 12) := box22706_4_gram1_leftRows.map Grid.ofRows
private theorem box22706_4_gram1_left_eq : splitChild? row22706Orientation.signs box22706_4_gram1_run0 0 0 4 5 (68282247473649) false = box22706_4_gram1_left := by decide +kernel

private def box22706_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_4_gram1_run0 0 0 4 5 (68282247473649) true).map Grid.toRows)
private def box22706_4_gram1_right : Option (Grid 12) := box22706_4_gram1_rightRows.map Grid.ofRows
private theorem box22706_4_gram1_right_eq : splitChild? row22706Orientation.signs box22706_4_gram1_run0 0 0 4 5 (68282247473649) true = box22706_4_gram1_right := by decide +kernel

private def box22706_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram1_left.bind (run row22706Orientation.signs 32 0x5394549395625341439592a3a2539562a341534192a032a0439590a3a2539562a051a34192a032a0a94095405064a15490a3a25354a1a051a341a1544351954150416540))).map Grid.toRows)
private def box22706_4_gram2_run0 : Option (Grid 12) := box22706_4_gram2_run0Rows.map Grid.ofRows
private theorem box22706_4_gram2_run0_eq : (box22706_4_gram1_left.bind (run row22706Orientation.signs 32 0x5394549395625341439592a3a2539562a341534192a032a0439590a3a2539562a051a34192a032a0a94095405064a15490a3a25354a1a051a341a1544351954150416540)) = box22706_4_gram2_run0 := by decide +kernel

private def box22706_4_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram2_run0.bind (run row22706Orientation.signs 2 0x53945493))).map Grid.toRows)
private def box22706_4_gram2_run32 : Option (Grid 12) := box22706_4_gram2_run32Rows.map Grid.ofRows
private theorem box22706_4_gram2_run32_eq : (box22706_4_gram2_run0.bind (run row22706Orientation.signs 2 0x53945493)) = box22706_4_gram2_run32 := by decide +kernel

private theorem box22706_4_gram2_run : box22706_4_gram1_left.bind (run row22706Orientation.signs 34 0x5394549395625341439592a3a2539562a341534192a032a0439590a3a2539562a051a34192a032a0a94095405064a15490a3a25354a1a051a341a1544351954150416540) = box22706_4_gram2_run32 :=
  run_from_eq row22706Orientation.signs 32 2 0x5394549395625341439592a3a2539562a341534192a032a0439590a3a2539562a051a34192a032a0a94095405064a15490a3a25354a1a051a341a1544351954150416540 box22706_4_gram2_run0_eq (box22706_4_gram2_run32_eq)

def box22706_4_gram2 : Tree 12 := .close 34 0x5394549395625341439592a3a2539562a341534192a032a0439590a3a2539562a051a34192a032a0a94095405064a15490a3a25354a1a051a341a1544351954150416540
private theorem box22706_4_gram2_checked : box22706_4_gram2.checkToFrom row22706Orientation.signs (fun _ => false) box22706_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box22706_4_gram2_run (by decide +kernel)

private def box22706_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram1_right.bind (run row22706Orientation.signs 1 0xa154))).map Grid.toRows)
private def box22706_4_gram3_run0 : Option (Grid 12) := box22706_4_gram3_run0Rows.map Grid.ofRows
private theorem box22706_4_gram3_run0_eq : (box22706_4_gram1_right.bind (run row22706Orientation.signs 1 0xa154)) = box22706_4_gram3_run0 := by decide +kernel

private theorem box22706_4_gram3_run : box22706_4_gram1_right.bind (run row22706Orientation.signs 1 0xa154) = box22706_4_gram3_run0 :=
  box22706_4_gram3_run0_eq

private def box22706_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_4_gram3_run0 0 0 0 5 (162551577998148) false).map Grid.toRows)
private def box22706_4_gram3_left : Option (Grid 12) := box22706_4_gram3_leftRows.map Grid.ofRows
private theorem box22706_4_gram3_left_eq : splitChild? row22706Orientation.signs box22706_4_gram3_run0 0 0 0 5 (162551577998148) false = box22706_4_gram3_left := by decide +kernel

private def box22706_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_4_gram3_run0 0 0 0 5 (162551577998148) true).map Grid.toRows)
private def box22706_4_gram3_right : Option (Grid 12) := box22706_4_gram3_rightRows.map Grid.ofRows
private theorem box22706_4_gram3_right_eq : splitChild? row22706Orientation.signs box22706_4_gram3_run0 0 0 0 5 (162551577998148) true = box22706_4_gram3_right := by decide +kernel

private def box22706_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram3_left.bind (run row22706Orientation.signs 32 0xa650a640a0b6b083b3a2b06260524051a3415021649054602150a640654021303210b2a6a395a2534351a0514051a341a32150216490956054602150a940a64095406540213053103210a253605253714351a0514051a3415021649021502130532032106052435180515021215065405310))).map Grid.toRows)
private def box22706_4_gram4_run0 : Option (Grid 12) := box22706_4_gram4_run0Rows.map Grid.ofRows
private theorem box22706_4_gram4_run0_eq : (box22706_4_gram3_left.bind (run row22706Orientation.signs 32 0xa650a640a0b6b083b3a2b06260524051a3415021649054602150a640654021303210b2a6a395a2534351a0514051a341a32150216490956054602150a940a64095406540213053103210a253605253714351a0514051a3415021649021502130532032106052435180515021215065405310)) = box22706_4_gram4_run0 := by decide +kernel

private def box22706_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram4_run0.bind (run row22706Orientation.signs 25 0xa650a640a0b6b083b3a2b06260524051a3415021649054602150a640654021303210b2a6a395a2534351a0514051a341a321))).map Grid.toRows)
private def box22706_4_gram4_run32 : Option (Grid 12) := box22706_4_gram4_run32Rows.map Grid.ofRows
private theorem box22706_4_gram4_run32_eq : (box22706_4_gram4_run0.bind (run row22706Orientation.signs 25 0xa650a640a0b6b083b3a2b06260524051a3415021649054602150a640654021303210b2a6a395a2534351a0514051a341a321)) = box22706_4_gram4_run32 := by decide +kernel

private theorem box22706_4_gram4_run : box22706_4_gram3_left.bind (run row22706Orientation.signs 57 0xa650a640a0b6b083b3a2b06260524051a3415021649054602150a640654021303210b2a6a395a2534351a0514051a341a32150216490956054602150a940a64095406540213053103210a253605253714351a0514051a3415021649021502130532032106052435180515021215065405310) = box22706_4_gram4_run32 :=
  run_from_eq row22706Orientation.signs 32 25 0xa650a640a0b6b083b3a2b06260524051a3415021649054602150a640654021303210b2a6a395a2534351a0514051a341a32150216490956054602150a940a64095406540213053103210a253605253714351a0514051a3415021649021502130532032106052435180515021215065405310 box22706_4_gram4_run0_eq (box22706_4_gram4_run32_eq)

def box22706_4_gram4 : Tree 12 := .close 57 0xa650a640a0b6b083b3a2b06260524051a3415021649054602150a640654021303210b2a6a395a2534351a0514051a341a32150216490956054602150a940a64095406540213053103210a253605253714351a0514051a3415021649021502130532032106052435180515021215065405310
private theorem box22706_4_gram4_checked : box22706_4_gram4.checkToFrom row22706Orientation.signs (fun _ => false) box22706_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box22706_4_gram4_run (by decide +kernel)

private theorem box22706_4_gram5_run : box22706_4_gram3_right.bind (run row22706Orientation.signs 0 0x0) = box22706_4_gram3_right :=
  run_from_zero row22706Orientation.signs 0 box22706_4_gram3_right

private def box22706_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_4_gram3_right 0 0 4 5 (91174383340237) false).map Grid.toRows)
private def box22706_4_gram5_left : Option (Grid 12) := box22706_4_gram5_leftRows.map Grid.ofRows
private theorem box22706_4_gram5_left_eq : splitChild? row22706Orientation.signs box22706_4_gram3_right 0 0 4 5 (91174383340237) false = box22706_4_gram5_left := by decide +kernel

private def box22706_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_4_gram3_right 0 0 4 5 (91174383340237) true).map Grid.toRows)
private def box22706_4_gram5_right : Option (Grid 12) := box22706_4_gram5_rightRows.map Grid.ofRows
private theorem box22706_4_gram5_right_eq : splitChild? row22706Orientation.signs box22706_4_gram3_right 0 0 4 5 (91174383340237) true = box22706_4_gram5_right := by decide +kernel

private def box22706_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram5_left.bind (run row22706Orientation.signs 2 0xa751a154))).map Grid.toRows)
private def box22706_4_gram6_run0 : Option (Grid 12) := box22706_4_gram6_run0Rows.map Grid.ofRows
private theorem box22706_4_gram6_run0_eq : (box22706_4_gram5_left.bind (run row22706Orientation.signs 2 0xa751a154)) = box22706_4_gram6_run0 := by decide +kernel

private theorem box22706_4_gram6_run : box22706_4_gram5_left.bind (run row22706Orientation.signs 2 0xa751a154) = box22706_4_gram6_run0 :=
  box22706_4_gram6_run0_eq

private def box22706_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_4_gram6_run0 0 0 0 5 (184093320335662) false).map Grid.toRows)
private def box22706_4_gram6_left : Option (Grid 12) := box22706_4_gram6_leftRows.map Grid.ofRows
private theorem box22706_4_gram6_left_eq : splitChild? row22706Orientation.signs box22706_4_gram6_run0 0 0 0 5 (184093320335662) false = box22706_4_gram6_left := by decide +kernel

private def box22706_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_4_gram6_run0 0 0 0 5 (184093320335662) true).map Grid.toRows)
private def box22706_4_gram6_right : Option (Grid 12) := box22706_4_gram6_rightRows.map Grid.ofRows
private theorem box22706_4_gram6_right_eq : splitChild? row22706Orientation.signs box22706_4_gram6_run0 0 0 0 5 (184093320335662) true = box22706_4_gram6_right := by decide +kernel

private def box22706_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram6_left.bind (run row22706Orientation.signs 32 0xb485847585b4b564b4a06490b460b540a0b6b083b3a2b0a2b06260527532a341a640b296439592a3a253b9a2956265403210b2a692a3a253a34192a06490a940a640843021303210605273514351a051805140518531215065405310))).map Grid.toRows)
private def box22706_4_gram7_run0 : Option (Grid 12) := box22706_4_gram7_run0Rows.map Grid.ofRows
private theorem box22706_4_gram7_run0_eq : (box22706_4_gram6_left.bind (run row22706Orientation.signs 32 0xb485847585b4b564b4a06490b460b540a0b6b083b3a2b0a2b06260527532a341a640b296439592a3a253b9a2956265403210b2a692a3a253a34192a06490a940a640843021303210605273514351a051805140518531215065405310)) = box22706_4_gram7_run0 := by decide +kernel

private def box22706_4_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram7_run0.bind (run row22706Orientation.signs 14 0xb485847585b4b564b4a06490b460b540a0b6b083b3a2b0a2b0626052))).map Grid.toRows)
private def box22706_4_gram7_run32 : Option (Grid 12) := box22706_4_gram7_run32Rows.map Grid.ofRows
private theorem box22706_4_gram7_run32_eq : (box22706_4_gram7_run0.bind (run row22706Orientation.signs 14 0xb485847585b4b564b4a06490b460b540a0b6b083b3a2b0a2b0626052)) = box22706_4_gram7_run32 := by decide +kernel

private theorem box22706_4_gram7_run : box22706_4_gram6_left.bind (run row22706Orientation.signs 46 0xb485847585b4b564b4a06490b460b540a0b6b083b3a2b0a2b06260527532a341a640b296439592a3a253b9a2956265403210b2a692a3a253a34192a06490a940a640843021303210605273514351a051805140518531215065405310) = box22706_4_gram7_run32 :=
  run_from_eq row22706Orientation.signs 32 14 0xb485847585b4b564b4a06490b460b540a0b6b083b3a2b0a2b06260527532a341a640b296439592a3a253b9a2956265403210b2a692a3a253a34192a06490a940a640843021303210605273514351a051805140518531215065405310 box22706_4_gram7_run0_eq (box22706_4_gram7_run32_eq)

def box22706_4_gram7 : Tree 12 := .close 46 0xb485847585b4b564b4a06490b460b540a0b6b083b3a2b0a2b06260527532a341a640b296439592a3a253b9a2956265403210b2a692a3a253a34192a06490a940a640843021303210605273514351a051805140518531215065405310
private theorem box22706_4_gram7_checked : box22706_4_gram7.checkToFrom row22706Orientation.signs (fun _ => false) box22706_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box22706_4_gram7_run (by decide +kernel)

private def box22706_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram6_right.bind (run row22706Orientation.signs 5 0x32102153a05121505310))).map Grid.toRows)
private def box22706_4_gram8_run0 : Option (Grid 12) := box22706_4_gram8_run0Rows.map Grid.ofRows
private theorem box22706_4_gram8_run0_eq : (box22706_4_gram6_right.bind (run row22706Orientation.signs 5 0x32102153a05121505310)) = box22706_4_gram8_run0 := by decide +kernel

private theorem box22706_4_gram8_run : box22706_4_gram6_right.bind (run row22706Orientation.signs 5 0x32102153a05121505310) = box22706_4_gram8_run0 :=
  box22706_4_gram8_run0_eq

private def box22706_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_4_gram8_run0 0 0 4 5 (79728315406943) false).map Grid.toRows)
private def box22706_4_gram8_left : Option (Grid 12) := box22706_4_gram8_leftRows.map Grid.ofRows
private theorem box22706_4_gram8_left_eq : splitChild? row22706Orientation.signs box22706_4_gram8_run0 0 0 4 5 (79728315406943) false = box22706_4_gram8_left := by decide +kernel

private def box22706_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_4_gram8_run0 0 0 4 5 (79728315406943) true).map Grid.toRows)
private def box22706_4_gram8_right : Option (Grid 12) := box22706_4_gram8_rightRows.map Grid.ofRows
private theorem box22706_4_gram8_right_eq : splitChild? row22706Orientation.signs box22706_4_gram8_run0 0 0 4 5 (79728315406943) true = box22706_4_gram8_right := by decide +kernel

private def box22706_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram8_left.bind (run row22706Orientation.signs 32 0x7654753276b1b78132a0649073b8b187b79661759754765461939143b9a2b3a2b1a295626352605276427532b781a3415341903132a06490b960a94095406540b296b09643957354915492a390a3b083a25342539143b9a2b3a2b1a29562b0626052753280328271a34140316490a9406540b296439592a390a3a2532153b9a29562605292a032a06490a9406540b2a692a3a253a051a341a64071a4a7547354a1546052435140516540))).map Grid.toRows)
private def box22706_4_gram9_run0 : Option (Grid 12) := box22706_4_gram9_run0Rows.map Grid.ofRows
private theorem box22706_4_gram9_run0_eq : (box22706_4_gram8_left.bind (run row22706Orientation.signs 32 0x7654753276b1b78132a0649073b8b187b79661759754765461939143b9a2b3a2b1a295626352605276427532b781a3415341903132a06490b960a94095406540b296b09643957354915492a390a3b083a25342539143b9a2b3a2b1a29562b0626052753280328271a34140316490a9406540b296439592a390a3a2532153b9a29562605292a032a06490a9406540b2a692a3a253a051a341a64071a4a7547354a1546052435140516540)) = box22706_4_gram9_run0 := by decide +kernel

private def box22706_4_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram9_run0.bind (run row22706Orientation.signs 32 0x7654753276b1b78132a0649073b8b187b79661759754765461939143b9a2b3a2b1a295626352605276427532b781a3415341903132a06490b960a94095406540b296b09643957354915492a390a3b083a25342539143b9a2b3a2b1a29562b0626052753280328271a341))).map Grid.toRows)
private def box22706_4_gram9_run32 : Option (Grid 12) := box22706_4_gram9_run32Rows.map Grid.ofRows
private theorem box22706_4_gram9_run32_eq : (box22706_4_gram9_run0.bind (run row22706Orientation.signs 32 0x7654753276b1b78132a0649073b8b187b79661759754765461939143b9a2b3a2b1a295626352605276427532b781a3415341903132a06490b960a94095406540b296b09643957354915492a390a3b083a25342539143b9a2b3a2b1a29562b0626052753280328271a341)) = box22706_4_gram9_run32 := by decide +kernel

private def box22706_4_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram9_run32.bind (run row22706Orientation.signs 21 0x7654753276b1b78132a0649073b8b187b79661759754765461939143b9a2b3a2b1a29562635260527642))).map Grid.toRows)
private def box22706_4_gram9_run64 : Option (Grid 12) := box22706_4_gram9_run64Rows.map Grid.ofRows
private theorem box22706_4_gram9_run64_eq : (box22706_4_gram9_run32.bind (run row22706Orientation.signs 21 0x7654753276b1b78132a0649073b8b187b79661759754765461939143b9a2b3a2b1a29562635260527642)) = box22706_4_gram9_run64 := by decide +kernel

private theorem box22706_4_gram9_run : box22706_4_gram8_left.bind (run row22706Orientation.signs 85 0x7654753276b1b78132a0649073b8b187b79661759754765461939143b9a2b3a2b1a295626352605276427532b781a3415341903132a06490b960a94095406540b296b09643957354915492a390a3b083a25342539143b9a2b3a2b1a29562b0626052753280328271a34140316490a9406540b296439592a390a3a2532153b9a29562605292a032a06490a9406540b2a692a3a253a051a341a64071a4a7547354a1546052435140516540) = box22706_4_gram9_run64 :=
  run_from_eq row22706Orientation.signs 32 53 0x7654753276b1b78132a0649073b8b187b79661759754765461939143b9a2b3a2b1a295626352605276427532b781a3415341903132a06490b960a94095406540b296b09643957354915492a390a3b083a25342539143b9a2b3a2b1a29562b0626052753280328271a34140316490a9406540b296439592a390a3a2532153b9a29562605292a032a06490a9406540b2a692a3a253a051a341a64071a4a7547354a1546052435140516540 box22706_4_gram9_run0_eq (run_from_eq row22706Orientation.signs 32 21 0x7654753276b1b78132a0649073b8b187b79661759754765461939143b9a2b3a2b1a295626352605276427532b781a3415341903132a06490b960a94095406540b296b09643957354915492a390a3b083a25342539143b9a2b3a2b1a29562b0626052753280328271a341 box22706_4_gram9_run32_eq (box22706_4_gram9_run64_eq))

def box22706_4_gram9 : Tree 12 := .close 85 0x7654753276b1b78132a0649073b8b187b79661759754765461939143b9a2b3a2b1a295626352605276427532b781a3415341903132a06490b960a94095406540b296b09643957354915492a390a3b083a25342539143b9a2b3a2b1a29562b0626052753280328271a34140316490a9406540b296439592a390a3a2532153b9a29562605292a032a06490a9406540b2a692a3a253a051a341a64071a4a7547354a1546052435140516540
private theorem box22706_4_gram9_checked : box22706_4_gram9.checkToFrom row22706Orientation.signs (fun _ => false) box22706_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box22706_4_gram9_run (by decide +kernel)

private def box22706_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram8_right.bind (run row22706Orientation.signs 32 0x21b881b7b187b296b1a5b7a4b5a4b574b781b9a0b4a0b460b083b3a2b1a2b0a2807282bab296b9a2b062a832b296b9a292a032a06490a940b2a670a492a3a2538271a051a341a64071a4a754a154a05443514051))).map Grid.toRows)
private def box22706_4_gram10_run0 : Option (Grid 12) := box22706_4_gram10_run0Rows.map Grid.ofRows
private theorem box22706_4_gram10_run0_eq : (box22706_4_gram8_right.bind (run row22706Orientation.signs 32 0x21b881b7b187b296b1a5b7a4b5a4b574b781b9a0b4a0b460b083b3a2b1a2b0a2807282bab296b9a2b062a832b296b9a292a032a06490a940b2a670a492a3a2538271a051a341a64071a4a754a154a05443514051)) = box22706_4_gram10_run0 := by decide +kernel

private def box22706_4_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram10_run0.bind (run row22706Orientation.signs 10 0x21b881b7b187b296b1a5b7a4b5a4b574b781b9a0))).map Grid.toRows)
private def box22706_4_gram10_run32 : Option (Grid 12) := box22706_4_gram10_run32Rows.map Grid.ofRows
private theorem box22706_4_gram10_run32_eq : (box22706_4_gram10_run0.bind (run row22706Orientation.signs 10 0x21b881b7b187b296b1a5b7a4b5a4b574b781b9a0)) = box22706_4_gram10_run32 := by decide +kernel

private theorem box22706_4_gram10_run : box22706_4_gram8_right.bind (run row22706Orientation.signs 42 0x21b881b7b187b296b1a5b7a4b5a4b574b781b9a0b4a0b460b083b3a2b1a2b0a2807282bab296b9a2b062a832b296b9a292a032a06490a940b2a670a492a3a2538271a051a341a64071a4a754a154a05443514051) = box22706_4_gram10_run32 :=
  run_from_eq row22706Orientation.signs 32 10 0x21b881b7b187b296b1a5b7a4b5a4b574b781b9a0b4a0b460b083b3a2b1a2b0a2807282bab296b9a2b062a832b296b9a292a032a06490a940b2a670a492a3a2538271a051a341a64071a4a754a154a05443514051 box22706_4_gram10_run0_eq (box22706_4_gram10_run32_eq)

def box22706_4_gram10 : Tree 12 := .close 42 0x21b881b7b187b296b1a5b7a4b5a4b574b781b9a0b4a0b460b083b3a2b1a2b0a2807282bab296b9a2b062a832b296b9a292a032a06490a940b2a670a492a3a2538271a051a341a64071a4a754a154a05443514051
private theorem box22706_4_gram10_checked : box22706_4_gram10.checkToFrom row22706Orientation.signs (fun _ => false) box22706_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box22706_4_gram10_run (by decide +kernel)

def box22706_4_gram8 : Tree 12 := .split 5 0x32102153a05121505310 4 5 (79728315406943) box22706_4_gram9 box22706_4_gram10
private theorem box22706_4_gram8_checked : box22706_4_gram8.checkToFrom row22706Orientation.signs (fun _ => false) box22706_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box22706_4_gram8_run box22706_4_gram8_left_eq box22706_4_gram8_right_eq box22706_4_gram9_checked box22706_4_gram10_checked

def box22706_4_gram6 : Tree 12 := .split 2 0xa751a154 0 5 (184093320335662) box22706_4_gram7 box22706_4_gram8
private theorem box22706_4_gram6_checked : box22706_4_gram6.checkToFrom row22706Orientation.signs (fun _ => false) box22706_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box22706_4_gram6_run box22706_4_gram6_left_eq box22706_4_gram6_right_eq box22706_4_gram7_checked box22706_4_gram8_checked

private def box22706_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram5_right.bind (run row22706Orientation.signs 4 0xa7516490a1544051))).map Grid.toRows)
private def box22706_4_gram11_run0 : Option (Grid 12) := box22706_4_gram11_run0Rows.map Grid.ofRows
private theorem box22706_4_gram11_run0_eq : (box22706_4_gram5_right.bind (run row22706Orientation.signs 4 0xa7516490a1544051)) = box22706_4_gram11_run0 := by decide +kernel

private theorem box22706_4_gram11_run : box22706_4_gram5_right.bind (run row22706Orientation.signs 4 0xa7516490a1544051) = box22706_4_gram11_run0 :=
  box22706_4_gram11_run0_eq

private def box22706_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_4_gram11_run0 0 0 0 5 (184093320335662) false).map Grid.toRows)
private def box22706_4_gram11_left : Option (Grid 12) := box22706_4_gram11_leftRows.map Grid.ofRows
private theorem box22706_4_gram11_left_eq : splitChild? row22706Orientation.signs box22706_4_gram11_run0 0 0 0 5 (184093320335662) false = box22706_4_gram11_left := by decide +kernel

private def box22706_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_4_gram11_run0 0 0 0 5 (184093320335662) true).map Grid.toRows)
private def box22706_4_gram11_right : Option (Grid 12) := box22706_4_gram11_rightRows.map Grid.ofRows
private theorem box22706_4_gram11_right_eq : splitChild? row22706Orientation.signs box22706_4_gram11_run0 0 0 0 5 (184093320335662) true = box22706_4_gram11_right := by decide +kernel

private def box22706_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram11_left.bind (run row22706Orientation.signs 32 0xb48784b5b485847585b4b7a4b5a4a754b583b3a27532a321b4a0b46084303210b2a68475b083a2532153b3a2b062605285718051a321a640654021303210b2a671a4a754a2538571a751a3416490a6402130321071546052753273514351a051405185313250215065405310))).map Grid.toRows)
private def box22706_4_gram12_run0 : Option (Grid 12) := box22706_4_gram12_run0Rows.map Grid.ofRows
private theorem box22706_4_gram12_run0_eq : (box22706_4_gram11_left.bind (run row22706Orientation.signs 32 0xb48784b5b485847585b4b7a4b5a4a754b583b3a27532a321b4a0b46084303210b2a68475b083a2532153b3a2b062605285718051a321a640654021303210b2a671a4a754a2538571a751a3416490a6402130321071546052753273514351a051405185313250215065405310)) = box22706_4_gram12_run0 := by decide +kernel

private def box22706_4_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram12_run0.bind (run row22706Orientation.signs 22 0xb48784b5b485847585b4b7a4b5a4a754b583b3a27532a321b4a0b46084303210b2a68475b083a2532153b3a2))).map Grid.toRows)
private def box22706_4_gram12_run32 : Option (Grid 12) := box22706_4_gram12_run32Rows.map Grid.ofRows
private theorem box22706_4_gram12_run32_eq : (box22706_4_gram12_run0.bind (run row22706Orientation.signs 22 0xb48784b5b485847585b4b7a4b5a4a754b583b3a27532a321b4a0b46084303210b2a68475b083a2532153b3a2)) = box22706_4_gram12_run32 := by decide +kernel

private theorem box22706_4_gram12_run : box22706_4_gram11_left.bind (run row22706Orientation.signs 54 0xb48784b5b485847585b4b7a4b5a4a754b583b3a27532a321b4a0b46084303210b2a68475b083a2532153b3a2b062605285718051a321a640654021303210b2a671a4a754a2538571a751a3416490a6402130321071546052753273514351a051405185313250215065405310) = box22706_4_gram12_run32 :=
  run_from_eq row22706Orientation.signs 32 22 0xb48784b5b485847585b4b7a4b5a4a754b583b3a27532a321b4a0b46084303210b2a68475b083a2532153b3a2b062605285718051a321a640654021303210b2a671a4a754a2538571a751a3416490a6402130321071546052753273514351a051405185313250215065405310 box22706_4_gram12_run0_eq (box22706_4_gram12_run32_eq)

def box22706_4_gram12 : Tree 12 := .close 54 0xb48784b5b485847585b4b7a4b5a4a754b583b3a27532a321b4a0b46084303210b2a68475b083a2532153b3a2b062605285718051a321a640654021303210b2a671a4a754a2538571a751a3416490a6402130321071546052753273514351a051405185313250215065405310
private theorem box22706_4_gram12_checked : box22706_4_gram12.checkToFrom row22706Orientation.signs (fun _ => false) box22706_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box22706_4_gram12_run (by decide +kernel)

private def box22706_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram11_right.bind (run row22706Orientation.signs 6 0x215332102153a05121505310))).map Grid.toRows)
private def box22706_4_gram13_run0 : Option (Grid 12) := box22706_4_gram13_run0Rows.map Grid.ofRows
private theorem box22706_4_gram13_run0_eq : (box22706_4_gram11_right.bind (run row22706Orientation.signs 6 0x215332102153a05121505310)) = box22706_4_gram13_run0 := by decide +kernel

private theorem box22706_4_gram13_run : box22706_4_gram11_right.bind (run row22706Orientation.signs 6 0x215332102153a05121505310) = box22706_4_gram13_run0 :=
  box22706_4_gram13_run0_eq

private def box22706_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_4_gram13_run0 0 0 4 5 (102620451273531) false).map Grid.toRows)
private def box22706_4_gram13_left : Option (Grid 12) := box22706_4_gram13_leftRows.map Grid.ofRows
private theorem box22706_4_gram13_left_eq : splitChild? row22706Orientation.signs box22706_4_gram13_run0 0 0 4 5 (102620451273531) false = box22706_4_gram13_left := by decide +kernel

private def box22706_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_4_gram13_run0 0 0 4 5 (102620451273531) true).map Grid.toRows)
private def box22706_4_gram13_right : Option (Grid 12) := box22706_4_gram13_rightRows.map Grid.ofRows
private theorem box22706_4_gram13_right_eq : splitChild? row22706Orientation.signs box22706_4_gram13_run0 0 0 4 5 (102620451273531) true = box22706_4_gram13_right := by decide +kernel

private def box22706_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram13_left.bind (run row22706Orientation.signs 32 0x32b8b296b3a2b9a082bab296b064b083b3a2b9a0b4a0b29680b4b064b054b083b9a2b3a2b062b4a08430b296b4a5b583b083b9a2b5a2b3a28072b062a83292a0a940b2a670a4a2538271a051a341a64071a4a754a154a05443514051))).map Grid.toRows)
private def box22706_4_gram14_run0 : Option (Grid 12) := box22706_4_gram14_run0Rows.map Grid.ofRows
private theorem box22706_4_gram14_run0_eq : (box22706_4_gram13_left.bind (run row22706Orientation.signs 32 0x32b8b296b3a2b9a082bab296b064b083b3a2b9a0b4a0b29680b4b064b054b083b9a2b3a2b062b4a08430b296b4a5b583b083b9a2b5a2b3a28072b062a83292a0a940b2a670a4a2538271a051a341a64071a4a754a154a05443514051)) = box22706_4_gram14_run0 := by decide +kernel

private def box22706_4_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram14_run0.bind (run row22706Orientation.signs 14 0x32b8b296b3a2b9a082bab296b064b083b3a2b9a0b4a0b29680b4b064))).map Grid.toRows)
private def box22706_4_gram14_run32 : Option (Grid 12) := box22706_4_gram14_run32Rows.map Grid.ofRows
private theorem box22706_4_gram14_run32_eq : (box22706_4_gram14_run0.bind (run row22706Orientation.signs 14 0x32b8b296b3a2b9a082bab296b064b083b3a2b9a0b4a0b29680b4b064)) = box22706_4_gram14_run32 := by decide +kernel

private theorem box22706_4_gram14_run : box22706_4_gram13_left.bind (run row22706Orientation.signs 46 0x32b8b296b3a2b9a082bab296b064b083b3a2b9a0b4a0b29680b4b064b054b083b9a2b3a2b062b4a08430b296b4a5b583b083b9a2b5a2b3a28072b062a83292a0a940b2a670a4a2538271a051a341a64071a4a754a154a05443514051) = box22706_4_gram14_run32 :=
  run_from_eq row22706Orientation.signs 32 14 0x32b8b296b3a2b9a082bab296b064b083b3a2b9a0b4a0b29680b4b064b054b083b9a2b3a2b062b4a08430b296b4a5b583b083b9a2b5a2b3a28072b062a83292a0a940b2a670a4a2538271a051a341a64071a4a754a154a05443514051 box22706_4_gram14_run0_eq (box22706_4_gram14_run32_eq)

def box22706_4_gram14 : Tree 12 := .close 46 0x32b8b296b3a2b9a082bab296b064b083b3a2b9a0b4a0b29680b4b064b054b083b9a2b3a2b062b4a08430b296b4a5b583b083b9a2b5a2b3a28072b062a83292a0a940b2a670a4a2538271a051a341a64071a4a754a154a05443514051
private theorem box22706_4_gram14_checked : box22706_4_gram14.checkToFrom row22706Orientation.signs (fun _ => false) box22706_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box22706_4_gram14_run (by decide +kernel)

private def box22706_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_4_gram13_right.bind (run row22706Orientation.signs 32 0x32b8b296b3a2b9a0b296b064b9a0b4a0b4a5b583b083b3a28072b0628571827192a0a940b2a671a470a4a754a253a751a351a051a341a640a154a05443514051))).map Grid.toRows)
private def box22706_4_gram15_run0 : Option (Grid 12) := box22706_4_gram15_run0Rows.map Grid.ofRows
private theorem box22706_4_gram15_run0_eq : (box22706_4_gram13_right.bind (run row22706Orientation.signs 32 0x32b8b296b3a2b9a0b296b064b9a0b4a0b4a5b583b083b3a28072b0628571827192a0a940b2a671a470a4a754a253a751a351a051a341a640a154a05443514051)) = box22706_4_gram15_run0 := by decide +kernel

private theorem box22706_4_gram15_run : box22706_4_gram13_right.bind (run row22706Orientation.signs 32 0x32b8b296b3a2b9a0b296b064b9a0b4a0b4a5b583b083b3a28072b0628571827192a0a940b2a671a470a4a754a253a751a351a051a341a640a154a05443514051) = box22706_4_gram15_run0 :=
  box22706_4_gram15_run0_eq

def box22706_4_gram15 : Tree 12 := .close 32 0x32b8b296b3a2b9a0b296b064b9a0b4a0b4a5b583b083b3a28072b0628571827192a0a940b2a671a470a4a754a253a751a351a051a341a640a154a05443514051
private theorem box22706_4_gram15_checked : box22706_4_gram15.checkToFrom row22706Orientation.signs (fun _ => false) box22706_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box22706_4_gram15_run (by decide +kernel)

def box22706_4_gram13 : Tree 12 := .split 6 0x215332102153a05121505310 4 5 (102620451273531) box22706_4_gram14 box22706_4_gram15
private theorem box22706_4_gram13_checked : box22706_4_gram13.checkToFrom row22706Orientation.signs (fun _ => false) box22706_4_gram11_right = true :=
  Tree.checkToFrom_split_eq box22706_4_gram13_run box22706_4_gram13_left_eq box22706_4_gram13_right_eq box22706_4_gram14_checked box22706_4_gram15_checked

def box22706_4_gram11 : Tree 12 := .split 4 0xa7516490a1544051 0 5 (184093320335662) box22706_4_gram12 box22706_4_gram13
private theorem box22706_4_gram11_checked : box22706_4_gram11.checkToFrom row22706Orientation.signs (fun _ => false) box22706_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box22706_4_gram11_run box22706_4_gram11_left_eq box22706_4_gram11_right_eq box22706_4_gram12_checked box22706_4_gram13_checked

def box22706_4_gram5 : Tree 12 := .split 0 0x0 4 5 (91174383340237) box22706_4_gram6 box22706_4_gram11
private theorem box22706_4_gram5_checked : box22706_4_gram5.checkToFrom row22706Orientation.signs (fun _ => false) box22706_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box22706_4_gram5_run box22706_4_gram5_left_eq box22706_4_gram5_right_eq box22706_4_gram6_checked box22706_4_gram11_checked

def box22706_4_gram3 : Tree 12 := .split 1 0xa154 0 5 (162551577998148) box22706_4_gram4 box22706_4_gram5
private theorem box22706_4_gram3_checked : box22706_4_gram3.checkToFrom row22706Orientation.signs (fun _ => false) box22706_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box22706_4_gram3_run box22706_4_gram3_left_eq box22706_4_gram3_right_eq box22706_4_gram4_checked box22706_4_gram5_checked

def box22706_4_gram1 : Tree 12 := .split 7 0x5021213032102153213032102153 4 5 (68282247473649) box22706_4_gram2 box22706_4_gram3
theorem box22706_4_gram1_checked : box22706_4_gram1.checkToFrom row22706Orientation.signs (fun _ => false) box22706_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box22706_4_gram1_run box22706_4_gram1_left_eq box22706_4_gram1_right_eq box22706_4_gram2_checked box22706_4_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
