module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box07.Bounds

/-! # Gram checks for row 30312 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30312_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_7_gram3_left.bind (run row30312Orientation.signs 3 0xb27665717651))).map Grid.toRows)
private def box30312_7_gram4_run0 : Option (Grid 12) := box30312_7_gram4_run0Rows.map Grid.ofRows
private theorem box30312_7_gram4_run0_eq : (box30312_7_gram3_left.bind (run row30312Orientation.signs 3 0xb27665717651)) = box30312_7_gram4_run0 := by decide +kernel

private theorem box30312_7_gram4_run : box30312_7_gram3_left.bind (run row30312Orientation.signs 3 0xb27665717651) = box30312_7_gram4_run0 :=
  box30312_7_gram4_run0_eq

private def box30312_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_7_gram4_run0 0 0 5 11 (-67263995620297) false).map Grid.toRows)
private def box30312_7_gram4_left : Option (Grid 12) := box30312_7_gram4_leftRows.map Grid.ofRows
private theorem box30312_7_gram4_left_eq : splitChild? row30312Orientation.signs box30312_7_gram4_run0 0 0 5 11 (-67263995620297) false = box30312_7_gram4_left := by decide +kernel

private def box30312_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_7_gram4_run0 0 0 5 11 (-67263995620297) true).map Grid.toRows)
private def box30312_7_gram4_right : Option (Grid 12) := box30312_7_gram4_rightRows.map Grid.ofRows
private theorem box30312_7_gram4_right_eq : splitChild? row30312Orientation.signs box30312_7_gram4_run0 0 0 5 11 (-67263995620297) true = box30312_7_gram4_right := by decide +kernel

private theorem box30312_7_gram5_run : box30312_7_gram4_left.bind (run row30312Orientation.signs 0 0x0) = box30312_7_gram4_left :=
  run_from_zero row30312Orientation.signs 0 box30312_7_gram4_left

private def box30312_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_7_gram4_left 0 0 1 6 (-68336024451890) false).map Grid.toRows)
private def box30312_7_gram5_left : Option (Grid 12) := box30312_7_gram5_leftRows.map Grid.ofRows
private theorem box30312_7_gram5_left_eq : splitChild? row30312Orientation.signs box30312_7_gram4_left 0 0 1 6 (-68336024451890) false = box30312_7_gram5_left := by decide +kernel

private def box30312_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_7_gram4_left 0 0 1 6 (-68336024451890) true).map Grid.toRows)
private def box30312_7_gram5_right : Option (Grid 12) := box30312_7_gram5_rightRows.map Grid.ofRows
private theorem box30312_7_gram5_right_eq : splitChild? row30312Orientation.signs box30312_7_gram4_left 0 0 1 6 (-68336024451890) true = box30312_7_gram5_right := by decide +kernel

private def box30312_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_7_gram5_left.bind (run row30312Orientation.signs 5 0xa6526571a26571656571))).map Grid.toRows)
private def box30312_7_gram6_run0 : Option (Grid 12) := box30312_7_gram6_run0Rows.map Grid.ofRows
private theorem box30312_7_gram6_run0_eq : (box30312_7_gram5_left.bind (run row30312Orientation.signs 5 0xa6526571a26571656571)) = box30312_7_gram6_run0 := by decide +kernel

private theorem box30312_7_gram6_run : box30312_7_gram5_left.bind (run row30312Orientation.signs 5 0xa6526571a26571656571) = box30312_7_gram6_run0 :=
  box30312_7_gram6_run0_eq

def box30312_7_gram6 : Tree 12 := .close 5 0xa6526571a26571656571
private theorem box30312_7_gram6_checked : box30312_7_gram6.checkToFrom row30312Orientation.signs (fun _ => false) box30312_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box30312_7_gram6_run (by decide +kernel)

private theorem box30312_7_gram7_run : box30312_7_gram5_right.bind (run row30312Orientation.signs 0 0x0) = box30312_7_gram5_right :=
  run_from_zero row30312Orientation.signs 0 box30312_7_gram5_right

private def box30312_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_7_gram5_right 0 0 5 6 (55947056032691) false).map Grid.toRows)
private def box30312_7_gram7_left : Option (Grid 12) := box30312_7_gram7_leftRows.map Grid.ofRows
private theorem box30312_7_gram7_left_eq : splitChild? row30312Orientation.signs box30312_7_gram5_right 0 0 5 6 (55947056032691) false = box30312_7_gram7_left := by decide +kernel

private def box30312_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_7_gram5_right 0 0 5 6 (55947056032691) true).map Grid.toRows)
private def box30312_7_gram7_right : Option (Grid 12) := box30312_7_gram7_rightRows.map Grid.ofRows
private theorem box30312_7_gram7_right_eq : splitChild? row30312Orientation.signs box30312_7_gram5_right 0 0 5 6 (55947056032691) true = box30312_7_gram7_right := by decide +kernel

private def box30312_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_7_gram7_left.bind (run row30312Orientation.signs 1 0xa652))).map Grid.toRows)
private def box30312_7_gram8_run0 : Option (Grid 12) := box30312_7_gram8_run0Rows.map Grid.ofRows
private theorem box30312_7_gram8_run0_eq : (box30312_7_gram7_left.bind (run row30312Orientation.signs 1 0xa652)) = box30312_7_gram8_run0 := by decide +kernel

private theorem box30312_7_gram8_run : box30312_7_gram7_left.bind (run row30312Orientation.signs 1 0xa652) = box30312_7_gram8_run0 :=
  box30312_7_gram8_run0_eq

def box30312_7_gram8 : Tree 12 := .close 1 0xa652
private theorem box30312_7_gram8_checked : box30312_7_gram8.checkToFrom row30312Orientation.signs (fun _ => false) box30312_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box30312_7_gram8_run (by decide +kernel)

private def box30312_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_7_gram7_right.bind (run row30312Orientation.signs 32 0x96ba74b9b2a9b4a676b16471ba6174b9b4a6b19576b16471b56174b9a498b4a6b195647174b9b4a676b190a16471b56174b9b4a6b195217598a4a09276b190a1a4916471b561975174b9b4a672a5b195a9759175a2657165a09265716471a761b561975174b9a498b4a6b1959175a265b165716598a490a1a491657164717492a0924271ba61b561975174514251327074b9b4a964a9a49872a5b195a9759175a2657165216598a4a05296a190a1a49154916571a761a0615061975176519051917561757165))).map Grid.toRows)
private def box30312_7_gram9_run0 : Option (Grid 12) := box30312_7_gram9_run0Rows.map Grid.ofRows
private theorem box30312_7_gram9_run0_eq : (box30312_7_gram7_right.bind (run row30312Orientation.signs 32 0x96ba74b9b2a9b4a676b16471ba6174b9b4a6b19576b16471b56174b9a498b4a6b195647174b9b4a676b190a16471b56174b9b4a6b195217598a4a09276b190a1a4916471b561975174b9b4a672a5b195a9759175a2657165a09265716471a761b561975174b9a498b4a6b1959175a265b165716598a490a1a491657164717492a0924271ba61b561975174514251327074b9b4a964a9a49872a5b195a9759175a2657165216598a4a05296a190a1a49154916571a761a0615061975176519051917561757165)) = box30312_7_gram9_run0 := by decide +kernel

private def box30312_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_7_gram9_run0.bind (run row30312Orientation.signs 32 0x96ba74b9b2a9b4a676b16471ba6174b9b4a6b19576b16471b56174b9a498b4a6b195647174b9b4a676b190a16471b56174b9b4a6b195217598a4a09276b190a1a4916471b561975174b9b4a672a5b195a9759175a2657165a09265716471a761b561975174b9a498b4a6b1959175a265b165716598a490a1a491657164717492a0924271ba61))).map Grid.toRows)
private def box30312_7_gram9_run32 : Option (Grid 12) := box30312_7_gram9_run32Rows.map Grid.ofRows
private theorem box30312_7_gram9_run32_eq : (box30312_7_gram9_run0.bind (run row30312Orientation.signs 32 0x96ba74b9b2a9b4a676b16471ba6174b9b4a6b19576b16471b56174b9a498b4a6b195647174b9b4a676b190a16471b56174b9b4a6b195217598a4a09276b190a1a4916471b561975174b9b4a672a5b195a9759175a2657165a09265716471a761b561975174b9a498b4a6b1959175a265b165716598a490a1a491657164717492a0924271ba61)) = box30312_7_gram9_run32 := by decide +kernel

private def box30312_7_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_7_gram9_run32.bind (run row30312Orientation.signs 32 0x96ba74b9b2a9b4a676b16471ba6174b9b4a6b19576b16471b56174b9a498b4a6b195647174b9b4a676b190a16471b56174b9b4a6b195217598a4a09276b190a1a4916471b561))).map Grid.toRows)
private def box30312_7_gram9_run64 : Option (Grid 12) := box30312_7_gram9_run64Rows.map Grid.ofRows
private theorem box30312_7_gram9_run64_eq : (box30312_7_gram9_run32.bind (run row30312Orientation.signs 32 0x96ba74b9b2a9b4a676b16471ba6174b9b4a6b19576b16471b56174b9a498b4a6b195647174b9b4a676b190a16471b56174b9b4a6b195217598a4a09276b190a1a4916471b561)) = box30312_7_gram9_run64 := by decide +kernel

private def box30312_7_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_7_gram9_run64.bind (run row30312Orientation.signs 3 0x96ba74b9b2a9))).map Grid.toRows)
private def box30312_7_gram9_run96 : Option (Grid 12) := box30312_7_gram9_run96Rows.map Grid.ofRows
private theorem box30312_7_gram9_run96_eq : (box30312_7_gram9_run64.bind (run row30312Orientation.signs 3 0x96ba74b9b2a9)) = box30312_7_gram9_run96 := by decide +kernel

private theorem box30312_7_gram9_run : box30312_7_gram7_right.bind (run row30312Orientation.signs 99 0x96ba74b9b2a9b4a676b16471ba6174b9b4a6b19576b16471b56174b9a498b4a6b195647174b9b4a676b190a16471b56174b9b4a6b195217598a4a09276b190a1a4916471b561975174b9b4a672a5b195a9759175a2657165a09265716471a761b561975174b9a498b4a6b1959175a265b165716598a490a1a491657164717492a0924271ba61b561975174514251327074b9b4a964a9a49872a5b195a9759175a2657165216598a4a05296a190a1a49154916571a761a0615061975176519051917561757165) = box30312_7_gram9_run96 :=
  run_from_eq row30312Orientation.signs 32 67 0x96ba74b9b2a9b4a676b16471ba6174b9b4a6b19576b16471b56174b9a498b4a6b195647174b9b4a676b190a16471b56174b9b4a6b195217598a4a09276b190a1a4916471b561975174b9b4a672a5b195a9759175a2657165a09265716471a761b561975174b9a498b4a6b1959175a265b165716598a490a1a491657164717492a0924271ba61b561975174514251327074b9b4a964a9a49872a5b195a9759175a2657165216598a4a05296a190a1a49154916571a761a0615061975176519051917561757165 box30312_7_gram9_run0_eq (run_from_eq row30312Orientation.signs 32 35 0x96ba74b9b2a9b4a676b16471ba6174b9b4a6b19576b16471b56174b9a498b4a6b195647174b9b4a676b190a16471b56174b9b4a6b195217598a4a09276b190a1a4916471b561975174b9b4a672a5b195a9759175a2657165a09265716471a761b561975174b9a498b4a6b1959175a265b165716598a490a1a491657164717492a0924271ba61 box30312_7_gram9_run32_eq (run_from_eq row30312Orientation.signs 32 3 0x96ba74b9b2a9b4a676b16471ba6174b9b4a6b19576b16471b56174b9a498b4a6b195647174b9b4a676b190a16471b56174b9b4a6b195217598a4a09276b190a1a4916471b561 box30312_7_gram9_run64_eq (box30312_7_gram9_run96_eq)))

private def box30312_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_7_gram9_run96 0 0 5 11 (-88379536698764) false).map Grid.toRows)
private def box30312_7_gram9_left : Option (Grid 12) := box30312_7_gram9_leftRows.map Grid.ofRows
private theorem box30312_7_gram9_left_eq : splitChild? row30312Orientation.signs box30312_7_gram9_run96 0 0 5 11 (-88379536698764) false = box30312_7_gram9_left := by decide +kernel

private def box30312_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_7_gram9_run96 0 0 5 11 (-88379536698764) true).map Grid.toRows)
private def box30312_7_gram9_right : Option (Grid 12) := box30312_7_gram9_rightRows.map Grid.ofRows
private theorem box30312_7_gram9_right_eq : splitChild? row30312Orientation.signs box30312_7_gram9_run96 0 0 5 11 (-88379536698764) true = box30312_7_gram9_right := by decide +kernel

private def box30312_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_7_gram9_left.bind (run row30312Orientation.signs 3 0x51b991b7b165))).map Grid.toRows)
private def box30312_7_gram10_run0 : Option (Grid 12) := box30312_7_gram10_run0Rows.map Grid.ofRows
private theorem box30312_7_gram10_run0_eq : (box30312_7_gram9_left.bind (run row30312Orientation.signs 3 0x51b991b7b165)) = box30312_7_gram10_run0 := by decide +kernel

private theorem box30312_7_gram10_run : box30312_7_gram9_left.bind (run row30312Orientation.signs 3 0x51b991b7b165) = box30312_7_gram10_run0 :=
  box30312_7_gram10_run0_eq

def box30312_7_gram10 : Tree 12 := .close 3 0x51b991b7b165
private theorem box30312_7_gram10_checked : box30312_7_gram10.checkToFrom row30312Orientation.signs (fun _ => false) box30312_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box30312_7_gram10_run (by decide +kernel)

private def box30312_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_7_gram9_right.bind (run row30312Orientation.signs 32 0x74327461321043a821b642a6a475a3847483a39243829372437231728742873276b182b16471b2714271b8617461321086ba82ba74b954b943a8a498a4b6b8a6b4a682a6b2764276317621758694819461949864a3929372637276b16471ba61b861b451321096ba81ba74b954b9b8a9a49821b6b8a6b4a6b276317696b572a5a9759175b265a265b1657165869481949864637276b165b16471b271ba61b451329074b954b993b721b6b4a6a7b597b596b5a1b5b1958694b3726471))).map Grid.toRows)
private def box30312_7_gram11_run0 : Option (Grid 12) := box30312_7_gram11_run0Rows.map Grid.ofRows
private theorem box30312_7_gram11_run0_eq : (box30312_7_gram9_right.bind (run row30312Orientation.signs 32 0x74327461321043a821b642a6a475a3847483a39243829372437231728742873276b182b16471b2714271b8617461321086ba82ba74b954b943a8a498a4b6b8a6b4a682a6b2764276317621758694819461949864a3929372637276b16471ba61b861b451321096ba81ba74b954b9b8a9a49821b6b8a6b4a6b276317696b572a5a9759175b265a265b1657165869481949864637276b165b16471b271ba61b451329074b954b993b721b6b4a6a7b597b596b5a1b5b1958694b3726471)) = box30312_7_gram11_run0 := by decide +kernel

private def box30312_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_7_gram11_run0.bind (run row30312Orientation.signs 32 0x74327461321043a821b642a6a475a3847483a39243829372437231728742873276b182b16471b2714271b8617461321086ba82ba74b954b943a8a498a4b6b8a6b4a682a6b2764276317621758694819461949864a3929372637276b16471ba61b861b451321096ba81ba74b954b9b8a9a49821b6b8a6b4a6b2763176))).map Grid.toRows)
private def box30312_7_gram11_run32 : Option (Grid 12) := box30312_7_gram11_run32Rows.map Grid.ofRows
private theorem box30312_7_gram11_run32_eq : (box30312_7_gram11_run0.bind (run row30312Orientation.signs 32 0x74327461321043a821b642a6a475a3847483a39243829372437231728742873276b182b16471b2714271b8617461321086ba82ba74b954b943a8a498a4b6b8a6b4a682a6b2764276317621758694819461949864a3929372637276b16471ba61b861b451321096ba81ba74b954b9b8a9a49821b6b8a6b4a6b2763176)) = box30312_7_gram11_run32 := by decide +kernel

private def box30312_7_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_7_gram11_run32.bind (run row30312Orientation.signs 30 0x74327461321043a821b642a6a475a3847483a39243829372437231728742873276b182b16471b2714271b8617461321086ba82ba74b954b943a8a498))).map Grid.toRows)
private def box30312_7_gram11_run64 : Option (Grid 12) := box30312_7_gram11_run64Rows.map Grid.ofRows
private theorem box30312_7_gram11_run64_eq : (box30312_7_gram11_run32.bind (run row30312Orientation.signs 30 0x74327461321043a821b642a6a475a3847483a39243829372437231728742873276b182b16471b2714271b8617461321086ba82ba74b954b943a8a498)) = box30312_7_gram11_run64 := by decide +kernel

private theorem box30312_7_gram11_run : box30312_7_gram9_right.bind (run row30312Orientation.signs 94 0x74327461321043a821b642a6a475a3847483a39243829372437231728742873276b182b16471b2714271b8617461321086ba82ba74b954b943a8a498a4b6b8a6b4a682a6b2764276317621758694819461949864a3929372637276b16471ba61b861b451321096ba81ba74b954b9b8a9a49821b6b8a6b4a6b276317696b572a5a9759175b265a265b1657165869481949864637276b165b16471b271ba61b451329074b954b993b721b6b4a6a7b597b596b5a1b5b1958694b3726471) = box30312_7_gram11_run64 :=
  run_from_eq row30312Orientation.signs 32 62 0x74327461321043a821b642a6a475a3847483a39243829372437231728742873276b182b16471b2714271b8617461321086ba82ba74b954b943a8a498a4b6b8a6b4a682a6b2764276317621758694819461949864a3929372637276b16471ba61b861b451321096ba81ba74b954b9b8a9a49821b6b8a6b4a6b276317696b572a5a9759175b265a265b1657165869481949864637276b165b16471b271ba61b451329074b954b993b721b6b4a6a7b597b596b5a1b5b1958694b3726471 box30312_7_gram11_run0_eq (run_from_eq row30312Orientation.signs 32 30 0x74327461321043a821b642a6a475a3847483a39243829372437231728742873276b182b16471b2714271b8617461321086ba82ba74b954b943a8a498a4b6b8a6b4a682a6b2764276317621758694819461949864a3929372637276b16471ba61b861b451321096ba81ba74b954b9b8a9a49821b6b8a6b4a6b2763176 box30312_7_gram11_run32_eq (box30312_7_gram11_run64_eq))

def box30312_7_gram11 : Tree 12 := .close 94 0x74327461321043a821b642a6a475a3847483a39243829372437231728742873276b182b16471b2714271b8617461321086ba82ba74b954b943a8a498a4b6b8a6b4a682a6b2764276317621758694819461949864a3929372637276b16471ba61b861b451321096ba81ba74b954b9b8a9a49821b6b8a6b4a6b276317696b572a5a9759175b265a265b1657165869481949864637276b165b16471b271ba61b451329074b954b993b721b6b4a6a7b597b596b5a1b5b1958694b3726471
private theorem box30312_7_gram11_checked : box30312_7_gram11.checkToFrom row30312Orientation.signs (fun _ => false) box30312_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box30312_7_gram11_run (by decide +kernel)

def box30312_7_gram9 : Tree 12 := .split 99 0x96ba74b9b2a9b4a676b16471ba6174b9b4a6b19576b16471b56174b9a498b4a6b195647174b9b4a676b190a16471b56174b9b4a6b195217598a4a09276b190a1a4916471b561975174b9b4a672a5b195a9759175a2657165a09265716471a761b561975174b9a498b4a6b1959175a265b165716598a490a1a491657164717492a0924271ba61b561975174514251327074b9b4a964a9a49872a5b195a9759175a2657165216598a4a05296a190a1a49154916571a761a0615061975176519051917561757165 5 11 (-88379536698764) box30312_7_gram10 box30312_7_gram11
private theorem box30312_7_gram9_checked : box30312_7_gram9.checkToFrom row30312Orientation.signs (fun _ => false) box30312_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box30312_7_gram9_run box30312_7_gram9_left_eq box30312_7_gram9_right_eq box30312_7_gram10_checked box30312_7_gram11_checked

def box30312_7_gram7 : Tree 12 := .split 0 0x0 5 6 (55947056032691) box30312_7_gram8 box30312_7_gram9
private theorem box30312_7_gram7_checked : box30312_7_gram7.checkToFrom row30312Orientation.signs (fun _ => false) box30312_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box30312_7_gram7_run box30312_7_gram7_left_eq box30312_7_gram7_right_eq box30312_7_gram8_checked box30312_7_gram9_checked

def box30312_7_gram5 : Tree 12 := .split 0 0x0 1 6 (-68336024451890) box30312_7_gram6 box30312_7_gram7
private theorem box30312_7_gram5_checked : box30312_7_gram5.checkToFrom row30312Orientation.signs (fun _ => false) box30312_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box30312_7_gram5_run box30312_7_gram5_left_eq box30312_7_gram5_right_eq box30312_7_gram6_checked box30312_7_gram7_checked

private def box30312_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_7_gram4_right.bind (run row30312Orientation.signs 29 0xa2b5a26565b265b1b2a1ba21b59721b6b27697b576b5a1b5a265a1b2b1a265b1a2b176a1b2a1b59797b5a1b561b5ba75b165b59721b697b5b175))).map Grid.toRows)
private def box30312_7_gram12_run0 : Option (Grid 12) := box30312_7_gram12_run0Rows.map Grid.ofRows
private theorem box30312_7_gram12_run0_eq : (box30312_7_gram4_right.bind (run row30312Orientation.signs 29 0xa2b5a26565b265b1b2a1ba21b59721b6b27697b576b5a1b5a265a1b2b1a265b1a2b176a1b2a1b59797b5a1b561b5ba75b165b59721b697b5b175)) = box30312_7_gram12_run0 := by decide +kernel

private theorem box30312_7_gram12_run : box30312_7_gram4_right.bind (run row30312Orientation.signs 29 0xa2b5a26565b265b1b2a1ba21b59721b6b27697b576b5a1b5a265a1b2b1a265b1a2b176a1b2a1b59797b5a1b561b5ba75b165b59721b697b5b175) = box30312_7_gram12_run0 :=
  box30312_7_gram12_run0_eq

def box30312_7_gram12 : Tree 12 := .close 29 0xa2b5a26565b265b1b2a1ba21b59721b6b27697b576b5a1b5a265a1b2b1a265b1a2b176a1b2a1b59797b5a1b561b5ba75b165b59721b697b5b175
private theorem box30312_7_gram12_checked : box30312_7_gram12.checkToFrom row30312Orientation.signs (fun _ => false) box30312_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box30312_7_gram12_run (by decide +kernel)

def box30312_7_gram4 : Tree 12 := .split 3 0xb27665717651 5 11 (-67263995620297) box30312_7_gram5 box30312_7_gram12
theorem box30312_7_gram4_checked : box30312_7_gram4.checkToFrom row30312Orientation.signs (fun _ => false) box30312_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box30312_7_gram4_run box30312_7_gram4_left_eq box30312_7_gram4_right_eq box30312_7_gram5_checked box30312_7_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
