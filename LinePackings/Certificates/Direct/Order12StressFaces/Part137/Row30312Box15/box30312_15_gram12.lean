module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box15.Bounds

/-! # Gram checks for row 30312 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30312_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram11_left.bind (run row30312Orientation.signs 12 0x31202175b3723270b4a964a9b2a942a972a5a975ba61a761))).map Grid.toRows)
private def box30312_15_gram12_run0 : Option (Grid 12) := box30312_15_gram12_run0Rows.map Grid.ofRows
private theorem box30312_15_gram12_run0_eq : (box30312_15_gram11_left.bind (run row30312Orientation.signs 12 0x31202175b3723270b4a964a9b2a942a972a5a975ba61a761)) = box30312_15_gram12_run0 := by decide +kernel

private theorem box30312_15_gram12_run : box30312_15_gram11_left.bind (run row30312Orientation.signs 12 0x31202175b3723270b4a964a9b2a942a972a5a975ba61a761) = box30312_15_gram12_run0 :=
  box30312_15_gram12_run0_eq

private def box30312_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram12_run0 0 0 5 11 (-93031908571022) false).map Grid.toRows)
private def box30312_15_gram12_left : Option (Grid 12) := box30312_15_gram12_leftRows.map Grid.ofRows
private theorem box30312_15_gram12_left_eq : splitChild? row30312Orientation.signs box30312_15_gram12_run0 0 0 5 11 (-93031908571022) false = box30312_15_gram12_left := by decide +kernel

private def box30312_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram12_run0 0 0 5 11 (-93031908571022) true).map Grid.toRows)
private def box30312_15_gram12_right : Option (Grid 12) := box30312_15_gram12_rightRows.map Grid.ofRows
private theorem box30312_15_gram12_right_eq : splitChild? row30312Orientation.signs box30312_15_gram12_run0 0 0 5 11 (-93031908571022) true = box30312_15_gram12_right := by decide +kernel

private def box30312_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram12_left.bind (run row30312Orientation.signs 32 0x43a8a475a384a493a483a3929372437297429342743254b943a87492a392b471a4714271a761a3617492937274324271321043a8317692a572a571a5a9757492a3929372637274324271a761a36193413120321043a831767492a39243929372637276b1a491427131203210317672a571a521a57195a975637276b1321074b993b731b7a7b597b5a1b591b5b1a5b195))).map Grid.toRows)
private def box30312_15_gram13_run0 : Option (Grid 12) := box30312_15_gram13_run0Rows.map Grid.ofRows
private theorem box30312_15_gram13_run0_eq : (box30312_15_gram12_left.bind (run row30312Orientation.signs 32 0x43a8a475a384a493a483a3929372437297429342743254b943a87492a392b471a4714271a761a3617492937274324271321043a8317692a572a571a5a9757492a3929372637274324271a761a36193413120321043a831767492a39243929372637276b1a491427131203210317672a571a521a57195a975637276b1321074b993b731b7a7b597b5a1b591b5b1a5b195)) = box30312_15_gram13_run0 := by decide +kernel

private def box30312_15_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram13_run0.bind (run row30312Orientation.signs 32 0x43a8a475a384a493a483a3929372437297429342743254b943a87492a392b471a4714271a761a3617492937274324271321043a8317692a572a571a5a9757492a3929372637274324271a761a3619341))).map Grid.toRows)
private def box30312_15_gram13_run32 : Option (Grid 12) := box30312_15_gram13_run32Rows.map Grid.ofRows
private theorem box30312_15_gram13_run32_eq : (box30312_15_gram13_run0.bind (run row30312Orientation.signs 32 0x43a8a475a384a493a483a3929372437297429342743254b943a87492a392b471a4714271a761a3617492937274324271321043a8317692a572a571a5a9757492a3929372637274324271a761a3619341)) = box30312_15_gram13_run32 := by decide +kernel

private def box30312_15_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram13_run32.bind (run row30312Orientation.signs 8 0x43a8a475a384a493a483a39293724372))).map Grid.toRows)
private def box30312_15_gram13_run64 : Option (Grid 12) := box30312_15_gram13_run64Rows.map Grid.ofRows
private theorem box30312_15_gram13_run64_eq : (box30312_15_gram13_run32.bind (run row30312Orientation.signs 8 0x43a8a475a384a493a483a39293724372)) = box30312_15_gram13_run64 := by decide +kernel

private theorem box30312_15_gram13_run : box30312_15_gram12_left.bind (run row30312Orientation.signs 72 0x43a8a475a384a493a483a3929372437297429342743254b943a87492a392b471a4714271a761a3617492937274324271321043a8317692a572a571a5a9757492a3929372637274324271a761a36193413120321043a831767492a39243929372637276b1a491427131203210317672a571a521a57195a975637276b1321074b993b731b7a7b597b5a1b591b5b1a5b195) = box30312_15_gram13_run64 :=
  run_from_eq row30312Orientation.signs 32 40 0x43a8a475a384a493a483a3929372437297429342743254b943a87492a392b471a4714271a761a3617492937274324271321043a8317692a572a571a5a9757492a3929372637274324271a761a36193413120321043a831767492a39243929372637276b1a491427131203210317672a571a521a57195a975637276b1321074b993b731b7a7b597b5a1b591b5b1a5b195 box30312_15_gram13_run0_eq (run_from_eq row30312Orientation.signs 32 8 0x43a8a475a384a493a483a3929372437297429342743254b943a87492a392b471a4714271a761a3617492937274324271321043a8317692a572a571a5a9757492a3929372637274324271a761a3619341 box30312_15_gram13_run32_eq (box30312_15_gram13_run64_eq))

def box30312_15_gram13 : Tree 12 := .close 72 0x43a8a475a384a493a483a3929372437297429342743254b943a87492a392b471a4714271a761a3617492937274324271321043a8317692a572a571a5a9757492a3929372637274324271a761a36193413120321043a831767492a39243929372637276b1a491427131203210317672a571a521a57195a975637276b1321074b993b731b7a7b597b5a1b591b5b1a5b195
private theorem box30312_15_gram13_checked : box30312_15_gram13.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box30312_15_gram13_run (by decide +kernel)

private def box30312_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram12_right.bind (run row30312Orientation.signs 12 0xa09290a1b2a991a5a975a09290a174b9a7b597b5a1b5b195))).map Grid.toRows)
private def box30312_15_gram14_run0 : Option (Grid 12) := box30312_15_gram14_run0Rows.map Grid.ofRows
private theorem box30312_15_gram14_run0_eq : (box30312_15_gram12_right.bind (run row30312Orientation.signs 12 0xa09290a1b2a991a5a975a09290a174b9a7b597b5a1b5b195)) = box30312_15_gram14_run0 := by decide +kernel

private theorem box30312_15_gram14_run : box30312_15_gram12_right.bind (run row30312Orientation.signs 12 0xa09290a1b2a991a5a975a09290a174b9a7b597b5a1b5b195) = box30312_15_gram14_run0 :=
  box30312_15_gram14_run0_eq

private def box30312_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram14_run0 0 0 5 6 (63731853404595) false).map Grid.toRows)
private def box30312_15_gram14_left : Option (Grid 12) := box30312_15_gram14_leftRows.map Grid.ofRows
private theorem box30312_15_gram14_left_eq : splitChild? row30312Orientation.signs box30312_15_gram14_run0 0 0 5 6 (63731853404595) false = box30312_15_gram14_left := by decide +kernel

private def box30312_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram14_run0 0 0 5 6 (63731853404595) true).map Grid.toRows)
private def box30312_15_gram14_right : Option (Grid 12) := box30312_15_gram14_rightRows.map Grid.ofRows
private theorem box30312_15_gram14_right_eq : splitChild? row30312Orientation.signs box30312_15_gram14_run0 0 0 5 6 (63731853404595) true = box30312_15_gram14_right := by decide +kernel

private def box30312_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram14_left.bind (run row30312Orientation.signs 1 0xa652))).map Grid.toRows)
private def box30312_15_gram15_run0 : Option (Grid 12) := box30312_15_gram15_run0Rows.map Grid.ofRows
private theorem box30312_15_gram15_run0_eq : (box30312_15_gram14_left.bind (run row30312Orientation.signs 1 0xa652)) = box30312_15_gram15_run0 := by decide +kernel

private theorem box30312_15_gram15_run : box30312_15_gram14_left.bind (run row30312Orientation.signs 1 0xa652) = box30312_15_gram15_run0 :=
  box30312_15_gram15_run0_eq

def box30312_15_gram15 : Tree 12 := .close 1 0xa652
private theorem box30312_15_gram15_checked : box30312_15_gram15.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box30312_15_gram15_run (by decide +kernel)

private def box30312_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram14_right.bind (run row30312Orientation.signs 12 0x329093b72175b37290a172a5a9759175a765a265b1657165))).map Grid.toRows)
private def box30312_15_gram16_run0 : Option (Grid 12) := box30312_15_gram16_run0Rows.map Grid.ofRows
private theorem box30312_15_gram16_run0_eq : (box30312_15_gram14_right.bind (run row30312Orientation.signs 12 0x329093b72175b37290a172a5a9759175a765a265b1657165)) = box30312_15_gram16_run0 := by decide +kernel

private theorem box30312_15_gram16_run : box30312_15_gram14_right.bind (run row30312Orientation.signs 12 0x329093b72175b37290a172a5a9759175a765a265b1657165) = box30312_15_gram16_run0 :=
  box30312_15_gram16_run0_eq

private def box30312_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram16_run0 0 0 1 6 (-2296761606749) false).map Grid.toRows)
private def box30312_15_gram16_left : Option (Grid 12) := box30312_15_gram16_leftRows.map Grid.ofRows
private theorem box30312_15_gram16_left_eq : splitChild? row30312Orientation.signs box30312_15_gram16_run0 0 0 1 6 (-2296761606749) false = box30312_15_gram16_left := by decide +kernel

private def box30312_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram16_run0 0 0 1 6 (-2296761606749) true).map Grid.toRows)
private def box30312_15_gram16_right : Option (Grid 12) := box30312_15_gram16_rightRows.map Grid.ofRows
private theorem box30312_15_gram16_right_eq : splitChild? row30312Orientation.signs box30312_15_gram16_run0 0 0 1 6 (-2296761606749) true = box30312_15_gram16_right := by decide +kernel

private def box30312_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram16_left.bind (run row30312Orientation.signs 31 0xb4a66471749242713176749263724271321031767492637242713210a498317698a47492a498b27698a4637276b1a4914271ba6196519175b16571652165))).map Grid.toRows)
private def box30312_15_gram17_run0 : Option (Grid 12) := box30312_15_gram17_run0Rows.map Grid.ofRows
private theorem box30312_15_gram17_run0_eq : (box30312_15_gram16_left.bind (run row30312Orientation.signs 31 0xb4a66471749242713176749263724271321031767492637242713210a498317698a47492a498b27698a4637276b1a4914271ba6196519175b16571652165)) = box30312_15_gram17_run0 := by decide +kernel

private theorem box30312_15_gram17_run : box30312_15_gram16_left.bind (run row30312Orientation.signs 31 0xb4a66471749242713176749263724271321031767492637242713210a498317698a47492a498b27698a4637276b1a4914271ba6196519175b16571652165) = box30312_15_gram17_run0 :=
  box30312_15_gram17_run0_eq

private def box30312_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram17_run0 0 0 5 11 (-82505985801452) false).map Grid.toRows)
private def box30312_15_gram17_left : Option (Grid 12) := box30312_15_gram17_leftRows.map Grid.ofRows
private theorem box30312_15_gram17_left_eq : splitChild? row30312Orientation.signs box30312_15_gram17_run0 0 0 5 11 (-82505985801452) false = box30312_15_gram17_left := by decide +kernel

private def box30312_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram17_run0 0 0 5 11 (-82505985801452) true).map Grid.toRows)
private def box30312_15_gram17_right : Option (Grid 12) := box30312_15_gram17_rightRows.map Grid.ofRows
private theorem box30312_15_gram17_right_eq : splitChild? row30312Orientation.signs box30312_15_gram17_run0 0 0 5 11 (-82505985801452) true = box30312_15_gram17_right := by decide +kernel

private def box30312_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram17_left.bind (run row30312Orientation.signs 32 0x927392434392937293424271321043a8a4757492a392937274324271a3613120321043a831b7b37631762176a7b572a521a57195a975a3929372637276b1a4915491ba613210a7b597b5a1b591b5b195b165))).map Grid.toRows)
private def box30312_15_gram18_run0 : Option (Grid 12) := box30312_15_gram18_run0Rows.map Grid.ofRows
private theorem box30312_15_gram18_run0_eq : (box30312_15_gram17_left.bind (run row30312Orientation.signs 32 0x927392434392937293424271321043a8a4757492a392937274324271a3613120321043a831b7b37631762176a7b572a521a57195a975a3929372637276b1a4915491ba613210a7b597b5a1b591b5b195b165)) = box30312_15_gram18_run0 := by decide +kernel

private def box30312_15_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram18_run0.bind (run row30312Orientation.signs 9 0x927392434392937293424271321043a8a475))).map Grid.toRows)
private def box30312_15_gram18_run32 : Option (Grid 12) := box30312_15_gram18_run32Rows.map Grid.ofRows
private theorem box30312_15_gram18_run32_eq : (box30312_15_gram18_run0.bind (run row30312Orientation.signs 9 0x927392434392937293424271321043a8a475)) = box30312_15_gram18_run32 := by decide +kernel

private theorem box30312_15_gram18_run : box30312_15_gram17_left.bind (run row30312Orientation.signs 41 0x927392434392937293424271321043a8a4757492a392937274324271a3613120321043a831b7b37631762176a7b572a521a57195a975a3929372637276b1a4915491ba613210a7b597b5a1b591b5b195b165) = box30312_15_gram18_run32 :=
  run_from_eq row30312Orientation.signs 32 9 0x927392434392937293424271321043a8a4757492a392937274324271a3613120321043a831b7b37631762176a7b572a521a57195a975a3929372637276b1a4915491ba613210a7b597b5a1b591b5b195b165 box30312_15_gram18_run0_eq (box30312_15_gram18_run32_eq)

def box30312_15_gram18 : Tree 12 := .close 41 0x927392434392937293424271321043a8a4757492a392937274324271a3613120321043a831b7b37631762176a7b572a521a57195a975a3929372637276b1a4915491ba613210a7b597b5a1b591b5b195b165
private theorem box30312_15_gram18_checked : box30312_15_gram18.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box30312_15_gram18_run (by decide +kernel)

private def box30312_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram17_right.bind (run row30312Orientation.signs 32 0x74324271321074b9b4a943a8a498a398b4a63176a47563749842743264714271321082ba74b954b9b8a9b4a943a8a49831b7a4b6b4a63176b8538243a392b3729372637243729842743264714271a361321085ba82ba74b9b4a943a8a49831b7b4a682a6317621759864b853a392b372937263727432a47164714271b861a3618631321085ba81ba74b9b8a9b4a943a8a49853b731b785a6b4a65376317672a5a975217598a481949864a392b37293726372a4716471a361321096ba74b9b4a9a49831b721b6b4a6b2763176a7b572a521a5a97598a4b372637276b1a4916471ba61321074b986a921b6a7b597b596b5a1b5b195b265))).map Grid.toRows)
private def box30312_15_gram19_run0 : Option (Grid 12) := box30312_15_gram19_run0Rows.map Grid.ofRows
private theorem box30312_15_gram19_run0_eq : (box30312_15_gram17_right.bind (run row30312Orientation.signs 32 0x74324271321074b9b4a943a8a498a398b4a63176a47563749842743264714271321082ba74b954b9b8a9b4a943a8a49831b7a4b6b4a63176b8538243a392b3729372637243729842743264714271a361321085ba82ba74b9b4a943a8a49831b7b4a682a6317621759864b853a392b372937263727432a47164714271b861a3618631321085ba81ba74b9b8a9b4a943a8a49853b731b785a6b4a65376317672a5a975217598a481949864a392b37293726372a4716471a361321096ba74b9b4a9a49831b721b6b4a6b2763176a7b572a521a5a97598a4b372637276b1a4916471ba61321074b986a921b6a7b597b596b5a1b5b195b265)) = box30312_15_gram19_run0 := by decide +kernel

private def box30312_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram19_run0.bind (run row30312Orientation.signs 32 0x74324271321074b9b4a943a8a498a398b4a63176a47563749842743264714271321082ba74b954b9b8a9b4a943a8a49831b7a4b6b4a63176b8538243a392b3729372637243729842743264714271a361321085ba82ba74b9b4a943a8a49831b7b4a682a6317621759864b853a392b372937263727432a47164714271b861a3618631321085ba81ba74b9b8a9b4a943a8a49853b731b785a6b4a65376317672a5a975217598a481949864a392b37293726372a4716471))).map Grid.toRows)
private def box30312_15_gram19_run32 : Option (Grid 12) := box30312_15_gram19_run32Rows.map Grid.ofRows
private theorem box30312_15_gram19_run32_eq : (box30312_15_gram19_run0.bind (run row30312Orientation.signs 32 0x74324271321074b9b4a943a8a498a398b4a63176a47563749842743264714271321082ba74b954b9b8a9b4a943a8a49831b7a4b6b4a63176b8538243a392b3729372637243729842743264714271a361321085ba82ba74b9b4a943a8a49831b7b4a682a6317621759864b853a392b372937263727432a47164714271b861a3618631321085ba81ba74b9b8a9b4a943a8a49853b731b785a6b4a65376317672a5a975217598a481949864a392b37293726372a4716471)) = box30312_15_gram19_run32 := by decide +kernel

private def box30312_15_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram19_run32.bind (run row30312Orientation.signs 32 0x74324271321074b9b4a943a8a498a398b4a63176a47563749842743264714271321082ba74b954b9b8a9b4a943a8a49831b7a4b6b4a63176b8538243a392b3729372637243729842743264714271a361321085ba82ba74b9b4a943a8a49831b7b4a682a6317621759864b853a392b372937263727432))).map Grid.toRows)
private def box30312_15_gram19_run64 : Option (Grid 12) := box30312_15_gram19_run64Rows.map Grid.ofRows
private theorem box30312_15_gram19_run64_eq : (box30312_15_gram19_run32.bind (run row30312Orientation.signs 32 0x74324271321074b9b4a943a8a498a398b4a63176a47563749842743264714271321082ba74b954b9b8a9b4a943a8a49831b7a4b6b4a63176b8538243a392b3729372637243729842743264714271a361321085ba82ba74b9b4a943a8a49831b7b4a682a6317621759864b853a392b372937263727432)) = box30312_15_gram19_run64 := by decide +kernel

private def box30312_15_gram19_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram19_run64.bind (run row30312Orientation.signs 27 0x74324271321074b9b4a943a8a498a398b4a63176a47563749842743264714271321082ba74b954b9b8a9b4a943a8a49831b7a4b6b4a6))).map Grid.toRows)
private def box30312_15_gram19_run96 : Option (Grid 12) := box30312_15_gram19_run96Rows.map Grid.ofRows
private theorem box30312_15_gram19_run96_eq : (box30312_15_gram19_run64.bind (run row30312Orientation.signs 27 0x74324271321074b9b4a943a8a498a398b4a63176a47563749842743264714271321082ba74b954b9b8a9b4a943a8a49831b7a4b6b4a6)) = box30312_15_gram19_run96 := by decide +kernel

private theorem box30312_15_gram19_run : box30312_15_gram17_right.bind (run row30312Orientation.signs 123 0x74324271321074b9b4a943a8a498a398b4a63176a47563749842743264714271321082ba74b954b9b8a9b4a943a8a49831b7a4b6b4a63176b8538243a392b3729372637243729842743264714271a361321085ba82ba74b9b4a943a8a49831b7b4a682a6317621759864b853a392b372937263727432a47164714271b861a3618631321085ba81ba74b9b8a9b4a943a8a49853b731b785a6b4a65376317672a5a975217598a481949864a392b37293726372a4716471a361321096ba74b9b4a9a49831b721b6b4a6b2763176a7b572a521a5a97598a4b372637276b1a4916471ba61321074b986a921b6a7b597b596b5a1b5b195b265) = box30312_15_gram19_run96 :=
  run_from_eq row30312Orientation.signs 32 91 0x74324271321074b9b4a943a8a498a398b4a63176a47563749842743264714271321082ba74b954b9b8a9b4a943a8a49831b7a4b6b4a63176b8538243a392b3729372637243729842743264714271a361321085ba82ba74b9b4a943a8a49831b7b4a682a6317621759864b853a392b372937263727432a47164714271b861a3618631321085ba81ba74b9b8a9b4a943a8a49853b731b785a6b4a65376317672a5a975217598a481949864a392b37293726372a4716471a361321096ba74b9b4a9a49831b721b6b4a6b2763176a7b572a521a5a97598a4b372637276b1a4916471ba61321074b986a921b6a7b597b596b5a1b5b195b265 box30312_15_gram19_run0_eq (run_from_eq row30312Orientation.signs 32 59 0x74324271321074b9b4a943a8a498a398b4a63176a47563749842743264714271321082ba74b954b9b8a9b4a943a8a49831b7a4b6b4a63176b8538243a392b3729372637243729842743264714271a361321085ba82ba74b9b4a943a8a49831b7b4a682a6317621759864b853a392b372937263727432a47164714271b861a3618631321085ba81ba74b9b8a9b4a943a8a49853b731b785a6b4a65376317672a5a975217598a481949864a392b37293726372a4716471 box30312_15_gram19_run32_eq (run_from_eq row30312Orientation.signs 32 27 0x74324271321074b9b4a943a8a498a398b4a63176a47563749842743264714271321082ba74b954b9b8a9b4a943a8a49831b7a4b6b4a63176b8538243a392b3729372637243729842743264714271a361321085ba82ba74b9b4a943a8a49831b7b4a682a6317621759864b853a392b372937263727432 box30312_15_gram19_run64_eq (box30312_15_gram19_run96_eq)))

def box30312_15_gram19 : Tree 12 := .close 123 0x74324271321074b9b4a943a8a498a398b4a63176a47563749842743264714271321082ba74b954b9b8a9b4a943a8a49831b7a4b6b4a63176b8538243a392b3729372637243729842743264714271a361321085ba82ba74b9b4a943a8a49831b7b4a682a6317621759864b853a392b372937263727432a47164714271b861a3618631321085ba81ba74b9b8a9b4a943a8a49853b731b785a6b4a65376317672a5a975217598a481949864a392b37293726372a4716471a361321096ba74b9b4a9a49831b721b6b4a6b2763176a7b572a521a5a97598a4b372637276b1a4916471ba61321074b986a921b6a7b597b596b5a1b5b195b265
private theorem box30312_15_gram19_checked : box30312_15_gram19.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box30312_15_gram19_run (by decide +kernel)

def box30312_15_gram17 : Tree 12 := .split 31 0xb4a66471749242713176749263724271321031767492637242713210a498317698a47492a498b27698a4637276b1a4914271ba6196519175b16571652165 5 11 (-82505985801452) box30312_15_gram18 box30312_15_gram19
private theorem box30312_15_gram17_checked : box30312_15_gram17.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box30312_15_gram17_run box30312_15_gram17_left_eq box30312_15_gram17_right_eq box30312_15_gram18_checked box30312_15_gram19_checked

private def box30312_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram16_right.bind (run row30312Orientation.signs 10 0x6372321031766372312072a5216576b1a7619651))).map Grid.toRows)
private def box30312_15_gram20_run0 : Option (Grid 12) := box30312_15_gram20_run0Rows.map Grid.ofRows
private theorem box30312_15_gram20_run0_eq : (box30312_15_gram16_right.bind (run row30312Orientation.signs 10 0x6372321031766372312072a5216576b1a7619651)) = box30312_15_gram20_run0 := by decide +kernel

private theorem box30312_15_gram20_run : box30312_15_gram16_right.bind (run row30312Orientation.signs 10 0x6372321031766372312072a5216576b1a7619651) = box30312_15_gram20_run0 :=
  box30312_15_gram20_run0_eq

private def box30312_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram20_run0 0 0 5 11 (-82505985801452) false).map Grid.toRows)
private def box30312_15_gram20_left : Option (Grid 12) := box30312_15_gram20_leftRows.map Grid.ofRows
private theorem box30312_15_gram20_left_eq : splitChild? row30312Orientation.signs box30312_15_gram20_run0 0 0 5 11 (-82505985801452) false = box30312_15_gram20_left := by decide +kernel

private def box30312_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram20_run0 0 0 5 11 (-82505985801452) true).map Grid.toRows)
private def box30312_15_gram20_right : Option (Grid 12) := box30312_15_gram20_rightRows.map Grid.ofRows
private theorem box30312_15_gram20_right_eq : splitChild? row30312Orientation.signs box30312_15_gram20_run0 0 0 5 11 (-82505985801452) true = box30312_15_gram20_right := by decide +kernel

private def box30312_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram20_left.bind (run row30312Orientation.signs 32 0x743274b9b4a943a8b4a6a475a48343727432647174b954b9b4a943a8a498a398b4a6a4759842934274326471427182ba54b9b8a943a8a498b4a68243437298427432a4716471427182bab8a943a8a49898a48243749243727432a471427143a874927432a471427143a87492a39293727432a4914271321082bab8a943a8317692a572a5a9757492a3929372637276b1a4914271a3613120321082a6b2763176a7b592a572a521a57195a975637276b1ba613120321086a93176a7b597b5a1b591b5b195b165))).map Grid.toRows)
private def box30312_15_gram21_run0 : Option (Grid 12) := box30312_15_gram21_run0Rows.map Grid.ofRows
private theorem box30312_15_gram21_run0_eq : (box30312_15_gram20_left.bind (run row30312Orientation.signs 32 0x743274b9b4a943a8b4a6a475a48343727432647174b954b9b4a943a8a498a398b4a6a4759842934274326471427182ba54b9b8a943a8a498b4a68243437298427432a4716471427182bab8a943a8a49898a48243749243727432a471427143a874927432a471427143a87492a39293727432a4914271321082bab8a943a8317692a572a5a9757492a3929372637276b1a4914271a3613120321082a6b2763176a7b592a572a521a57195a975637276b1ba613120321086a93176a7b597b5a1b591b5b195b165)) = box30312_15_gram21_run0 := by decide +kernel

private def box30312_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram21_run0.bind (run row30312Orientation.signs 32 0x743274b9b4a943a8b4a6a475a48343727432647174b954b9b4a943a8a498a398b4a6a4759842934274326471427182ba54b9b8a943a8a498b4a68243437298427432a4716471427182bab8a943a8a49898a48243749243727432a471427143a874927432a471427143a87492a39293727432a4914271321082bab8a943a8317692a572a5a975))).map Grid.toRows)
private def box30312_15_gram21_run32 : Option (Grid 12) := box30312_15_gram21_run32Rows.map Grid.ofRows
private theorem box30312_15_gram21_run32_eq : (box30312_15_gram21_run0.bind (run row30312Orientation.signs 32 0x743274b9b4a943a8b4a6a475a48343727432647174b954b9b4a943a8a498a398b4a6a4759842934274326471427182ba54b9b8a943a8a498b4a68243437298427432a4716471427182bab8a943a8a49898a48243749243727432a471427143a874927432a471427143a87492a39293727432a4914271321082bab8a943a8317692a572a5a975)) = box30312_15_gram21_run32 := by decide +kernel

private def box30312_15_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram21_run32.bind (run row30312Orientation.signs 32 0x743274b9b4a943a8b4a6a475a48343727432647174b954b9b4a943a8a498a398b4a6a4759842934274326471427182ba54b9b8a943a8a498b4a68243437298427432a4716471))).map Grid.toRows)
private def box30312_15_gram21_run64 : Option (Grid 12) := box30312_15_gram21_run64Rows.map Grid.ofRows
private theorem box30312_15_gram21_run64_eq : (box30312_15_gram21_run32.bind (run row30312Orientation.signs 32 0x743274b9b4a943a8b4a6a475a48343727432647174b954b9b4a943a8a498a398b4a6a4759842934274326471427182ba54b9b8a943a8a498b4a68243437298427432a4716471)) = box30312_15_gram21_run64 := by decide +kernel

private def box30312_15_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram21_run64.bind (run row30312Orientation.signs 3 0x743274b9b4a9))).map Grid.toRows)
private def box30312_15_gram21_run96 : Option (Grid 12) := box30312_15_gram21_run96Rows.map Grid.ofRows
private theorem box30312_15_gram21_run96_eq : (box30312_15_gram21_run64.bind (run row30312Orientation.signs 3 0x743274b9b4a9)) = box30312_15_gram21_run96 := by decide +kernel

private theorem box30312_15_gram21_run : box30312_15_gram20_left.bind (run row30312Orientation.signs 99 0x743274b9b4a943a8b4a6a475a48343727432647174b954b9b4a943a8a498a398b4a6a4759842934274326471427182ba54b9b8a943a8a498b4a68243437298427432a4716471427182bab8a943a8a49898a48243749243727432a471427143a874927432a471427143a87492a39293727432a4914271321082bab8a943a8317692a572a5a9757492a3929372637276b1a4914271a3613120321082a6b2763176a7b592a572a521a57195a975637276b1ba613120321086a93176a7b597b5a1b591b5b195b165) = box30312_15_gram21_run96 :=
  run_from_eq row30312Orientation.signs 32 67 0x743274b9b4a943a8b4a6a475a48343727432647174b954b9b4a943a8a498a398b4a6a4759842934274326471427182ba54b9b8a943a8a498b4a68243437298427432a4716471427182bab8a943a8a49898a48243749243727432a471427143a874927432a471427143a87492a39293727432a4914271321082bab8a943a8317692a572a5a9757492a3929372637276b1a4914271a3613120321082a6b2763176a7b592a572a521a57195a975637276b1ba613120321086a93176a7b597b5a1b591b5b195b165 box30312_15_gram21_run0_eq (run_from_eq row30312Orientation.signs 32 35 0x743274b9b4a943a8b4a6a475a48343727432647174b954b9b4a943a8a498a398b4a6a4759842934274326471427182ba54b9b8a943a8a498b4a68243437298427432a4716471427182bab8a943a8a49898a48243749243727432a471427143a874927432a471427143a87492a39293727432a4914271321082bab8a943a8317692a572a5a975 box30312_15_gram21_run32_eq (run_from_eq row30312Orientation.signs 32 3 0x743274b9b4a943a8b4a6a475a48343727432647174b954b9b4a943a8a498a398b4a6a4759842934274326471427182ba54b9b8a943a8a498b4a68243437298427432a4716471 box30312_15_gram21_run64_eq (box30312_15_gram21_run96_eq)))

def box30312_15_gram21 : Tree 12 := .close 99 0x743274b9b4a943a8b4a6a475a48343727432647174b954b9b4a943a8a498a398b4a6a4759842934274326471427182ba54b9b8a943a8a498b4a68243437298427432a4716471427182bab8a943a8a49898a48243749243727432a471427143a874927432a471427143a87492a39293727432a4914271321082bab8a943a8317692a572a5a9757492a3929372637276b1a4914271a3613120321082a6b2763176a7b592a572a521a57195a975637276b1ba613120321086a93176a7b597b5a1b591b5b195b165
private theorem box30312_15_gram21_checked : box30312_15_gram21.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box30312_15_gram21_run (by decide +kernel)

private def box30312_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram20_right.bind (run row30312Orientation.signs 32 0x53b798a47492b3726372a4714271321096baa498317672a5a97598a474926372a471427185a682a6a7b572a574924271ba61321074b986a9b2763176a7b597b596b576b5a1b5b195))).map Grid.toRows)
private def box30312_15_gram22_run0 : Option (Grid 12) := box30312_15_gram22_run0Rows.map Grid.ofRows
private theorem box30312_15_gram22_run0_eq : (box30312_15_gram20_right.bind (run row30312Orientation.signs 32 0x53b798a47492b3726372a4714271321096baa498317672a5a97598a474926372a471427185a682a6a7b572a574924271ba61321074b986a9b2763176a7b597b596b576b5a1b5b195)) = box30312_15_gram22_run0 := by decide +kernel

private def box30312_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram22_run0.bind (run row30312Orientation.signs 4 0x53b798a47492b372))).map Grid.toRows)
private def box30312_15_gram22_run32 : Option (Grid 12) := box30312_15_gram22_run32Rows.map Grid.ofRows
private theorem box30312_15_gram22_run32_eq : (box30312_15_gram22_run0.bind (run row30312Orientation.signs 4 0x53b798a47492b372)) = box30312_15_gram22_run32 := by decide +kernel

private theorem box30312_15_gram22_run : box30312_15_gram20_right.bind (run row30312Orientation.signs 36 0x53b798a47492b3726372a4714271321096baa498317672a5a97598a474926372a471427185a682a6a7b572a574924271ba61321074b986a9b2763176a7b597b596b576b5a1b5b195) = box30312_15_gram22_run32 :=
  run_from_eq row30312Orientation.signs 32 4 0x53b798a47492b3726372a4714271321096baa498317672a5a97598a474926372a471427185a682a6a7b572a574924271ba61321074b986a9b2763176a7b597b596b576b5a1b5b195 box30312_15_gram22_run0_eq (box30312_15_gram22_run32_eq)

private def box30312_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram22_run32 0 0 5 6 (73436840858688) false).map Grid.toRows)
private def box30312_15_gram22_left : Option (Grid 12) := box30312_15_gram22_leftRows.map Grid.ofRows
private theorem box30312_15_gram22_left_eq : splitChild? row30312Orientation.signs box30312_15_gram22_run32 0 0 5 6 (73436840858688) false = box30312_15_gram22_left := by decide +kernel

private def box30312_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_15_gram22_run32 0 0 5 6 (73436840858688) true).map Grid.toRows)
private def box30312_15_gram22_right : Option (Grid 12) := box30312_15_gram22_rightRows.map Grid.ofRows
private theorem box30312_15_gram22_right_eq : splitChild? row30312Orientation.signs box30312_15_gram22_run32 0 0 5 6 (73436840858688) true = box30312_15_gram22_right := by decide +kernel

private def box30312_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram22_left.bind (run row30312Orientation.signs 3 0xa2b6b265a265))).map Grid.toRows)
private def box30312_15_gram23_run0 : Option (Grid 12) := box30312_15_gram23_run0Rows.map Grid.ofRows
private theorem box30312_15_gram23_run0_eq : (box30312_15_gram22_left.bind (run row30312Orientation.signs 3 0xa2b6b265a265)) = box30312_15_gram23_run0 := by decide +kernel

private theorem box30312_15_gram23_run : box30312_15_gram22_left.bind (run row30312Orientation.signs 3 0xa2b6b265a265) = box30312_15_gram23_run0 :=
  box30312_15_gram23_run0_eq

def box30312_15_gram23 : Tree 12 := .close 3 0xa2b6b265a265
private theorem box30312_15_gram23_checked : box30312_15_gram23.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box30312_15_gram23_run (by decide +kernel)

private def box30312_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram22_right.bind (run row30312Orientation.signs 32 0x9174748387434382437287428732427182ba74b9b8a9b4a9a498b4a64293b853b37293729842743264714271321085ba82bab8a943a8a49853b792b653763176b8538243a392b372937263724372984293427432a47142713120321096ba85ba82bab8a943a853b792b6317672a5a975a765b853a4927492a392b3729372637298424271ba613120321096ba85ba82bab8a9a2b692b65376b276317696b576b572a5a975ba65a765b265a265b165a16571652165))).map Grid.toRows)
private def box30312_15_gram24_run0 : Option (Grid 12) := box30312_15_gram24_run0Rows.map Grid.ofRows
private theorem box30312_15_gram24_run0_eq : (box30312_15_gram22_right.bind (run row30312Orientation.signs 32 0x9174748387434382437287428732427182ba74b9b8a9b4a9a498b4a64293b853b37293729842743264714271321085ba82bab8a943a8a49853b792b653763176b8538243a392b372937263724372984293427432a47142713120321096ba85ba82bab8a943a853b792b6317672a5a975a765b853a4927492a392b3729372637298424271ba613120321096ba85ba82bab8a9a2b692b65376b276317696b576b572a5a975ba65a765b265a265b165a16571652165)) = box30312_15_gram24_run0 := by decide +kernel

private def box30312_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram24_run0.bind (run row30312Orientation.signs 32 0x9174748387434382437287428732427182ba74b9b8a9b4a9a498b4a64293b853b37293729842743264714271321085ba82bab8a943a8a49853b792b653763176b8538243a392b372937263724372984293427432a47142713120321096ba85ba82bab8a943a853b792b6317672a5a975a765b853))).map Grid.toRows)
private def box30312_15_gram24_run32 : Option (Grid 12) := box30312_15_gram24_run32Rows.map Grid.ofRows
private theorem box30312_15_gram24_run32_eq : (box30312_15_gram24_run0.bind (run row30312Orientation.signs 32 0x9174748387434382437287428732427182ba74b9b8a9b4a9a498b4a64293b853b37293729842743264714271321085ba82bab8a943a8a49853b792b653763176b8538243a392b372937263724372984293427432a47142713120321096ba85ba82bab8a943a853b792b6317672a5a975a765b853)) = box30312_15_gram24_run32 := by decide +kernel

private def box30312_15_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_15_gram24_run32.bind (run row30312Orientation.signs 26 0x9174748387434382437287428732427182ba74b9b8a9b4a9a498b4a64293b853b37293729842743264714271321085ba82bab8a9))).map Grid.toRows)
private def box30312_15_gram24_run64 : Option (Grid 12) := box30312_15_gram24_run64Rows.map Grid.ofRows
private theorem box30312_15_gram24_run64_eq : (box30312_15_gram24_run32.bind (run row30312Orientation.signs 26 0x9174748387434382437287428732427182ba74b9b8a9b4a9a498b4a64293b853b37293729842743264714271321085ba82bab8a9)) = box30312_15_gram24_run64 := by decide +kernel

private theorem box30312_15_gram24_run : box30312_15_gram22_right.bind (run row30312Orientation.signs 90 0x9174748387434382437287428732427182ba74b9b8a9b4a9a498b4a64293b853b37293729842743264714271321085ba82bab8a943a8a49853b792b653763176b8538243a392b372937263724372984293427432a47142713120321096ba85ba82bab8a943a853b792b6317672a5a975a765b853a4927492a392b3729372637298424271ba613120321096ba85ba82bab8a9a2b692b65376b276317696b576b572a5a975ba65a765b265a265b165a16571652165) = box30312_15_gram24_run64 :=
  run_from_eq row30312Orientation.signs 32 58 0x9174748387434382437287428732427182ba74b9b8a9b4a9a498b4a64293b853b37293729842743264714271321085ba82bab8a943a8a49853b792b653763176b8538243a392b372937263724372984293427432a47142713120321096ba85ba82bab8a943a853b792b6317672a5a975a765b853a4927492a392b3729372637298424271ba613120321096ba85ba82bab8a9a2b692b65376b276317696b576b572a5a975ba65a765b265a265b165a16571652165 box30312_15_gram24_run0_eq (run_from_eq row30312Orientation.signs 32 26 0x9174748387434382437287428732427182ba74b9b8a9b4a9a498b4a64293b853b37293729842743264714271321085ba82bab8a943a8a49853b792b653763176b8538243a392b372937263724372984293427432a47142713120321096ba85ba82bab8a943a853b792b6317672a5a975a765b853 box30312_15_gram24_run32_eq (box30312_15_gram24_run64_eq))

def box30312_15_gram24 : Tree 12 := .close 90 0x9174748387434382437287428732427182ba74b9b8a9b4a9a498b4a64293b853b37293729842743264714271321085ba82bab8a943a8a49853b792b653763176b8538243a392b372937263724372984293427432a47142713120321096ba85ba82bab8a943a853b792b6317672a5a975a765b853a4927492a392b3729372637298424271ba613120321096ba85ba82bab8a9a2b692b65376b276317696b576b572a5a975ba65a765b265a265b165a16571652165
private theorem box30312_15_gram24_checked : box30312_15_gram24.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box30312_15_gram24_run (by decide +kernel)

def box30312_15_gram22 : Tree 12 := .split 36 0x53b798a47492b3726372a4714271321096baa498317672a5a97598a474926372a471427185a682a6a7b572a574924271ba61321074b986a9b2763176a7b597b596b576b5a1b5b195 5 6 (73436840858688) box30312_15_gram23 box30312_15_gram24
private theorem box30312_15_gram22_checked : box30312_15_gram22.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram20_right = true :=
  Tree.checkToFrom_split_eq box30312_15_gram22_run box30312_15_gram22_left_eq box30312_15_gram22_right_eq box30312_15_gram23_checked box30312_15_gram24_checked

def box30312_15_gram20 : Tree 12 := .split 10 0x6372321031766372312072a5216576b1a7619651 5 11 (-82505985801452) box30312_15_gram21 box30312_15_gram22
private theorem box30312_15_gram20_checked : box30312_15_gram20.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box30312_15_gram20_run box30312_15_gram20_left_eq box30312_15_gram20_right_eq box30312_15_gram21_checked box30312_15_gram22_checked

def box30312_15_gram16 : Tree 12 := .split 12 0x329093b72175b37290a172a5a9759175a765a265b1657165 1 6 (-2296761606749) box30312_15_gram17 box30312_15_gram20
private theorem box30312_15_gram16_checked : box30312_15_gram16.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram14_right = true :=
  Tree.checkToFrom_split_eq box30312_15_gram16_run box30312_15_gram16_left_eq box30312_15_gram16_right_eq box30312_15_gram17_checked box30312_15_gram20_checked

def box30312_15_gram14 : Tree 12 := .split 12 0xa09290a1b2a991a5a975a09290a174b9a7b597b5a1b5b195 5 6 (63731853404595) box30312_15_gram15 box30312_15_gram16
private theorem box30312_15_gram14_checked : box30312_15_gram14.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box30312_15_gram14_run box30312_15_gram14_left_eq box30312_15_gram14_right_eq box30312_15_gram15_checked box30312_15_gram16_checked

def box30312_15_gram12 : Tree 12 := .split 12 0x31202175b3723270b4a964a9b2a942a972a5a975ba61a761 5 11 (-93031908571022) box30312_15_gram13 box30312_15_gram14
theorem box30312_15_gram12_checked : box30312_15_gram12.checkToFrom row30312Orientation.signs (fun _ => false) box30312_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box30312_15_gram12_run box30312_15_gram12_left_eq box30312_15_gram12_right_eq box30312_15_gram13_checked box30312_15_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
