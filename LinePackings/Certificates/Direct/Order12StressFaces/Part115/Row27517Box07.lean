module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27517 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27517_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27517Pattern row27517Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box27517_7_start : Option (Grid 12) := box27517_7_startRows.map Grid.ofRows
private theorem box27517_7_start_eq : (some (angleStart row27517Pattern row27517Cuts (207112806300908, 207482242207841))) = box27517_7_start := by decide +kernel

private def box27517_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_7_start.bind (run row27517Orientation.signs 6 0xb39798535481b26152618641))).map Grid.toRows)
private def box27517_7_gram0_run0 : Option (Grid 12) := box27517_7_gram0_run0Rows.map Grid.ofRows
private theorem box27517_7_gram0_run0_eq : (box27517_7_start.bind (run row27517Orientation.signs 6 0xb39798535481b26152618641)) = box27517_7_gram0_run0 := by decide +kernel

private theorem box27517_7_gram0_run : box27517_7_start.bind (run row27517Orientation.signs 6 0xb39798535481b26152618641) = box27517_7_gram0_run0 :=
  box27517_7_gram0_run0_eq

private def box27517_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_7_gram0_run0 0 0 4 10 (115545919763295) false).map Grid.toRows)
private def box27517_7_gram0_left : Option (Grid 12) := box27517_7_gram0_leftRows.map Grid.ofRows
private theorem box27517_7_gram0_left_eq : splitChild? row27517Orientation.signs box27517_7_gram0_run0 0 0 4 10 (115545919763295) false = box27517_7_gram0_left := by decide +kernel

private def box27517_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_7_gram0_run0 0 0 4 10 (115545919763295) true).map Grid.toRows)
private def box27517_7_gram0_right : Option (Grid 12) := box27517_7_gram0_rightRows.map Grid.ofRows
private theorem box27517_7_gram0_right_eq : splitChild? row27517Orientation.signs box27517_7_gram0_run0 0 0 4 10 (115545919763295) true = box27517_7_gram0_right := by decide +kernel

private def box27517_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_7_gram0_left.bind (run row27517Orientation.signs 1 0x42a7))).map Grid.toRows)
private def box27517_7_gram1_run0 : Option (Grid 12) := box27517_7_gram1_run0Rows.map Grid.ofRows
private theorem box27517_7_gram1_run0_eq : (box27517_7_gram0_left.bind (run row27517Orientation.signs 1 0x42a7)) = box27517_7_gram1_run0 := by decide +kernel

private theorem box27517_7_gram1_run : box27517_7_gram0_left.bind (run row27517Orientation.signs 1 0x42a7) = box27517_7_gram1_run0 :=
  box27517_7_gram1_run0_eq

private def box27517_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_7_gram1_run0 0 0 4 11 (-98630959819604) false).map Grid.toRows)
private def box27517_7_gram1_left : Option (Grid 12) := box27517_7_gram1_leftRows.map Grid.ofRows
private theorem box27517_7_gram1_left_eq : splitChild? row27517Orientation.signs box27517_7_gram1_run0 0 0 4 11 (-98630959819604) false = box27517_7_gram1_left := by decide +kernel

private def box27517_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_7_gram1_run0 0 0 4 11 (-98630959819604) true).map Grid.toRows)
private def box27517_7_gram1_right : Option (Grid 12) := box27517_7_gram1_rightRows.map Grid.ofRows
private theorem box27517_7_gram1_right_eq : splitChild? row27517Orientation.signs box27517_7_gram1_run0 0 0 4 11 (-98630959819604) true = box27517_7_gram1_right := by decide +kernel

private def box27517_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_7_gram1_left.bind (run row27517Orientation.signs 10 0x926496b4b094b4a5543143b942b6a1b5b184b041))).map Grid.toRows)
private def box27517_7_gram2_run0 : Option (Grid 12) := box27517_7_gram2_run0Rows.map Grid.ofRows
private theorem box27517_7_gram2_run0_eq : (box27517_7_gram1_left.bind (run row27517Orientation.signs 10 0x926496b4b094b4a5543143b942b6a1b5b184b041)) = box27517_7_gram2_run0 := by decide +kernel

private theorem box27517_7_gram2_run : box27517_7_gram1_left.bind (run row27517Orientation.signs 10 0x926496b4b094b4a5543143b942b6a1b5b184b041) = box27517_7_gram2_run0 :=
  box27517_7_gram2_run0_eq

private def box27517_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_7_gram2_run0 0 0 4 10 (71560407857695) false).map Grid.toRows)
private def box27517_7_gram2_left : Option (Grid 12) := box27517_7_gram2_leftRows.map Grid.ofRows
private theorem box27517_7_gram2_left_eq : splitChild? row27517Orientation.signs box27517_7_gram2_run0 0 0 4 10 (71560407857695) false = box27517_7_gram2_left := by decide +kernel

private def box27517_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_7_gram2_run0 0 0 4 10 (71560407857695) true).map Grid.toRows)
private def box27517_7_gram2_right : Option (Grid 12) := box27517_7_gram2_rightRows.map Grid.ofRows
private theorem box27517_7_gram2_right_eq : splitChild? row27517Orientation.signs box27517_7_gram2_run0 0 0 4 10 (71560407857695) true = box27517_7_gram2_right := by decide +kernel

private def box27517_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_7_gram2_left.bind (run row27517Orientation.signs 23 0xb462b2a12130321021baa186a1b5329552a421a4b184a274b864b264926496728672a4727642924042a742a682a4))).map Grid.toRows)
private def box27517_7_gram3_run0 : Option (Grid 12) := box27517_7_gram3_run0Rows.map Grid.ofRows
private theorem box27517_7_gram3_run0_eq : (box27517_7_gram2_left.bind (run row27517Orientation.signs 23 0xb462b2a12130321021baa186a1b5329552a421a4b184a274b864b264926496728672a4727642924042a742a682a4)) = box27517_7_gram3_run0 := by decide +kernel

private theorem box27517_7_gram3_run : box27517_7_gram2_left.bind (run row27517Orientation.signs 23 0xb462b2a12130321021baa186a1b5329552a421a4b184a274b864b264926496728672a4727642924042a742a682a4) = box27517_7_gram3_run0 :=
  box27517_7_gram3_run0_eq

def box27517_7_gram3 : Tree 12 := .close 23 0xb462b2a12130321021baa186a1b5329552a421a4b184a274b864b264926496728672a4727642924042a742a682a4
private theorem box27517_7_gram3_checked : box27517_7_gram3.checkToFrom row27517Orientation.signs (fun _ => false) box27517_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box27517_7_gram3_run (by decide +kernel)

private def box27517_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_7_gram2_right.bind (run row27517Orientation.signs 16 0x906460a2a6b1a0514031a1b5b1a5438596b450b1b4a184a7a1b5b1a5a1b4a0b4))).map Grid.toRows)
private def box27517_7_gram4_run0 : Option (Grid 12) := box27517_7_gram4_run0Rows.map Grid.ofRows
private theorem box27517_7_gram4_run0_eq : (box27517_7_gram2_right.bind (run row27517Orientation.signs 16 0x906460a2a6b1a0514031a1b5b1a5438596b450b1b4a184a7a1b5b1a5a1b4a0b4)) = box27517_7_gram4_run0 := by decide +kernel

private theorem box27517_7_gram4_run : box27517_7_gram2_right.bind (run row27517Orientation.signs 16 0x906460a2a6b1a0514031a1b5b1a5438596b450b1b4a184a7a1b5b1a5a1b4a0b4) = box27517_7_gram4_run0 :=
  box27517_7_gram4_run0_eq

def box27517_7_gram4 : Tree 12 := .close 16 0x906460a2a6b1a0514031a1b5b1a5438596b450b1b4a184a7a1b5b1a5a1b4a0b4
private theorem box27517_7_gram4_checked : box27517_7_gram4.checkToFrom row27517Orientation.signs (fun _ => false) box27517_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box27517_7_gram4_run (by decide +kernel)

def box27517_7_gram2 : Tree 12 := .split 10 0x926496b4b094b4a5543143b942b6a1b5b184b041 4 10 (71560407857695) box27517_7_gram3 box27517_7_gram4
private theorem box27517_7_gram2_checked : box27517_7_gram2.checkToFrom row27517Orientation.signs (fun _ => false) box27517_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box27517_7_gram2_run box27517_7_gram2_left_eq box27517_7_gram2_right_eq box27517_7_gram3_checked box27517_7_gram4_checked

private def box27517_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_7_gram1_right.bind (run row27517Orientation.signs 2 0x609496b4))).map Grid.toRows)
private def box27517_7_gram5_run0 : Option (Grid 12) := box27517_7_gram5_run0Rows.map Grid.ofRows
private theorem box27517_7_gram5_run0_eq : (box27517_7_gram1_right.bind (run row27517Orientation.signs 2 0x609496b4)) = box27517_7_gram5_run0 := by decide +kernel

private theorem box27517_7_gram5_run : box27517_7_gram1_right.bind (run row27517Orientation.signs 2 0x609496b4) = box27517_7_gram5_run0 :=
  box27517_7_gram5_run0_eq

private def box27517_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_7_gram5_run0 0 0 4 10 (71560407857695) false).map Grid.toRows)
private def box27517_7_gram5_left : Option (Grid 12) := box27517_7_gram5_leftRows.map Grid.ofRows
private theorem box27517_7_gram5_left_eq : splitChild? row27517Orientation.signs box27517_7_gram5_run0 0 0 4 10 (71560407857695) false = box27517_7_gram5_left := by decide +kernel

private def box27517_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_7_gram5_run0 0 0 4 10 (71560407857695) true).map Grid.toRows)
private def box27517_7_gram5_right : Option (Grid 12) := box27517_7_gram5_rightRows.map Grid.ofRows
private theorem box27517_7_gram5_right_eq : splitChild? row27517Orientation.signs box27517_7_gram5_run0 0 0 4 10 (71560407857695) true = box27517_7_gram5_right := by decide +kernel

private def box27517_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_7_gram5_left.bind (run row27517Orientation.signs 16 0xa985a96485939583a972987296728297928782a49764a2649264764242a742a6))).map Grid.toRows)
private def box27517_7_gram6_run0 : Option (Grid 12) := box27517_7_gram6_run0Rows.map Grid.ofRows
private theorem box27517_7_gram6_run0_eq : (box27517_7_gram5_left.bind (run row27517Orientation.signs 16 0xa985a96485939583a972987296728297928782a49764a2649264764242a742a6)) = box27517_7_gram6_run0 := by decide +kernel

private theorem box27517_7_gram6_run : box27517_7_gram5_left.bind (run row27517Orientation.signs 16 0xa985a96485939583a972987296728297928782a49764a2649264764242a742a6) = box27517_7_gram6_run0 :=
  box27517_7_gram6_run0_eq

def box27517_7_gram6 : Tree 12 := .close 16 0xa985a96485939583a972987296728297928782a49764a2649264764242a742a6
private theorem box27517_7_gram6_checked : box27517_7_gram6.checkToFrom row27517Orientation.signs (fun _ => false) box27517_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box27517_7_gram6_run (by decide +kernel)

private def box27517_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_7_gram5_right.bind (run row27517Orientation.signs 32 0x3210329792b621b6b1a5619491849864a1b291b2b2a1b261862121303210329792b661849253b2a152a1b2618261862121a03270321052ba52a973a8a38786947092a062a6b1b2a1b26192a021a0a31073a8a39892b6a1b5b1a58695609465849864a0627062a6b140a1b261a051862121a0a940a310a1b5b1a586956094a062a6b165b1b2a182a140a1a05121a02160a1b5b1a550a4a062a6b1a1b5b1a5a084a061a0518051a1b5b1a586a4a1845084548184a7a1b5b1a582a4a184))).map Grid.toRows)
private def box27517_7_gram7_run0 : Option (Grid 12) := box27517_7_gram7_run0Rows.map Grid.ofRows
private theorem box27517_7_gram7_run0_eq : (box27517_7_gram5_right.bind (run row27517Orientation.signs 32 0x3210329792b621b6b1a5619491849864a1b291b2b2a1b261862121303210329792b661849253b2a152a1b2618261862121a03270321052ba52a973a8a38786947092a062a6b1b2a1b26192a021a0a31073a8a39892b6a1b5b1a58695609465849864a0627062a6b140a1b261a051862121a0a940a310a1b5b1a586956094a062a6b165b1b2a182a140a1a05121a02160a1b5b1a550a4a062a6b1a1b5b1a5a084a061a0518051a1b5b1a586a4a1845084548184a7a1b5b1a582a4a184)) = box27517_7_gram7_run0 := by decide +kernel

private def box27517_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_7_gram7_run0.bind (run row27517Orientation.signs 32 0x3210329792b621b6b1a5619491849864a1b291b2b2a1b261862121303210329792b661849253b2a152a1b2618261862121a03270321052ba52a973a8a38786947092a062a6b1b2a1b26192a021a0a31073a8a39892b6a1b5b1a58695609465849864a0627062a6b140a1b261a051862121a0a940a310a1b5b1a58695))).map Grid.toRows)
private def box27517_7_gram7_run32 : Option (Grid 12) := box27517_7_gram7_run32Rows.map Grid.ofRows
private theorem box27517_7_gram7_run32_eq : (box27517_7_gram7_run0.bind (run row27517Orientation.signs 32 0x3210329792b621b6b1a5619491849864a1b291b2b2a1b261862121303210329792b661849253b2a152a1b2618261862121a03270321052ba52a973a8a38786947092a062a6b1b2a1b26192a021a0a31073a8a39892b6a1b5b1a58695609465849864a0627062a6b140a1b261a051862121a0a940a310a1b5b1a58695)) = box27517_7_gram7_run32 := by decide +kernel

private def box27517_7_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_7_gram7_run32.bind (run row27517Orientation.signs 30 0x3210329792b621b6b1a5619491849864a1b291b2b2a1b261862121303210329792b661849253b2a152a1b2618261862121a03270321052ba52a973a8))).map Grid.toRows)
private def box27517_7_gram7_run64 : Option (Grid 12) := box27517_7_gram7_run64Rows.map Grid.ofRows
private theorem box27517_7_gram7_run64_eq : (box27517_7_gram7_run32.bind (run row27517Orientation.signs 30 0x3210329792b621b6b1a5619491849864a1b291b2b2a1b261862121303210329792b661849253b2a152a1b2618261862121a03270321052ba52a973a8)) = box27517_7_gram7_run64 := by decide +kernel

private theorem box27517_7_gram7_run : box27517_7_gram5_right.bind (run row27517Orientation.signs 94 0x3210329792b621b6b1a5619491849864a1b291b2b2a1b261862121303210329792b661849253b2a152a1b2618261862121a03270321052ba52a973a8a38786947092a062a6b1b2a1b26192a021a0a31073a8a39892b6a1b5b1a58695609465849864a0627062a6b140a1b261a051862121a0a940a310a1b5b1a586956094a062a6b165b1b2a182a140a1a05121a02160a1b5b1a550a4a062a6b1a1b5b1a5a084a061a0518051a1b5b1a586a4a1845084548184a7a1b5b1a582a4a184) = box27517_7_gram7_run64 :=
  run_from_eq row27517Orientation.signs 32 62 0x3210329792b621b6b1a5619491849864a1b291b2b2a1b261862121303210329792b661849253b2a152a1b2618261862121a03270321052ba52a973a8a38786947092a062a6b1b2a1b26192a021a0a31073a8a39892b6a1b5b1a58695609465849864a0627062a6b140a1b261a051862121a0a940a310a1b5b1a586956094a062a6b165b1b2a182a140a1a05121a02160a1b5b1a550a4a062a6b1a1b5b1a5a084a061a0518051a1b5b1a586a4a1845084548184a7a1b5b1a582a4a184 box27517_7_gram7_run0_eq (run_from_eq row27517Orientation.signs 32 30 0x3210329792b621b6b1a5619491849864a1b291b2b2a1b261862121303210329792b661849253b2a152a1b2618261862121a03270321052ba52a973a8a38786947092a062a6b1b2a1b26192a021a0a31073a8a39892b6a1b5b1a58695609465849864a0627062a6b140a1b261a051862121a0a940a310a1b5b1a58695 box27517_7_gram7_run32_eq (box27517_7_gram7_run64_eq))

def box27517_7_gram7 : Tree 12 := .close 94 0x3210329792b621b6b1a5619491849864a1b291b2b2a1b261862121303210329792b661849253b2a152a1b2618261862121a03270321052ba52a973a8a38786947092a062a6b1b2a1b26192a021a0a31073a8a39892b6a1b5b1a58695609465849864a0627062a6b140a1b261a051862121a0a940a310a1b5b1a586956094a062a6b165b1b2a182a140a1a05121a02160a1b5b1a550a4a062a6b1a1b5b1a5a084a061a0518051a1b5b1a586a4a1845084548184a7a1b5b1a582a4a184
private theorem box27517_7_gram7_checked : box27517_7_gram7.checkToFrom row27517Orientation.signs (fun _ => false) box27517_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box27517_7_gram7_run (by decide +kernel)

def box27517_7_gram5 : Tree 12 := .split 2 0x609496b4 4 10 (71560407857695) box27517_7_gram6 box27517_7_gram7
private theorem box27517_7_gram5_checked : box27517_7_gram5.checkToFrom row27517Orientation.signs (fun _ => false) box27517_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box27517_7_gram5_run box27517_7_gram5_left_eq box27517_7_gram5_right_eq box27517_7_gram6_checked box27517_7_gram7_checked

def box27517_7_gram1 : Tree 12 := .split 1 0x42a7 4 11 (-98630959819604) box27517_7_gram2 box27517_7_gram5
private theorem box27517_7_gram1_checked : box27517_7_gram1.checkToFrom row27517Orientation.signs (fun _ => false) box27517_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27517_7_gram1_run box27517_7_gram1_left_eq box27517_7_gram1_right_eq box27517_7_gram2_checked box27517_7_gram5_checked

private def box27517_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_7_gram0_right.bind (run row27517Orientation.signs 9 0x84a7a1b5b1a5b4a1a461a1b5b1a5a1b5a164))).map Grid.toRows)
private def box27517_7_gram8_run0 : Option (Grid 12) := box27517_7_gram8_run0Rows.map Grid.ofRows
private theorem box27517_7_gram8_run0_eq : (box27517_7_gram0_right.bind (run row27517Orientation.signs 9 0x84a7a1b5b1a5b4a1a461a1b5b1a5a1b5a164)) = box27517_7_gram8_run0 := by decide +kernel

private theorem box27517_7_gram8_run : box27517_7_gram0_right.bind (run row27517Orientation.signs 9 0x84a7a1b5b1a5b4a1a461a1b5b1a5a1b5a164) = box27517_7_gram8_run0 :=
  box27517_7_gram8_run0_eq

private def box27517_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_7_gram8_run0 0 0 4 11 (-67976294499584) false).map Grid.toRows)
private def box27517_7_gram8_left : Option (Grid 12) := box27517_7_gram8_leftRows.map Grid.ofRows
private theorem box27517_7_gram8_left_eq : splitChild? row27517Orientation.signs box27517_7_gram8_run0 0 0 4 11 (-67976294499584) false = box27517_7_gram8_left := by decide +kernel

private def box27517_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_7_gram8_run0 0 0 4 11 (-67976294499584) true).map Grid.toRows)
private def box27517_7_gram8_right : Option (Grid 12) := box27517_7_gram8_rightRows.map Grid.ofRows
private theorem box27517_7_gram8_right_eq : splitChild? row27517Orientation.signs box27517_7_gram8_run0 0 0 4 11 (-67976294499584) true = box27517_7_gram8_right := by decide +kernel

private def box27517_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_7_gram8_left.bind (run row27517Orientation.signs 10 0xa74171a881a7a1b5b1a5a1b471b471a4a184a4b1))).map Grid.toRows)
private def box27517_7_gram9_run0 : Option (Grid 12) := box27517_7_gram9_run0Rows.map Grid.ofRows
private theorem box27517_7_gram9_run0_eq : (box27517_7_gram8_left.bind (run row27517Orientation.signs 10 0xa74171a881a7a1b5b1a5a1b471b471a4a184a4b1)) = box27517_7_gram9_run0 := by decide +kernel

private theorem box27517_7_gram9_run : box27517_7_gram8_left.bind (run row27517Orientation.signs 10 0xa74171a881a7a1b5b1a5a1b471b471a4a184a4b1) = box27517_7_gram9_run0 :=
  box27517_7_gram9_run0_eq

def box27517_7_gram9 : Tree 12 := .close 10 0xa74171a881a7a1b5b1a5a1b471b471a4a184a4b1
private theorem box27517_7_gram9_checked : box27517_7_gram9.checkToFrom row27517Orientation.signs (fun _ => false) box27517_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box27517_7_gram9_run (by decide +kernel)

private def box27517_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_7_gram8_right.bind (run row27517Orientation.signs 4 0x94b696b4b49696b4))).map Grid.toRows)
private def box27517_7_gram10_run0 : Option (Grid 12) := box27517_7_gram10_run0Rows.map Grid.ofRows
private theorem box27517_7_gram10_run0_eq : (box27517_7_gram8_right.bind (run row27517Orientation.signs 4 0x94b696b4b49696b4)) = box27517_7_gram10_run0 := by decide +kernel

private theorem box27517_7_gram10_run : box27517_7_gram8_right.bind (run row27517Orientation.signs 4 0x94b696b4b49696b4) = box27517_7_gram10_run0 :=
  box27517_7_gram10_run0_eq

def box27517_7_gram10 : Tree 12 := .close 4 0x94b696b4b49696b4
private theorem box27517_7_gram10_checked : box27517_7_gram10.checkToFrom row27517Orientation.signs (fun _ => false) box27517_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box27517_7_gram10_run (by decide +kernel)

def box27517_7_gram8 : Tree 12 := .split 9 0x84a7a1b5b1a5b4a1a461a1b5b1a5a1b5a164 4 11 (-67976294499584) box27517_7_gram9 box27517_7_gram10
private theorem box27517_7_gram8_checked : box27517_7_gram8.checkToFrom row27517Orientation.signs (fun _ => false) box27517_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27517_7_gram8_run box27517_7_gram8_left_eq box27517_7_gram8_right_eq box27517_7_gram9_checked box27517_7_gram10_checked

def box27517_7_gram0 : Tree 12 := .split 6 0xb39798535481b26152618641 4 10 (115545919763295) box27517_7_gram1 box27517_7_gram8
private theorem box27517_7_gram0_checked : box27517_7_gram0.checkToFrom row27517Orientation.signs (fun _ => false) box27517_7_start = true :=
  Tree.checkToFrom_split_eq box27517_7_gram0_run box27517_7_gram0_left_eq box27517_7_gram0_right_eq box27517_7_gram1_checked box27517_7_gram8_checked

def box27517_7 : CoherenceTree 12 := .box box27517_7_gram0

theorem box27517_7_checked : box27517_7.withAngles row27517Pattern row27517Orientation.signs row27517Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27517Pattern) (s := row27517Orientation.signs) (cuts := row27517Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27517_7_gram0)
    box27517_7_start_eq box27517_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
