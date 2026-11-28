module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box08.Bounds

/-! # Gram checks for row 23830 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23830_8_gram6_run : box23830_8_gram5_left.bind (run row23830Orientation.signs 0 0x0) = box23830_8_gram5_left :=
  run_from_zero row23830Orientation.signs 0 box23830_8_gram5_left

private def box23830_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram5_left 0 0 0 5 (185612445021838) false).map Grid.toRows)
private def box23830_8_gram6_left : Option (Grid 12) := box23830_8_gram6_leftRows.map Grid.ofRows
private theorem box23830_8_gram6_left_eq : splitChild? row23830Orientation.signs box23830_8_gram5_left 0 0 0 5 (185612445021838) false = box23830_8_gram6_left := by decide +kernel

private def box23830_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram5_left 0 0 0 5 (185612445021838) true).map Grid.toRows)
private def box23830_8_gram6_right : Option (Grid 12) := box23830_8_gram6_rightRows.map Grid.ofRows
private theorem box23830_8_gram6_right_eq : splitChild? row23830Orientation.signs box23830_8_gram5_left 0 0 0 5 (185612445021838) true = box23830_8_gram6_right := by decide +kernel

private def box23830_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram6_left.bind (run row23830Orientation.signs 4 0x7385703242515310))).map Grid.toRows)
private def box23830_8_gram7_run0 : Option (Grid 12) := box23830_8_gram7_run0Rows.map Grid.ofRows
private theorem box23830_8_gram7_run0_eq : (box23830_8_gram6_left.bind (run row23830Orientation.signs 4 0x7385703242515310)) = box23830_8_gram7_run0 := by decide +kernel

private theorem box23830_8_gram7_run : box23830_8_gram6_left.bind (run row23830Orientation.signs 4 0x7385703242515310) = box23830_8_gram7_run0 :=
  box23830_8_gram7_run0_eq

private def box23830_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram7_run0 0 0 1 11 (79152518408003) false).map Grid.toRows)
private def box23830_8_gram7_left : Option (Grid 12) := box23830_8_gram7_leftRows.map Grid.ofRows
private theorem box23830_8_gram7_left_eq : splitChild? row23830Orientation.signs box23830_8_gram7_run0 0 0 1 11 (79152518408003) false = box23830_8_gram7_left := by decide +kernel

private def box23830_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram7_run0 0 0 1 11 (79152518408003) true).map Grid.toRows)
private def box23830_8_gram7_right : Option (Grid 12) := box23830_8_gram7_rightRows.map Grid.ofRows
private theorem box23830_8_gram7_right_eq : splitChild? row23830Orientation.signs box23830_8_gram7_run0 0 0 1 11 (79152518408003) true = box23830_8_gram7_right := by decide +kernel

private def box23830_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram7_left.bind (run row23830Orientation.signs 14 0x3240213042533240425394b0431086b940514321b690425354b1b051))).map Grid.toRows)
private def box23830_8_gram8_run0 : Option (Grid 12) := box23830_8_gram8_run0Rows.map Grid.ofRows
private theorem box23830_8_gram8_run0_eq : (box23830_8_gram7_left.bind (run row23830Orientation.signs 14 0x3240213042533240425394b0431086b940514321b690425354b1b051)) = box23830_8_gram8_run0 := by decide +kernel

private theorem box23830_8_gram8_run : box23830_8_gram7_left.bind (run row23830Orientation.signs 14 0x3240213042533240425394b0431086b940514321b690425354b1b051) = box23830_8_gram8_run0 :=
  box23830_8_gram8_run0_eq

private def box23830_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram8_run0 0 0 0 5 (174862264382303) false).map Grid.toRows)
private def box23830_8_gram8_left : Option (Grid 12) := box23830_8_gram8_leftRows.map Grid.ofRows
private theorem box23830_8_gram8_left_eq : splitChild? row23830Orientation.signs box23830_8_gram8_run0 0 0 0 5 (174862264382303) false = box23830_8_gram8_left := by decide +kernel

private def box23830_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram8_run0 0 0 0 5 (174862264382303) true).map Grid.toRows)
private def box23830_8_gram8_right : Option (Grid 12) := box23830_8_gram8_rightRows.map Grid.ofRows
private theorem box23830_8_gram8_right_eq : splitChild? row23830Orientation.signs box23830_8_gram8_run0 0 0 0 5 (174862264382303) true = box23830_8_gram8_right := by decide +kernel

private def box23830_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram8_left.bind (run row23830Orientation.signs 32 0x964064a774a67685867576a4904365b2867265726072753286b1b25176b094b064b061b0b690213074203210738576a4825342537053904375327432b781432194b064b0b6902130742071203210738542537153705390434351b051405121505310))).map Grid.toRows)
private def box23830_8_gram9_run0 : Option (Grid 12) := box23830_8_gram9_run0Rows.map Grid.ofRows
private theorem box23830_8_gram9_run0_eq : (box23830_8_gram8_left.bind (run row23830Orientation.signs 32 0x964064a774a67685867576a4904365b2867265726072753286b1b25176b094b064b061b0b690213074203210738576a4825342537053904375327432b781432194b064b0b6902130742071203210738542537153705390434351b051405121505310)) = box23830_8_gram9_run0 := by decide +kernel

private def box23830_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram9_run0.bind (run row23830Orientation.signs 17 0x964064a774a67685867576a4904365b2867265726072753286b1b25176b094b064b0))).map Grid.toRows)
private def box23830_8_gram9_run32 : Option (Grid 12) := box23830_8_gram9_run32Rows.map Grid.ofRows
private theorem box23830_8_gram9_run32_eq : (box23830_8_gram9_run0.bind (run row23830Orientation.signs 17 0x964064a774a67685867576a4904365b2867265726072753286b1b25176b094b064b0)) = box23830_8_gram9_run32 := by decide +kernel

private theorem box23830_8_gram9_run : box23830_8_gram8_left.bind (run row23830Orientation.signs 49 0x964064a774a67685867576a4904365b2867265726072753286b1b25176b094b064b061b0b690213074203210738576a4825342537053904375327432b781432194b064b0b6902130742071203210738542537153705390434351b051405121505310) = box23830_8_gram9_run32 :=
  run_from_eq row23830Orientation.signs 32 17 0x964064a774a67685867576a4904365b2867265726072753286b1b25176b094b064b061b0b690213074203210738576a4825342537053904375327432b781432194b064b0b6902130742071203210738542537153705390434351b051405121505310 box23830_8_gram9_run0_eq (box23830_8_gram9_run32_eq)

def box23830_8_gram9 : Tree 12 := .close 49 0x964064a774a67685867576a4904365b2867265726072753286b1b25176b094b064b061b0b690213074203210738576a4825342537053904375327432b781432194b064b0b6902130742071203210738542537153705390434351b051405121505310
private theorem box23830_8_gram9_checked : box23830_8_gram9.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box23830_8_gram9_run (by decide +kernel)

private def box23830_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram8_right.bind (run row23830Orientation.signs 32 0x64a774a67685867576a486726572753286b165b164b061b0b690742064a774a6738576a442537053904376427532743294b064b0b6906490324074207385825342537053904375324351b05140515310))).map Grid.toRows)
private def box23830_8_gram10_run0 : Option (Grid 12) := box23830_8_gram10_run0Rows.map Grid.ofRows
private theorem box23830_8_gram10_run0_eq : (box23830_8_gram8_right.bind (run row23830Orientation.signs 32 0x64a774a67685867576a486726572753286b165b164b061b0b690742064a774a6738576a442537053904376427532743294b064b0b6906490324074207385825342537053904375324351b05140515310)) = box23830_8_gram10_run0 := by decide +kernel

private def box23830_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram10_run0.bind (run row23830Orientation.signs 8 0x64a774a67685867576a4867265727532))).map Grid.toRows)
private def box23830_8_gram10_run32 : Option (Grid 12) := box23830_8_gram10_run32Rows.map Grid.ofRows
private theorem box23830_8_gram10_run32_eq : (box23830_8_gram10_run0.bind (run row23830Orientation.signs 8 0x64a774a67685867576a4867265727532)) = box23830_8_gram10_run32 := by decide +kernel

private theorem box23830_8_gram10_run : box23830_8_gram8_right.bind (run row23830Orientation.signs 40 0x64a774a67685867576a486726572753286b165b164b061b0b690742064a774a6738576a442537053904376427532743294b064b0b6906490324074207385825342537053904375324351b05140515310) = box23830_8_gram10_run32 :=
  run_from_eq row23830Orientation.signs 32 8 0x64a774a67685867576a486726572753286b165b164b061b0b690742064a774a6738576a442537053904376427532743294b064b0b6906490324074207385825342537053904375324351b05140515310 box23830_8_gram10_run0_eq (box23830_8_gram10_run32_eq)

def box23830_8_gram10 : Tree 12 := .close 40 0x64a774a67685867576a486726572753286b165b164b061b0b690742064a774a6738576a442537053904376427532743294b064b0b6906490324074207385825342537053904375324351b05140515310
private theorem box23830_8_gram10_checked : box23830_8_gram10.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box23830_8_gram10_run (by decide +kernel)

def box23830_8_gram8 : Tree 12 := .split 14 0x3240213042533240425394b0431086b940514321b690425354b1b051 0 5 (174862264382303) box23830_8_gram9 box23830_8_gram10
private theorem box23830_8_gram8_checked : box23830_8_gram8.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram7_left = true :=
  Tree.checkToFrom_split_eq box23830_8_gram8_run box23830_8_gram8_left_eq box23830_8_gram8_right_eq box23830_8_gram9_checked box23830_8_gram10_checked

private def box23830_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram7_right.bind (run row23830Orientation.signs 4 0x94b0405154b1b051))).map Grid.toRows)
private def box23830_8_gram11_run0 : Option (Grid 12) := box23830_8_gram11_run0Rows.map Grid.ofRows
private theorem box23830_8_gram11_run0_eq : (box23830_8_gram7_right.bind (run row23830Orientation.signs 4 0x94b0405154b1b051)) = box23830_8_gram11_run0 := by decide +kernel

private theorem box23830_8_gram11_run : box23830_8_gram7_right.bind (run row23830Orientation.signs 4 0x94b0405154b1b051) = box23830_8_gram11_run0 :=
  box23830_8_gram11_run0_eq

private def box23830_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram11_run0 0 0 0 5 (174862264382303) false).map Grid.toRows)
private def box23830_8_gram11_left : Option (Grid 12) := box23830_8_gram11_leftRows.map Grid.ofRows
private theorem box23830_8_gram11_left_eq : splitChild? row23830Orientation.signs box23830_8_gram11_run0 0 0 0 5 (174862264382303) false = box23830_8_gram11_left := by decide +kernel

private def box23830_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram11_run0 0 0 0 5 (174862264382303) true).map Grid.toRows)
private def box23830_8_gram11_right : Option (Grid 12) := box23830_8_gram11_rightRows.map Grid.ofRows
private theorem box23830_8_gram11_right_eq : splitChild? row23830Orientation.signs box23830_8_gram11_run0 0 0 0 5 (174862264382303) true = box23830_8_gram11_right := by decide +kernel

private def box23830_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram11_left.bind (run row23830Orientation.signs 32 0xb076768576a465b286b1b78164b0b690b64064a774a67685867576a465b26572617260727532713286b1b25176b0213074207120321064a774a6738576a44253705361b28672617275327132b781b2514251432176b0213074207120321086b9738576a482534253705375327132b781425164b0b6902130b7207420712043103210738542537153705375324351b251b0514051325021505310))).map Grid.toRows)
private def box23830_8_gram12_run0 : Option (Grid 12) := box23830_8_gram12_run0Rows.map Grid.ofRows
private theorem box23830_8_gram12_run0_eq : (box23830_8_gram11_left.bind (run row23830Orientation.signs 32 0xb076768576a465b286b1b78164b0b690b64064a774a67685867576a465b26572617260727532713286b1b25176b0213074207120321064a774a6738576a44253705361b28672617275327132b781b2514251432176b0213074207120321086b9738576a482534253705375327132b781425164b0b6902130b7207420712043103210738542537153705375324351b251b0514051325021505310)) = box23830_8_gram12_run0 := by decide +kernel

private def box23830_8_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram12_run0.bind (run row23830Orientation.signs 32 0xb076768576a465b286b1b78164b0b690b64064a774a67685867576a465b26572617260727532713286b1b25176b0213074207120321064a774a6738576a44253705361b28672617275327132b781b2514251432176b021307420))).map Grid.toRows)
private def box23830_8_gram12_run32 : Option (Grid 12) := box23830_8_gram12_run32Rows.map Grid.ofRows
private theorem box23830_8_gram12_run32_eq : (box23830_8_gram12_run0.bind (run row23830Orientation.signs 32 0xb076768576a465b286b1b78164b0b690b64064a774a67685867576a465b26572617260727532713286b1b25176b0213074207120321064a774a6738576a44253705361b28672617275327132b781b2514251432176b021307420)) = box23830_8_gram12_run32 := by decide +kernel

private def box23830_8_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram12_run32.bind (run row23830Orientation.signs 13 0xb076768576a465b286b1b78164b0b690b64064a774a676858675))).map Grid.toRows)
private def box23830_8_gram12_run64 : Option (Grid 12) := box23830_8_gram12_run64Rows.map Grid.ofRows
private theorem box23830_8_gram12_run64_eq : (box23830_8_gram12_run32.bind (run row23830Orientation.signs 13 0xb076768576a465b286b1b78164b0b690b64064a774a676858675)) = box23830_8_gram12_run64 := by decide +kernel

private theorem box23830_8_gram12_run : box23830_8_gram11_left.bind (run row23830Orientation.signs 77 0xb076768576a465b286b1b78164b0b690b64064a774a67685867576a465b26572617260727532713286b1b25176b0213074207120321064a774a6738576a44253705361b28672617275327132b781b2514251432176b0213074207120321086b9738576a482534253705375327132b781425164b0b6902130b7207420712043103210738542537153705375324351b251b0514051325021505310) = box23830_8_gram12_run64 :=
  run_from_eq row23830Orientation.signs 32 45 0xb076768576a465b286b1b78164b0b690b64064a774a67685867576a465b26572617260727532713286b1b25176b0213074207120321064a774a6738576a44253705361b28672617275327132b781b2514251432176b0213074207120321086b9738576a482534253705375327132b781425164b0b6902130b7207420712043103210738542537153705375324351b251b0514051325021505310 box23830_8_gram12_run0_eq (run_from_eq row23830Orientation.signs 32 13 0xb076768576a465b286b1b78164b0b690b64064a774a67685867576a465b26572617260727532713286b1b25176b0213074207120321064a774a6738576a44253705361b28672617275327132b781b2514251432176b021307420 box23830_8_gram12_run32_eq (box23830_8_gram12_run64_eq))

def box23830_8_gram12 : Tree 12 := .close 77 0xb076768576a465b286b1b78164b0b690b64064a774a67685867576a465b26572617260727532713286b1b25176b0213074207120321064a774a6738576a44253705361b28672617275327132b781b2514251432176b0213074207120321086b9738576a482534253705375327132b781425164b0b6902130b7207420712043103210738542537153705375324351b251b0514051325021505310
private theorem box23830_8_gram12_checked : box23830_8_gram12.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box23830_8_gram12_run (by decide +kernel)

private def box23830_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram11_right.bind (run row23830Orientation.signs 32 0x60a4a0946094a964a07264a774a6a296a2767685867576a46572753286b1654164b0b6909240742064a774a676857385867576a470539043867265726172753286b16541742086b974a6738576a46172753276b094b064b061b0b690738576a4705390437532b78194b064b0b6907420738582534253705390437532713294b0b720712032107385705390434351b251b051405121505310))).map Grid.toRows)
private def box23830_8_gram13_run0 : Option (Grid 12) := box23830_8_gram13_run0Rows.map Grid.ofRows
private theorem box23830_8_gram13_run0_eq : (box23830_8_gram11_right.bind (run row23830Orientation.signs 32 0x60a4a0946094a964a07264a774a6a296a2767685867576a46572753286b1654164b0b6909240742064a774a676857385867576a470539043867265726172753286b16541742086b974a6738576a46172753276b094b064b061b0b690738576a4705390437532b78194b064b0b6907420738582534253705390437532713294b0b720712032107385705390434351b251b051405121505310)) = box23830_8_gram13_run0 := by decide +kernel

private def box23830_8_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram13_run0.bind (run row23830Orientation.signs 32 0x60a4a0946094a964a07264a774a6a296a2767685867576a46572753286b1654164b0b6909240742064a774a676857385867576a470539043867265726172753286b16541742086b974a6738576a46172753276b094b064b0))).map Grid.toRows)
private def box23830_8_gram13_run32 : Option (Grid 12) := box23830_8_gram13_run32Rows.map Grid.ofRows
private theorem box23830_8_gram13_run32_eq : (box23830_8_gram13_run0.bind (run row23830Orientation.signs 32 0x60a4a0946094a964a07264a774a6a296a2767685867576a46572753286b1654164b0b6909240742064a774a676857385867576a470539043867265726172753286b16541742086b974a6738576a46172753276b094b064b0)) = box23830_8_gram13_run32 := by decide +kernel

private def box23830_8_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram13_run32.bind (run row23830Orientation.signs 12 0x60a4a0946094a964a07264a774a6a296a2767685867576a4))).map Grid.toRows)
private def box23830_8_gram13_run64 : Option (Grid 12) := box23830_8_gram13_run64Rows.map Grid.ofRows
private theorem box23830_8_gram13_run64_eq : (box23830_8_gram13_run32.bind (run row23830Orientation.signs 12 0x60a4a0946094a964a07264a774a6a296a2767685867576a4)) = box23830_8_gram13_run64 := by decide +kernel

private theorem box23830_8_gram13_run : box23830_8_gram11_right.bind (run row23830Orientation.signs 76 0x60a4a0946094a964a07264a774a6a296a2767685867576a46572753286b1654164b0b6909240742064a774a676857385867576a470539043867265726172753286b16541742086b974a6738576a46172753276b094b064b061b0b690738576a4705390437532b78194b064b0b6907420738582534253705390437532713294b0b720712032107385705390434351b251b051405121505310) = box23830_8_gram13_run64 :=
  run_from_eq row23830Orientation.signs 32 44 0x60a4a0946094a964a07264a774a6a296a2767685867576a46572753286b1654164b0b6909240742064a774a676857385867576a470539043867265726172753286b16541742086b974a6738576a46172753276b094b064b061b0b690738576a4705390437532b78194b064b0b6907420738582534253705390437532713294b0b720712032107385705390434351b251b051405121505310 box23830_8_gram13_run0_eq (run_from_eq row23830Orientation.signs 32 12 0x60a4a0946094a964a07264a774a6a296a2767685867576a46572753286b1654164b0b6909240742064a774a676857385867576a470539043867265726172753286b16541742086b974a6738576a46172753276b094b064b0 box23830_8_gram13_run32_eq (box23830_8_gram13_run64_eq))

def box23830_8_gram13 : Tree 12 := .close 76 0x60a4a0946094a964a07264a774a6a296a2767685867576a46572753286b1654164b0b6909240742064a774a676857385867576a470539043867265726172753286b16541742086b974a6738576a46172753276b094b064b061b0b690738576a4705390437532b78194b064b0b6907420738582534253705390437532713294b0b720712032107385705390434351b251b051405121505310
private theorem box23830_8_gram13_checked : box23830_8_gram13.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box23830_8_gram13_run (by decide +kernel)

def box23830_8_gram11 : Tree 12 := .split 4 0x94b0405154b1b051 0 5 (174862264382303) box23830_8_gram12 box23830_8_gram13
private theorem box23830_8_gram11_checked : box23830_8_gram11.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box23830_8_gram11_run box23830_8_gram11_left_eq box23830_8_gram11_right_eq box23830_8_gram12_checked box23830_8_gram13_checked

def box23830_8_gram7 : Tree 12 := .split 4 0x7385703242515310 1 11 (79152518408003) box23830_8_gram8 box23830_8_gram11
private theorem box23830_8_gram7_checked : box23830_8_gram7.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box23830_8_gram7_run box23830_8_gram7_left_eq box23830_8_gram7_right_eq box23830_8_gram8_checked box23830_8_gram11_checked

private def box23830_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram6_right.bind (run row23830Orientation.signs 2 0x73855310))).map Grid.toRows)
private def box23830_8_gram14_run0 : Option (Grid 12) := box23830_8_gram14_run0Rows.map Grid.ofRows
private theorem box23830_8_gram14_run0_eq : (box23830_8_gram6_right.bind (run row23830Orientation.signs 2 0x73855310)) = box23830_8_gram14_run0 := by decide +kernel

private theorem box23830_8_gram14_run : box23830_8_gram6_right.bind (run row23830Orientation.signs 2 0x73855310) = box23830_8_gram14_run0 :=
  box23830_8_gram14_run0_eq

private def box23830_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram14_run0 0 0 1 11 (79152518408003) false).map Grid.toRows)
private def box23830_8_gram14_left : Option (Grid 12) := box23830_8_gram14_leftRows.map Grid.ofRows
private theorem box23830_8_gram14_left_eq : splitChild? row23830Orientation.signs box23830_8_gram14_run0 0 0 1 11 (79152518408003) false = box23830_8_gram14_left := by decide +kernel

private def box23830_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram14_run0 0 0 1 11 (79152518408003) true).map Grid.toRows)
private def box23830_8_gram14_right : Option (Grid 12) := box23830_8_gram14_rightRows.map Grid.ofRows
private theorem box23830_8_gram14_right_eq : splitChild? row23830Orientation.signs box23830_8_gram14_run0 0 0 1 11 (79152518408003) true = box23830_8_gram14_right := by decide +kernel

private def box23830_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram14_left.bind (run row23830Orientation.signs 14 0x86b932404253703294b0b6903240425390434351405194b054b1b051))).map Grid.toRows)
private def box23830_8_gram15_run0 : Option (Grid 12) := box23830_8_gram15_run0Rows.map Grid.ofRows
private theorem box23830_8_gram15_run0_eq : (box23830_8_gram14_left.bind (run row23830Orientation.signs 14 0x86b932404253703294b0b6903240425390434351405194b054b1b051)) = box23830_8_gram15_run0 := by decide +kernel

private theorem box23830_8_gram15_run : box23830_8_gram14_left.bind (run row23830Orientation.signs 14 0x86b932404253703294b0b6903240425390434351405194b054b1b051) = box23830_8_gram15_run0 :=
  box23830_8_gram15_run0_eq

private def box23830_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram15_run0 0 0 0 5 (196362625661373) false).map Grid.toRows)
private def box23830_8_gram15_left : Option (Grid 12) := box23830_8_gram15_leftRows.map Grid.ofRows
private theorem box23830_8_gram15_left_eq : splitChild? row23830Orientation.signs box23830_8_gram15_run0 0 0 0 5 (196362625661373) false = box23830_8_gram15_left := by decide +kernel

private def box23830_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram15_run0 0 0 0 5 (196362625661373) true).map Grid.toRows)
private def box23830_8_gram15_right : Option (Grid 12) := box23830_8_gram15_rightRows.map Grid.ofRows
private theorem box23830_8_gram15_right_eq : splitChild? row23830Orientation.signs box23830_8_gram15_run0 0 0 0 5 (196362625661373) true = box23830_8_gram15_right := by decide +kernel

private def box23830_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram15_left.bind (run row23830Orientation.signs 32 0x60a4a0946094a964a07264a774a6a296a2767685867576a49243867286b165b194b064b061b0b690742074a676a482534253904376427432703294b064b0b6906490324074204253705390434351b05140515310))).map Grid.toRows)
private def box23830_8_gram16_run0 : Option (Grid 12) := box23830_8_gram16_run0Rows.map Grid.ofRows
private theorem box23830_8_gram16_run0_eq : (box23830_8_gram15_left.bind (run row23830Orientation.signs 32 0x60a4a0946094a964a07264a774a6a296a2767685867576a49243867286b165b194b064b061b0b690742074a676a482534253904376427432703294b064b0b6906490324074204253705390434351b05140515310)) = box23830_8_gram16_run0 := by decide +kernel

private def box23830_8_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram16_run0.bind (run row23830Orientation.signs 10 0x60a4a0946094a964a07264a774a6a296a2767685))).map Grid.toRows)
private def box23830_8_gram16_run32 : Option (Grid 12) := box23830_8_gram16_run32Rows.map Grid.ofRows
private theorem box23830_8_gram16_run32_eq : (box23830_8_gram16_run0.bind (run row23830Orientation.signs 10 0x60a4a0946094a964a07264a774a6a296a2767685)) = box23830_8_gram16_run32 := by decide +kernel

private theorem box23830_8_gram16_run : box23830_8_gram15_left.bind (run row23830Orientation.signs 42 0x60a4a0946094a964a07264a774a6a296a2767685867576a49243867286b165b194b064b061b0b690742074a676a482534253904376427432703294b064b0b6906490324074204253705390434351b05140515310) = box23830_8_gram16_run32 :=
  run_from_eq row23830Orientation.signs 32 10 0x60a4a0946094a964a07264a774a6a296a2767685867576a49243867286b165b194b064b061b0b690742074a676a482534253904376427432703294b064b0b6906490324074204253705390434351b05140515310 box23830_8_gram16_run0_eq (box23830_8_gram16_run32_eq)

def box23830_8_gram16 : Tree 12 := .close 42 0x60a4a0946094a964a07264a774a6a296a2767685867576a49243867286b165b194b064b061b0b690742074a676a482534253904376427432703294b064b0b6906490324074204253705390434351b05140515310
private theorem box23830_8_gram16_checked : box23830_8_gram16.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box23830_8_gram16_run (by decide +kernel)

private def box23830_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram15_right.bind (run row23830Orientation.signs 32 0xa0646493a0726072704276b1b78163b864a771b674a6a296b786a27661b57685867576a486726572756286b165b194b061b0b690649063b964a774a676a4924390436172b762764294b0b69064907420712074a676a4425321539043764274327132703294b064b0b69064903240742073858253425321539043b3514351b251b051405121505310))).map Grid.toRows)
private def box23830_8_gram17_run0 : Option (Grid 12) := box23830_8_gram17_run0Rows.map Grid.ofRows
private theorem box23830_8_gram17_run0_eq : (box23830_8_gram15_right.bind (run row23830Orientation.signs 32 0xa0646493a0726072704276b1b78163b864a771b674a6a296b786a27661b57685867576a486726572756286b165b194b061b0b690649063b964a774a676a4924390436172b762764294b0b69064907420712074a676a4425321539043764274327132703294b064b0b69064903240742073858253425321539043b3514351b251b051405121505310)) = box23830_8_gram17_run0 := by decide +kernel

private def box23830_8_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram17_run0.bind (run row23830Orientation.signs 32 0xa0646493a0726072704276b1b78163b864a771b674a6a296b786a27661b57685867576a486726572756286b165b194b061b0b690649063b964a774a676a4924390436172b7627642))).map Grid.toRows)
private def box23830_8_gram17_run32 : Option (Grid 12) := box23830_8_gram17_run32Rows.map Grid.ofRows
private theorem box23830_8_gram17_run32_eq : (box23830_8_gram17_run0.bind (run row23830Orientation.signs 32 0xa0646493a0726072704276b1b78163b864a771b674a6a296b786a27661b57685867576a486726572756286b165b194b061b0b690649063b964a774a676a4924390436172b7627642)) = box23830_8_gram17_run32 := by decide +kernel

private def box23830_8_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram17_run32.bind (run row23830Orientation.signs 4 0xa0646493a0726072))).map Grid.toRows)
private def box23830_8_gram17_run64 : Option (Grid 12) := box23830_8_gram17_run64Rows.map Grid.ofRows
private theorem box23830_8_gram17_run64_eq : (box23830_8_gram17_run32.bind (run row23830Orientation.signs 4 0xa0646493a0726072)) = box23830_8_gram17_run64 := by decide +kernel

private theorem box23830_8_gram17_run : box23830_8_gram15_right.bind (run row23830Orientation.signs 68 0xa0646493a0726072704276b1b78163b864a771b674a6a296b786a27661b57685867576a486726572756286b165b194b061b0b690649063b964a774a676a4924390436172b762764294b0b69064907420712074a676a4425321539043764274327132703294b064b0b69064903240742073858253425321539043b3514351b251b051405121505310) = box23830_8_gram17_run64 :=
  run_from_eq row23830Orientation.signs 32 36 0xa0646493a0726072704276b1b78163b864a771b674a6a296b786a27661b57685867576a486726572756286b165b194b061b0b690649063b964a774a676a4924390436172b762764294b0b69064907420712074a676a4425321539043764274327132703294b064b0b69064903240742073858253425321539043b3514351b251b051405121505310 box23830_8_gram17_run0_eq (run_from_eq row23830Orientation.signs 32 4 0xa0646493a0726072704276b1b78163b864a771b674a6a296b786a27661b57685867576a486726572756286b165b194b061b0b690649063b964a774a676a4924390436172b7627642 box23830_8_gram17_run32_eq (box23830_8_gram17_run64_eq))

def box23830_8_gram17 : Tree 12 := .close 68 0xa0646493a0726072704276b1b78163b864a771b674a6a296b786a27661b57685867576a486726572756286b165b194b061b0b690649063b964a774a676a4924390436172b762764294b0b69064907420712074a676a4425321539043764274327132703294b064b0b69064903240742073858253425321539043b3514351b251b051405121505310
private theorem box23830_8_gram17_checked : box23830_8_gram17.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box23830_8_gram17_run (by decide +kernel)

def box23830_8_gram15 : Tree 12 := .split 14 0x86b932404253703294b0b6903240425390434351405194b054b1b051 0 5 (196362625661373) box23830_8_gram16 box23830_8_gram17
private theorem box23830_8_gram15_checked : box23830_8_gram15.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box23830_8_gram15_run box23830_8_gram15_left_eq box23830_8_gram15_right_eq box23830_8_gram16_checked box23830_8_gram17_checked

private def box23830_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram14_right.bind (run row23830Orientation.signs 7 0x7032324042534351405154b1b051))).map Grid.toRows)
private def box23830_8_gram18_run0 : Option (Grid 12) := box23830_8_gram18_run0Rows.map Grid.ofRows
private theorem box23830_8_gram18_run0_eq : (box23830_8_gram14_right.bind (run row23830Orientation.signs 7 0x7032324042534351405154b1b051)) = box23830_8_gram18_run0 := by decide +kernel

private theorem box23830_8_gram18_run : box23830_8_gram14_right.bind (run row23830Orientation.signs 7 0x7032324042534351405154b1b051) = box23830_8_gram18_run0 :=
  box23830_8_gram18_run0_eq

private def box23830_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram18_run0 0 0 0 5 (196362625661373) false).map Grid.toRows)
private def box23830_8_gram18_left : Option (Grid 12) := box23830_8_gram18_leftRows.map Grid.ofRows
private theorem box23830_8_gram18_left_eq : splitChild? row23830Orientation.signs box23830_8_gram18_run0 0 0 0 5 (196362625661373) false = box23830_8_gram18_left := by decide +kernel

private def box23830_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram18_run0 0 0 0 5 (196362625661373) true).map Grid.toRows)
private def box23830_8_gram18_right : Option (Grid 12) := box23830_8_gram18_rightRows.map Grid.ofRows
private theorem box23830_8_gram18_right_eq : splitChild? row23830Orientation.signs box23830_8_gram18_run0 0 0 0 5 (196362625661373) true = box23830_8_gram18_right := by decide +kernel

private def box23830_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram18_left.bind (run row23830Orientation.signs 32 0x608770b6b78680767685867576a470946572756286b16541b690742064a774a67685867576a4709490438672657261729762756286b1654197b874a676a4657261727652654194b064b061b0b6906490b76086b974a676a482539043617276527132b781654194b064b061b0b6906490742074a676a4425390437652654194b064b061b0b690649092403240742042537053904394b03240b7207120738598b342537153805370539043b3514351b251b051405194b021505310))).map Grid.toRows)
private def box23830_8_gram19_run0 : Option (Grid 12) := box23830_8_gram19_run0Rows.map Grid.ofRows
private theorem box23830_8_gram19_run0_eq : (box23830_8_gram18_left.bind (run row23830Orientation.signs 32 0x608770b6b78680767685867576a470946572756286b16541b690742064a774a67685867576a4709490438672657261729762756286b1654197b874a676a4657261727652654194b064b061b0b6906490b76086b974a676a482539043617276527132b781654194b064b061b0b6906490742074a676a4425390437652654194b064b061b0b690649092403240742042537053904394b03240b7207120738598b342537153805370539043b3514351b251b051405194b021505310)) = box23830_8_gram19_run0 := by decide +kernel

private def box23830_8_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram19_run0.bind (run row23830Orientation.signs 32 0x608770b6b78680767685867576a470946572756286b16541b690742064a774a67685867576a4709490438672657261729762756286b1654197b874a676a4657261727652654194b064b061b0b6906490b76086b974a676a482539043617276527132b781654194b064b061b0b6906490742074a676a442539043))).map Grid.toRows)
private def box23830_8_gram19_run32 : Option (Grid 12) := box23830_8_gram19_run32Rows.map Grid.ofRows
private theorem box23830_8_gram19_run32_eq : (box23830_8_gram19_run0.bind (run row23830Orientation.signs 32 0x608770b6b78680767685867576a470946572756286b16541b690742064a774a67685867576a4709490438672657261729762756286b1654197b874a676a4657261727652654194b064b061b0b6906490b76086b974a676a482539043617276527132b781654194b064b061b0b6906490742074a676a442539043)) = box23830_8_gram19_run32 := by decide +kernel

private def box23830_8_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram19_run32.bind (run row23830Orientation.signs 29 0x608770b6b78680767685867576a470946572756286b16541b690742064a774a67685867576a4709490438672657261729762756286b1654197b8))).map Grid.toRows)
private def box23830_8_gram19_run64 : Option (Grid 12) := box23830_8_gram19_run64Rows.map Grid.ofRows
private theorem box23830_8_gram19_run64_eq : (box23830_8_gram19_run32.bind (run row23830Orientation.signs 29 0x608770b6b78680767685867576a470946572756286b16541b690742064a774a67685867576a4709490438672657261729762756286b1654197b8)) = box23830_8_gram19_run64 := by decide +kernel

private theorem box23830_8_gram19_run : box23830_8_gram18_left.bind (run row23830Orientation.signs 93 0x608770b6b78680767685867576a470946572756286b16541b690742064a774a67685867576a4709490438672657261729762756286b1654197b874a676a4657261727652654194b064b061b0b6906490b76086b974a676a482539043617276527132b781654194b064b061b0b6906490742074a676a4425390437652654194b064b061b0b690649092403240742042537053904394b03240b7207120738598b342537153805370539043b3514351b251b051405194b021505310) = box23830_8_gram19_run64 :=
  run_from_eq row23830Orientation.signs 32 61 0x608770b6b78680767685867576a470946572756286b16541b690742064a774a67685867576a4709490438672657261729762756286b1654197b874a676a4657261727652654194b064b061b0b6906490b76086b974a676a482539043617276527132b781654194b064b061b0b6906490742074a676a4425390437652654194b064b061b0b690649092403240742042537053904394b03240b7207120738598b342537153805370539043b3514351b251b051405194b021505310 box23830_8_gram19_run0_eq (run_from_eq row23830Orientation.signs 32 29 0x608770b6b78680767685867576a470946572756286b16541b690742064a774a67685867576a4709490438672657261729762756286b1654197b874a676a4657261727652654194b064b061b0b6906490b76086b974a676a482539043617276527132b781654194b064b061b0b6906490742074a676a442539043 box23830_8_gram19_run32_eq (box23830_8_gram19_run64_eq))

def box23830_8_gram19 : Tree 12 := .close 93 0x608770b6b78680767685867576a470946572756286b16541b690742064a774a67685867576a4709490438672657261729762756286b1654197b874a676a4657261727652654194b064b061b0b6906490b76086b974a676a482539043617276527132b781654194b064b061b0b6906490742074a676a4425390437652654194b064b061b0b690649092403240742042537053904394b03240b7207120738598b342537153805370539043b3514351b251b051405194b021505310
private theorem box23830_8_gram19_checked : box23830_8_gram19.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box23830_8_gram19_run (by decide +kernel)

private def box23830_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram18_right.bind (run row23830Orientation.signs 32 0x74a676a474a676a46172765286b1654174a676a461727652654164b0b69074a676a4904361727652654194b064b061b0b69074a676a4904361727652654194b064b0b690649074a676a4825390437652654194b064b061b0b690649032407420712074a676a44253215390437652654194b064b061b0b69064903240742086b9425371539043703294b0b69032407385425390434351b051405194b021505310))).map Grid.toRows)
private def box23830_8_gram20_run0 : Option (Grid 12) := box23830_8_gram20_run0Rows.map Grid.ofRows
private theorem box23830_8_gram20_run0_eq : (box23830_8_gram18_right.bind (run row23830Orientation.signs 32 0x74a676a474a676a46172765286b1654174a676a461727652654164b0b69074a676a4904361727652654194b064b061b0b69074a676a4904361727652654194b064b0b690649074a676a4825390437652654194b064b061b0b690649032407420712074a676a44253215390437652654194b064b061b0b69064903240742086b9425371539043703294b0b69032407385425390434351b051405194b021505310)) = box23830_8_gram20_run0 := by decide +kernel

private def box23830_8_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram20_run0.bind (run row23830Orientation.signs 32 0x74a676a474a676a46172765286b1654174a676a461727652654164b0b69074a676a4904361727652654194b064b061b0b69074a676a4904361727652654194b064b0b690649074a676a4825390437652654194b064b061b0b690649032407420))).map Grid.toRows)
private def box23830_8_gram20_run32 : Option (Grid 12) := box23830_8_gram20_run32Rows.map Grid.ofRows
private theorem box23830_8_gram20_run32_eq : (box23830_8_gram20_run0.bind (run row23830Orientation.signs 32 0x74a676a474a676a46172765286b1654174a676a461727652654164b0b69074a676a4904361727652654194b064b061b0b69074a676a4904361727652654194b064b0b690649074a676a4825390437652654194b064b061b0b690649032407420)) = box23830_8_gram20_run32 := by decide +kernel

private def box23830_8_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram20_run32.bind (run row23830Orientation.signs 16 0x74a676a474a676a46172765286b1654174a676a461727652654164b0b69074a6))).map Grid.toRows)
private def box23830_8_gram20_run64 : Option (Grid 12) := box23830_8_gram20_run64Rows.map Grid.ofRows
private theorem box23830_8_gram20_run64_eq : (box23830_8_gram20_run32.bind (run row23830Orientation.signs 16 0x74a676a474a676a46172765286b1654174a676a461727652654164b0b69074a6)) = box23830_8_gram20_run64 := by decide +kernel

private theorem box23830_8_gram20_run : box23830_8_gram18_right.bind (run row23830Orientation.signs 80 0x74a676a474a676a46172765286b1654174a676a461727652654164b0b69074a676a4904361727652654194b064b061b0b69074a676a4904361727652654194b064b0b690649074a676a4825390437652654194b064b061b0b690649032407420712074a676a44253215390437652654194b064b061b0b69064903240742086b9425371539043703294b0b69032407385425390434351b051405194b021505310) = box23830_8_gram20_run64 :=
  run_from_eq row23830Orientation.signs 32 48 0x74a676a474a676a46172765286b1654174a676a461727652654164b0b69074a676a4904361727652654194b064b061b0b69074a676a4904361727652654194b064b0b690649074a676a4825390437652654194b064b061b0b690649032407420712074a676a44253215390437652654194b064b061b0b69064903240742086b9425371539043703294b0b69032407385425390434351b051405194b021505310 box23830_8_gram20_run0_eq (run_from_eq row23830Orientation.signs 32 16 0x74a676a474a676a46172765286b1654174a676a461727652654164b0b69074a676a4904361727652654194b064b061b0b69074a676a4904361727652654194b064b0b690649074a676a4825390437652654194b064b061b0b690649032407420 box23830_8_gram20_run32_eq (box23830_8_gram20_run64_eq))

private def box23830_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram20_run64 0 0 1 11 (84844666808994) false).map Grid.toRows)
private def box23830_8_gram20_left : Option (Grid 12) := box23830_8_gram20_leftRows.map Grid.ofRows
private theorem box23830_8_gram20_left_eq : splitChild? row23830Orientation.signs box23830_8_gram20_run64 0 0 1 11 (84844666808994) false = box23830_8_gram20_left := by decide +kernel

private def box23830_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram20_run64 0 0 1 11 (84844666808994) true).map Grid.toRows)
private def box23830_8_gram20_right : Option (Grid 12) := box23830_8_gram20_rightRows.map Grid.ofRows
private theorem box23830_8_gram20_right_eq : splitChild? row23830Orientation.signs box23830_8_gram20_run64 0 0 1 11 (84844666808994) true = box23830_8_gram20_right := by decide +kernel

private def box23830_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram20_left.bind (run row23830Orientation.signs 32 0x9076768597a476a47094a9649743904343514051654194b064b061b0b690742097b864a774a661b5768573858675b76598b342538672657286b185b165b154b1b351b051))).map Grid.toRows)
private def box23830_8_gram21_run0 : Option (Grid 12) := box23830_8_gram21_run0Rows.map Grid.ofRows
private theorem box23830_8_gram21_run0_eq : (box23830_8_gram20_left.bind (run row23830Orientation.signs 32 0x9076768597a476a47094a9649743904343514051654194b064b061b0b690742097b864a774a661b5768573858675b76598b342538672657286b185b165b154b1b351b051)) = box23830_8_gram21_run0 := by decide +kernel

private def box23830_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram21_run0.bind (run row23830Orientation.signs 2 0x90767685))).map Grid.toRows)
private def box23830_8_gram21_run32 : Option (Grid 12) := box23830_8_gram21_run32Rows.map Grid.ofRows
private theorem box23830_8_gram21_run32_eq : (box23830_8_gram21_run0.bind (run row23830Orientation.signs 2 0x90767685)) = box23830_8_gram21_run32 := by decide +kernel

private theorem box23830_8_gram21_run : box23830_8_gram20_left.bind (run row23830Orientation.signs 34 0x9076768597a476a47094a9649743904343514051654194b064b061b0b690742097b864a774a661b5768573858675b76598b342538672657286b185b165b154b1b351b051) = box23830_8_gram21_run32 :=
  run_from_eq row23830Orientation.signs 32 2 0x9076768597a476a47094a9649743904343514051654194b064b061b0b690742097b864a774a661b5768573858675b76598b342538672657286b185b165b154b1b351b051 box23830_8_gram21_run0_eq (box23830_8_gram21_run32_eq)

def box23830_8_gram21 : Tree 12 := .close 34 0x9076768597a476a47094a9649743904343514051654194b064b061b0b690742097b864a774a661b5768573858675b76598b342538672657286b185b165b154b1b351b051
private theorem box23830_8_gram21_checked : box23830_8_gram21.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box23830_8_gram21_run (by decide +kernel)

private def box23830_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram20_right.bind (run row23830Orientation.signs 32 0x649394b063b963b864a774a67685867576a49043743286b143514051654194b064b061b0b690324074a676857385867576a4425390438672657285b154b140b1b351b051))).map Grid.toRows)
private def box23830_8_gram22_run0 : Option (Grid 12) := box23830_8_gram22_run0Rows.map Grid.ofRows
private theorem box23830_8_gram22_run0_eq : (box23830_8_gram20_right.bind (run row23830Orientation.signs 32 0x649394b063b963b864a774a67685867576a49043743286b143514051654194b064b061b0b690324074a676857385867576a4425390438672657285b154b140b1b351b051)) = box23830_8_gram22_run0 := by decide +kernel

private def box23830_8_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram22_run0.bind (run row23830Orientation.signs 2 0x649394b0))).map Grid.toRows)
private def box23830_8_gram22_run32 : Option (Grid 12) := box23830_8_gram22_run32Rows.map Grid.ofRows
private theorem box23830_8_gram22_run32_eq : (box23830_8_gram22_run0.bind (run row23830Orientation.signs 2 0x649394b0)) = box23830_8_gram22_run32 := by decide +kernel

private theorem box23830_8_gram22_run : box23830_8_gram20_right.bind (run row23830Orientation.signs 34 0x649394b063b963b864a774a67685867576a49043743286b143514051654194b064b061b0b690324074a676857385867576a4425390438672657285b154b140b1b351b051) = box23830_8_gram22_run32 :=
  run_from_eq row23830Orientation.signs 32 2 0x649394b063b963b864a774a67685867576a49043743286b143514051654194b064b061b0b690324074a676857385867576a4425390438672657285b154b140b1b351b051 box23830_8_gram22_run0_eq (box23830_8_gram22_run32_eq)

def box23830_8_gram22 : Tree 12 := .close 34 0x649394b063b963b864a774a67685867576a49043743286b143514051654194b064b061b0b690324074a676857385867576a4425390438672657285b154b140b1b351b051
private theorem box23830_8_gram22_checked : box23830_8_gram22.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram20_right = true :=
  Tree.checkToFrom_close_eq box23830_8_gram22_run (by decide +kernel)

def box23830_8_gram20 : Tree 12 := .split 80 0x74a676a474a676a46172765286b1654174a676a461727652654164b0b69074a676a4904361727652654194b064b061b0b69074a676a4904361727652654194b064b0b690649074a676a4825390437652654194b064b061b0b690649032407420712074a676a44253215390437652654194b064b061b0b69064903240742086b9425371539043703294b0b69032407385425390434351b051405194b021505310 1 11 (84844666808994) box23830_8_gram21 box23830_8_gram22
private theorem box23830_8_gram20_checked : box23830_8_gram20.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram18_right = true :=
  Tree.checkToFrom_split_eq box23830_8_gram20_run box23830_8_gram20_left_eq box23830_8_gram20_right_eq box23830_8_gram21_checked box23830_8_gram22_checked

def box23830_8_gram18 : Tree 12 := .split 7 0x7032324042534351405154b1b051 0 5 (196362625661373) box23830_8_gram19 box23830_8_gram20
private theorem box23830_8_gram18_checked : box23830_8_gram18.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box23830_8_gram18_run box23830_8_gram18_left_eq box23830_8_gram18_right_eq box23830_8_gram19_checked box23830_8_gram20_checked

def box23830_8_gram14 : Tree 12 := .split 2 0x73855310 1 11 (79152518408003) box23830_8_gram15 box23830_8_gram18
private theorem box23830_8_gram14_checked : box23830_8_gram14.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box23830_8_gram14_run box23830_8_gram14_left_eq box23830_8_gram14_right_eq box23830_8_gram15_checked box23830_8_gram18_checked

def box23830_8_gram6 : Tree 12 := .split 0 0x0 0 5 (185612445021838) box23830_8_gram7 box23830_8_gram14
theorem box23830_8_gram6_checked : box23830_8_gram6.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box23830_8_gram6_run box23830_8_gram6_left_eq box23830_8_gram6_right_eq box23830_8_gram7_checked box23830_8_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
