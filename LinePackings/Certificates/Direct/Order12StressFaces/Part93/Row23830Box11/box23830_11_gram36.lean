module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box11.Bounds

/-! # Gram checks for row 23830 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23830_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram35_left.bind (run row23830Orientation.signs 14 0x21303210213032102130321021303210213073857032325021505310))).map Grid.toRows)
private def box23830_11_gram36_run0 : Option (Grid 12) := box23830_11_gram36_run0Rows.map Grid.ofRows
private theorem box23830_11_gram36_run0_eq : (box23830_11_gram35_left.bind (run row23830Orientation.signs 14 0x21303210213032102130321021303210213073857032325021505310)) = box23830_11_gram36_run0 := by decide +kernel

private theorem box23830_11_gram36_run : box23830_11_gram35_left.bind (run row23830Orientation.signs 14 0x21303210213032102130321021303210213073857032325021505310) = box23830_11_gram36_run0 :=
  box23830_11_gram36_run0_eq

private def box23830_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram36_run0 0 0 1 11 (102608086506629) false).map Grid.toRows)
private def box23830_11_gram36_left : Option (Grid 12) := box23830_11_gram36_leftRows.map Grid.ofRows
private theorem box23830_11_gram36_left_eq : splitChild? row23830Orientation.signs box23830_11_gram36_run0 0 0 1 11 (102608086506629) false = box23830_11_gram36_left := by decide +kernel

private def box23830_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram36_run0 0 0 1 11 (102608086506629) true).map Grid.toRows)
private def box23830_11_gram36_right : Option (Grid 12) := box23830_11_gram36_rightRows.map Grid.ofRows
private theorem box23830_11_gram36_right_eq : splitChild? row23830Orientation.signs box23830_11_gram36_run0 0 0 1 11 (102608086506629) true = box23830_11_gram36_right := by decide +kernel

private def box23830_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram36_left.bind (run row23830Orientation.signs 4 0x86b9b69054b1b051))).map Grid.toRows)
private def box23830_11_gram37_run0 : Option (Grid 12) := box23830_11_gram37_run0Rows.map Grid.ofRows
private theorem box23830_11_gram37_run0_eq : (box23830_11_gram36_left.bind (run row23830Orientation.signs 4 0x86b9b69054b1b051)) = box23830_11_gram37_run0 := by decide +kernel

private theorem box23830_11_gram37_run : box23830_11_gram36_left.bind (run row23830Orientation.signs 4 0x86b9b69054b1b051) = box23830_11_gram37_run0 :=
  box23830_11_gram37_run0_eq

private def box23830_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram37_run0 0 0 0 5 (175995856655868) false).map Grid.toRows)
private def box23830_11_gram37_left : Option (Grid 12) := box23830_11_gram37_leftRows.map Grid.ofRows
private theorem box23830_11_gram37_left_eq : splitChild? row23830Orientation.signs box23830_11_gram37_run0 0 0 0 5 (175995856655868) false = box23830_11_gram37_left := by decide +kernel

private def box23830_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram37_run0 0 0 0 5 (175995856655868) true).map Grid.toRows)
private def box23830_11_gram37_right : Option (Grid 12) := box23830_11_gram37_rightRows.map Grid.ofRows
private theorem box23830_11_gram37_right_eq : splitChild? row23830Orientation.signs box23830_11_gram37_run0 0 0 0 5 (175995856655868) true = box23830_11_gram37_right := by decide +kernel

private def box23830_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram37_left.bind (run row23830Orientation.signs 32 0x738575327132213032107385a243a372753242512130321073857532213071203210738575322130b72032107385a3947532b6908430213032107385805370534351b251b051405121505310))).map Grid.toRows)
private def box23830_11_gram38_run0 : Option (Grid 12) := box23830_11_gram38_run0Rows.map Grid.ofRows
private theorem box23830_11_gram38_run0_eq : (box23830_11_gram37_left.bind (run row23830Orientation.signs 32 0x738575327132213032107385a243a372753242512130321073857532213071203210738575322130b72032107385a3947532b6908430213032107385805370534351b251b051405121505310)) = box23830_11_gram38_run0 := by decide +kernel

private def box23830_11_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram38_run0.bind (run row23830Orientation.signs 6 0x738575327132213032107385))).map Grid.toRows)
private def box23830_11_gram38_run32 : Option (Grid 12) := box23830_11_gram38_run32Rows.map Grid.ofRows
private theorem box23830_11_gram38_run32_eq : (box23830_11_gram38_run0.bind (run row23830Orientation.signs 6 0x738575327132213032107385)) = box23830_11_gram38_run32 := by decide +kernel

private theorem box23830_11_gram38_run : box23830_11_gram37_left.bind (run row23830Orientation.signs 38 0x738575327132213032107385a243a372753242512130321073857532213071203210738575322130b72032107385a3947532b6908430213032107385805370534351b251b051405121505310) = box23830_11_gram38_run32 :=
  run_from_eq row23830Orientation.signs 32 6 0x738575327132213032107385a243a372753242512130321073857532213071203210738575322130b72032107385a3947532b6908430213032107385805370534351b251b051405121505310 box23830_11_gram38_run0_eq (box23830_11_gram38_run32_eq)

private def box23830_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram38_run32 0 0 1 11 (97100078213662) false).map Grid.toRows)
private def box23830_11_gram38_left : Option (Grid 12) := box23830_11_gram38_leftRows.map Grid.ofRows
private theorem box23830_11_gram38_left_eq : splitChild? row23830Orientation.signs box23830_11_gram38_run32 0 0 1 11 (97100078213662) false = box23830_11_gram38_left := by decide +kernel

private def box23830_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram38_run32 0 0 1 11 (97100078213662) true).map Grid.toRows)
private def box23830_11_gram38_right : Option (Grid 12) := box23830_11_gram38_rightRows.map Grid.ofRows
private theorem box23830_11_gram38_right_eq : splitChild? row23830Orientation.signs box23830_11_gram38_run32 0 0 1 11 (97100078213662) true = box23830_11_gram38_right := by decide +kernel

private def box23830_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram38_left.bind (run row23830Orientation.signs 32 0x907697a476a470946094a9649764906476526042753297b864a774a6738576a497627652b7327532742064a774a6738576a442537652753285b1432194b064b081307420431074a6738580b476a4425365b276527532435142514051b32164b0b690924084307420b310738580b498b3425365b2753285b184b154b1b781b351b251b051))).map Grid.toRows)
private def box23830_11_gram39_run0 : Option (Grid 12) := box23830_11_gram39_run0Rows.map Grid.ofRows
private theorem box23830_11_gram39_run0_eq : (box23830_11_gram38_left.bind (run row23830Orientation.signs 32 0x907697a476a470946094a9649764906476526042753297b864a774a6738576a497627652b7327532742064a774a6738576a442537652753285b1432194b064b081307420431074a6738580b476a4425365b276527532435142514051b32164b0b690924084307420b310738580b498b3425365b2753285b184b154b1b781b351b251b051)) = box23830_11_gram39_run0 := by decide +kernel

private def box23830_11_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram39_run0.bind (run row23830Orientation.signs 32 0x907697a476a470946094a9649764906476526042753297b864a774a6738576a497627652b7327532742064a774a6738576a442537652753285b1432194b064b081307420))).map Grid.toRows)
private def box23830_11_gram39_run32 : Option (Grid 12) := box23830_11_gram39_run32Rows.map Grid.ofRows
private theorem box23830_11_gram39_run32_eq : (box23830_11_gram39_run0.bind (run row23830Orientation.signs 32 0x907697a476a470946094a9649764906476526042753297b864a774a6738576a497627652b7327532742064a774a6738576a442537652753285b1432194b064b081307420)) = box23830_11_gram39_run32 := by decide +kernel

private def box23830_11_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram39_run32.bind (run row23830Orientation.signs 2 0x907697a4))).map Grid.toRows)
private def box23830_11_gram39_run64 : Option (Grid 12) := box23830_11_gram39_run64Rows.map Grid.ofRows
private theorem box23830_11_gram39_run64_eq : (box23830_11_gram39_run32.bind (run row23830Orientation.signs 2 0x907697a4)) = box23830_11_gram39_run64 := by decide +kernel

private theorem box23830_11_gram39_run : box23830_11_gram38_left.bind (run row23830Orientation.signs 66 0x907697a476a470946094a9649764906476526042753297b864a774a6738576a497627652b7327532742064a774a6738576a442537652753285b1432194b064b081307420431074a6738580b476a4425365b276527532435142514051b32164b0b690924084307420b310738580b498b3425365b2753285b184b154b1b781b351b251b051) = box23830_11_gram39_run64 :=
  run_from_eq row23830Orientation.signs 32 34 0x907697a476a470946094a9649764906476526042753297b864a774a6738576a497627652b7327532742064a774a6738576a442537652753285b1432194b064b081307420431074a6738580b476a4425365b276527532435142514051b32164b0b690924084307420b310738580b498b3425365b2753285b184b154b1b781b351b251b051 box23830_11_gram39_run0_eq (run_from_eq row23830Orientation.signs 32 2 0x907697a476a470946094a9649764906476526042753297b864a774a6738576a497627652b7327532742064a774a6738576a442537652753285b1432194b064b081307420 box23830_11_gram39_run32_eq (box23830_11_gram39_run64_eq))

def box23830_11_gram39 : Tree 12 := .close 66 0x907697a476a470946094a9649764906476526042753297b864a774a6738576a497627652b7327532742064a774a6738576a442537652753285b1432194b064b081307420431074a6738580b476a4425365b276527532435142514051b32164b0b690924084307420b310738580b498b3425365b2753285b184b154b1b781b351b251b051
private theorem box23830_11_gram39_checked : box23830_11_gram39.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram38_left = true :=
  Tree.checkToFrom_close_eq box23830_11_gram39_run (by decide +kernel)

private def box23830_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram38_right.bind (run row23830Orientation.signs 32 0xa064a093a0439043a3726072a9627642a34243216490924064a794a674a692a642a6a296a27676a4a9409240742064a774a676a442537053a0727652753294b064b074207385a24365b2a3727532435142514051b6907385a243a372753285b154b142b1b251b051))).map Grid.toRows)
private def box23830_11_gram40_run0 : Option (Grid 12) := box23830_11_gram40_run0Rows.map Grid.ofRows
private theorem box23830_11_gram40_run0_eq : (box23830_11_gram38_right.bind (run row23830Orientation.signs 32 0xa064a093a0439043a3726072a9627642a34243216490924064a794a674a692a642a6a296a27676a4a9409240742064a774a676a442537053a0727652753294b064b074207385a24365b2a3727532435142514051b6907385a243a372753285b154b142b1b251b051)) = box23830_11_gram40_run0 := by decide +kernel

private def box23830_11_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram40_run0.bind (run row23830Orientation.signs 20 0xa064a093a0439043a3726072a9627642a34243216490924064a794a674a692a642a6a296a27676a4))).map Grid.toRows)
private def box23830_11_gram40_run32 : Option (Grid 12) := box23830_11_gram40_run32Rows.map Grid.ofRows
private theorem box23830_11_gram40_run32_eq : (box23830_11_gram40_run0.bind (run row23830Orientation.signs 20 0xa064a093a0439043a3726072a9627642a34243216490924064a794a674a692a642a6a296a27676a4)) = box23830_11_gram40_run32 := by decide +kernel

private theorem box23830_11_gram40_run : box23830_11_gram38_right.bind (run row23830Orientation.signs 52 0xa064a093a0439043a3726072a9627642a34243216490924064a794a674a692a642a6a296a27676a4a9409240742064a774a676a442537053a0727652753294b064b074207385a24365b2a3727532435142514051b6907385a243a372753285b154b142b1b251b051) = box23830_11_gram40_run32 :=
  run_from_eq row23830Orientation.signs 32 20 0xa064a093a0439043a3726072a9627642a34243216490924064a794a674a692a642a6a296a27676a4a9409240742064a774a676a442537053a0727652753294b064b074207385a24365b2a3727532435142514051b6907385a243a372753285b154b142b1b251b051 box23830_11_gram40_run0_eq (box23830_11_gram40_run32_eq)

def box23830_11_gram40 : Tree 12 := .close 52 0xa064a093a0439043a3726072a9627642a34243216490924064a794a674a692a642a6a296a27676a4a9409240742064a774a676a442537053a0727652753294b064b074207385a24365b2a3727532435142514051b6907385a243a372753285b154b142b1b251b051
private theorem box23830_11_gram40_checked : box23830_11_gram40.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram38_right = true :=
  Tree.checkToFrom_close_eq box23830_11_gram40_run (by decide +kernel)

def box23830_11_gram38 : Tree 12 := .split 38 0x738575327132213032107385a243a372753242512130321073857532213071203210738575322130b72032107385a3947532b6908430213032107385805370534351b251b051405121505310 1 11 (97100078213662) box23830_11_gram39 box23830_11_gram40
private theorem box23830_11_gram38_checked : box23830_11_gram38.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram37_left = true :=
  Tree.checkToFrom_split_eq box23830_11_gram38_run box23830_11_gram38_left_eq box23830_11_gram38_right_eq box23830_11_gram39_checked box23830_11_gram40_checked

private def box23830_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram37_right.bind (run row23830Orientation.signs 10 0xb7207120321070537385b251b051405121505310))).map Grid.toRows)
private def box23830_11_gram41_run0 : Option (Grid 12) := box23830_11_gram41_run0Rows.map Grid.ofRows
private theorem box23830_11_gram41_run0_eq : (box23830_11_gram37_right.bind (run row23830Orientation.signs 10 0xb7207120321070537385b251b051405121505310)) = box23830_11_gram41_run0 := by decide +kernel

private theorem box23830_11_gram41_run : box23830_11_gram37_right.bind (run row23830Orientation.signs 10 0xb7207120321070537385b251b051405121505310) = box23830_11_gram41_run0 :=
  box23830_11_gram41_run0_eq

private def box23830_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram41_run0 0 0 1 11 (97100078213662) false).map Grid.toRows)
private def box23830_11_gram41_left : Option (Grid 12) := box23830_11_gram41_leftRows.map Grid.ofRows
private theorem box23830_11_gram41_left_eq : splitChild? row23830Orientation.signs box23830_11_gram41_run0 0 0 1 11 (97100078213662) false = box23830_11_gram41_left := by decide +kernel

private def box23830_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram41_run0 0 0 1 11 (97100078213662) true).map Grid.toRows)
private def box23830_11_gram41_right : Option (Grid 12) := box23830_11_gram41_rightRows.map Grid.ofRows
private theorem box23830_11_gram41_right_eq : splitChild? row23830Orientation.signs box23830_11_gram41_run0 0 0 1 11 (97100078213662) true = box23830_11_gram41_right := by decide +kernel

private def box23830_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram41_left.bind (run row23830Orientation.signs 32 0x8176867571b476a4617286b1b781654161b0b760b640712064a774a676a486726172764264b0b6902130742064a774a676a48253425390437642713294b064b0b69032407420425390434351405194b054b1b051))).map Grid.toRows)
private def box23830_11_gram42_run0 : Option (Grid 12) := box23830_11_gram42_run0Rows.map Grid.ofRows
private theorem box23830_11_gram42_run0_eq : (box23830_11_gram41_left.bind (run row23830Orientation.signs 32 0x8176867571b476a4617286b1b781654161b0b760b640712064a774a676a486726172764264b0b6902130742064a774a676a48253425390437642713294b064b0b69032407420425390434351405194b054b1b051)) = box23830_11_gram42_run0 := by decide +kernel

private def box23830_11_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram42_run0.bind (run row23830Orientation.signs 10 0x8176867571b476a4617286b1b781654161b0b760))).map Grid.toRows)
private def box23830_11_gram42_run32 : Option (Grid 12) := box23830_11_gram42_run32Rows.map Grid.ofRows
private theorem box23830_11_gram42_run32_eq : (box23830_11_gram42_run0.bind (run row23830Orientation.signs 10 0x8176867571b476a4617286b1b781654161b0b760)) = box23830_11_gram42_run32 := by decide +kernel

private theorem box23830_11_gram42_run : box23830_11_gram41_left.bind (run row23830Orientation.signs 42 0x8176867571b476a4617286b1b781654161b0b760b640712064a774a676a486726172764264b0b6902130742064a774a676a48253425390437642713294b064b0b69032407420425390434351405194b054b1b051) = box23830_11_gram42_run32 :=
  run_from_eq row23830Orientation.signs 32 10 0x8176867571b476a4617286b1b781654161b0b760b640712064a774a676a486726172764264b0b6902130742064a774a676a48253425390437642713294b064b0b69032407420425390434351405194b054b1b051 box23830_11_gram42_run0_eq (box23830_11_gram42_run32_eq)

def box23830_11_gram42 : Tree 12 := .close 42 0x8176867571b476a4617286b1b781654161b0b760b640712064a774a676a486726172764264b0b6902130742064a774a676a48253425390437642713294b064b0b69032407420425390434351405194b054b1b051
private theorem box23830_11_gram42_checked : box23830_11_gram42.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram41_left = true :=
  Tree.checkToFrom_close_eq box23830_11_gram42_run (by decide +kernel)

private def box23830_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram41_right.bind (run row23830Orientation.signs 32 0xa094a964a07264b064a0b690a296a27676a460a4a094a964a072a0b1ba40a94064a774a6a276a1b476a4a164a072764264b0b690ba40924064a774a6a27676a490436172a0727642742064a774a676a494b064b0b69074a676a44253a2439043a372764294b064b0b6903240742074a676a44253a2439043a372764294b064b061b0b69032404253904394b032407420ba94a394425390434351405194b054b1b051))).map Grid.toRows)
private def box23830_11_gram43_run0 : Option (Grid 12) := box23830_11_gram43_run0Rows.map Grid.ofRows
private theorem box23830_11_gram43_run0_eq : (box23830_11_gram41_right.bind (run row23830Orientation.signs 32 0xa094a964a07264b064a0b690a296a27676a460a4a094a964a072a0b1ba40a94064a774a6a276a1b476a4a164a072764264b0b690ba40924064a774a6a27676a490436172a0727642742064a774a676a494b064b0b69074a676a44253a2439043a372764294b064b0b6903240742074a676a44253a2439043a372764294b064b061b0b69032404253904394b032407420ba94a394425390434351405194b054b1b051)) = box23830_11_gram43_run0 := by decide +kernel

private def box23830_11_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram43_run0.bind (run row23830Orientation.signs 32 0xa094a964a07264b064a0b690a296a27676a460a4a094a964a072a0b1ba40a94064a774a6a276a1b476a4a164a072764264b0b690ba40924064a774a6a27676a490436172a0727642742064a774a676a494b064b0b69074a676a44253a2439043a372))).map Grid.toRows)
private def box23830_11_gram43_run32 : Option (Grid 12) := box23830_11_gram43_run32Rows.map Grid.ofRows
private theorem box23830_11_gram43_run32_eq : (box23830_11_gram43_run0.bind (run row23830Orientation.signs 32 0xa094a964a07264b064a0b690a296a27676a460a4a094a964a072a0b1ba40a94064a774a6a276a1b476a4a164a072764264b0b690ba40924064a774a6a27676a490436172a0727642742064a774a676a494b064b0b69074a676a44253a2439043a372)) = box23830_11_gram43_run32 := by decide +kernel

private def box23830_11_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram43_run32.bind (run row23830Orientation.signs 17 0xa094a964a07264b064a0b690a296a27676a460a4a094a964a072a0b1ba40a94064a7))).map Grid.toRows)
private def box23830_11_gram43_run64 : Option (Grid 12) := box23830_11_gram43_run64Rows.map Grid.ofRows
private theorem box23830_11_gram43_run64_eq : (box23830_11_gram43_run32.bind (run row23830Orientation.signs 17 0xa094a964a07264b064a0b690a296a27676a460a4a094a964a072a0b1ba40a94064a7)) = box23830_11_gram43_run64 := by decide +kernel

private theorem box23830_11_gram43_run : box23830_11_gram41_right.bind (run row23830Orientation.signs 81 0xa094a964a07264b064a0b690a296a27676a460a4a094a964a072a0b1ba40a94064a774a6a276a1b476a4a164a072764264b0b690ba40924064a774a6a27676a490436172a0727642742064a774a676a494b064b0b69074a676a44253a2439043a372764294b064b0b6903240742074a676a44253a2439043a372764294b064b061b0b69032404253904394b032407420ba94a394425390434351405194b054b1b051) = box23830_11_gram43_run64 :=
  run_from_eq row23830Orientation.signs 32 49 0xa094a964a07264b064a0b690a296a27676a460a4a094a964a072a0b1ba40a94064a774a6a276a1b476a4a164a072764264b0b690ba40924064a774a6a27676a490436172a0727642742064a774a676a494b064b0b69074a676a44253a2439043a372764294b064b0b6903240742074a676a44253a2439043a372764294b064b061b0b69032404253904394b032407420ba94a394425390434351405194b054b1b051 box23830_11_gram43_run0_eq (run_from_eq row23830Orientation.signs 32 17 0xa094a964a07264b064a0b690a296a27676a460a4a094a964a072a0b1ba40a94064a774a6a276a1b476a4a164a072764264b0b690ba40924064a774a6a27676a490436172a0727642742064a774a676a494b064b0b69074a676a44253a2439043a372 box23830_11_gram43_run32_eq (box23830_11_gram43_run64_eq))

def box23830_11_gram43 : Tree 12 := .close 81 0xa094a964a07264b064a0b690a296a27676a460a4a094a964a072a0b1ba40a94064a774a6a276a1b476a4a164a072764264b0b690ba40924064a774a6a27676a490436172a0727642742064a774a676a494b064b0b69074a676a44253a2439043a372764294b064b0b6903240742074a676a44253a2439043a372764294b064b061b0b69032404253904394b032407420ba94a394425390434351405194b054b1b051
private theorem box23830_11_gram43_checked : box23830_11_gram43.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram41_right = true :=
  Tree.checkToFrom_close_eq box23830_11_gram43_run (by decide +kernel)

def box23830_11_gram41 : Tree 12 := .split 10 0xb7207120321070537385b251b051405121505310 1 11 (97100078213662) box23830_11_gram42 box23830_11_gram43
private theorem box23830_11_gram41_checked : box23830_11_gram41.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram37_right = true :=
  Tree.checkToFrom_split_eq box23830_11_gram41_run box23830_11_gram41_left_eq box23830_11_gram41_right_eq box23830_11_gram42_checked box23830_11_gram43_checked

def box23830_11_gram37 : Tree 12 := .split 4 0x86b9b69054b1b051 0 5 (175995856655868) box23830_11_gram38 box23830_11_gram41
private theorem box23830_11_gram37_checked : box23830_11_gram37.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram36_left = true :=
  Tree.checkToFrom_split_eq box23830_11_gram37_run box23830_11_gram37_left_eq box23830_11_gram37_right_eq box23830_11_gram38_checked box23830_11_gram41_checked

private def box23830_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram36_right.bind (run row23830Orientation.signs 3 0xa394435154b1))).map Grid.toRows)
private def box23830_11_gram44_run0 : Option (Grid 12) := box23830_11_gram44_run0Rows.map Grid.ofRows
private theorem box23830_11_gram44_run0_eq : (box23830_11_gram36_right.bind (run row23830Orientation.signs 3 0xa394435154b1)) = box23830_11_gram44_run0 := by decide +kernel

private theorem box23830_11_gram44_run : box23830_11_gram36_right.bind (run row23830Orientation.signs 3 0xa394435154b1) = box23830_11_gram44_run0 :=
  box23830_11_gram44_run0_eq

private def box23830_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram44_run0 0 0 0 5 (175995856655868) false).map Grid.toRows)
private def box23830_11_gram44_left : Option (Grid 12) := box23830_11_gram44_leftRows.map Grid.ofRows
private theorem box23830_11_gram44_left_eq : splitChild? row23830Orientation.signs box23830_11_gram44_run0 0 0 0 5 (175995856655868) false = box23830_11_gram44_left := by decide +kernel

private def box23830_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram44_run0 0 0 0 5 (175995856655868) true).map Grid.toRows)
private def box23830_11_gram44_right : Option (Grid 12) := box23830_11_gram44_rightRows.map Grid.ofRows
private theorem box23830_11_gram44_right_eq : splitChild? row23830Orientation.signs box23830_11_gram44_run0 0 0 0 5 (175995856655868) true = box23830_11_gram44_right := by decide +kernel

private def box23830_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram44_left.bind (run row23830Orientation.signs 32 0x40a6a09660a4a043a072a962a3424251a3b0ba40a9402130321042a6a296a243a372a0724251a940924021303210a29673857053a243a372a07275324251a9409240213032107385a243a372a072753242512130321073857053a243a3727532425194b064b0b690213032107385a243a372b35143514251b0514051325021505310))).map Grid.toRows)
private def box23830_11_gram45_run0 : Option (Grid 12) := box23830_11_gram45_run0Rows.map Grid.ofRows
private theorem box23830_11_gram45_run0_eq : (box23830_11_gram44_left.bind (run row23830Orientation.signs 32 0x40a6a09660a4a043a072a962a3424251a3b0ba40a9402130321042a6a296a243a372a0724251a940924021303210a29673857053a243a372a07275324251a9409240213032107385a243a372a072753242512130321073857053a243a3727532425194b064b0b690213032107385a243a372b35143514251b0514051325021505310)) = box23830_11_gram45_run0 := by decide +kernel

private def box23830_11_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram45_run0.bind (run row23830Orientation.signs 32 0x40a6a09660a4a043a072a962a3424251a3b0ba40a9402130321042a6a296a243a372a0724251a940924021303210a29673857053a243a372a07275324251a9409240))).map Grid.toRows)
private def box23830_11_gram45_run32 : Option (Grid 12) := box23830_11_gram45_run32Rows.map Grid.ofRows
private theorem box23830_11_gram45_run32_eq : (box23830_11_gram45_run0.bind (run row23830Orientation.signs 32 0x40a6a09660a4a043a072a962a3424251a3b0ba40a9402130321042a6a296a243a372a0724251a940924021303210a29673857053a243a372a07275324251a9409240)) = box23830_11_gram45_run32 := by decide +kernel

private def box23830_11_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram45_run32.bind (run row23830Orientation.signs 1 0x40a6))).map Grid.toRows)
private def box23830_11_gram45_run64 : Option (Grid 12) := box23830_11_gram45_run64Rows.map Grid.ofRows
private theorem box23830_11_gram45_run64_eq : (box23830_11_gram45_run32.bind (run row23830Orientation.signs 1 0x40a6)) = box23830_11_gram45_run64 := by decide +kernel

private theorem box23830_11_gram45_run : box23830_11_gram44_left.bind (run row23830Orientation.signs 65 0x40a6a09660a4a043a072a962a3424251a3b0ba40a9402130321042a6a296a243a372a0724251a940924021303210a29673857053a243a372a07275324251a9409240213032107385a243a372a072753242512130321073857053a243a3727532425194b064b0b690213032107385a243a372b35143514251b0514051325021505310) = box23830_11_gram45_run64 :=
  run_from_eq row23830Orientation.signs 32 33 0x40a6a09660a4a043a072a962a3424251a3b0ba40a9402130321042a6a296a243a372a0724251a940924021303210a29673857053a243a372a07275324251a9409240213032107385a243a372a072753242512130321073857053a243a3727532425194b064b0b690213032107385a243a372b35143514251b0514051325021505310 box23830_11_gram45_run0_eq (run_from_eq row23830Orientation.signs 32 1 0x40a6a09660a4a043a072a962a3424251a3b0ba40a9402130321042a6a296a243a372a0724251a940924021303210a29673857053a243a372a07275324251a9409240 box23830_11_gram45_run32_eq (box23830_11_gram45_run64_eq))

def box23830_11_gram45 : Tree 12 := .close 65 0x40a6a09660a4a043a072a962a3424251a3b0ba40a9402130321042a6a296a243a372a0724251a940924021303210a29673857053a243a372a07275324251a9409240213032107385a243a372a072753242512130321073857053a243a3727532425194b064b0b690213032107385a243a372b35143514251b0514051325021505310
private theorem box23830_11_gram45_checked : box23830_11_gram45.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram44_left = true :=
  Tree.checkToFrom_close_eq box23830_11_gram45_run (by decide +kernel)

private def box23830_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram44_right.bind (run row23830Orientation.signs 10 0xa3727053a243a372321073854253435121505310))).map Grid.toRows)
private def box23830_11_gram46_run0 : Option (Grid 12) := box23830_11_gram46_run0Rows.map Grid.ofRows
private theorem box23830_11_gram46_run0_eq : (box23830_11_gram44_right.bind (run row23830Orientation.signs 10 0xa3727053a243a372321073854253435121505310)) = box23830_11_gram46_run0 := by decide +kernel

private theorem box23830_11_gram46_run : box23830_11_gram44_right.bind (run row23830Orientation.signs 10 0xa3727053a243a372321073854253435121505310) = box23830_11_gram46_run0 :=
  box23830_11_gram46_run0_eq

private def box23830_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram46_run0 0 0 1 11 (108116094799595) false).map Grid.toRows)
private def box23830_11_gram46_left : Option (Grid 12) := box23830_11_gram46_leftRows.map Grid.ofRows
private theorem box23830_11_gram46_left_eq : splitChild? row23830Orientation.signs box23830_11_gram46_run0 0 0 1 11 (108116094799595) false = box23830_11_gram46_left := by decide +kernel

private def box23830_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram46_run0 0 0 1 11 (108116094799595) true).map Grid.toRows)
private def box23830_11_gram46_right : Option (Grid 12) := box23830_11_gram46_rightRows.map Grid.ofRows
private theorem box23830_11_gram46_right_eq : splitChild? row23830Orientation.signs box23830_11_gram46_run0 0 0 1 11 (108116094799595) true = box23830_11_gram46_right := by decide +kernel

private def box23830_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram46_left.bind (run row23830Orientation.signs 32 0x40a6a09660a4a043a372a072a962a342a0b1a3b0ba40a940a296a1b4a243a372a072ba40a940a296a243a372a072a9409240a243a372a07294b064b04253a24343514051b690425354b1b351b051))).map Grid.toRows)
private def box23830_11_gram47_run0 : Option (Grid 12) := box23830_11_gram47_run0Rows.map Grid.ofRows
private theorem box23830_11_gram47_run0_eq : (box23830_11_gram46_left.bind (run row23830Orientation.signs 32 0x40a6a09660a4a043a372a072a962a342a0b1a3b0ba40a940a296a1b4a243a372a072ba40a940a296a243a372a072a9409240a243a372a07294b064b04253a24343514051b690425354b1b351b051)) = box23830_11_gram47_run0 := by decide +kernel

private def box23830_11_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram47_run0.bind (run row23830Orientation.signs 7 0x40a6a09660a4a043a372a072a962))).map Grid.toRows)
private def box23830_11_gram47_run32 : Option (Grid 12) := box23830_11_gram47_run32Rows.map Grid.ofRows
private theorem box23830_11_gram47_run32_eq : (box23830_11_gram47_run0.bind (run row23830Orientation.signs 7 0x40a6a09660a4a043a372a072a962)) = box23830_11_gram47_run32 := by decide +kernel

private theorem box23830_11_gram47_run : box23830_11_gram46_left.bind (run row23830Orientation.signs 39 0x40a6a09660a4a043a372a072a962a342a0b1a3b0ba40a940a296a1b4a243a372a072ba40a940a296a243a372a072a9409240a243a372a07294b064b04253a24343514051b690425354b1b351b051) = box23830_11_gram47_run32 :=
  run_from_eq row23830Orientation.signs 32 7 0x40a6a09660a4a043a372a072a962a342a0b1a3b0ba40a940a296a1b4a243a372a072ba40a940a296a243a372a072a9409240a243a372a07294b064b04253a24343514051b690425354b1b351b051 box23830_11_gram47_run0_eq (box23830_11_gram47_run32_eq)

def box23830_11_gram47 : Tree 12 := .close 39 0x40a6a09660a4a043a372a072a962a342a0b1a3b0ba40a940a296a1b4a243a372a072ba40a940a296a243a372a072a9409240a243a372a07294b064b04253a24343514051b690425354b1b351b051
private theorem box23830_11_gram47_checked : box23830_11_gram47.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram46_left = true :=
  Tree.checkToFrom_close_eq box23830_11_gram47_run (by decide +kernel)

private def box23830_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram46_right.bind (run row23830Orientation.signs 12 0x94a6a940a07294b064b0a24343514051b690425354b1b051))).map Grid.toRows)
private def box23830_11_gram48_run0 : Option (Grid 12) := box23830_11_gram48_run0Rows.map Grid.ofRows
private theorem box23830_11_gram48_run0_eq : (box23830_11_gram46_right.bind (run row23830Orientation.signs 12 0x94a6a940a07294b064b0a24343514051b690425354b1b051)) = box23830_11_gram48_run0 := by decide +kernel

private theorem box23830_11_gram48_run : box23830_11_gram46_right.bind (run row23830Orientation.signs 12 0x94a6a940a07294b064b0a24343514051b690425354b1b051) = box23830_11_gram48_run0 :=
  box23830_11_gram48_run0_eq

def box23830_11_gram48 : Tree 12 := .close 12 0x94a6a940a07294b064b0a24343514051b690425354b1b051
private theorem box23830_11_gram48_checked : box23830_11_gram48.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram46_right = true :=
  Tree.checkToFrom_close_eq box23830_11_gram48_run (by decide +kernel)

def box23830_11_gram46 : Tree 12 := .split 10 0xa3727053a243a372321073854253435121505310 1 11 (108116094799595) box23830_11_gram47 box23830_11_gram48
private theorem box23830_11_gram46_checked : box23830_11_gram46.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram44_right = true :=
  Tree.checkToFrom_split_eq box23830_11_gram46_run box23830_11_gram46_left_eq box23830_11_gram46_right_eq box23830_11_gram47_checked box23830_11_gram48_checked

def box23830_11_gram44 : Tree 12 := .split 3 0xa394435154b1 0 5 (175995856655868) box23830_11_gram45 box23830_11_gram46
private theorem box23830_11_gram44_checked : box23830_11_gram44.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram36_right = true :=
  Tree.checkToFrom_split_eq box23830_11_gram44_run box23830_11_gram44_left_eq box23830_11_gram44_right_eq box23830_11_gram45_checked box23830_11_gram46_checked

def box23830_11_gram36 : Tree 12 := .split 14 0x21303210213032102130321021303210213073857032325021505310 1 11 (102608086506629) box23830_11_gram37 box23830_11_gram44
theorem box23830_11_gram36_checked : box23830_11_gram36.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram35_left = true :=
  Tree.checkToFrom_split_eq box23830_11_gram36_run box23830_11_gram36_left_eq box23830_11_gram36_right_eq box23830_11_gram37_checked box23830_11_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
