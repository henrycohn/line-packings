module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box07.Bounds

/-! # Gram checks for row 23830 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23830_7_gram21_run : box23830_7_gram5_right.bind (run row23830Orientation.signs 0 0x0) = box23830_7_gram5_right :=
  run_from_zero row23830Orientation.signs 0 box23830_7_gram5_right

private def box23830_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram5_right 0 0 0 5 (185233882200497) false).map Grid.toRows)
private def box23830_7_gram21_left : Option (Grid 12) := box23830_7_gram21_leftRows.map Grid.ofRows
private theorem box23830_7_gram21_left_eq : splitChild? row23830Orientation.signs box23830_7_gram5_right 0 0 0 5 (185233882200497) false = box23830_7_gram21_left := by decide +kernel

private def box23830_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram5_right 0 0 0 5 (185233882200497) true).map Grid.toRows)
private def box23830_7_gram21_right : Option (Grid 12) := box23830_7_gram21_rightRows.map Grid.ofRows
private theorem box23830_7_gram21_right_eq : splitChild? row23830Orientation.signs box23830_7_gram5_right 0 0 0 5 (185233882200497) true = box23830_7_gram21_right := by decide +kernel

private def box23830_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram21_left.bind (run row23830Orientation.signs 8 0x21303210213032107032325021505310))).map Grid.toRows)
private def box23830_7_gram22_run0 : Option (Grid 12) := box23830_7_gram22_run0Rows.map Grid.ofRows
private theorem box23830_7_gram22_run0_eq : (box23830_7_gram21_left.bind (run row23830Orientation.signs 8 0x21303210213032107032325021505310)) = box23830_7_gram22_run0 := by decide +kernel

private theorem box23830_7_gram22_run : box23830_7_gram21_left.bind (run row23830Orientation.signs 8 0x21303210213032107032325021505310) = box23830_7_gram22_run0 :=
  box23830_7_gram22_run0_eq

private def box23830_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram22_run0 0 0 1 11 (101683074193722) false).map Grid.toRows)
private def box23830_7_gram22_left : Option (Grid 12) := box23830_7_gram22_leftRows.map Grid.ofRows
private theorem box23830_7_gram22_left_eq : splitChild? row23830Orientation.signs box23830_7_gram22_run0 0 0 1 11 (101683074193722) false = box23830_7_gram22_left := by decide +kernel

private def box23830_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram22_run0 0 0 1 11 (101683074193722) true).map Grid.toRows)
private def box23830_7_gram22_right : Option (Grid 12) := box23830_7_gram22_rightRows.map Grid.ofRows
private theorem box23830_7_gram22_right_eq : splitChild? row23830Orientation.signs box23830_7_gram22_run0 0 0 1 11 (101683074193722) true = box23830_7_gram22_right := by decide +kernel

private def box23830_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram22_left.bind (run row23830Orientation.signs 11 0x76a464b0742086b9705342514051b690738554b1b051))).map Grid.toRows)
private def box23830_7_gram23_run0 : Option (Grid 12) := box23830_7_gram23_run0Rows.map Grid.ofRows
private theorem box23830_7_gram23_run0_eq : (box23830_7_gram22_left.bind (run row23830Orientation.signs 11 0x76a464b0742086b9705342514051b690738554b1b051)) = box23830_7_gram23_run0 := by decide +kernel

private theorem box23830_7_gram23_run : box23830_7_gram22_left.bind (run row23830Orientation.signs 11 0x76a464b0742086b9705342514051b690738554b1b051) = box23830_7_gram23_run0 :=
  box23830_7_gram23_run0_eq

private def box23830_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram23_run0 0 0 0 5 (174479138103757) false).map Grid.toRows)
private def box23830_7_gram23_left : Option (Grid 12) := box23830_7_gram23_leftRows.map Grid.ofRows
private theorem box23830_7_gram23_left_eq : splitChild? row23830Orientation.signs box23830_7_gram23_run0 0 0 0 5 (174479138103757) false = box23830_7_gram23_left := by decide +kernel

private def box23830_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram23_run0 0 0 0 5 (174479138103757) true).map Grid.toRows)
private def box23830_7_gram23_right : Option (Grid 12) := box23830_7_gram23_rightRows.map Grid.ofRows
private theorem box23830_7_gram23_right_eq : splitChild? row23830Orientation.signs box23830_7_gram23_run0 0 0 0 5 (174479138103757) true = box23830_7_gram23_right := by decide +kernel

private def box23830_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram23_left.bind (run row23830Orientation.signs 32 0x64a774a67685867576a465b26572753286b18691b25121307420321064a774a6738576a461b28672765275324251654164b091b061b0b690213074203210738598b38253425361b27532b3514351b2514251b0514051325021505310))).map Grid.toRows)
private def box23830_7_gram24_run0 : Option (Grid 12) := box23830_7_gram24_run0Rows.map Grid.ofRows
private theorem box23830_7_gram24_run0_eq : (box23830_7_gram23_left.bind (run row23830Orientation.signs 32 0x64a774a67685867576a465b26572753286b18691b25121307420321064a774a6738576a461b28672765275324251654164b091b061b0b690213074203210738598b38253425361b27532b3514351b2514251b0514051325021505310)) = box23830_7_gram24_run0 := by decide +kernel

private def box23830_7_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram24_run0.bind (run row23830Orientation.signs 14 0x64a774a67685867576a465b26572753286b18691b251213074203210))).map Grid.toRows)
private def box23830_7_gram24_run32 : Option (Grid 12) := box23830_7_gram24_run32Rows.map Grid.ofRows
private theorem box23830_7_gram24_run32_eq : (box23830_7_gram24_run0.bind (run row23830Orientation.signs 14 0x64a774a67685867576a465b26572753286b18691b251213074203210)) = box23830_7_gram24_run32 := by decide +kernel

private theorem box23830_7_gram24_run : box23830_7_gram23_left.bind (run row23830Orientation.signs 46 0x64a774a67685867576a465b26572753286b18691b25121307420321064a774a6738576a461b28672765275324251654164b091b061b0b690213074203210738598b38253425361b27532b3514351b2514251b0514051325021505310) = box23830_7_gram24_run32 :=
  run_from_eq row23830Orientation.signs 32 14 0x64a774a67685867576a465b26572753286b18691b25121307420321064a774a6738576a461b28672765275324251654164b091b061b0b690213074203210738598b38253425361b27532b3514351b2514251b0514051325021505310 box23830_7_gram24_run0_eq (box23830_7_gram24_run32_eq)

def box23830_7_gram24 : Tree 12 := .close 46 0x64a774a67685867576a465b26572753286b18691b25121307420321064a774a6738576a461b28672765275324251654164b091b061b0b690213074203210738598b38253425361b27532b3514351b2514251b0514051325021505310
private theorem box23830_7_gram24_checked : box23830_7_gram24.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram23_left = true :=
  Tree.checkToFrom_close_eq box23830_7_gram24_run (by decide +kernel)

private def box23830_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram23_right.bind (run row23830Orientation.signs 32 0x60a4a0946094a964a07264b064a774a6a276768576a46052753286b18691654164a774a67385867576a486726572617276527532654164b091b061b0b6907420738576a4825342539043753294b064b0742071203210738598b342537532b3514351b0514051325021505310))).map Grid.toRows)
private def box23830_7_gram25_run0 : Option (Grid 12) := box23830_7_gram25_run0Rows.map Grid.ofRows
private theorem box23830_7_gram25_run0_eq : (box23830_7_gram23_right.bind (run row23830Orientation.signs 32 0x60a4a0946094a964a07264b064a774a6a276768576a46052753286b18691654164a774a67385867576a486726572617276527532654164b091b061b0b6907420738576a4825342539043753294b064b0742071203210738598b342537532b3514351b0514051325021505310)) = box23830_7_gram25_run0 := by decide +kernel

private def box23830_7_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram25_run0.bind (run row23830Orientation.signs 22 0x60a4a0946094a964a07264b064a774a6a276768576a46052753286b18691654164a774a67385867576a48672))).map Grid.toRows)
private def box23830_7_gram25_run32 : Option (Grid 12) := box23830_7_gram25_run32Rows.map Grid.ofRows
private theorem box23830_7_gram25_run32_eq : (box23830_7_gram25_run0.bind (run row23830Orientation.signs 22 0x60a4a0946094a964a07264b064a774a6a276768576a46052753286b18691654164a774a67385867576a48672)) = box23830_7_gram25_run32 := by decide +kernel

private theorem box23830_7_gram25_run : box23830_7_gram23_right.bind (run row23830Orientation.signs 54 0x60a4a0946094a964a07264b064a774a6a276768576a46052753286b18691654164a774a67385867576a486726572617276527532654164b091b061b0b6907420738576a4825342539043753294b064b0742071203210738598b342537532b3514351b0514051325021505310) = box23830_7_gram25_run32 :=
  run_from_eq row23830Orientation.signs 32 22 0x60a4a0946094a964a07264b064a774a6a276768576a46052753286b18691654164a774a67385867576a486726572617276527532654164b091b061b0b6907420738576a4825342539043753294b064b0742071203210738598b342537532b3514351b0514051325021505310 box23830_7_gram25_run0_eq (box23830_7_gram25_run32_eq)

def box23830_7_gram25 : Tree 12 := .close 54 0x60a4a0946094a964a07264b064a774a6a276768576a46052753286b18691654164a774a67385867576a486726572617276527532654164b091b061b0b6907420738576a4825342539043753294b064b0742071203210738598b342537532b3514351b0514051325021505310
private theorem box23830_7_gram25_checked : box23830_7_gram25.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box23830_7_gram25_run (by decide +kernel)

def box23830_7_gram23 : Tree 12 := .split 11 0x76a464b0742086b9705342514051b690738554b1b051 0 5 (174479138103757) box23830_7_gram24 box23830_7_gram25
private theorem box23830_7_gram23_checked : box23830_7_gram23.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram22_left = true :=
  Tree.checkToFrom_split_eq box23830_7_gram23_run box23830_7_gram23_left_eq box23830_7_gram23_right_eq box23830_7_gram24_checked box23830_7_gram25_checked

private def box23830_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram22_right.bind (run row23830Orientation.signs 11 0x76a464b074204253705343514051b690738554b1b051))).map Grid.toRows)
private def box23830_7_gram26_run0 : Option (Grid 12) := box23830_7_gram26_run0Rows.map Grid.ofRows
private theorem box23830_7_gram26_run0_eq : (box23830_7_gram22_right.bind (run row23830Orientation.signs 11 0x76a464b074204253705343514051b690738554b1b051)) = box23830_7_gram26_run0 := by decide +kernel

private theorem box23830_7_gram26_run : box23830_7_gram22_right.bind (run row23830Orientation.signs 11 0x76a464b074204253705343514051b690738554b1b051) = box23830_7_gram26_run0 :=
  box23830_7_gram26_run0_eq

private def box23830_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram26_run0 0 0 0 5 (174479138103757) false).map Grid.toRows)
private def box23830_7_gram26_left : Option (Grid 12) := box23830_7_gram26_leftRows.map Grid.ofRows
private theorem box23830_7_gram26_left_eq : splitChild? row23830Orientation.signs box23830_7_gram26_run0 0 0 0 5 (174479138103757) false = box23830_7_gram26_left := by decide +kernel

private def box23830_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram26_run0 0 0 0 5 (174479138103757) true).map Grid.toRows)
private def box23830_7_gram26_right : Option (Grid 12) := box23830_7_gram26_rightRows.map Grid.ofRows
private theorem box23830_7_gram26_right_eq : splitChild? row23830Orientation.signs box23830_7_gram26_run0 0 0 0 5 (174479138103757) true = box23830_7_gram26_right := by decide +kernel

private def box23830_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram26_left.bind (run row23830Orientation.signs 23 0x60a4a072a091a961a041a27676a4a16461b261727132b25164b091b0b69021307420712032104251b05140512150))).map Grid.toRows)
private def box23830_7_gram27_run0 : Option (Grid 12) := box23830_7_gram27_run0Rows.map Grid.ofRows
private theorem box23830_7_gram27_run0_eq : (box23830_7_gram26_left.bind (run row23830Orientation.signs 23 0x60a4a072a091a961a041a27676a4a16461b261727132b25164b091b0b69021307420712032104251b05140512150)) = box23830_7_gram27_run0 := by decide +kernel

private theorem box23830_7_gram27_run : box23830_7_gram26_left.bind (run row23830Orientation.signs 23 0x60a4a072a091a961a041a27676a4a16461b261727132b25164b091b0b69021307420712032104251b05140512150) = box23830_7_gram27_run0 :=
  box23830_7_gram27_run0_eq

def box23830_7_gram27 : Tree 12 := .close 23 0x60a4a072a091a961a041a27676a4a16461b261727132b25164b091b0b69021307420712032104251b05140512150
private theorem box23830_7_gram27_checked : box23830_7_gram27.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box23830_7_gram27_run (by decide +kernel)

private def box23830_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram26_right.bind (run row23830Orientation.signs 10 0x94a6a940a072a27676a494b064b07420b0514250))).map Grid.toRows)
private def box23830_7_gram28_run0 : Option (Grid 12) := box23830_7_gram28_run0Rows.map Grid.ofRows
private theorem box23830_7_gram28_run0_eq : (box23830_7_gram26_right.bind (run row23830Orientation.signs 10 0x94a6a940a072a27676a494b064b07420b0514250)) = box23830_7_gram28_run0 := by decide +kernel

private theorem box23830_7_gram28_run : box23830_7_gram26_right.bind (run row23830Orientation.signs 10 0x94a6a940a072a27676a494b064b07420b0514250) = box23830_7_gram28_run0 :=
  box23830_7_gram28_run0_eq

def box23830_7_gram28 : Tree 12 := .close 10 0x94a6a940a072a27676a494b064b07420b0514250
private theorem box23830_7_gram28_checked : box23830_7_gram28.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram26_right = true :=
  Tree.checkToFrom_close_eq box23830_7_gram28_run (by decide +kernel)

def box23830_7_gram26 : Tree 12 := .split 11 0x76a464b074204253705343514051b690738554b1b051 0 5 (174479138103757) box23830_7_gram27 box23830_7_gram28
private theorem box23830_7_gram26_checked : box23830_7_gram26.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram22_right = true :=
  Tree.checkToFrom_split_eq box23830_7_gram26_run box23830_7_gram26_left_eq box23830_7_gram26_right_eq box23830_7_gram27_checked box23830_7_gram28_checked

def box23830_7_gram22 : Tree 12 := .split 8 0x21303210213032107032325021505310 1 11 (101683074193722) box23830_7_gram23 box23830_7_gram26
private theorem box23830_7_gram22_checked : box23830_7_gram22.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram21_left = true :=
  Tree.checkToFrom_split_eq box23830_7_gram22_run box23830_7_gram22_left_eq box23830_7_gram22_right_eq box23830_7_gram23_checked box23830_7_gram26_checked

private theorem box23830_7_gram29_run : box23830_7_gram21_right.bind (run row23830Orientation.signs 0 0x0) = box23830_7_gram21_right :=
  run_from_zero row23830Orientation.signs 0 box23830_7_gram21_right

private def box23830_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram21_right 0 0 1 11 (101683074193722) false).map Grid.toRows)
private def box23830_7_gram29_left : Option (Grid 12) := box23830_7_gram29_leftRows.map Grid.ofRows
private theorem box23830_7_gram29_left_eq : splitChild? row23830Orientation.signs box23830_7_gram21_right 0 0 1 11 (101683074193722) false = box23830_7_gram29_left := by decide +kernel

private def box23830_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram21_right 0 0 1 11 (101683074193722) true).map Grid.toRows)
private def box23830_7_gram29_right : Option (Grid 12) := box23830_7_gram29_rightRows.map Grid.ofRows
private theorem box23830_7_gram29_right_eq : splitChild? row23830Orientation.signs box23830_7_gram21_right 0 0 1 11 (101683074193722) true = box23830_7_gram29_right := by decide +kernel

private def box23830_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram29_left.bind (run row23830Orientation.signs 3 0x94b054b1b051))).map Grid.toRows)
private def box23830_7_gram30_run0 : Option (Grid 12) := box23830_7_gram30_run0Rows.map Grid.ofRows
private theorem box23830_7_gram30_run0_eq : (box23830_7_gram29_left.bind (run row23830Orientation.signs 3 0x94b054b1b051)) = box23830_7_gram30_run0 := by decide +kernel

private theorem box23830_7_gram30_run : box23830_7_gram29_left.bind (run row23830Orientation.signs 3 0x94b054b1b051) = box23830_7_gram30_run0 :=
  box23830_7_gram30_run0_eq

private def box23830_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram30_run0 0 0 0 5 (195988626297236) false).map Grid.toRows)
private def box23830_7_gram30_left : Option (Grid 12) := box23830_7_gram30_leftRows.map Grid.ofRows
private theorem box23830_7_gram30_left_eq : splitChild? row23830Orientation.signs box23830_7_gram30_run0 0 0 0 5 (195988626297236) false = box23830_7_gram30_left := by decide +kernel

private def box23830_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram30_run0 0 0 0 5 (195988626297236) true).map Grid.toRows)
private def box23830_7_gram30_right : Option (Grid 12) := box23830_7_gram30_rightRows.map Grid.ofRows
private theorem box23830_7_gram30_right_eq : splitChild? row23830Orientation.signs box23830_7_gram30_run0 0 0 0 5 (195988626297236) true = box23830_7_gram30_right := by decide +kernel

private def box23830_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram30_left.bind (run row23830Orientation.signs 28 0x60a4a094a964a07264a774a6a27676a474a676a47652654164b061b0b6906490742042537053904394b0738570324351b051405132505310))).map Grid.toRows)
private def box23830_7_gram31_run0 : Option (Grid 12) := box23830_7_gram31_run0Rows.map Grid.ofRows
private theorem box23830_7_gram31_run0_eq : (box23830_7_gram30_left.bind (run row23830Orientation.signs 28 0x60a4a094a964a07264a774a6a27676a474a676a47652654164b061b0b6906490742042537053904394b0738570324351b051405132505310)) = box23830_7_gram31_run0 := by decide +kernel

private theorem box23830_7_gram31_run : box23830_7_gram30_left.bind (run row23830Orientation.signs 28 0x60a4a094a964a07264a774a6a27676a474a676a47652654164b061b0b6906490742042537053904394b0738570324351b051405132505310) = box23830_7_gram31_run0 :=
  box23830_7_gram31_run0_eq

def box23830_7_gram31 : Tree 12 := .close 28 0x60a4a094a964a07264a774a6a27676a474a676a47652654164b061b0b6906490742042537053904394b0738570324351b051405132505310
private theorem box23830_7_gram31_checked : box23830_7_gram31.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box23830_7_gram31_run (by decide +kernel)

private def box23830_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram30_right.bind (run row23830Orientation.signs 32 0x60a4a094a964a07264a774a6a296a27676a464b0b690924074a676a490437652654194b064b061b0b69064907420425370539043703294b03210738590434351b051405121505310))).map Grid.toRows)
private def box23830_7_gram32_run0 : Option (Grid 12) := box23830_7_gram32_run0Rows.map Grid.ofRows
private theorem box23830_7_gram32_run0_eq : (box23830_7_gram30_right.bind (run row23830Orientation.signs 32 0x60a4a094a964a07264a774a6a296a27676a464b0b690924074a676a490437652654194b064b061b0b69064907420425370539043703294b03210738590434351b051405121505310)) = box23830_7_gram32_run0 := by decide +kernel

private def box23830_7_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram32_run0.bind (run row23830Orientation.signs 4 0x60a4a094a964a072))).map Grid.toRows)
private def box23830_7_gram32_run32 : Option (Grid 12) := box23830_7_gram32_run32Rows.map Grid.ofRows
private theorem box23830_7_gram32_run32_eq : (box23830_7_gram32_run0.bind (run row23830Orientation.signs 4 0x60a4a094a964a072)) = box23830_7_gram32_run32 := by decide +kernel

private theorem box23830_7_gram32_run : box23830_7_gram30_right.bind (run row23830Orientation.signs 36 0x60a4a094a964a07264a774a6a296a27676a464b0b690924074a676a490437652654194b064b061b0b69064907420425370539043703294b03210738590434351b051405121505310) = box23830_7_gram32_run32 :=
  run_from_eq row23830Orientation.signs 32 4 0x60a4a094a964a07264a774a6a296a27676a464b0b690924074a676a490437652654194b064b061b0b69064907420425370539043703294b03210738590434351b051405121505310 box23830_7_gram32_run0_eq (box23830_7_gram32_run32_eq)

def box23830_7_gram32 : Tree 12 := .close 36 0x60a4a094a964a07264a774a6a296a27676a464b0b690924074a676a490437652654194b064b061b0b69064907420425370539043703294b03210738590434351b051405121505310
private theorem box23830_7_gram32_checked : box23830_7_gram32.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box23830_7_gram32_run (by decide +kernel)

def box23830_7_gram30 : Tree 12 := .split 3 0x94b054b1b051 0 5 (195988626297236) box23830_7_gram31 box23830_7_gram32
private theorem box23830_7_gram30_checked : box23830_7_gram30.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram29_left = true :=
  Tree.checkToFrom_split_eq box23830_7_gram30_run box23830_7_gram30_left_eq box23830_7_gram30_right_eq box23830_7_gram31_checked box23830_7_gram32_checked

private def box23830_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram29_right.bind (run row23830Orientation.signs 4 0x94b0405154b1b051))).map Grid.toRows)
private def box23830_7_gram33_run0 : Option (Grid 12) := box23830_7_gram33_run0Rows.map Grid.ofRows
private theorem box23830_7_gram33_run0_eq : (box23830_7_gram29_right.bind (run row23830Orientation.signs 4 0x94b0405154b1b051)) = box23830_7_gram33_run0 := by decide +kernel

private theorem box23830_7_gram33_run : box23830_7_gram29_right.bind (run row23830Orientation.signs 4 0x94b0405154b1b051) = box23830_7_gram33_run0 :=
  box23830_7_gram33_run0_eq

private def box23830_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram33_run0 0 0 0 5 (195988626297236) false).map Grid.toRows)
private def box23830_7_gram33_left : Option (Grid 12) := box23830_7_gram33_leftRows.map Grid.ofRows
private theorem box23830_7_gram33_left_eq : splitChild? row23830Orientation.signs box23830_7_gram33_run0 0 0 0 5 (195988626297236) false = box23830_7_gram33_left := by decide +kernel

private def box23830_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram33_run0 0 0 0 5 (195988626297236) true).map Grid.toRows)
private def box23830_7_gram33_right : Option (Grid 12) := box23830_7_gram33_rightRows.map Grid.ofRows
private theorem box23830_7_gram33_right_eq : splitChild? row23830Orientation.signs box23830_7_gram33_run0 0 0 0 5 (195988626297236) true = box23830_7_gram33_right := by decide +kernel

private def box23830_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram33_left.bind (run row23830Orientation.signs 19 0xa27676a4904394b064b0b6907420ba9442537053904394b0738570324351b051405132505310))).map Grid.toRows)
private def box23830_7_gram34_run0 : Option (Grid 12) := box23830_7_gram34_run0Rows.map Grid.ofRows
private theorem box23830_7_gram34_run0_eq : (box23830_7_gram33_left.bind (run row23830Orientation.signs 19 0xa27676a4904394b064b0b6907420ba9442537053904394b0738570324351b051405132505310)) = box23830_7_gram34_run0 := by decide +kernel

private theorem box23830_7_gram34_run : box23830_7_gram33_left.bind (run row23830Orientation.signs 19 0xa27676a4904394b064b0b6907420ba9442537053904394b0738570324351b051405132505310) = box23830_7_gram34_run0 :=
  box23830_7_gram34_run0_eq

private def box23830_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram34_run0 0 0 1 11 (107435679388075) false).map Grid.toRows)
private def box23830_7_gram34_left : Option (Grid 12) := box23830_7_gram34_leftRows.map Grid.ofRows
private theorem box23830_7_gram34_left_eq : splitChild? row23830Orientation.signs box23830_7_gram34_run0 0 0 1 11 (107435679388075) false = box23830_7_gram34_left := by decide +kernel

private def box23830_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram34_run0 0 0 1 11 (107435679388075) true).map Grid.toRows)
private def box23830_7_gram34_right : Option (Grid 12) := box23830_7_gram34_rightRows.map Grid.ofRows
private theorem box23830_7_gram34_right_eq : splitChild? row23830Orientation.signs box23830_7_gram34_run0 0 0 1 11 (107435679388075) true = box23830_7_gram34_right := by decide +kernel

private def box23830_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram34_left.bind (run row23830Orientation.signs 22 0x60a4a094a964a072649064a774a6a27676a49043765243514051654194b064b061b0b6907420425354b1b051))).map Grid.toRows)
private def box23830_7_gram35_run0 : Option (Grid 12) := box23830_7_gram35_run0Rows.map Grid.ofRows
private theorem box23830_7_gram35_run0_eq : (box23830_7_gram34_left.bind (run row23830Orientation.signs 22 0x60a4a094a964a072649064a774a6a27676a49043765243514051654194b064b061b0b6907420425354b1b051)) = box23830_7_gram35_run0 := by decide +kernel

private theorem box23830_7_gram35_run : box23830_7_gram34_left.bind (run row23830Orientation.signs 22 0x60a4a094a964a072649064a774a6a27676a49043765243514051654194b064b061b0b6907420425354b1b051) = box23830_7_gram35_run0 :=
  box23830_7_gram35_run0_eq

def box23830_7_gram35 : Tree 12 := .close 22 0x60a4a094a964a072649064a774a6a27676a49043765243514051654194b064b061b0b6907420425354b1b051
private theorem box23830_7_gram35_checked : box23830_7_gram35.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram34_left = true :=
  Tree.checkToFrom_close_eq box23830_7_gram35_run (by decide +kernel)

private def box23830_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram34_right.bind (run row23830Orientation.signs 24 0x60a4a072a0b1a04164b0b690ba40a276a1b476a4a164904376424351405164b061b0b690ba4074204253a07254b1b051))).map Grid.toRows)
private def box23830_7_gram36_run0 : Option (Grid 12) := box23830_7_gram36_run0Rows.map Grid.ofRows
private theorem box23830_7_gram36_run0_eq : (box23830_7_gram34_right.bind (run row23830Orientation.signs 24 0x60a4a072a0b1a04164b0b690ba40a276a1b476a4a164904376424351405164b061b0b690ba4074204253a07254b1b051)) = box23830_7_gram36_run0 := by decide +kernel

private theorem box23830_7_gram36_run : box23830_7_gram34_right.bind (run row23830Orientation.signs 24 0x60a4a072a0b1a04164b0b690ba40a276a1b476a4a164904376424351405164b061b0b690ba4074204253a07254b1b051) = box23830_7_gram36_run0 :=
  box23830_7_gram36_run0_eq

def box23830_7_gram36 : Tree 12 := .close 24 0x60a4a072a0b1a04164b0b690ba40a276a1b476a4a164904376424351405164b061b0b690ba4074204253a07254b1b051
private theorem box23830_7_gram36_checked : box23830_7_gram36.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram34_right = true :=
  Tree.checkToFrom_close_eq box23830_7_gram36_run (by decide +kernel)

def box23830_7_gram34 : Tree 12 := .split 19 0xa27676a4904394b064b0b6907420ba9442537053904394b0738570324351b051405132505310 1 11 (107435679388075) box23830_7_gram35 box23830_7_gram36
private theorem box23830_7_gram34_checked : box23830_7_gram34.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram33_left = true :=
  Tree.checkToFrom_split_eq box23830_7_gram34_run box23830_7_gram34_left_eq box23830_7_gram34_right_eq box23830_7_gram35_checked box23830_7_gram36_checked

private def box23830_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram33_right.bind (run row23830Orientation.signs 32 0x94a6a940a072a27676a4742074a676a442537652654194b064b061b0b6906490742032104253215370539043703294b03210738590434351b051405121505310))).map Grid.toRows)
private def box23830_7_gram37_run0 : Option (Grid 12) := box23830_7_gram37_run0Rows.map Grid.ofRows
private theorem box23830_7_gram37_run0_eq : (box23830_7_gram33_right.bind (run row23830Orientation.signs 32 0x94a6a940a072a27676a4742074a676a442537652654194b064b061b0b6906490742032104253215370539043703294b03210738590434351b051405121505310)) = box23830_7_gram37_run0 := by decide +kernel

private theorem box23830_7_gram37_run : box23830_7_gram33_right.bind (run row23830Orientation.signs 32 0x94a6a940a072a27676a4742074a676a442537652654194b064b061b0b6906490742032104253215370539043703294b03210738590434351b051405121505310) = box23830_7_gram37_run0 :=
  box23830_7_gram37_run0_eq

def box23830_7_gram37 : Tree 12 := .close 32 0x94a6a940a072a27676a4742074a676a442537652654194b064b061b0b6906490742032104253215370539043703294b03210738590434351b051405121505310
private theorem box23830_7_gram37_checked : box23830_7_gram37.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram33_right = true :=
  Tree.checkToFrom_close_eq box23830_7_gram37_run (by decide +kernel)

def box23830_7_gram33 : Tree 12 := .split 4 0x94b0405154b1b051 0 5 (195988626297236) box23830_7_gram34 box23830_7_gram37
private theorem box23830_7_gram33_checked : box23830_7_gram33.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram29_right = true :=
  Tree.checkToFrom_split_eq box23830_7_gram33_run box23830_7_gram33_left_eq box23830_7_gram33_right_eq box23830_7_gram34_checked box23830_7_gram37_checked

def box23830_7_gram29 : Tree 12 := .split 0 0x0 1 11 (101683074193722) box23830_7_gram30 box23830_7_gram33
private theorem box23830_7_gram29_checked : box23830_7_gram29.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram21_right = true :=
  Tree.checkToFrom_split_eq box23830_7_gram29_run box23830_7_gram29_left_eq box23830_7_gram29_right_eq box23830_7_gram30_checked box23830_7_gram33_checked

def box23830_7_gram21 : Tree 12 := .split 0 0x0 0 5 (185233882200497) box23830_7_gram22 box23830_7_gram29
theorem box23830_7_gram21_checked : box23830_7_gram21.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box23830_7_gram21_run box23830_7_gram21_left_eq box23830_7_gram21_right_eq box23830_7_gram22_checked box23830_7_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
