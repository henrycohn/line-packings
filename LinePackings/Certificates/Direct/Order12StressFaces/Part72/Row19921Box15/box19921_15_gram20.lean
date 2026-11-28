module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box15.Bounds

/-! # Gram checks for row 19921 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19921_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram19_left.bind (run row19921Orientation.signs 27 0x61a4a1b3b07364b0b480b3a770b3b0738073615221303210a3b7b3a765b2605250b1a081a3b721b5a07487b382b3a1b381b3b073b253))).map Grid.toRows)
private def box19921_15_gram20_run0 : Option (Grid 12) := box19921_15_gram20_run0Rows.map Grid.ofRows
private theorem box19921_15_gram20_run0_eq : (box19921_15_gram19_left.bind (run row19921Orientation.signs 27 0x61a4a1b3b07364b0b480b3a770b3b0738073615221303210a3b7b3a765b2605250b1a081a3b721b5a07487b382b3a1b381b3b073b253)) = box19921_15_gram20_run0 := by decide +kernel

private theorem box19921_15_gram20_run : box19921_15_gram19_left.bind (run row19921Orientation.signs 27 0x61a4a1b3b07364b0b480b3a770b3b0738073615221303210a3b7b3a765b2605250b1a081a3b721b5a07487b382b3a1b381b3b073b253) = box19921_15_gram20_run0 :=
  box19921_15_gram20_run0_eq

private def box19921_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram20_run0 0 0 1 11 (99318934780389) false).map Grid.toRows)
private def box19921_15_gram20_left : Option (Grid 12) := box19921_15_gram20_leftRows.map Grid.ofRows
private theorem box19921_15_gram20_left_eq : splitChild? row19921Orientation.signs box19921_15_gram20_run0 0 0 1 11 (99318934780389) false = box19921_15_gram20_left := by decide +kernel

private def box19921_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram20_run0 0 0 1 11 (99318934780389) true).map Grid.toRows)
private def box19921_15_gram20_right : Option (Grid 12) := box19921_15_gram20_rightRows.map Grid.ofRows
private theorem box19921_15_gram20_right_eq : splitChild? row19921Orientation.signs box19921_15_gram20_run0 0 0 1 11 (99318934780389) true = box19921_15_gram20_right := by decide +kernel

private def box19921_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram20_left.bind (run row19921Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19921_15_gram21_run0 : Option (Grid 12) := box19921_15_gram21_run0Rows.map Grid.ofRows
private theorem box19921_15_gram21_run0_eq : (box19921_15_gram20_left.bind (run row19921Orientation.signs 1 0xb051)) = box19921_15_gram21_run0 := by decide +kernel

private theorem box19921_15_gram21_run : box19921_15_gram20_left.bind (run row19921Orientation.signs 1 0xb051) = box19921_15_gram21_run0 :=
  box19921_15_gram21_run0_eq

private def box19921_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram21_run0 0 0 3 11 (-101946958183005) false).map Grid.toRows)
private def box19921_15_gram21_left : Option (Grid 12) := box19921_15_gram21_leftRows.map Grid.ofRows
private theorem box19921_15_gram21_left_eq : splitChild? row19921Orientation.signs box19921_15_gram21_run0 0 0 3 11 (-101946958183005) false = box19921_15_gram21_left := by decide +kernel

private def box19921_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram21_run0 0 0 3 11 (-101946958183005) true).map Grid.toRows)
private def box19921_15_gram21_right : Option (Grid 12) := box19921_15_gram21_rightRows.map Grid.ofRows
private theorem box19921_15_gram21_right_eq : splitChild? row19921Orientation.signs box19921_15_gram21_run0 0 0 3 11 (-101946958183005) true = box19921_15_gram21_right := by decide +kernel

private def box19921_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram21_left.bind (run row19921Orientation.signs 22 0x21b5a8b387b3a1b3b073b253605250b121303210a3b7b3a743a721b5a3b7b3a7b253b9a8a3b7b3a7a8b7a3b7))).map Grid.toRows)
private def box19921_15_gram22_run0 : Option (Grid 12) := box19921_15_gram22_run0Rows.map Grid.ofRows
private theorem box19921_15_gram22_run0_eq : (box19921_15_gram21_left.bind (run row19921Orientation.signs 22 0x21b5a8b387b3a1b3b073b253605250b121303210a3b7b3a743a721b5a3b7b3a7b253b9a8a3b7b3a7a8b7a3b7)) = box19921_15_gram22_run0 := by decide +kernel

private theorem box19921_15_gram22_run : box19921_15_gram21_left.bind (run row19921Orientation.signs 22 0x21b5a8b387b3a1b3b073b253605250b121303210a3b7b3a743a721b5a3b7b3a7b253b9a8a3b7b3a7a8b7a3b7) = box19921_15_gram22_run0 :=
  box19921_15_gram22_run0_eq

private def box19921_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram22_run0 0 0 1 11 (96648066979359) false).map Grid.toRows)
private def box19921_15_gram22_left : Option (Grid 12) := box19921_15_gram22_leftRows.map Grid.ofRows
private theorem box19921_15_gram22_left_eq : splitChild? row19921Orientation.signs box19921_15_gram22_run0 0 0 1 11 (96648066979359) false = box19921_15_gram22_left := by decide +kernel

private def box19921_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram22_run0 0 0 1 11 (96648066979359) true).map Grid.toRows)
private def box19921_15_gram22_right : Option (Grid 12) := box19921_15_gram22_rightRows.map Grid.ofRows
private theorem box19921_15_gram22_right_eq : splitChild? row19921Orientation.signs box19921_15_gram22_run0 0 0 1 11 (96648066979359) true = box19921_15_gram22_right := by decide +kernel

private def box19921_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram22_left.bind (run row19921Orientation.signs 32 0x93b842314031b98090b6b2a382a3a26343a290624231b980321092b690b642a6b2a3a263a25343a2906265322130321092b642a621b5a263b2532130605265326320321021b58073b253a25375b154b160b184714271b251423163b02130321021b561a4a5b385b372b3a1b381b371b3a0b385a3b2537253605264b153b160b150b1b4a1b05161b03210))).map Grid.toRows)
private def box19921_15_gram23_run0 : Option (Grid 12) := box19921_15_gram23_run0Rows.map Grid.ofRows
private theorem box19921_15_gram23_run0_eq : (box19921_15_gram22_left.bind (run row19921Orientation.signs 32 0x93b842314031b98090b6b2a382a3a26343a290624231b980321092b690b642a6b2a3a263a25343a2906265322130321092b642a621b5a263b2532130605265326320321021b58073b253a25375b154b160b184714271b251423163b02130321021b561a4a5b385b372b3a1b381b371b3a0b385a3b2537253605264b153b160b150b1b4a1b05161b03210)) = box19921_15_gram23_run0 := by decide +kernel

private def box19921_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram23_run0.bind (run row19921Orientation.signs 32 0x93b842314031b98090b6b2a382a3a26343a290624231b980321092b690b642a6b2a3a263a25343a2906265322130321092b642a621b5a263b2532130605265326320321021b58073b253))).map Grid.toRows)
private def box19921_15_gram23_run32 : Option (Grid 12) := box19921_15_gram23_run32Rows.map Grid.ofRows
private theorem box19921_15_gram23_run32_eq : (box19921_15_gram23_run0.bind (run row19921Orientation.signs 32 0x93b842314031b98090b6b2a382a3a26343a290624231b980321092b690b642a6b2a3a263a25343a2906265322130321092b642a621b5a263b2532130605265326320321021b58073b253)) = box19921_15_gram23_run32 := by decide +kernel

private def box19921_15_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram23_run32.bind (run row19921Orientation.signs 5 0x93b842314031b98090b6))).map Grid.toRows)
private def box19921_15_gram23_run64 : Option (Grid 12) := box19921_15_gram23_run64Rows.map Grid.ofRows
private theorem box19921_15_gram23_run64_eq : (box19921_15_gram23_run32.bind (run row19921Orientation.signs 5 0x93b842314031b98090b6)) = box19921_15_gram23_run64 := by decide +kernel

private theorem box19921_15_gram23_run : box19921_15_gram22_left.bind (run row19921Orientation.signs 69 0x93b842314031b98090b6b2a382a3a26343a290624231b980321092b690b642a6b2a3a263a25343a2906265322130321092b642a621b5a263b2532130605265326320321021b58073b253a25375b154b160b184714271b251423163b02130321021b561a4a5b385b372b3a1b381b371b3a0b385a3b2537253605264b153b160b150b1b4a1b05161b03210) = box19921_15_gram23_run64 :=
  run_from_eq row19921Orientation.signs 32 37 0x93b842314031b98090b6b2a382a3a26343a290624231b980321092b690b642a6b2a3a263a25343a2906265322130321092b642a621b5a263b2532130605265326320321021b58073b253a25375b154b160b184714271b251423163b02130321021b561a4a5b385b372b3a1b381b371b3a0b385a3b2537253605264b153b160b150b1b4a1b05161b03210 box19921_15_gram23_run0_eq (run_from_eq row19921Orientation.signs 32 5 0x93b842314031b98090b6b2a382a3a26343a290624231b980321092b690b642a6b2a3a263a25343a2906265322130321092b642a621b5a263b2532130605265326320321021b58073b253 box19921_15_gram23_run32_eq (box19921_15_gram23_run64_eq))

private def box19921_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram23_run64 0 0 5 9 (-67779033011291) false).map Grid.toRows)
private def box19921_15_gram23_left : Option (Grid 12) := box19921_15_gram23_leftRows.map Grid.ofRows
private theorem box19921_15_gram23_left_eq : splitChild? row19921Orientation.signs box19921_15_gram23_run64 0 0 5 9 (-67779033011291) false = box19921_15_gram23_left := by decide +kernel

private def box19921_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram23_run64 0 0 5 9 (-67779033011291) true).map Grid.toRows)
private def box19921_15_gram23_right : Option (Grid 12) := box19921_15_gram23_rightRows.map Grid.ofRows
private theorem box19921_15_gram23_right_eq : splitChild? row19921Orientation.signs box19921_15_gram23_run64 0 0 5 9 (-67779033011291) true = box19921_15_gram23_right := by decide +kernel

private def box19921_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram23_left.bind (run row19921Orientation.signs 32 0xa29692a4a983a2539352a5b192b1b98095b692a642a6a29691a4a184a983906292b193b08490b980918092a691b5a983906292b19081b980918093b891b5906292b190b1b98091b5906290b1b98091b59285906595749783))).map Grid.toRows)
private def box19921_15_gram24_run0 : Option (Grid 12) := box19921_15_gram24_run0Rows.map Grid.ofRows
private theorem box19921_15_gram24_run0_eq : (box19921_15_gram23_left.bind (run row19921Orientation.signs 32 0xa29692a4a983a2539352a5b192b1b98095b692a642a6a29691a4a184a983906292b193b08490b980918092a691b5a983906292b19081b980918093b891b5906292b190b1b98091b5906290b1b98091b59285906595749783)) = box19921_15_gram24_run0 := by decide +kernel

private def box19921_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram24_run0.bind (run row19921Orientation.signs 12 0xa29692a4a983a2539352a5b192b1b98095b692a642a6a296))).map Grid.toRows)
private def box19921_15_gram24_run32 : Option (Grid 12) := box19921_15_gram24_run32Rows.map Grid.ofRows
private theorem box19921_15_gram24_run32_eq : (box19921_15_gram24_run0.bind (run row19921Orientation.signs 12 0xa29692a4a983a2539352a5b192b1b98095b692a642a6a296)) = box19921_15_gram24_run32 := by decide +kernel

private theorem box19921_15_gram24_run : box19921_15_gram23_left.bind (run row19921Orientation.signs 44 0xa29692a4a983a2539352a5b192b1b98095b692a642a6a29691a4a184a983906292b193b08490b980918092a691b5a983906292b19081b980918093b891b5906292b190b1b98091b5906290b1b98091b59285906595749783) = box19921_15_gram24_run32 :=
  run_from_eq row19921Orientation.signs 32 12 0xa29692a4a983a2539352a5b192b1b98095b692a642a6a29691a4a184a983906292b193b08490b980918092a691b5a983906292b19081b980918093b891b5906292b190b1b98091b5906290b1b98091b59285906595749783 box19921_15_gram24_run0_eq (box19921_15_gram24_run32_eq)

def box19921_15_gram24 : Tree 12 := .close 44 0xa29692a4a983a2539352a5b192b1b98095b692a642a6a29691a4a184a983906292b193b08490b980918092a691b5a983906292b19081b980918093b891b5906292b190b1b98091b5906290b1b98091b59285906595749783
private theorem box19921_15_gram24_checked : box19921_15_gram24.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram23_left = true :=
  Tree.checkToFrom_close_eq box19921_15_gram24_run (by decide +kernel)

private def box19921_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram23_right.bind (run row19921Orientation.signs 1 0xa983))).map Grid.toRows)
private def box19921_15_gram25_run0 : Option (Grid 12) := box19921_15_gram25_run0Rows.map Grid.ofRows
private theorem box19921_15_gram25_run0_eq : (box19921_15_gram23_right.bind (run row19921Orientation.signs 1 0xa983)) = box19921_15_gram25_run0 := by decide +kernel

private theorem box19921_15_gram25_run : box19921_15_gram23_right.bind (run row19921Orientation.signs 1 0xa983) = box19921_15_gram25_run0 :=
  box19921_15_gram25_run0_eq

private def box19921_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram25_run0 0 0 0 9 (15334608202788) false).map Grid.toRows)
private def box19921_15_gram25_left : Option (Grid 12) := box19921_15_gram25_leftRows.map Grid.ofRows
private theorem box19921_15_gram25_left_eq : splitChild? row19921Orientation.signs box19921_15_gram25_run0 0 0 0 9 (15334608202788) false = box19921_15_gram25_left := by decide +kernel

private def box19921_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram25_run0 0 0 0 9 (15334608202788) true).map Grid.toRows)
private def box19921_15_gram25_right : Option (Grid 12) := box19921_15_gram25_rightRows.map Grid.ofRows
private theorem box19921_15_gram25_right_eq : splitChild? row19921Orientation.signs box19921_15_gram25_run0 0 0 0 9 (15334608202788) true = box19921_15_gram25_right := by decide +kernel

private def box19921_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram25_left.bind (run row19921Orientation.signs 16 0xa18484a2a1328490a2964296906292b192a691a4b980a980906292b092a0b980))).map Grid.toRows)
private def box19921_15_gram26_run0 : Option (Grid 12) := box19921_15_gram26_run0Rows.map Grid.ofRows
private theorem box19921_15_gram26_run0_eq : (box19921_15_gram25_left.bind (run row19921Orientation.signs 16 0xa18484a2a1328490a2964296906292b192a691a4b980a980906292b092a0b980)) = box19921_15_gram26_run0 := by decide +kernel

private theorem box19921_15_gram26_run : box19921_15_gram25_left.bind (run row19921Orientation.signs 16 0xa18484a2a1328490a2964296906292b192a691a4b980a980906292b092a0b980) = box19921_15_gram26_run0 :=
  box19921_15_gram26_run0_eq

def box19921_15_gram26 : Tree 12 := .close 16 0xa18484a2a1328490a2964296906292b192a691a4b980a980906292b092a0b980
private theorem box19921_15_gram26_checked : box19921_15_gram26.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box19921_15_gram26_run (by decide +kernel)

private def box19921_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram25_right.bind (run row19921Orientation.signs 9 0xa09690a4a09490b3a983408193b08490b980))).map Grid.toRows)
private def box19921_15_gram27_run0 : Option (Grid 12) := box19921_15_gram27_run0Rows.map Grid.ofRows
private theorem box19921_15_gram27_run0_eq : (box19921_15_gram25_right.bind (run row19921Orientation.signs 9 0xa09690a4a09490b3a983408193b08490b980)) = box19921_15_gram27_run0 := by decide +kernel

private theorem box19921_15_gram27_run : box19921_15_gram25_right.bind (run row19921Orientation.signs 9 0xa09690a4a09490b3a983408193b08490b980) = box19921_15_gram27_run0 :=
  box19921_15_gram27_run0_eq

def box19921_15_gram27 : Tree 12 := .close 9 0xa09690a4a09490b3a983408193b08490b980
private theorem box19921_15_gram27_checked : box19921_15_gram27.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram25_right = true :=
  Tree.checkToFrom_close_eq box19921_15_gram27_run (by decide +kernel)

def box19921_15_gram25 : Tree 12 := .split 1 0xa983 0 9 (15334608202788) box19921_15_gram26 box19921_15_gram27
private theorem box19921_15_gram25_checked : box19921_15_gram25.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram23_right = true :=
  Tree.checkToFrom_split_eq box19921_15_gram25_run box19921_15_gram25_left_eq box19921_15_gram25_right_eq box19921_15_gram26_checked box19921_15_gram27_checked

def box19921_15_gram23 : Tree 12 := .split 69 0x93b842314031b98090b6b2a382a3a26343a290624231b980321092b690b642a6b2a3a263a25343a2906265322130321092b642a621b5a263b2532130605265326320321021b58073b253a25375b154b160b184714271b251423163b02130321021b561a4a5b385b372b3a1b381b371b3a0b385a3b2537253605264b153b160b150b1b4a1b05161b03210 5 9 (-67779033011291) box19921_15_gram24 box19921_15_gram25
private theorem box19921_15_gram23_checked : box19921_15_gram23.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram22_left = true :=
  Tree.checkToFrom_split_eq box19921_15_gram23_run box19921_15_gram23_left_eq box19921_15_gram23_right_eq box19921_15_gram24_checked box19921_15_gram25_checked

private def box19921_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram22_right.bind (run row19921Orientation.signs 32 0x432142a621b5b2a3a263632121306320321061b521a4b6a3a263a253653260b163b021306320321042a621a4b6a3a263a25360b163b02130321042a621a4b6a3a263a25343a26052653242b163b021306320321042a621b5a263b253a253605263b160b1b4a163b02130321021b561a4a5b3a1b3b25364b153b150b1b4a1b03161b03210))).map Grid.toRows)
private def box19921_15_gram28_run0 : Option (Grid 12) := box19921_15_gram28_run0Rows.map Grid.ofRows
private theorem box19921_15_gram28_run0_eq : (box19921_15_gram22_right.bind (run row19921Orientation.signs 32 0x432142a621b5b2a3a263632121306320321061b521a4b6a3a263a253653260b163b021306320321042a621a4b6a3a263a25360b163b02130321042a621a4b6a3a263a25343a26052653242b163b021306320321042a621b5a263b253a253605263b160b1b4a163b02130321021b561a4a5b3a1b3b25364b153b150b1b4a1b03161b03210)) = box19921_15_gram28_run0 := by decide +kernel

private def box19921_15_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram28_run0.bind (run row19921Orientation.signs 32 0x432142a621b5b2a3a263632121306320321061b521a4b6a3a263a253653260b163b021306320321042a621a4b6a3a263a25360b163b02130321042a621a4b6a3a263a253))).map Grid.toRows)
private def box19921_15_gram28_run32 : Option (Grid 12) := box19921_15_gram28_run32Rows.map Grid.ofRows
private theorem box19921_15_gram28_run32_eq : (box19921_15_gram28_run0.bind (run row19921Orientation.signs 32 0x432142a621b5b2a3a263632121306320321061b521a4b6a3a263a253653260b163b021306320321042a621a4b6a3a263a25360b163b02130321042a621a4b6a3a263a253)) = box19921_15_gram28_run32 := by decide +kernel

private def box19921_15_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram28_run32.bind (run row19921Orientation.signs 2 0x432142a6))).map Grid.toRows)
private def box19921_15_gram28_run64 : Option (Grid 12) := box19921_15_gram28_run64Rows.map Grid.ofRows
private theorem box19921_15_gram28_run64_eq : (box19921_15_gram28_run32.bind (run row19921Orientation.signs 2 0x432142a6)) = box19921_15_gram28_run64 := by decide +kernel

private theorem box19921_15_gram28_run : box19921_15_gram22_right.bind (run row19921Orientation.signs 66 0x432142a621b5b2a3a263632121306320321061b521a4b6a3a263a253653260b163b021306320321042a621a4b6a3a263a25360b163b02130321042a621a4b6a3a263a25343a26052653242b163b021306320321042a621b5a263b253a253605263b160b1b4a163b02130321021b561a4a5b3a1b3b25364b153b150b1b4a1b03161b03210) = box19921_15_gram28_run64 :=
  run_from_eq row19921Orientation.signs 32 34 0x432142a621b5b2a3a263632121306320321061b521a4b6a3a263a253653260b163b021306320321042a621a4b6a3a263a25360b163b02130321042a621a4b6a3a263a25343a26052653242b163b021306320321042a621b5a263b253a253605263b160b1b4a163b02130321021b561a4a5b3a1b3b25364b153b150b1b4a1b03161b03210 box19921_15_gram28_run0_eq (run_from_eq row19921Orientation.signs 32 2 0x432142a621b5b2a3a263632121306320321061b521a4b6a3a263a253653260b163b021306320321042a621a4b6a3a263a25360b163b02130321042a621a4b6a3a263a253 box19921_15_gram28_run32_eq (box19921_15_gram28_run64_eq))

def box19921_15_gram28 : Tree 12 := .close 66 0x432142a621b5b2a3a263632121306320321061b521a4b6a3a263a253653260b163b021306320321042a621a4b6a3a263a25360b163b02130321042a621a4b6a3a263a25343a26052653242b163b021306320321042a621b5a263b253a253605263b160b1b4a163b02130321021b561a4a5b3a1b3b25364b153b150b1b4a1b03161b03210
private theorem box19921_15_gram28_checked : box19921_15_gram28.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box19921_15_gram28_run (by decide +kernel)

def box19921_15_gram22 : Tree 12 := .split 22 0x21b5a8b387b3a1b3b073b253605250b121303210a3b7b3a743a721b5a3b7b3a7b253b9a8a3b7b3a7a8b7a3b7 1 11 (96648066979359) box19921_15_gram23 box19921_15_gram28
private theorem box19921_15_gram22_checked : box19921_15_gram22.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram21_left = true :=
  Tree.checkToFrom_split_eq box19921_15_gram22_run box19921_15_gram22_left_eq box19921_15_gram22_right_eq box19921_15_gram23_checked box19921_15_gram28_checked

private def box19921_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram21_right.bind (run row19921Orientation.signs 11 0x61a464b161b0b4808073605250b1a3b7a1b5a5b3b073))).map Grid.toRows)
private def box19921_15_gram29_run0 : Option (Grid 12) := box19921_15_gram29_run0Rows.map Grid.ofRows
private theorem box19921_15_gram29_run0_eq : (box19921_15_gram21_right.bind (run row19921Orientation.signs 11 0x61a464b161b0b4808073605250b1a3b7a1b5a5b3b073)) = box19921_15_gram29_run0 := by decide +kernel

private theorem box19921_15_gram29_run : box19921_15_gram21_right.bind (run row19921Orientation.signs 11 0x61a464b161b0b4808073605250b1a3b7a1b5a5b3b073) = box19921_15_gram29_run0 :=
  box19921_15_gram29_run0_eq

private def box19921_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram29_run0 0 0 1 11 (96648066979359) false).map Grid.toRows)
private def box19921_15_gram29_left : Option (Grid 12) := box19921_15_gram29_leftRows.map Grid.ofRows
private theorem box19921_15_gram29_left_eq : splitChild? row19921Orientation.signs box19921_15_gram29_run0 0 0 1 11 (96648066979359) false = box19921_15_gram29_left := by decide +kernel

private def box19921_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram29_run0 0 0 1 11 (96648066979359) true).map Grid.toRows)
private def box19921_15_gram29_right : Option (Grid 12) := box19921_15_gram29_rightRows.map Grid.ofRows
private theorem box19921_15_gram29_right_eq : splitChild? row19921Orientation.signs box19921_15_gram29_run0 0 0 1 11 (96648066979359) true = box19921_15_gram29_right := by decide +kernel

private def box19921_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram29_left.bind (run row19921Orientation.signs 18 0xa26363b06320321021b5b25360b12130321021b561a4b25364b1b4a13210a1b7a1b521b5))).map Grid.toRows)
private def box19921_15_gram30_run0 : Option (Grid 12) := box19921_15_gram30_run0Rows.map Grid.ofRows
private theorem box19921_15_gram30_run0_eq : (box19921_15_gram29_left.bind (run row19921Orientation.signs 18 0xa26363b06320321021b5b25360b12130321021b561a4b25364b1b4a13210a1b7a1b521b5)) = box19921_15_gram30_run0 := by decide +kernel

private theorem box19921_15_gram30_run : box19921_15_gram29_left.bind (run row19921Orientation.signs 18 0xa26363b06320321021b5b25360b12130321021b561a4b25364b1b4a13210a1b7a1b521b5) = box19921_15_gram30_run0 :=
  box19921_15_gram30_run0_eq

private def box19921_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram30_run0 0 0 3 11 (-100258118307102) false).map Grid.toRows)
private def box19921_15_gram30_left : Option (Grid 12) := box19921_15_gram30_leftRows.map Grid.ofRows
private theorem box19921_15_gram30_left_eq : splitChild? row19921Orientation.signs box19921_15_gram30_run0 0 0 3 11 (-100258118307102) false = box19921_15_gram30_left := by decide +kernel

private def box19921_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram30_run0 0 0 3 11 (-100258118307102) true).map Grid.toRows)
private def box19921_15_gram30_right : Option (Grid 12) := box19921_15_gram30_rightRows.map Grid.ofRows
private theorem box19921_15_gram30_right_eq : splitChild? row19921Orientation.signs box19921_15_gram30_run0 0 0 3 11 (-100258118307102) true = box19921_15_gram30_right := by decide +kernel

private def box19921_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram30_left.bind (run row19921Orientation.signs 6 0xb25161a4a1b3a1b771b3b073))).map Grid.toRows)
private def box19921_15_gram31_run0 : Option (Grid 12) := box19921_15_gram31_run0Rows.map Grid.ofRows
private theorem box19921_15_gram31_run0_eq : (box19921_15_gram30_left.bind (run row19921Orientation.signs 6 0xb25161a4a1b3a1b771b3b073)) = box19921_15_gram31_run0 := by decide +kernel

private theorem box19921_15_gram31_run : box19921_15_gram30_left.bind (run row19921Orientation.signs 6 0xb25161a4a1b3a1b771b3b073) = box19921_15_gram31_run0 :=
  box19921_15_gram31_run0_eq

private def box19921_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram31_run0 0 0 0 11 (-2423390100655) false).map Grid.toRows)
private def box19921_15_gram31_left : Option (Grid 12) := box19921_15_gram31_leftRows.map Grid.ofRows
private theorem box19921_15_gram31_left_eq : splitChild? row19921Orientation.signs box19921_15_gram31_run0 0 0 0 11 (-2423390100655) false = box19921_15_gram31_left := by decide +kernel

private def box19921_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram31_run0 0 0 0 11 (-2423390100655) true).map Grid.toRows)
private def box19921_15_gram31_right : Option (Grid 12) := box19921_15_gram31_rightRows.map Grid.ofRows
private theorem box19921_15_gram31_right_eq : splitChild? row19921Orientation.signs box19921_15_gram31_run0 0 0 0 11 (-2423390100655) true = box19921_15_gram31_right := by decide +kernel

private def box19921_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram31_left.bind (run row19921Orientation.signs 17 0xa632632161b0b6a032a02150a230213063203210a0b3603260b150b1b03163b021b0))).map Grid.toRows)
private def box19921_15_gram32_run0 : Option (Grid 12) := box19921_15_gram32_run0Rows.map Grid.ofRows
private theorem box19921_15_gram32_run0_eq : (box19921_15_gram31_left.bind (run row19921Orientation.signs 17 0xa632632161b0b6a032a02150a230213063203210a0b3603260b150b1b03163b021b0)) = box19921_15_gram32_run0 := by decide +kernel

private theorem box19921_15_gram32_run : box19921_15_gram31_left.bind (run row19921Orientation.signs 17 0xa632632161b0b6a032a02150a230213063203210a0b3603260b150b1b03163b021b0) = box19921_15_gram32_run0 :=
  box19921_15_gram32_run0_eq

def box19921_15_gram32 : Tree 12 := .close 17 0xa632632161b0b6a032a02150a230213063203210a0b3603260b150b1b03163b021b0
private theorem box19921_15_gram32_checked : box19921_15_gram32.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram31_left = true :=
  Tree.checkToFrom_close_eq box19921_15_gram32_run (by decide +kernel)

private def box19921_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram31_right.bind (run row19921Orientation.signs 4 0x506260b150b1b031))).map Grid.toRows)
private def box19921_15_gram33_run0 : Option (Grid 12) := box19921_15_gram33_run0Rows.map Grid.ofRows
private theorem box19921_15_gram33_run0_eq : (box19921_15_gram31_right.bind (run row19921Orientation.signs 4 0x506260b150b1b031)) = box19921_15_gram33_run0 := by decide +kernel

private theorem box19921_15_gram33_run : box19921_15_gram31_right.bind (run row19921Orientation.signs 4 0x506260b150b1b031) = box19921_15_gram33_run0 :=
  box19921_15_gram33_run0_eq

def box19921_15_gram33 : Tree 12 := .close 4 0x506260b150b1b031
private theorem box19921_15_gram33_checked : box19921_15_gram33.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram31_right = true :=
  Tree.checkToFrom_close_eq box19921_15_gram33_run (by decide +kernel)

def box19921_15_gram31 : Tree 12 := .split 6 0xb25161a4a1b3a1b771b3b073 0 11 (-2423390100655) box19921_15_gram32 box19921_15_gram33
private theorem box19921_15_gram31_checked : box19921_15_gram31.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram30_left = true :=
  Tree.checkToFrom_split_eq box19921_15_gram31_run box19921_15_gram31_left_eq box19921_15_gram31_right_eq box19921_15_gram32_checked box19921_15_gram33_checked

private def box19921_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram30_right.bind (run row19921Orientation.signs 15 0x504254b142b150b140b1b4a1b0717031a1b742a6a1b5a5b371b3a25353b1))).map Grid.toRows)
private def box19921_15_gram34_run0 : Option (Grid 12) := box19921_15_gram34_run0Rows.map Grid.ofRows
private theorem box19921_15_gram34_run0_eq : (box19921_15_gram30_right.bind (run row19921Orientation.signs 15 0x504254b142b150b140b1b4a1b0717031a1b742a6a1b5a5b371b3a25353b1)) = box19921_15_gram34_run0 := by decide +kernel

private theorem box19921_15_gram34_run : box19921_15_gram30_right.bind (run row19921Orientation.signs 15 0x504254b142b150b140b1b4a1b0717031a1b742a6a1b5a5b371b3a25353b1) = box19921_15_gram34_run0 :=
  box19921_15_gram34_run0_eq

def box19921_15_gram34 : Tree 12 := .close 15 0x504254b142b150b140b1b4a1b0717031a1b742a6a1b5a5b371b3a25353b1
private theorem box19921_15_gram34_checked : box19921_15_gram34.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram30_right = true :=
  Tree.checkToFrom_close_eq box19921_15_gram34_run (by decide +kernel)

def box19921_15_gram30 : Tree 12 := .split 18 0xa26363b06320321021b5b25360b12130321021b561a4b25364b1b4a13210a1b7a1b521b5 3 11 (-100258118307102) box19921_15_gram31 box19921_15_gram34
private theorem box19921_15_gram30_checked : box19921_15_gram30.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram29_left = true :=
  Tree.checkToFrom_split_eq box19921_15_gram30_run box19921_15_gram30_left_eq box19921_15_gram30_right_eq box19921_15_gram31_checked box19921_15_gram34_checked

private def box19921_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram29_right.bind (run row19921Orientation.signs 32 0x43a2423143a24231a26343a24231321042a6a263a25343a242312130321021b5a263b25343a2423121303210a26343a242312130321042a621b5a263b253a25343a242312130321042a621b5a263b253a2532130321021b5b25321306320321021b543a5b25364b154b160b1b4a163b061a4a5b3a1b364b153b160b1b05161b0))).map Grid.toRows)
private def box19921_15_gram35_run0 : Option (Grid 12) := box19921_15_gram35_run0Rows.map Grid.ofRows
private theorem box19921_15_gram35_run0_eq : (box19921_15_gram29_right.bind (run row19921Orientation.signs 32 0x43a2423143a24231a26343a24231321042a6a263a25343a242312130321021b5a263b25343a2423121303210a26343a242312130321042a621b5a263b253a25343a242312130321042a621b5a263b253a2532130321021b5b25321306320321021b543a5b25364b154b160b1b4a163b061a4a5b3a1b364b153b160b1b05161b0)) = box19921_15_gram35_run0 := by decide +kernel

private def box19921_15_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram35_run0.bind (run row19921Orientation.signs 32 0x43a2423143a24231a26343a24231321042a6a263a25343a242312130321021b5a263b25343a2423121303210a26343a242312130321042a621b5a263b253a253))).map Grid.toRows)
private def box19921_15_gram35_run32 : Option (Grid 12) := box19921_15_gram35_run32Rows.map Grid.ofRows
private theorem box19921_15_gram35_run32_eq : (box19921_15_gram35_run0.bind (run row19921Orientation.signs 32 0x43a2423143a24231a26343a24231321042a6a263a25343a242312130321021b5a263b25343a2423121303210a26343a242312130321042a621b5a263b253a253)) = box19921_15_gram35_run32 := by decide +kernel

private theorem box19921_15_gram35_run : box19921_15_gram29_right.bind (run row19921Orientation.signs 64 0x43a2423143a24231a26343a24231321042a6a263a25343a242312130321021b5a263b25343a2423121303210a26343a242312130321042a621b5a263b253a25343a242312130321042a621b5a263b253a2532130321021b5b25321306320321021b543a5b25364b154b160b1b4a163b061a4a5b3a1b364b153b160b1b05161b0) = box19921_15_gram35_run32 :=
  run_from_eq row19921Orientation.signs 32 32 0x43a2423143a24231a26343a24231321042a6a263a25343a242312130321021b5a263b25343a2423121303210a26343a242312130321042a621b5a263b253a25343a242312130321042a621b5a263b253a2532130321021b5b25321306320321021b543a5b25364b154b160b1b4a163b061a4a5b3a1b364b153b160b1b05161b0 box19921_15_gram35_run0_eq (box19921_15_gram35_run32_eq)

private def box19921_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram35_run32 0 0 3 11 (-100258118307102) false).map Grid.toRows)
private def box19921_15_gram35_left : Option (Grid 12) := box19921_15_gram35_leftRows.map Grid.ofRows
private theorem box19921_15_gram35_left_eq : splitChild? row19921Orientation.signs box19921_15_gram35_run32 0 0 3 11 (-100258118307102) false = box19921_15_gram35_left := by decide +kernel

private def box19921_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram35_run32 0 0 3 11 (-100258118307102) true).map Grid.toRows)
private def box19921_15_gram35_right : Option (Grid 12) := box19921_15_gram35_rightRows.map Grid.ofRows
private theorem box19921_15_gram35_right_eq : splitChild? row19921Orientation.signs box19921_15_gram35_run32 0 0 3 11 (-100258118307102) true = box19921_15_gram35_right := by decide +kernel

private def box19921_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram35_left.bind (run row19921Orientation.signs 32 0x21b521a4b2a3a243a14343a2423143212130321042a621a4a263a25343a242312130321042a621a4a26342312130632042a6a263a25343a260b16320321043a742a661a4a5b3a1b3a26360b121303210a3b721b561a4a1b3b073b253a25353b14231))).map Grid.toRows)
private def box19921_15_gram36_run0 : Option (Grid 12) := box19921_15_gram36_run0Rows.map Grid.ofRows
private theorem box19921_15_gram36_run0_eq : (box19921_15_gram35_left.bind (run row19921Orientation.signs 32 0x21b521a4b2a3a243a14343a2423143212130321042a621a4a263a25343a242312130321042a621a4a26342312130632042a6a263a25343a260b16320321043a742a661a4a5b3a1b3a26360b121303210a3b721b561a4a1b3b073b253a25353b14231)) = box19921_15_gram36_run0 := by decide +kernel

private def box19921_15_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram36_run0.bind (run row19921Orientation.signs 17 0x21b521a4b2a3a243a14343a2423143212130321042a621a4a263a25343a242312130))).map Grid.toRows)
private def box19921_15_gram36_run32 : Option (Grid 12) := box19921_15_gram36_run32Rows.map Grid.ofRows
private theorem box19921_15_gram36_run32_eq : (box19921_15_gram36_run0.bind (run row19921Orientation.signs 17 0x21b521a4b2a3a243a14343a2423143212130321042a621a4a263a25343a242312130)) = box19921_15_gram36_run32 := by decide +kernel

private theorem box19921_15_gram36_run : box19921_15_gram35_left.bind (run row19921Orientation.signs 49 0x21b521a4b2a3a243a14343a2423143212130321042a621a4a263a25343a242312130321042a621a4a26342312130632042a6a263a25343a260b16320321043a742a661a4a5b3a1b3a26360b121303210a3b721b561a4a1b3b073b253a25353b14231) = box19921_15_gram36_run32 :=
  run_from_eq row19921Orientation.signs 32 17 0x21b521a4b2a3a243a14343a2423143212130321042a621a4a263a25343a242312130321042a621a4a26342312130632042a6a263a25343a260b16320321043a742a661a4a5b3a1b3a26360b121303210a3b721b561a4a1b3b073b253a25353b14231 box19921_15_gram36_run0_eq (box19921_15_gram36_run32_eq)

def box19921_15_gram36 : Tree 12 := .close 49 0x21b521a4b2a3a243a14343a2423143212130321042a621a4a263a25343a242312130321042a621a4a26342312130632042a6a263a25343a260b16320321043a742a661a4a5b3a1b3a26360b121303210a3b721b561a4a1b3b073b253a25353b14231
private theorem box19921_15_gram36_checked : box19921_15_gram36.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram35_left = true :=
  Tree.checkToFrom_close_eq box19921_15_gram36_run (by decide +kernel)

private def box19921_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram35_right.bind (run row19921Orientation.signs 32 0x432121b5b2a3a24343a2423143212130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a263a25343a22130321042a621a4a263a25342312130321042a621a4a263a25343a242312130321042a621b5a263b253a25343a2423121306320321042a621b5a263b253a25343a260b1423121306320321043a742a621b561a4a1b3a263b253a25343a260b1423121303210a3b742a621b561a4a5b3a1b3b073b253a25343a253b14231))).map Grid.toRows)
private def box19921_15_gram37_run0 : Option (Grid 12) := box19921_15_gram37_run0Rows.map Grid.ofRows
private theorem box19921_15_gram37_run0_eq : (box19921_15_gram35_right.bind (run row19921Orientation.signs 32 0x432121b5b2a3a24343a2423143212130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a263a25343a22130321042a621a4a263a25342312130321042a621a4a263a25343a242312130321042a621b5a263b253a25343a2423121306320321042a621b5a263b253a25343a260b1423121306320321043a742a621b561a4a1b3a263b253a25343a260b1423121303210a3b742a621b561a4a5b3a1b3b073b253a25343a253b14231)) = box19921_15_gram37_run0 := by decide +kernel

private def box19921_15_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram37_run0.bind (run row19921Orientation.signs 32 0x432121b5b2a3a24343a2423143212130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a263a25343a22130321042a621a4a263a25342312130321042a621a4a263a25343a242312130321042a621b5a263b253a25343a2423121306320321042a621b5a263b253))).map Grid.toRows)
private def box19921_15_gram37_run32 : Option (Grid 12) := box19921_15_gram37_run32Rows.map Grid.ofRows
private theorem box19921_15_gram37_run32_eq : (box19921_15_gram37_run0.bind (run row19921Orientation.signs 32 0x432121b5b2a3a24343a2423143212130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a263a25343a22130321042a621a4a263a25342312130321042a621a4a263a25343a242312130321042a621b5a263b253a25343a2423121306320321042a621b5a263b253)) = box19921_15_gram37_run32 := by decide +kernel

private def box19921_15_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram37_run32.bind (run row19921Orientation.signs 29 0x432121b5b2a3a24343a2423143212130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a263a253))).map Grid.toRows)
private def box19921_15_gram37_run64 : Option (Grid 12) := box19921_15_gram37_run64Rows.map Grid.ofRows
private theorem box19921_15_gram37_run64_eq : (box19921_15_gram37_run32.bind (run row19921Orientation.signs 29 0x432121b5b2a3a24343a2423143212130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a263a253)) = box19921_15_gram37_run64 := by decide +kernel

private theorem box19921_15_gram37_run : box19921_15_gram35_right.bind (run row19921Orientation.signs 93 0x432121b5b2a3a24343a2423143212130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a263a25343a22130321042a621a4a263a25342312130321042a621a4a263a25343a242312130321042a621b5a263b253a25343a2423121306320321042a621b5a263b253a25343a260b1423121306320321043a742a621b561a4a1b3a263b253a25343a260b1423121303210a3b742a621b561a4a5b3a1b3b073b253a25343a253b14231) = box19921_15_gram37_run64 :=
  run_from_eq row19921Orientation.signs 32 61 0x432121b5b2a3a24343a2423143212130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a263a25343a22130321042a621a4a263a25342312130321042a621a4a263a25343a242312130321042a621b5a263b253a25343a2423121306320321042a621b5a263b253a25343a260b1423121306320321043a742a621b561a4a1b3a263b253a25343a260b1423121303210a3b742a621b561a4a5b3a1b3b073b253a25343a253b14231 box19921_15_gram37_run0_eq (run_from_eq row19921Orientation.signs 32 29 0x432121b5b2a3a24343a2423143212130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a263a25343a22130321042a621a4a263a25342312130321042a621a4a263a25343a242312130321042a621b5a263b253a25343a2423121306320321042a621b5a263b253 box19921_15_gram37_run32_eq (box19921_15_gram37_run64_eq))

def box19921_15_gram37 : Tree 12 := .close 93 0x432121b5b2a3a24343a2423143212130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a263a25343a22130321042a621a4a263a25342312130321042a621a4a263a25343a242312130321042a621b5a263b253a25343a2423121306320321042a621b5a263b253a25343a260b1423121306320321043a742a621b561a4a1b3a263b253a25343a260b1423121303210a3b742a621b561a4a5b3a1b3b073b253a25343a253b14231
private theorem box19921_15_gram37_checked : box19921_15_gram37.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram35_right = true :=
  Tree.checkToFrom_close_eq box19921_15_gram37_run (by decide +kernel)

def box19921_15_gram35 : Tree 12 := .split 64 0x43a2423143a24231a26343a24231321042a6a263a25343a242312130321021b5a263b25343a2423121303210a26343a242312130321042a621b5a263b253a25343a242312130321042a621b5a263b253a2532130321021b5b25321306320321021b543a5b25364b154b160b1b4a163b061a4a5b3a1b364b153b160b1b05161b0 3 11 (-100258118307102) box19921_15_gram36 box19921_15_gram37
private theorem box19921_15_gram35_checked : box19921_15_gram35.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram29_right = true :=
  Tree.checkToFrom_split_eq box19921_15_gram35_run box19921_15_gram35_left_eq box19921_15_gram35_right_eq box19921_15_gram36_checked box19921_15_gram37_checked

def box19921_15_gram29 : Tree 12 := .split 11 0x61a464b161b0b4808073605250b1a3b7a1b5a5b3b073 1 11 (96648066979359) box19921_15_gram30 box19921_15_gram35
private theorem box19921_15_gram29_checked : box19921_15_gram29.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram21_right = true :=
  Tree.checkToFrom_split_eq box19921_15_gram29_run box19921_15_gram29_left_eq box19921_15_gram29_right_eq box19921_15_gram30_checked box19921_15_gram35_checked

def box19921_15_gram21 : Tree 12 := .split 1 0xb051 3 11 (-101946958183005) box19921_15_gram22 box19921_15_gram29
private theorem box19921_15_gram21_checked : box19921_15_gram21.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram20_left = true :=
  Tree.checkToFrom_split_eq box19921_15_gram21_run box19921_15_gram21_left_eq box19921_15_gram21_right_eq box19921_15_gram22_checked box19921_15_gram29_checked

private def box19921_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram20_right.bind (run row19921Orientation.signs 9 0x61a464b1b4a161b0a1b3605260b150b1b051))).map Grid.toRows)
private def box19921_15_gram38_run0 : Option (Grid 12) := box19921_15_gram38_run0Rows.map Grid.ofRows
private theorem box19921_15_gram38_run0_eq : (box19921_15_gram20_right.bind (run row19921Orientation.signs 9 0x61a464b1b4a161b0a1b3605260b150b1b051)) = box19921_15_gram38_run0 := by decide +kernel

private theorem box19921_15_gram38_run : box19921_15_gram20_right.bind (run row19921Orientation.signs 9 0x61a464b1b4a161b0a1b3605260b150b1b051) = box19921_15_gram38_run0 :=
  box19921_15_gram38_run0_eq

private def box19921_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram38_run0 0 0 3 11 (-101946958183005) false).map Grid.toRows)
private def box19921_15_gram38_left : Option (Grid 12) := box19921_15_gram38_leftRows.map Grid.ofRows
private theorem box19921_15_gram38_left_eq : splitChild? row19921Orientation.signs box19921_15_gram38_run0 0 0 3 11 (-101946958183005) false = box19921_15_gram38_left := by decide +kernel

private def box19921_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram38_run0 0 0 3 11 (-101946958183005) true).map Grid.toRows)
private def box19921_15_gram38_right : Option (Grid 12) := box19921_15_gram38_rightRows.map Grid.ofRows
private theorem box19921_15_gram38_right_eq : splitChild? row19921Orientation.signs box19921_15_gram38_run0 0 0 3 11 (-101946958183005) true = box19921_15_gram38_right := by decide +kernel

private def box19921_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram38_left.bind (run row19921Orientation.signs 12 0x605265b1b6a161b061a4a1b36052653263b160b150b1b031))).map Grid.toRows)
private def box19921_15_gram39_run0 : Option (Grid 12) := box19921_15_gram39_run0Rows.map Grid.ofRows
private theorem box19921_15_gram39_run0_eq : (box19921_15_gram38_left.bind (run row19921Orientation.signs 12 0x605265b1b6a161b061a4a1b36052653263b160b150b1b031)) = box19921_15_gram39_run0 := by decide +kernel

private theorem box19921_15_gram39_run : box19921_15_gram38_left.bind (run row19921Orientation.signs 12 0x605265b1b6a161b061a4a1b36052653263b160b150b1b031) = box19921_15_gram39_run0 :=
  box19921_15_gram39_run0_eq

def box19921_15_gram39 : Tree 12 := .close 12 0x605265b1b6a161b061a4a1b36052653263b160b150b1b031
private theorem box19921_15_gram39_checked : box19921_15_gram39.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram38_left = true :=
  Tree.checkToFrom_close_eq box19921_15_gram39_run (by decide +kernel)

private def box19921_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram38_right.bind (run row19921Orientation.signs 27 0x321042a6a263a25321306320321021b5b2532130321043a761a4a5b3a1b363b021303210a3b721b5b073b253605253b160b150b1b031))).map Grid.toRows)
private def box19921_15_gram40_run0 : Option (Grid 12) := box19921_15_gram40_run0Rows.map Grid.ofRows
private theorem box19921_15_gram40_run0_eq : (box19921_15_gram38_right.bind (run row19921Orientation.signs 27 0x321042a6a263a25321306320321021b5b2532130321043a761a4a5b3a1b363b021303210a3b721b5b073b253605253b160b150b1b031)) = box19921_15_gram40_run0 := by decide +kernel

private theorem box19921_15_gram40_run : box19921_15_gram38_right.bind (run row19921Orientation.signs 27 0x321042a6a263a25321306320321021b5b2532130321043a761a4a5b3a1b363b021303210a3b721b5b073b253605253b160b150b1b031) = box19921_15_gram40_run0 :=
  box19921_15_gram40_run0_eq

private def box19921_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram40_run0 0 0 1 11 (101989802581419) false).map Grid.toRows)
private def box19921_15_gram40_left : Option (Grid 12) := box19921_15_gram40_leftRows.map Grid.ofRows
private theorem box19921_15_gram40_left_eq : splitChild? row19921Orientation.signs box19921_15_gram40_run0 0 0 1 11 (101989802581419) false = box19921_15_gram40_left := by decide +kernel

private def box19921_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram40_run0 0 0 1 11 (101989802581419) true).map Grid.toRows)
private def box19921_15_gram40_right : Option (Grid 12) := box19921_15_gram40_rightRows.map Grid.ofRows
private theorem box19921_15_gram40_right_eq : splitChild? row19921Orientation.signs box19921_15_gram40_run0 0 0 1 11 (101989802581419) true = box19921_15_gram40_right := by decide +kernel

private def box19921_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram40_left.bind (run row19921Orientation.signs 32 0x32a532a442a3a24343a2a53243212130321042a621a4a263a2532130321042a621a4a263a25342312130321042a621a4a263a25342312130321042a621a4a263a25343a2423121306320321042a621b5a263b253a25343a242b160b1b4a121306320321042a621b561a4a5b3a1b3a263b25363b153b160b1b05161b0))).map Grid.toRows)
private def box19921_15_gram41_run0 : Option (Grid 12) := box19921_15_gram41_run0Rows.map Grid.ofRows
private theorem box19921_15_gram41_run0_eq : (box19921_15_gram40_left.bind (run row19921Orientation.signs 32 0x32a532a442a3a24343a2a53243212130321042a621a4a263a2532130321042a621a4a263a25342312130321042a621a4a263a25342312130321042a621a4a263a25343a2423121306320321042a621b5a263b253a25343a242b160b1b4a121306320321042a621b561a4a5b3a1b3a263b25363b153b160b1b05161b0)) = box19921_15_gram41_run0 := by decide +kernel

private def box19921_15_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram41_run0.bind (run row19921Orientation.signs 30 0x32a532a442a3a24343a2a53243212130321042a621a4a263a2532130321042a621a4a263a25342312130321042a621a4a263a25342312130321042a6))).map Grid.toRows)
private def box19921_15_gram41_run32 : Option (Grid 12) := box19921_15_gram41_run32Rows.map Grid.ofRows
private theorem box19921_15_gram41_run32_eq : (box19921_15_gram41_run0.bind (run row19921Orientation.signs 30 0x32a532a442a3a24343a2a53243212130321042a621a4a263a2532130321042a621a4a263a25342312130321042a621a4a263a25342312130321042a6)) = box19921_15_gram41_run32 := by decide +kernel

private theorem box19921_15_gram41_run : box19921_15_gram40_left.bind (run row19921Orientation.signs 62 0x32a532a442a3a24343a2a53243212130321042a621a4a263a2532130321042a621a4a263a25342312130321042a621a4a263a25342312130321042a621a4a263a25343a2423121306320321042a621b5a263b253a25343a242b160b1b4a121306320321042a621b561a4a5b3a1b3a263b25363b153b160b1b05161b0) = box19921_15_gram41_run32 :=
  run_from_eq row19921Orientation.signs 32 30 0x32a532a442a3a24343a2a53243212130321042a621a4a263a2532130321042a621a4a263a25342312130321042a621a4a263a25342312130321042a621a4a263a25343a2423121306320321042a621b5a263b253a25343a242b160b1b4a121306320321042a621b561a4a5b3a1b3a263b25363b153b160b1b05161b0 box19921_15_gram41_run0_eq (box19921_15_gram41_run32_eq)

def box19921_15_gram41 : Tree 12 := .close 62 0x32a532a442a3a24343a2a53243212130321042a621a4a263a2532130321042a621a4a263a25342312130321042a621a4a263a25342312130321042a621a4a263a25343a2423121306320321042a621b5a263b253a25343a242b160b1b4a121306320321042a621b561a4a5b3a1b3a263b25363b153b160b1b05161b0
private theorem box19921_15_gram41_checked : box19921_15_gram41.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram40_left = true :=
  Tree.checkToFrom_close_eq box19921_15_gram41_run (by decide +kernel)

private def box19921_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram40_right.bind (run row19921Orientation.signs 21 0x504254b1b4a1403143212130321042a643a521a4a5b3a1b3a263a25354b163b153b142b150b1b4a1b031))).map Grid.toRows)
private def box19921_15_gram42_run0 : Option (Grid 12) := box19921_15_gram42_run0Rows.map Grid.ofRows
private theorem box19921_15_gram42_run0_eq : (box19921_15_gram40_right.bind (run row19921Orientation.signs 21 0x504254b1b4a1403143212130321042a643a521a4a5b3a1b3a263a25354b163b153b142b150b1b4a1b031)) = box19921_15_gram42_run0 := by decide +kernel

private theorem box19921_15_gram42_run : box19921_15_gram40_right.bind (run row19921Orientation.signs 21 0x504254b1b4a1403143212130321042a643a521a4a5b3a1b3a263a25354b163b153b142b150b1b4a1b031) = box19921_15_gram42_run0 :=
  box19921_15_gram42_run0_eq

def box19921_15_gram42 : Tree 12 := .close 21 0x504254b1b4a1403143212130321042a643a521a4a5b3a1b3a263a25354b163b153b142b150b1b4a1b031
private theorem box19921_15_gram42_checked : box19921_15_gram42.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram40_right = true :=
  Tree.checkToFrom_close_eq box19921_15_gram42_run (by decide +kernel)

def box19921_15_gram40 : Tree 12 := .split 27 0x321042a6a263a25321306320321021b5b2532130321043a761a4a5b3a1b363b021303210a3b721b5b073b253605253b160b150b1b031 1 11 (101989802581419) box19921_15_gram41 box19921_15_gram42
private theorem box19921_15_gram40_checked : box19921_15_gram40.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram38_right = true :=
  Tree.checkToFrom_split_eq box19921_15_gram40_run box19921_15_gram40_left_eq box19921_15_gram40_right_eq box19921_15_gram41_checked box19921_15_gram42_checked

def box19921_15_gram38 : Tree 12 := .split 9 0x61a464b1b4a161b0a1b3605260b150b1b051 3 11 (-101946958183005) box19921_15_gram39 box19921_15_gram40
private theorem box19921_15_gram38_checked : box19921_15_gram38.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram20_right = true :=
  Tree.checkToFrom_split_eq box19921_15_gram38_run box19921_15_gram38_left_eq box19921_15_gram38_right_eq box19921_15_gram39_checked box19921_15_gram40_checked

def box19921_15_gram20 : Tree 12 := .split 27 0x61a4a1b3b07364b0b480b3a770b3b0738073615221303210a3b7b3a765b2605250b1a081a3b721b5a07487b382b3a1b381b3b073b253 1 11 (99318934780389) box19921_15_gram21 box19921_15_gram38
theorem box19921_15_gram20_checked : box19921_15_gram20.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram19_left = true :=
  Tree.checkToFrom_split_eq box19921_15_gram20_run box19921_15_gram20_left_eq box19921_15_gram20_right_eq box19921_15_gram21_checked box19921_15_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
