module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13172 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13172_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13172Pattern row13172Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box13172_6_start : Option (Grid 12) := box13172_6_startRows.map Grid.ofRows
private theorem box13172_6_start_eq : (some (angleStart row13172Pattern row13172Cuts (206004498580110, 206373934487043))) = box13172_6_start := by decide +kernel

private def box13172_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_6_start.bind (run row13172Orientation.signs 12 0x60b8b08686b942a7a9b642a6a276b085b7a2a3726372a072))).map Grid.toRows)
private def box13172_6_gram0_run0 : Option (Grid 12) := box13172_6_gram0_run0Rows.map Grid.ofRows
private theorem box13172_6_gram0_run0_eq : (box13172_6_start.bind (run row13172Orientation.signs 12 0x60b8b08686b942a7a9b642a6a276b085b7a2a3726372a072)) = box13172_6_gram0_run0 := by decide +kernel

private theorem box13172_6_gram0_run : box13172_6_start.bind (run row13172Orientation.signs 12 0x60b8b08686b942a7a9b642a6a276b085b7a2a3726372a072) = box13172_6_gram0_run0 :=
  box13172_6_gram0_run0_eq

private def box13172_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_6_gram0_run0 0 0 3 4 (111646155563497) false).map Grid.toRows)
private def box13172_6_gram0_left : Option (Grid 12) := box13172_6_gram0_leftRows.map Grid.ofRows
private theorem box13172_6_gram0_left_eq : splitChild? row13172Orientation.signs box13172_6_gram0_run0 0 0 3 4 (111646155563497) false = box13172_6_gram0_left := by decide +kernel

private def box13172_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_6_gram0_run0 0 0 3 4 (111646155563497) true).map Grid.toRows)
private def box13172_6_gram0_right : Option (Grid 12) := box13172_6_gram0_rightRows.map Grid.ofRows
private theorem box13172_6_gram0_right_eq : splitChild? row13172Orientation.signs box13172_6_gram0_run0 0 0 3 4 (111646155563497) true = box13172_6_gram0_right := by decide +kernel

private def box13172_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_6_gram0_left.bind (run row13172Orientation.signs 5 0xa57454baa57454baa574))).map Grid.toRows)
private def box13172_6_gram1_run0 : Option (Grid 12) := box13172_6_gram1_run0Rows.map Grid.ofRows
private theorem box13172_6_gram1_run0_eq : (box13172_6_gram0_left.bind (run row13172Orientation.signs 5 0xa57454baa57454baa574)) = box13172_6_gram1_run0 := by decide +kernel

private theorem box13172_6_gram1_run : box13172_6_gram0_left.bind (run row13172Orientation.signs 5 0xa57454baa57454baa574) = box13172_6_gram1_run0 :=
  box13172_6_gram1_run0_eq

private def box13172_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_6_gram1_run0 0 0 3 10 (-117530689587941) false).map Grid.toRows)
private def box13172_6_gram1_left : Option (Grid 12) := box13172_6_gram1_leftRows.map Grid.ofRows
private theorem box13172_6_gram1_left_eq : splitChild? row13172Orientation.signs box13172_6_gram1_run0 0 0 3 10 (-117530689587941) false = box13172_6_gram1_left := by decide +kernel

private def box13172_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_6_gram1_run0 0 0 3 10 (-117530689587941) true).map Grid.toRows)
private def box13172_6_gram1_right : Option (Grid 12) := box13172_6_gram1_rightRows.map Grid.ofRows
private theorem box13172_6_gram1_right_eq : splitChild? row13172Orientation.signs box13172_6_gram1_run0 0 0 3 10 (-117530689587941) true = box13172_6_gram1_right := by decide +kernel

private def box13172_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_6_gram1_left.bind (run row13172Orientation.signs 2 0x875353a7))).map Grid.toRows)
private def box13172_6_gram2_run0 : Option (Grid 12) := box13172_6_gram2_run0Rows.map Grid.ofRows
private theorem box13172_6_gram2_run0_eq : (box13172_6_gram1_left.bind (run row13172Orientation.signs 2 0x875353a7)) = box13172_6_gram2_run0 := by decide +kernel

private theorem box13172_6_gram2_run : box13172_6_gram1_left.bind (run row13172Orientation.signs 2 0x875353a7) = box13172_6_gram2_run0 :=
  box13172_6_gram2_run0_eq

private def box13172_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_6_gram2_run0 0 0 3 4 (65855131824737) false).map Grid.toRows)
private def box13172_6_gram2_left : Option (Grid 12) := box13172_6_gram2_leftRows.map Grid.ofRows
private theorem box13172_6_gram2_left_eq : splitChild? row13172Orientation.signs box13172_6_gram2_run0 0 0 3 4 (65855131824737) false = box13172_6_gram2_left := by decide +kernel

private def box13172_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_6_gram2_run0 0 0 3 4 (65855131824737) true).map Grid.toRows)
private def box13172_6_gram2_right : Option (Grid 12) := box13172_6_gram2_rightRows.map Grid.ofRows
private theorem box13172_6_gram2_right_eq : splitChild? row13172Orientation.signs box13172_6_gram2_run0 0 0 3 4 (65855131824737) true = box13172_6_gram2_right := by decide +kernel

private def box13172_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_6_gram2_left.bind (run row13172Orientation.signs 32 0xb296a29642b532742174b25454839243427174218470324021305387b29642b593845374327421745483875384539243704340723240b29642b5938453743274548384539243847042703240538792a642a6b296a29693845374327454838753845392437043a27140716480847042702170324093b8b3a8538792a642a6a27653745483a87387538453704376a2a2714271407164808470217032105387a276a3b45374548387538453704376a2a271407121705387b385938453745483875384537043538753745483875370535043537454835374548353745483847387535374548384734031))).map Grid.toRows)
private def box13172_6_gram3_run0 : Option (Grid 12) := box13172_6_gram3_run0Rows.map Grid.ofRows
private theorem box13172_6_gram3_run0_eq : (box13172_6_gram2_left.bind (run row13172Orientation.signs 32 0xb296a29642b532742174b25454839243427174218470324021305387b29642b593845374327421745483875384539243704340723240b29642b5938453743274548384539243847042703240538792a642a6b296a29693845374327454838753845392437043a27140716480847042702170324093b8b3a8538792a642a6a27653745483a87387538453704376a2a2714271407164808470217032105387a276a3b45374548387538453704376a2a271407121705387b385938453745483875384537043538753745483875370535043537454835374548353745483847387535374548384734031)) = box13172_6_gram3_run0 := by decide +kernel

private def box13172_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_6_gram3_run0.bind (run row13172Orientation.signs 32 0xb296a29642b532742174b25454839243427174218470324021305387b29642b593845374327421745483875384539243704340723240b29642b5938453743274548384539243847042703240538792a642a6b296a29693845374327454838753845392437043a27140716480847042702170324093b8b3a8538792a642a6a27653745483a87387538453704376a2a2714271407164808470217032105387a276a3b4537454838753))).map Grid.toRows)
private def box13172_6_gram3_run32 : Option (Grid 12) := box13172_6_gram3_run32Rows.map Grid.ofRows
private theorem box13172_6_gram3_run32_eq : (box13172_6_gram3_run0.bind (run row13172Orientation.signs 32 0xb296a29642b532742174b25454839243427174218470324021305387b29642b593845374327421745483875384539243704340723240b29642b5938453743274548384539243847042703240538792a642a6b296a29693845374327454838753845392437043a27140716480847042702170324093b8b3a8538792a642a6a27653745483a87387538453704376a2a2714271407164808470217032105387a276a3b4537454838753)) = box13172_6_gram3_run32 := by decide +kernel

private def box13172_6_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_6_gram3_run32.bind (run row13172Orientation.signs 32 0xb296a29642b532742174b25454839243427174218470324021305387b29642b593845374327421745483875384539243704340723240b29642b5938453743274548384539243847042703240538792a642a6b296a29693845374327454838753845392437043a271))).map Grid.toRows)
private def box13172_6_gram3_run64 : Option (Grid 12) := box13172_6_gram3_run64Rows.map Grid.ofRows
private theorem box13172_6_gram3_run64_eq : (box13172_6_gram3_run32.bind (run row13172Orientation.signs 32 0xb296a29642b532742174b25454839243427174218470324021305387b29642b593845374327421745483875384539243704340723240b29642b5938453743274548384539243847042703240538792a642a6b296a29693845374327454838753845392437043a271)) = box13172_6_gram3_run64 := by decide +kernel

private def box13172_6_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_6_gram3_run64.bind (run row13172Orientation.signs 20 0xb296a29642b532742174b25454839243427174218470324021305387b29642b59384537432742174))).map Grid.toRows)
private def box13172_6_gram3_run96 : Option (Grid 12) := box13172_6_gram3_run96Rows.map Grid.ofRows
private theorem box13172_6_gram3_run96_eq : (box13172_6_gram3_run64.bind (run row13172Orientation.signs 20 0xb296a29642b532742174b25454839243427174218470324021305387b29642b59384537432742174)) = box13172_6_gram3_run96 := by decide +kernel

private theorem box13172_6_gram3_run : box13172_6_gram2_left.bind (run row13172Orientation.signs 116 0xb296a29642b532742174b25454839243427174218470324021305387b29642b593845374327421745483875384539243704340723240b29642b5938453743274548384539243847042703240538792a642a6b296a29693845374327454838753845392437043a27140716480847042702170324093b8b3a8538792a642a6a27653745483a87387538453704376a2a2714271407164808470217032105387a276a3b45374548387538453704376a2a271407121705387b385938453745483875384537043538753745483875370535043537454835374548353745483847387535374548384734031) = box13172_6_gram3_run96 :=
  run_from_eq row13172Orientation.signs 32 84 0xb296a29642b532742174b25454839243427174218470324021305387b29642b593845374327421745483875384539243704340723240b29642b5938453743274548384539243847042703240538792a642a6b296a29693845374327454838753845392437043a27140716480847042702170324093b8b3a8538792a642a6a27653745483a87387538453704376a2a2714271407164808470217032105387a276a3b45374548387538453704376a2a271407121705387b385938453745483875384537043538753745483875370535043537454835374548353745483847387535374548384734031 box13172_6_gram3_run0_eq (run_from_eq row13172Orientation.signs 32 52 0xb296a29642b532742174b25454839243427174218470324021305387b29642b593845374327421745483875384539243704340723240b29642b5938453743274548384539243847042703240538792a642a6b296a29693845374327454838753845392437043a27140716480847042702170324093b8b3a8538792a642a6a27653745483a87387538453704376a2a2714271407164808470217032105387a276a3b4537454838753 box13172_6_gram3_run32_eq (run_from_eq row13172Orientation.signs 32 20 0xb296a29642b532742174b25454839243427174218470324021305387b29642b593845374327421745483875384539243704340723240b29642b5938453743274548384539243847042703240538792a642a6b296a29693845374327454838753845392437043a271 box13172_6_gram3_run64_eq (box13172_6_gram3_run96_eq)))

private def box13172_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_6_gram3_run96 0 0 3 10 (-155423106587774) false).map Grid.toRows)
private def box13172_6_gram3_left : Option (Grid 12) := box13172_6_gram3_leftRows.map Grid.ofRows
private theorem box13172_6_gram3_left_eq : splitChild? row13172Orientation.signs box13172_6_gram3_run96 0 0 3 10 (-155423106587774) false = box13172_6_gram3_left := by decide +kernel

private def box13172_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_6_gram3_run96 0 0 3 10 (-155423106587774) true).map Grid.toRows)
private def box13172_6_gram3_right : Option (Grid 12) := box13172_6_gram3_rightRows.map Grid.ofRows
private theorem box13172_6_gram3_right_eq : splitChild? row13172Orientation.signs box13172_6_gram3_run96 0 0 3 10 (-155423106587774) true = box13172_6_gram3_right := by decide +kernel

private def box13172_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_6_gram3_left.bind (run row13172Orientation.signs 9 0xba43b372a3724372b7527241432121303210))).map Grid.toRows)
private def box13172_6_gram4_run0 : Option (Grid 12) := box13172_6_gram4_run0Rows.map Grid.ofRows
private theorem box13172_6_gram4_run0_eq : (box13172_6_gram3_left.bind (run row13172Orientation.signs 9 0xba43b372a3724372b7527241432121303210)) = box13172_6_gram4_run0 := by decide +kernel

private theorem box13172_6_gram4_run : box13172_6_gram3_left.bind (run row13172Orientation.signs 9 0xba43b372a3724372b7527241432121303210) = box13172_6_gram4_run0 :=
  box13172_6_gram4_run0_eq

def box13172_6_gram4 : Tree 12 := .close 9 0xba43b372a3724372b7527241432121303210
private theorem box13172_6_gram4_checked : box13172_6_gram4.checkToFrom row13172Orientation.signs (fun _ => false) box13172_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box13172_6_gram4_run (by decide +kernel)

private def box13172_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_6_gram3_right.bind (run row13172Orientation.signs 4 0x1073714270422130))).map Grid.toRows)
private def box13172_6_gram5_run0 : Option (Grid 12) := box13172_6_gram5_run0Rows.map Grid.ofRows
private theorem box13172_6_gram5_run0_eq : (box13172_6_gram3_right.bind (run row13172Orientation.signs 4 0x1073714270422130)) = box13172_6_gram5_run0 := by decide +kernel

private theorem box13172_6_gram5_run : box13172_6_gram3_right.bind (run row13172Orientation.signs 4 0x1073714270422130) = box13172_6_gram5_run0 :=
  box13172_6_gram5_run0_eq

def box13172_6_gram5 : Tree 12 := .close 4 0x1073714270422130
private theorem box13172_6_gram5_checked : box13172_6_gram5.checkToFrom row13172Orientation.signs (fun _ => false) box13172_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box13172_6_gram5_run (by decide +kernel)

def box13172_6_gram3 : Tree 12 := .split 116 0xb296a29642b532742174b25454839243427174218470324021305387b29642b593845374327421745483875384539243704340723240b29642b5938453743274548384539243847042703240538792a642a6b296a29693845374327454838753845392437043a27140716480847042702170324093b8b3a8538792a642a6a27653745483a87387538453704376a2a2714271407164808470217032105387a276a3b45374548387538453704376a2a271407121705387b385938453745483875384537043538753745483875370535043537454835374548353745483847387535374548384734031 3 10 (-155423106587774) box13172_6_gram4 box13172_6_gram5
private theorem box13172_6_gram3_checked : box13172_6_gram3.checkToFrom row13172Orientation.signs (fun _ => false) box13172_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box13172_6_gram3_run box13172_6_gram3_left_eq box13172_6_gram3_right_eq box13172_6_gram4_checked box13172_6_gram5_checked

private def box13172_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_6_gram2_right.bind (run row13172Orientation.signs 6 0x427121303270b14070434031))).map Grid.toRows)
private def box13172_6_gram6_run0 : Option (Grid 12) := box13172_6_gram6_run0Rows.map Grid.ofRows
private theorem box13172_6_gram6_run0_eq : (box13172_6_gram2_right.bind (run row13172Orientation.signs 6 0x427121303270b14070434031)) = box13172_6_gram6_run0 := by decide +kernel

private theorem box13172_6_gram6_run : box13172_6_gram2_right.bind (run row13172Orientation.signs 6 0x427121303270b14070434031) = box13172_6_gram6_run0 :=
  box13172_6_gram6_run0_eq

private def box13172_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_6_gram6_run0 0 0 3 10 (-152617947670995) false).map Grid.toRows)
private def box13172_6_gram6_left : Option (Grid 12) := box13172_6_gram6_leftRows.map Grid.ofRows
private theorem box13172_6_gram6_left_eq : splitChild? row13172Orientation.signs box13172_6_gram6_run0 0 0 3 10 (-152617947670995) false = box13172_6_gram6_left := by decide +kernel

private def box13172_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_6_gram6_run0 0 0 3 10 (-152617947670995) true).map Grid.toRows)
private def box13172_6_gram6_right : Option (Grid 12) := box13172_6_gram6_rightRows.map Grid.ofRows
private theorem box13172_6_gram6_right_eq : splitChild? row13172Orientation.signs box13172_6_gram6_run0 0 0 3 10 (-152617947670995) true = box13172_6_gram6_right := by decide +kernel

private def box13172_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_6_gram6_left.bind (run row13172Orientation.signs 1 0xa043))).map Grid.toRows)
private def box13172_6_gram7_run0 : Option (Grid 12) := box13172_6_gram7_run0Rows.map Grid.ofRows
private theorem box13172_6_gram7_run0_eq : (box13172_6_gram6_left.bind (run row13172Orientation.signs 1 0xa043)) = box13172_6_gram7_run0 := by decide +kernel

private theorem box13172_6_gram7_run : box13172_6_gram6_left.bind (run row13172Orientation.signs 1 0xa043) = box13172_6_gram7_run0 :=
  box13172_6_gram7_run0_eq

def box13172_6_gram7 : Tree 12 := .close 1 0xa043
private theorem box13172_6_gram7_checked : box13172_6_gram7.checkToFrom row13172Orientation.signs (fun _ => false) box13172_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box13172_6_gram7_run (by decide +kernel)

private def box13172_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_6_gram6_right.bind (run row13172Orientation.signs 9 0xb3a7a873b741874093b8b3a7b1a7b741b341))).map Grid.toRows)
private def box13172_6_gram8_run0 : Option (Grid 12) := box13172_6_gram8_run0Rows.map Grid.ofRows
private theorem box13172_6_gram8_run0_eq : (box13172_6_gram6_right.bind (run row13172Orientation.signs 9 0xb3a7a873b741874093b8b3a7b1a7b741b341)) = box13172_6_gram8_run0 := by decide +kernel

private theorem box13172_6_gram8_run : box13172_6_gram6_right.bind (run row13172Orientation.signs 9 0xb3a7a873b741874093b8b3a7b1a7b741b341) = box13172_6_gram8_run0 :=
  box13172_6_gram8_run0_eq

private def box13172_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_6_gram8_run0 0 0 3 4 (88750643694117) false).map Grid.toRows)
private def box13172_6_gram8_left : Option (Grid 12) := box13172_6_gram8_leftRows.map Grid.ofRows
private theorem box13172_6_gram8_left_eq : splitChild? row13172Orientation.signs box13172_6_gram8_run0 0 0 3 4 (88750643694117) false = box13172_6_gram8_left := by decide +kernel

private def box13172_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_6_gram8_run0 0 0 3 4 (88750643694117) true).map Grid.toRows)
private def box13172_6_gram8_right : Option (Grid 12) := box13172_6_gram8_rightRows.map Grid.ofRows
private theorem box13172_6_gram8_right_eq : splitChild? row13172Orientation.signs box13172_6_gram8_run0 0 0 3 4 (88750643694117) true = box13172_6_gram8_right := by decide +kernel

private def box13172_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_6_gram8_left.bind (run row13172Orientation.signs 30 0x32a6a273324063b993b863b8b3a742a6a2969243a271b741b341923164808470427021703240b140a9b893b860a8a0b4a8b39143b0437043b3414031))).map Grid.toRows)
private def box13172_6_gram9_run0 : Option (Grid 12) := box13172_6_gram9_run0Rows.map Grid.ofRows
private theorem box13172_6_gram9_run0_eq : (box13172_6_gram8_left.bind (run row13172Orientation.signs 30 0x32a6a273324063b993b863b8b3a742a6a2969243a271b741b341923164808470427021703240b140a9b893b860a8a0b4a8b39143b0437043b3414031)) = box13172_6_gram9_run0 := by decide +kernel

private theorem box13172_6_gram9_run : box13172_6_gram8_left.bind (run row13172Orientation.signs 30 0x32a6a273324063b993b863b8b3a742a6a2969243a271b741b341923164808470427021703240b140a9b893b860a8a0b4a8b39143b0437043b3414031) = box13172_6_gram9_run0 :=
  box13172_6_gram9_run0_eq

def box13172_6_gram9 : Tree 12 := .close 30 0x32a6a273324063b993b863b8b3a742a6a2969243a271b741b341923164808470427021703240b140a9b893b860a8a0b4a8b39143b0437043b3414031
private theorem box13172_6_gram9_checked : box13172_6_gram9.checkToFrom row13172Orientation.signs (fun _ => false) box13172_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box13172_6_gram9_run (by decide +kernel)

private def box13172_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_6_gram8_right.bind (run row13172Orientation.signs 1 0xa043))).map Grid.toRows)
private def box13172_6_gram10_run0 : Option (Grid 12) := box13172_6_gram10_run0Rows.map Grid.ofRows
private theorem box13172_6_gram10_run0_eq : (box13172_6_gram8_right.bind (run row13172Orientation.signs 1 0xa043)) = box13172_6_gram10_run0 := by decide +kernel

private theorem box13172_6_gram10_run : box13172_6_gram8_right.bind (run row13172Orientation.signs 1 0xa043) = box13172_6_gram10_run0 :=
  box13172_6_gram10_run0_eq

def box13172_6_gram10 : Tree 12 := .close 1 0xa043
private theorem box13172_6_gram10_checked : box13172_6_gram10.checkToFrom row13172Orientation.signs (fun _ => false) box13172_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box13172_6_gram10_run (by decide +kernel)

def box13172_6_gram8 : Tree 12 := .split 9 0xb3a7a873b741874093b8b3a7b1a7b741b341 3 4 (88750643694117) box13172_6_gram9 box13172_6_gram10
private theorem box13172_6_gram8_checked : box13172_6_gram8.checkToFrom row13172Orientation.signs (fun _ => false) box13172_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box13172_6_gram8_run box13172_6_gram8_left_eq box13172_6_gram8_right_eq box13172_6_gram9_checked box13172_6_gram10_checked

def box13172_6_gram6 : Tree 12 := .split 6 0x427121303270b14070434031 3 10 (-152617947670995) box13172_6_gram7 box13172_6_gram8
private theorem box13172_6_gram6_checked : box13172_6_gram6.checkToFrom row13172Orientation.signs (fun _ => false) box13172_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box13172_6_gram6_run box13172_6_gram6_left_eq box13172_6_gram6_right_eq box13172_6_gram7_checked box13172_6_gram8_checked

def box13172_6_gram2 : Tree 12 := .split 2 0x875353a7 3 4 (65855131824737) box13172_6_gram3 box13172_6_gram6
private theorem box13172_6_gram2_checked : box13172_6_gram2.checkToFrom row13172Orientation.signs (fun _ => false) box13172_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box13172_6_gram2_run box13172_6_gram2_left_eq box13172_6_gram2_right_eq box13172_6_gram3_checked box13172_6_gram6_checked

private theorem box13172_6_gram11_run : box13172_6_gram1_right.bind (run row13172Orientation.signs 0 0x0) = box13172_6_gram1_right :=
  run_from_zero row13172Orientation.signs 0 box13172_6_gram1_right

private def box13172_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_6_gram1_right 0 0 3 4 (65855131824737) false).map Grid.toRows)
private def box13172_6_gram11_left : Option (Grid 12) := box13172_6_gram11_leftRows.map Grid.ofRows
private theorem box13172_6_gram11_left_eq : splitChild? row13172Orientation.signs box13172_6_gram1_right 0 0 3 4 (65855131824737) false = box13172_6_gram11_left := by decide +kernel

private def box13172_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_6_gram1_right 0 0 3 4 (65855131824737) true).map Grid.toRows)
private def box13172_6_gram11_right : Option (Grid 12) := box13172_6_gram11_rightRows.map Grid.ofRows
private theorem box13172_6_gram11_right_eq : splitChild? row13172Orientation.signs box13172_6_gram1_right 0 0 3 4 (65855131824737) true = box13172_6_gram11_right := by decide +kernel

private def box13172_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_6_gram11_left.bind (run row13172Orientation.signs 1 0x4031))).map Grid.toRows)
private def box13172_6_gram12_run0 : Option (Grid 12) := box13172_6_gram12_run0Rows.map Grid.ofRows
private theorem box13172_6_gram12_run0_eq : (box13172_6_gram11_left.bind (run row13172Orientation.signs 1 0x4031)) = box13172_6_gram12_run0 := by decide +kernel

private theorem box13172_6_gram12_run : box13172_6_gram11_left.bind (run row13172Orientation.signs 1 0x4031) = box13172_6_gram12_run0 :=
  box13172_6_gram12_run0_eq

private def box13172_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_6_gram12_run0 0 0 3 10 (-73109067138390) false).map Grid.toRows)
private def box13172_6_gram12_left : Option (Grid 12) := box13172_6_gram12_leftRows.map Grid.ofRows
private theorem box13172_6_gram12_left_eq : splitChild? row13172Orientation.signs box13172_6_gram12_run0 0 0 3 10 (-73109067138390) false = box13172_6_gram12_left := by decide +kernel

private def box13172_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_6_gram12_run0 0 0 3 10 (-73109067138390) true).map Grid.toRows)
private def box13172_6_gram12_right : Option (Grid 12) := box13172_6_gram12_rightRows.map Grid.ofRows
private theorem box13172_6_gram12_right_eq : splitChild? row13172Orientation.signs box13172_6_gram12_run0 0 0 3 10 (-73109067138390) true = box13172_6_gram12_right := by decide +kernel

private def box13172_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_6_gram12_left.bind (run row13172Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box13172_6_gram13_run0 : Option (Grid 12) := box13172_6_gram13_run0Rows.map Grid.ofRows
private theorem box13172_6_gram13_run0_eq : (box13172_6_gram12_left.bind (run row13172Orientation.signs 1 0xb3a7)) = box13172_6_gram13_run0 := by decide +kernel

private theorem box13172_6_gram13_run : box13172_6_gram12_left.bind (run row13172Orientation.signs 1 0xb3a7) = box13172_6_gram13_run0 :=
  box13172_6_gram13_run0_eq

private def box13172_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_6_gram13_run0 0 0 3 4 (42959619955357) false).map Grid.toRows)
private def box13172_6_gram13_left : Option (Grid 12) := box13172_6_gram13_leftRows.map Grid.ofRows
private theorem box13172_6_gram13_left_eq : splitChild? row13172Orientation.signs box13172_6_gram13_run0 0 0 3 4 (42959619955357) false = box13172_6_gram13_left := by decide +kernel

private def box13172_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_6_gram13_run0 0 0 3 4 (42959619955357) true).map Grid.toRows)
private def box13172_6_gram13_right : Option (Grid 12) := box13172_6_gram13_rightRows.map Grid.ofRows
private theorem box13172_6_gram13_right_eq : splitChild? row13172Orientation.signs box13172_6_gram13_run0 0 0 3 4 (42959619955357) true = box13172_6_gram13_right := by decide +kernel

private def box13172_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_6_gram13_left.bind (run row13172Orientation.signs 9 0xa043a0714071a3b4b3a4a0737043b3414031))).map Grid.toRows)
private def box13172_6_gram14_run0 : Option (Grid 12) := box13172_6_gram14_run0Rows.map Grid.ofRows
private theorem box13172_6_gram14_run0_eq : (box13172_6_gram13_left.bind (run row13172Orientation.signs 9 0xa043a0714071a3b4b3a4a0737043b3414031)) = box13172_6_gram14_run0 := by decide +kernel

private theorem box13172_6_gram14_run : box13172_6_gram13_left.bind (run row13172Orientation.signs 9 0xa043a0714071a3b4b3a4a0737043b3414031) = box13172_6_gram14_run0 :=
  box13172_6_gram14_run0_eq

def box13172_6_gram14 : Tree 12 := .close 9 0xa043a0714071a3b4b3a4a0737043b3414031
private theorem box13172_6_gram14_checked : box13172_6_gram14.checkToFrom row13172Orientation.signs (fun _ => false) box13172_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box13172_6_gram14_run (by decide +kernel)

private def box13172_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_6_gram13_right.bind (run row13172Orientation.signs 9 0xa430a310431040a3a031a0737043a0414031))).map Grid.toRows)
private def box13172_6_gram15_run0 : Option (Grid 12) := box13172_6_gram15_run0Rows.map Grid.ofRows
private theorem box13172_6_gram15_run0_eq : (box13172_6_gram13_right.bind (run row13172Orientation.signs 9 0xa430a310431040a3a031a0737043a0414031)) = box13172_6_gram15_run0 := by decide +kernel

private theorem box13172_6_gram15_run : box13172_6_gram13_right.bind (run row13172Orientation.signs 9 0xa430a310431040a3a031a0737043a0414031) = box13172_6_gram15_run0 :=
  box13172_6_gram15_run0_eq

def box13172_6_gram15 : Tree 12 := .close 9 0xa430a310431040a3a031a0737043a0414031
private theorem box13172_6_gram15_checked : box13172_6_gram15.checkToFrom row13172Orientation.signs (fun _ => false) box13172_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box13172_6_gram15_run (by decide +kernel)

def box13172_6_gram13 : Tree 12 := .split 1 0xb3a7 3 4 (42959619955357) box13172_6_gram14 box13172_6_gram15
private theorem box13172_6_gram13_checked : box13172_6_gram13.checkToFrom row13172Orientation.signs (fun _ => false) box13172_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box13172_6_gram13_run box13172_6_gram13_left_eq box13172_6_gram13_right_eq box13172_6_gram14_checked box13172_6_gram15_checked

private def box13172_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_6_gram12_right.bind (run row13172Orientation.signs 5 0x7043703232a770a3a031))).map Grid.toRows)
private def box13172_6_gram16_run0 : Option (Grid 12) := box13172_6_gram16_run0Rows.map Grid.ofRows
private theorem box13172_6_gram16_run0_eq : (box13172_6_gram12_right.bind (run row13172Orientation.signs 5 0x7043703232a770a3a031)) = box13172_6_gram16_run0 := by decide +kernel

private theorem box13172_6_gram16_run : box13172_6_gram12_right.bind (run row13172Orientation.signs 5 0x7043703232a770a3a031) = box13172_6_gram16_run0 :=
  box13172_6_gram16_run0_eq

def box13172_6_gram16 : Tree 12 := .close 5 0x7043703232a770a3a031
private theorem box13172_6_gram16_checked : box13172_6_gram16.checkToFrom row13172Orientation.signs (fun _ => false) box13172_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box13172_6_gram16_run (by decide +kernel)

def box13172_6_gram12 : Tree 12 := .split 1 0x4031 3 10 (-73109067138390) box13172_6_gram13 box13172_6_gram16
private theorem box13172_6_gram12_checked : box13172_6_gram12.checkToFrom row13172Orientation.signs (fun _ => false) box13172_6_gram11_left = true :=
  Tree.checkToFrom_split_eq box13172_6_gram12_run box13172_6_gram12_left_eq box13172_6_gram12_right_eq box13172_6_gram13_checked box13172_6_gram16_checked

private def box13172_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_6_gram11_right.bind (run row13172Orientation.signs 25 0x63b8b1a7b741b34193b8b1a7b741b341b1a793b6b34063b890b8b043b741b341a031b340b140a0b47043b041a04190414031))).map Grid.toRows)
private def box13172_6_gram17_run0 : Option (Grid 12) := box13172_6_gram17_run0Rows.map Grid.ofRows
private theorem box13172_6_gram17_run0_eq : (box13172_6_gram11_right.bind (run row13172Orientation.signs 25 0x63b8b1a7b741b34193b8b1a7b741b341b1a793b6b34063b890b8b043b741b341a031b340b140a0b47043b041a04190414031)) = box13172_6_gram17_run0 := by decide +kernel

private theorem box13172_6_gram17_run : box13172_6_gram11_right.bind (run row13172Orientation.signs 25 0x63b8b1a7b741b34193b8b1a7b741b341b1a793b6b34063b890b8b043b741b341a031b340b140a0b47043b041a04190414031) = box13172_6_gram17_run0 :=
  box13172_6_gram17_run0_eq

private def box13172_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_6_gram17_run0 0 0 3 10 (-73109067138390) false).map Grid.toRows)
private def box13172_6_gram17_left : Option (Grid 12) := box13172_6_gram17_leftRows.map Grid.ofRows
private theorem box13172_6_gram17_left_eq : splitChild? row13172Orientation.signs box13172_6_gram17_run0 0 0 3 10 (-73109067138390) false = box13172_6_gram17_left := by decide +kernel

private def box13172_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_6_gram17_run0 0 0 3 10 (-73109067138390) true).map Grid.toRows)
private def box13172_6_gram17_right : Option (Grid 12) := box13172_6_gram17_rightRows.map Grid.ofRows
private theorem box13172_6_gram17_right_eq : splitChild? row13172Orientation.signs box13172_6_gram17_run0 0 0 3 10 (-73109067138390) true = box13172_6_gram17_right := by decide +kernel

private def box13172_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_6_gram17_left.bind (run row13172Orientation.signs 5 0x42712130b3a732a0a031))).map Grid.toRows)
private def box13172_6_gram18_run0 : Option (Grid 12) := box13172_6_gram18_run0Rows.map Grid.ofRows
private theorem box13172_6_gram18_run0_eq : (box13172_6_gram17_left.bind (run row13172Orientation.signs 5 0x42712130b3a732a0a031)) = box13172_6_gram18_run0 := by decide +kernel

private theorem box13172_6_gram18_run : box13172_6_gram17_left.bind (run row13172Orientation.signs 5 0x42712130b3a732a0a031) = box13172_6_gram18_run0 :=
  box13172_6_gram18_run0_eq

private def box13172_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_6_gram18_run0 0 0 3 4 (88750643694117) false).map Grid.toRows)
private def box13172_6_gram18_left : Option (Grid 12) := box13172_6_gram18_leftRows.map Grid.ofRows
private theorem box13172_6_gram18_left_eq : splitChild? row13172Orientation.signs box13172_6_gram18_run0 0 0 3 4 (88750643694117) false = box13172_6_gram18_left := by decide +kernel

private def box13172_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_6_gram18_run0 0 0 3 4 (88750643694117) true).map Grid.toRows)
private def box13172_6_gram18_right : Option (Grid 12) := box13172_6_gram18_rightRows.map Grid.ofRows
private theorem box13172_6_gram18_right_eq : splitChild? row13172Orientation.signs box13172_6_gram18_run0 0 0 3 4 (88750643694117) true = box13172_6_gram18_right := by decide +kernel

private def box13172_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_6_gram18_left.bind (run row13172Orientation.signs 32 0xa275a5b4729454b3978354725372b3529342a5327432a231a3219740724032409730213092a632a6a29642b55374a9b392439043906254805340324063b993b863b860a8b3a792a642a6b296a2965074a9b3a8b3a87384739243a271b741b34192316480548084704270217087403240b14093b860b8914370435043b3414031))).map Grid.toRows)
private def box13172_6_gram19_run0 : Option (Grid 12) := box13172_6_gram19_run0Rows.map Grid.ofRows
private theorem box13172_6_gram19_run0_eq : (box13172_6_gram18_left.bind (run row13172Orientation.signs 32 0xa275a5b4729454b3978354725372b3529342a5327432a231a3219740724032409730213092a632a6a29642b55374a9b392439043906254805340324063b993b863b860a8b3a792a642a6b296a2965074a9b3a8b3a87384739243a271b741b34192316480548084704270217087403240b14093b860b8914370435043b3414031)) = box13172_6_gram19_run0 := by decide +kernel

private def box13172_6_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_6_gram19_run0.bind (run row13172Orientation.signs 32 0xa275a5b4729454b3978354725372b3529342a5327432a231a3219740724032409730213092a632a6a29642b55374a9b392439043906254805340324063b993b8))).map Grid.toRows)
private def box13172_6_gram19_run32 : Option (Grid 12) := box13172_6_gram19_run32Rows.map Grid.ofRows
private theorem box13172_6_gram19_run32_eq : (box13172_6_gram19_run0.bind (run row13172Orientation.signs 32 0xa275a5b4729454b3978354725372b3529342a5327432a231a3219740724032409730213092a632a6a29642b55374a9b392439043906254805340324063b993b8)) = box13172_6_gram19_run32 := by decide +kernel

private theorem box13172_6_gram19_run : box13172_6_gram18_left.bind (run row13172Orientation.signs 64 0xa275a5b4729454b3978354725372b3529342a5327432a231a3219740724032409730213092a632a6a29642b55374a9b392439043906254805340324063b993b863b860a8b3a792a642a6b296a2965074a9b3a8b3a87384739243a271b741b34192316480548084704270217087403240b14093b860b8914370435043b3414031) = box13172_6_gram19_run32 :=
  run_from_eq row13172Orientation.signs 32 32 0xa275a5b4729454b3978354725372b3529342a5327432a231a3219740724032409730213092a632a6a29642b55374a9b392439043906254805340324063b993b863b860a8b3a792a642a6b296a2965074a9b3a8b3a87384739243a271b741b34192316480548084704270217087403240b14093b860b8914370435043b3414031 box13172_6_gram19_run0_eq (box13172_6_gram19_run32_eq)

def box13172_6_gram19 : Tree 12 := .close 64 0xa275a5b4729454b3978354725372b3529342a5327432a231a3219740724032409730213092a632a6a29642b55374a9b392439043906254805340324063b993b863b860a8b3a792a642a6b296a2965074a9b3a8b3a87384739243a271b741b34192316480548084704270217087403240b14093b860b8914370435043b3414031
private theorem box13172_6_gram19_checked : box13172_6_gram19.checkToFrom row13172Orientation.signs (fun _ => false) box13172_6_gram18_left = true :=
  Tree.checkToFrom_close_eq box13172_6_gram19_run (by decide +kernel)

private def box13172_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_6_gram18_right.bind (run row13172Orientation.signs 32 0x8094847380439062403192a08490a940431090a6a296a096a0b4a9b3847387439243b04390438043b341403184904270b3409340431093b890a6b0969286a0b4a9b38473b04390437043b341403184708740b140431093b860b8b043b3414031))).map Grid.toRows)
private def box13172_6_gram20_run0 : Option (Grid 12) := box13172_6_gram20_run0Rows.map Grid.ofRows
private theorem box13172_6_gram20_run0_eq : (box13172_6_gram18_right.bind (run row13172Orientation.signs 32 0x8094847380439062403192a08490a940431090a6a296a096a0b4a9b3847387439243b04390438043b341403184904270b3409340431093b890a6b0969286a0b4a9b38473b04390437043b341403184708740b140431093b860b8b043b3414031)) = box13172_6_gram20_run0 := by decide +kernel

private def box13172_6_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_6_gram20_run0.bind (run row13172Orientation.signs 16 0x8094847380439062403192a08490a940431090a6a296a096a0b4a9b384738743))).map Grid.toRows)
private def box13172_6_gram20_run32 : Option (Grid 12) := box13172_6_gram20_run32Rows.map Grid.ofRows
private theorem box13172_6_gram20_run32_eq : (box13172_6_gram20_run0.bind (run row13172Orientation.signs 16 0x8094847380439062403192a08490a940431090a6a296a096a0b4a9b384738743)) = box13172_6_gram20_run32 := by decide +kernel

private theorem box13172_6_gram20_run : box13172_6_gram18_right.bind (run row13172Orientation.signs 48 0x8094847380439062403192a08490a940431090a6a296a096a0b4a9b3847387439243b04390438043b341403184904270b3409340431093b890a6b0969286a0b4a9b38473b04390437043b341403184708740b140431093b860b8b043b3414031) = box13172_6_gram20_run32 :=
  run_from_eq row13172Orientation.signs 32 16 0x8094847380439062403192a08490a940431090a6a296a096a0b4a9b3847387439243b04390438043b341403184904270b3409340431093b890a6b0969286a0b4a9b38473b04390437043b341403184708740b140431093b860b8b043b3414031 box13172_6_gram20_run0_eq (box13172_6_gram20_run32_eq)

def box13172_6_gram20 : Tree 12 := .close 48 0x8094847380439062403192a08490a940431090a6a296a096a0b4a9b3847387439243b04390438043b341403184904270b3409340431093b890a6b0969286a0b4a9b38473b04390437043b341403184708740b140431093b860b8b043b3414031
private theorem box13172_6_gram20_checked : box13172_6_gram20.checkToFrom row13172Orientation.signs (fun _ => false) box13172_6_gram18_right = true :=
  Tree.checkToFrom_close_eq box13172_6_gram20_run (by decide +kernel)

def box13172_6_gram18 : Tree 12 := .split 5 0x42712130b3a732a0a031 3 4 (88750643694117) box13172_6_gram19 box13172_6_gram20
private theorem box13172_6_gram18_checked : box13172_6_gram18.checkToFrom row13172Orientation.signs (fun _ => false) box13172_6_gram17_left = true :=
  Tree.checkToFrom_split_eq box13172_6_gram18_run box13172_6_gram18_left_eq box13172_6_gram18_right_eq box13172_6_gram19_checked box13172_6_gram20_checked

private def box13172_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_6_gram17_right.bind (run row13172Orientation.signs 15 0x934043ba93b8b3a790a6b3a4a394a9b360a3a0739043b741b341a03163a0))).map Grid.toRows)
private def box13172_6_gram21_run0 : Option (Grid 12) := box13172_6_gram21_run0Rows.map Grid.ofRows
private theorem box13172_6_gram21_run0_eq : (box13172_6_gram17_right.bind (run row13172Orientation.signs 15 0x934043ba93b8b3a790a6b3a4a394a9b360a3a0739043b741b341a03163a0)) = box13172_6_gram21_run0 := by decide +kernel

private theorem box13172_6_gram21_run : box13172_6_gram17_right.bind (run row13172Orientation.signs 15 0x934043ba93b8b3a790a6b3a4a394a9b360a3a0739043b741b341a03163a0) = box13172_6_gram21_run0 :=
  box13172_6_gram21_run0_eq

def box13172_6_gram21 : Tree 12 := .close 15 0x934043ba93b8b3a790a6b3a4a394a9b360a3a0739043b741b341a03163a0
private theorem box13172_6_gram21_checked : box13172_6_gram21.checkToFrom row13172Orientation.signs (fun _ => false) box13172_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box13172_6_gram21_run (by decide +kernel)

def box13172_6_gram17 : Tree 12 := .split 25 0x63b8b1a7b741b34193b8b1a7b741b341b1a793b6b34063b890b8b043b741b341a031b340b140a0b47043b041a04190414031 3 10 (-73109067138390) box13172_6_gram18 box13172_6_gram21
private theorem box13172_6_gram17_checked : box13172_6_gram17.checkToFrom row13172Orientation.signs (fun _ => false) box13172_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box13172_6_gram17_run box13172_6_gram17_left_eq box13172_6_gram17_right_eq box13172_6_gram18_checked box13172_6_gram21_checked

def box13172_6_gram11 : Tree 12 := .split 0 0x0 3 4 (65855131824737) box13172_6_gram12 box13172_6_gram17
private theorem box13172_6_gram11_checked : box13172_6_gram11.checkToFrom row13172Orientation.signs (fun _ => false) box13172_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box13172_6_gram11_run box13172_6_gram11_left_eq box13172_6_gram11_right_eq box13172_6_gram12_checked box13172_6_gram17_checked

def box13172_6_gram1 : Tree 12 := .split 5 0xa57454baa57454baa574 3 10 (-117530689587941) box13172_6_gram2 box13172_6_gram11
private theorem box13172_6_gram1_checked : box13172_6_gram1.checkToFrom row13172Orientation.signs (fun _ => false) box13172_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box13172_6_gram1_run box13172_6_gram1_left_eq box13172_6_gram1_right_eq box13172_6_gram2_checked box13172_6_gram11_checked

private def box13172_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_6_gram0_right.bind (run row13172Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13172_6_gram22_run0 : Option (Grid 12) := box13172_6_gram22_run0Rows.map Grid.ofRows
private theorem box13172_6_gram22_run0_eq : (box13172_6_gram0_right.bind (run row13172Orientation.signs 1 0x3041)) = box13172_6_gram22_run0 := by decide +kernel

private theorem box13172_6_gram22_run : box13172_6_gram0_right.bind (run row13172Orientation.signs 1 0x3041) = box13172_6_gram22_run0 :=
  box13172_6_gram22_run0_eq

def box13172_6_gram22 : Tree 12 := .close 1 0x3041
private theorem box13172_6_gram22_checked : box13172_6_gram22.checkToFrom row13172Orientation.signs (fun _ => false) box13172_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box13172_6_gram22_run (by decide +kernel)

def box13172_6_gram0 : Tree 12 := .split 12 0x60b8b08686b942a7a9b642a6a276b085b7a2a3726372a072 3 4 (111646155563497) box13172_6_gram1 box13172_6_gram22
private theorem box13172_6_gram0_checked : box13172_6_gram0.checkToFrom row13172Orientation.signs (fun _ => false) box13172_6_start = true :=
  Tree.checkToFrom_split_eq box13172_6_gram0_run box13172_6_gram0_left_eq box13172_6_gram0_right_eq box13172_6_gram1_checked box13172_6_gram22_checked

def box13172_6 : CoherenceTree 12 := .box box13172_6_gram0

theorem box13172_6_checked : box13172_6.withAngles row13172Pattern row13172Orientation.signs row13172Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13172Pattern) (s := row13172Orientation.signs) (cuts := row13172Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box13172_6_gram0)
    box13172_6_start_eq box13172_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
