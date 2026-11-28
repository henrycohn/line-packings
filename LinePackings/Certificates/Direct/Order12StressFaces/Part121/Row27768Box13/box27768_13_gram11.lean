module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box13.Bounds

/-! # Gram checks for row 27768 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27768_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram10_left.bind (run row27768Orientation.signs 8 0x73a2a452a3527642a271425132505210))).map Grid.toRows)
private def box27768_13_gram11_run0 : Option (Grid 12) := box27768_13_gram11_run0Rows.map Grid.ofRows
private theorem box27768_13_gram11_run0_eq : (box27768_13_gram10_left.bind (run row27768Orientation.signs 8 0x73a2a452a3527642a271425132505210)) = box27768_13_gram11_run0 := by decide +kernel

private theorem box27768_13_gram11_run : box27768_13_gram10_left.bind (run row27768Orientation.signs 8 0x73a2a452a3527642a271425132505210) = box27768_13_gram11_run0 :=
  box27768_13_gram11_run0_eq

private def box27768_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram11_run0 0 0 0 5 (99621374350006) false).map Grid.toRows)
private def box27768_13_gram11_left : Option (Grid 12) := box27768_13_gram11_leftRows.map Grid.ofRows
private theorem box27768_13_gram11_left_eq : splitChild? row27768Orientation.signs box27768_13_gram11_run0 0 0 0 5 (99621374350006) false = box27768_13_gram11_left := by decide +kernel

private def box27768_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram11_run0 0 0 0 5 (99621374350006) true).map Grid.toRows)
private def box27768_13_gram11_right : Option (Grid 12) := box27768_13_gram11_rightRows.map Grid.ofRows
private theorem box27768_13_gram11_right_eq : splitChild? row27768Orientation.signs box27768_13_gram11_run0 0 0 0 5 (99621374350006) true = box27768_13_gram11_right := by decide +kernel

private def box27768_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram11_left.bind (run row27768Orientation.signs 32 0xb3a8b365b593ba926372b362a952a3527632a27173215321325021509540b3a8b26473547154a983925390536372a3526352a1529832753282a1a27142514051a32173215321502182a03250215095407354715480a392539053a152a0527532a03243514051a3217321532150214350325021505210))).map Grid.toRows)
private def box27768_13_gram12_run0 : Option (Grid 12) := box27768_13_gram12_run0Rows.map Grid.ofRows
private theorem box27768_13_gram12_run0_eq : (box27768_13_gram11_left.bind (run row27768Orientation.signs 32 0xb3a8b365b593ba926372b362a952a3527632a27173215321325021509540b3a8b26473547154a983925390536372a3526352a1529832753282a1a27142514051a32173215321502182a03250215095407354715480a392539053a152a0527532a03243514051a3217321532150214350325021505210)) = box27768_13_gram12_run0 := by decide +kernel

private def box27768_13_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram12_run0.bind (run row27768Orientation.signs 27 0xb3a8b365b593ba926372b362a952a3527632a27173215321325021509540b3a8b26473547154a983925390536372a3526352a1529832))).map Grid.toRows)
private def box27768_13_gram12_run32 : Option (Grid 12) := box27768_13_gram12_run32Rows.map Grid.ofRows
private theorem box27768_13_gram12_run32_eq : (box27768_13_gram12_run0.bind (run row27768Orientation.signs 27 0xb3a8b365b593ba926372b362a952a3527632a27173215321325021509540b3a8b26473547154a983925390536372a3526352a1529832)) = box27768_13_gram12_run32 := by decide +kernel

private theorem box27768_13_gram12_run : box27768_13_gram11_left.bind (run row27768Orientation.signs 59 0xb3a8b365b593ba926372b362a952a3527632a27173215321325021509540b3a8b26473547154a983925390536372a3526352a1529832753282a1a27142514051a32173215321502182a03250215095407354715480a392539053a152a0527532a03243514051a3217321532150214350325021505210) = box27768_13_gram12_run32 :=
  run_from_eq row27768Orientation.signs 32 27 0xb3a8b365b593ba926372b362a952a3527632a27173215321325021509540b3a8b26473547154a983925390536372a3526352a1529832753282a1a27142514051a32173215321502182a03250215095407354715480a392539053a152a0527532a03243514051a3217321532150214350325021505210 box27768_13_gram12_run0_eq (box27768_13_gram12_run32_eq)

def box27768_13_gram12 : Tree 12 := .close 59 0xb3a8b365b593ba926372b362a952a3527632a27173215321325021509540b3a8b26473547154a983925390536372a3526352a1529832753282a1a27142514051a32173215321502182a03250215095407354715480a392539053a152a0527532a03243514051a3217321532150214350325021505210
private theorem box27768_13_gram12_checked : box27768_13_gram12.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box27768_13_gram12_run (by decide +kernel)

private def box27768_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram11_right.bind (run row27768Orientation.signs 7 0x7354a0524350a054a03240515310))).map Grid.toRows)
private def box27768_13_gram13_run0 : Option (Grid 12) := box27768_13_gram13_run0Rows.map Grid.ofRows
private theorem box27768_13_gram13_run0_eq : (box27768_13_gram11_right.bind (run row27768Orientation.signs 7 0x7354a0524350a054a03240515310)) = box27768_13_gram13_run0 := by decide +kernel

private theorem box27768_13_gram13_run : box27768_13_gram11_right.bind (run row27768Orientation.signs 7 0x7354a0524350a054a03240515310) = box27768_13_gram13_run0 :=
  box27768_13_gram13_run0_eq

private def box27768_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram13_run0 0 0 1 2 (43664604216673) false).map Grid.toRows)
private def box27768_13_gram13_left : Option (Grid 12) := box27768_13_gram13_leftRows.map Grid.ofRows
private theorem box27768_13_gram13_left_eq : splitChild? row27768Orientation.signs box27768_13_gram13_run0 0 0 1 2 (43664604216673) false = box27768_13_gram13_left := by decide +kernel

private def box27768_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram13_run0 0 0 1 2 (43664604216673) true).map Grid.toRows)
private def box27768_13_gram13_right : Option (Grid 12) := box27768_13_gram13_rightRows.map Grid.ofRows
private theorem box27768_13_gram13_right_eq : splitChild? row27768Orientation.signs box27768_13_gram13_run0 0 0 1 2 (43664604216673) true = box27768_13_gram13_right := by decide +kernel

private def box27768_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram13_left.bind (run row27768Orientation.signs 3 0x647242515210))).map Grid.toRows)
private def box27768_13_gram14_run0 : Option (Grid 12) := box27768_13_gram14_run0Rows.map Grid.ofRows
private theorem box27768_13_gram14_run0_eq : (box27768_13_gram13_left.bind (run row27768Orientation.signs 3 0x647242515210)) = box27768_13_gram14_run0 := by decide +kernel

private theorem box27768_13_gram14_run : box27768_13_gram13_left.bind (run row27768Orientation.signs 3 0x647242515210) = box27768_13_gram14_run0 :=
  box27768_13_gram14_run0_eq

def box27768_13_gram14 : Tree 12 := .close 3 0x647242515210
private theorem box27768_13_gram14_checked : box27768_13_gram14.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box27768_13_gram14_run (by decide +kernel)

private def box27768_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram13_right.bind (run row27768Orientation.signs 5 0x6372a3217321a0213210))).map Grid.toRows)
private def box27768_13_gram15_run0 : Option (Grid 12) := box27768_13_gram15_run0Rows.map Grid.ofRows
private theorem box27768_13_gram15_run0_eq : (box27768_13_gram13_right.bind (run row27768Orientation.signs 5 0x6372a3217321a0213210)) = box27768_13_gram15_run0 := by decide +kernel

private theorem box27768_13_gram15_run : box27768_13_gram13_right.bind (run row27768Orientation.signs 5 0x6372a3217321a0213210) = box27768_13_gram15_run0 :=
  box27768_13_gram15_run0_eq

private def box27768_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram15_run0 0 0 0 5 (109971624169413) false).map Grid.toRows)
private def box27768_13_gram15_left : Option (Grid 12) := box27768_13_gram15_leftRows.map Grid.ofRows
private theorem box27768_13_gram15_left_eq : splitChild? row27768Orientation.signs box27768_13_gram15_run0 0 0 0 5 (109971624169413) false = box27768_13_gram15_left := by decide +kernel

private def box27768_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram15_run0 0 0 0 5 (109971624169413) true).map Grid.toRows)
private def box27768_13_gram15_right : Option (Grid 12) := box27768_13_gram15_rightRows.map Grid.ofRows
private theorem box27768_13_gram15_right_eq : splitChild? row27768Orientation.signs box27768_13_gram15_run0 0 0 0 5 (109971624169413) true = box27768_13_gram15_right := by decide +kernel

private def box27768_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram15_left.bind (run row27768Orientation.signs 32 0xb3a8915471548193a352983282a1a271752195409154925390536372732182a09540b264715480a390536352a0527532703242514051a321732153213250915095405210))).map Grid.toRows)
private def box27768_13_gram16_run0 : Option (Grid 12) := box27768_13_gram16_run0Rows.map Grid.ofRows
private theorem box27768_13_gram16_run0_eq : (box27768_13_gram15_left.bind (run row27768Orientation.signs 32 0xb3a8915471548193a352983282a1a271752195409154925390536372732182a09540b264715480a390536352a0527532703242514051a321732153213250915095405210)) = box27768_13_gram16_run0 := by decide +kernel

private def box27768_13_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram16_run0.bind (run row27768Orientation.signs 2 0xb3a89154))).map Grid.toRows)
private def box27768_13_gram16_run32 : Option (Grid 12) := box27768_13_gram16_run32Rows.map Grid.ofRows
private theorem box27768_13_gram16_run32_eq : (box27768_13_gram16_run0.bind (run row27768Orientation.signs 2 0xb3a89154)) = box27768_13_gram16_run32 := by decide +kernel

private theorem box27768_13_gram16_run : box27768_13_gram15_left.bind (run row27768Orientation.signs 34 0xb3a8915471548193a352983282a1a271752195409154925390536372732182a09540b264715480a390536352a0527532703242514051a321732153213250915095405210) = box27768_13_gram16_run32 :=
  run_from_eq row27768Orientation.signs 32 2 0xb3a8915471548193a352983282a1a271752195409154925390536372732182a09540b264715480a390536352a0527532703242514051a321732153213250915095405210 box27768_13_gram16_run0_eq (box27768_13_gram16_run32_eq)

private def box27768_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram16_run32 0 0 1 2 (51655760273845) false).map Grid.toRows)
private def box27768_13_gram16_left : Option (Grid 12) := box27768_13_gram16_leftRows.map Grid.ofRows
private theorem box27768_13_gram16_left_eq : splitChild? row27768Orientation.signs box27768_13_gram16_run32 0 0 1 2 (51655760273845) false = box27768_13_gram16_left := by decide +kernel

private def box27768_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram16_run32 0 0 1 2 (51655760273845) true).map Grid.toRows)
private def box27768_13_gram16_right : Option (Grid 12) := box27768_13_gram16_rightRows.map Grid.ofRows
private theorem box27768_13_gram16_right_eq : splitChild? row27768Orientation.signs box27768_13_gram16_run32 0 0 1 2 (51655760273845) true = box27768_13_gram16_right := by decide +kernel

private def box27768_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram16_left.bind (run row27768Orientation.signs 25 0x82b6b29682a5b2859654b593859386739653925364726372b36263529832763287a182a1a271425173215321821052103210))).map Grid.toRows)
private def box27768_13_gram17_run0 : Option (Grid 12) := box27768_13_gram17_run0Rows.map Grid.ofRows
private theorem box27768_13_gram17_run0_eq : (box27768_13_gram16_left.bind (run row27768Orientation.signs 25 0x82b6b29682a5b2859654b593859386739653925364726372b36263529832763287a182a1a271425173215321821052103210)) = box27768_13_gram17_run0 := by decide +kernel

private theorem box27768_13_gram17_run : box27768_13_gram16_left.bind (run row27768Orientation.signs 25 0x82b6b29682a5b2859654b593859386739653925364726372b36263529832763287a182a1a271425173215321821052103210) = box27768_13_gram17_run0 :=
  box27768_13_gram17_run0_eq

def box27768_13_gram17 : Tree 12 := .close 25 0x82b6b29682a5b2859654b593859386739653925364726372b36263529832763287a182a1a271425173215321821052103210
private theorem box27768_13_gram17_checked : box27768_13_gram17.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box27768_13_gram17_run (by decide +kernel)

private def box27768_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram16_right.bind (run row27768Orientation.signs 32 0xb4636372b3627632b2817321b490635063b9b3a8b0a8a095b365b0657154b593b193ba83a9839053ba9263726072b362a952a3527532b281a2718271732180217021435096409540b3a882b6b2647154b1938193a983867392539053647263726072b362a3526352a152604298327632753287a182a1a2714251a32173215321702152103210))).map Grid.toRows)
private def box27768_13_gram18_run0 : Option (Grid 12) := box27768_13_gram18_run0Rows.map Grid.ofRows
private theorem box27768_13_gram18_run0_eq : (box27768_13_gram16_right.bind (run row27768Orientation.signs 32 0xb4636372b3627632b2817321b490635063b9b3a8b0a8a095b365b0657154b593b193ba83a9839053ba9263726072b362a952a3527532b281a2718271732180217021435096409540b3a882b6b2647154b1938193a983867392539053647263726072b362a3526352a152604298327632753287a182a1a2714251a32173215321702152103210)) = box27768_13_gram18_run0 := by decide +kernel

private def box27768_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram18_run0.bind (run row27768Orientation.signs 32 0xb4636372b3627632b2817321b490635063b9b3a8b0a8a095b365b0657154b593b193ba83a9839053ba9263726072b362a952a3527532b281a271827173218021702143509640))).map Grid.toRows)
private def box27768_13_gram18_run32 : Option (Grid 12) := box27768_13_gram18_run32Rows.map Grid.ofRows
private theorem box27768_13_gram18_run32_eq : (box27768_13_gram18_run0.bind (run row27768Orientation.signs 32 0xb4636372b3627632b2817321b490635063b9b3a8b0a8a095b365b0657154b593b193ba83a9839053ba9263726072b362a952a3527532b281a271827173218021702143509640)) = box27768_13_gram18_run32 := by decide +kernel

private def box27768_13_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram18_run32.bind (run row27768Orientation.signs 3 0xb4636372b362))).map Grid.toRows)
private def box27768_13_gram18_run64 : Option (Grid 12) := box27768_13_gram18_run64Rows.map Grid.ofRows
private theorem box27768_13_gram18_run64_eq : (box27768_13_gram18_run32.bind (run row27768Orientation.signs 3 0xb4636372b362)) = box27768_13_gram18_run64 := by decide +kernel

private theorem box27768_13_gram18_run : box27768_13_gram16_right.bind (run row27768Orientation.signs 67 0xb4636372b3627632b2817321b490635063b9b3a8b0a8a095b365b0657154b593b193ba83a9839053ba9263726072b362a952a3527532b281a2718271732180217021435096409540b3a882b6b2647154b1938193a983867392539053647263726072b362a3526352a152604298327632753287a182a1a2714251a32173215321702152103210) = box27768_13_gram18_run64 :=
  run_from_eq row27768Orientation.signs 32 35 0xb4636372b3627632b2817321b490635063b9b3a8b0a8a095b365b0657154b593b193ba83a9839053ba9263726072b362a952a3527532b281a2718271732180217021435096409540b3a882b6b2647154b1938193a983867392539053647263726072b362a3526352a152604298327632753287a182a1a2714251a32173215321702152103210 box27768_13_gram18_run0_eq (run_from_eq row27768Orientation.signs 32 3 0xb4636372b3627632b2817321b490635063b9b3a8b0a8a095b365b0657154b593b193ba83a9839053ba9263726072b362a952a3527532b281a271827173218021702143509640 box27768_13_gram18_run32_eq (box27768_13_gram18_run64_eq))

def box27768_13_gram18 : Tree 12 := .close 67 0xb4636372b3627632b2817321b490635063b9b3a8b0a8a095b365b0657154b593b193ba83a9839053ba9263726072b362a952a3527532b281a2718271732180217021435096409540b3a882b6b2647154b1938193a983867392539053647263726072b362a3526352a152604298327632753287a182a1a2714251a32173215321702152103210
private theorem box27768_13_gram18_checked : box27768_13_gram18.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box27768_13_gram18_run (by decide +kernel)

def box27768_13_gram16 : Tree 12 := .split 34 0xb3a8915471548193a352983282a1a271752195409154925390536372732182a09540b264715480a390536352a0527532703242514051a321732153213250915095405210 1 2 (51655760273845) box27768_13_gram17 box27768_13_gram18
private theorem box27768_13_gram16_checked : box27768_13_gram16.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram15_left = true :=
  Tree.checkToFrom_split_eq box27768_13_gram16_run box27768_13_gram16_left_eq box27768_13_gram16_right_eq box27768_13_gram17_checked box27768_13_gram18_checked

private def box27768_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram15_right.bind (run row27768Orientation.signs 6 0x954080a3a054905340519150))).map Grid.toRows)
private def box27768_13_gram19_run0 : Option (Grid 12) := box27768_13_gram19_run0Rows.map Grid.ofRows
private theorem box27768_13_gram19_run0_eq : (box27768_13_gram15_right.bind (run row27768Orientation.signs 6 0x954080a3a054905340519150)) = box27768_13_gram19_run0 := by decide +kernel

private theorem box27768_13_gram19_run : box27768_13_gram15_right.bind (run row27768Orientation.signs 6 0x954080a3a054905340519150) = box27768_13_gram19_run0 :=
  box27768_13_gram19_run0_eq

private def box27768_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram19_run0 0 0 1 2 (51655760273845) false).map Grid.toRows)
private def box27768_13_gram19_left : Option (Grid 12) := box27768_13_gram19_leftRows.map Grid.ofRows
private theorem box27768_13_gram19_left_eq : splitChild? row27768Orientation.signs box27768_13_gram19_run0 0 0 1 2 (51655760273845) false = box27768_13_gram19_left := by decide +kernel

private def box27768_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram19_run0 0 0 1 2 (51655760273845) true).map Grid.toRows)
private def box27768_13_gram19_right : Option (Grid 12) := box27768_13_gram19_rightRows.map Grid.ofRows
private theorem box27768_13_gram19_right_eq : splitChild? row27768Orientation.signs box27768_13_gram19_run0 0 0 1 2 (51655760273845) true = box27768_13_gram19_right := by decide +kernel

private def box27768_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram19_left.bind (run row27768Orientation.signs 32 0xb095b065b094b064b593b563b46363726072b3627632b281732170216350954063b9b3a882b6b1767154b593b1939053ba926072b362a952b781b281a27186217521a32170216350964095406120b3a8b1767154b193a983b78392539053b7926072b362b162a352a15297429832763287a182a1a2717521a32170216350954097647564b2647154615492539053647263726142604275327032a2714251732153218230821052103210))).map Grid.toRows)
private def box27768_13_gram20_run0 : Option (Grid 12) := box27768_13_gram20_run0Rows.map Grid.ofRows
private theorem box27768_13_gram20_run0_eq : (box27768_13_gram19_left.bind (run row27768Orientation.signs 32 0xb095b065b094b064b593b563b46363726072b3627632b281732170216350954063b9b3a882b6b1767154b593b1939053ba926072b362a952b781b281a27186217521a32170216350964095406120b3a8b1767154b193a983b78392539053b7926072b362b162a352a15297429832763287a182a1a2717521a32170216350954097647564b2647154615492539053647263726142604275327032a2714251732153218230821052103210)) = box27768_13_gram20_run0 := by decide +kernel

private def box27768_13_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram20_run0.bind (run row27768Orientation.signs 32 0xb095b065b094b064b593b563b46363726072b3627632b281732170216350954063b9b3a882b6b1767154b593b1939053ba926072b362a952b781b281a27186217521a32170216350964095406120b3a8b1767154b193a983b78392539053b7926072b362b162a352a152))).map Grid.toRows)
private def box27768_13_gram20_run32 : Option (Grid 12) := box27768_13_gram20_run32Rows.map Grid.ofRows
private theorem box27768_13_gram20_run32_eq : (box27768_13_gram20_run0.bind (run row27768Orientation.signs 32 0xb095b065b094b064b593b563b46363726072b3627632b281732170216350954063b9b3a882b6b1767154b593b1939053ba926072b362a952b781b281a27186217521a32170216350964095406120b3a8b1767154b193a983b78392539053b7926072b362b162a352a152)) = box27768_13_gram20_run32 := by decide +kernel

private def box27768_13_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram20_run32.bind (run row27768Orientation.signs 21 0xb095b065b094b064b593b563b46363726072b3627632b281732170216350954063b9b3a882b6b1767154))).map Grid.toRows)
private def box27768_13_gram20_run64 : Option (Grid 12) := box27768_13_gram20_run64Rows.map Grid.ofRows
private theorem box27768_13_gram20_run64_eq : (box27768_13_gram20_run32.bind (run row27768Orientation.signs 21 0xb095b065b094b064b593b563b46363726072b3627632b281732170216350954063b9b3a882b6b1767154)) = box27768_13_gram20_run64 := by decide +kernel

private theorem box27768_13_gram20_run : box27768_13_gram19_left.bind (run row27768Orientation.signs 85 0xb095b065b094b064b593b563b46363726072b3627632b281732170216350954063b9b3a882b6b1767154b593b1939053ba926072b362a952b781b281a27186217521a32170216350964095406120b3a8b1767154b193a983b78392539053b7926072b362b162a352a15297429832763287a182a1a2717521a32170216350954097647564b2647154615492539053647263726142604275327032a2714251732153218230821052103210) = box27768_13_gram20_run64 :=
  run_from_eq row27768Orientation.signs 32 53 0xb095b065b094b064b593b563b46363726072b3627632b281732170216350954063b9b3a882b6b1767154b593b1939053ba926072b362a952b781b281a27186217521a32170216350964095406120b3a8b1767154b193a983b78392539053b7926072b362b162a352a15297429832763287a182a1a2717521a32170216350954097647564b2647154615492539053647263726142604275327032a2714251732153218230821052103210 box27768_13_gram20_run0_eq (run_from_eq row27768Orientation.signs 32 21 0xb095b065b094b064b593b563b46363726072b3627632b281732170216350954063b9b3a882b6b1767154b593b1939053ba926072b362a952b781b281a27186217521a32170216350964095406120b3a8b1767154b193a983b78392539053b7926072b362b162a352a152 box27768_13_gram20_run32_eq (box27768_13_gram20_run64_eq))

def box27768_13_gram20 : Tree 12 := .close 85 0xb095b065b094b064b593b563b46363726072b3627632b281732170216350954063b9b3a882b6b1767154b593b1939053ba926072b362a952b781b281a27186217521a32170216350964095406120b3a8b1767154b193a983b78392539053b7926072b362b162a352a15297429832763287a182a1a2717521a32170216350954097647564b2647154615492539053647263726142604275327032a2714251732153218230821052103210
private theorem box27768_13_gram20_checked : box27768_13_gram20.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram19_left = true :=
  Tree.checkToFrom_close_eq box27768_13_gram20_run (by decide +kernel)

private def box27768_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram19_right.bind (run row27768Orientation.signs 32 0xb593b563b36263b9b3a896b797b6ba65b365b764b593b562b3627632b781b281a621b490965063b8b3a882b686a5ba65b5938593b1939053b0436072b362b162b062b281a271a621a3217021b4909540b3a882b6b1767154b193b783b083867380739053b792b4926072b362b162b062974298327632753287a182a1a271a3217321632170214350b3a8b26471549253647263526152605275327032a2714251a32173215321823052103210))).map Grid.toRows)
private def box27768_13_gram21_run0 : Option (Grid 12) := box27768_13_gram21_run0Rows.map Grid.ofRows
private theorem box27768_13_gram21_run0_eq : (box27768_13_gram19_right.bind (run row27768Orientation.signs 32 0xb593b563b36263b9b3a896b797b6ba65b365b764b593b562b3627632b781b281a621b490965063b8b3a882b686a5ba65b5938593b1939053b0436072b362b162b062b281a271a621a3217021b4909540b3a882b6b1767154b193b783b083867380739053b792b4926072b362b162b062974298327632753287a182a1a271a3217321632170214350b3a8b26471549253647263526152605275327032a2714251a32173215321823052103210)) = box27768_13_gram21_run0 := by decide +kernel

private def box27768_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram21_run0.bind (run row27768Orientation.signs 32 0xb593b563b36263b9b3a896b797b6ba65b365b764b593b562b3627632b781b281a621b490965063b8b3a882b686a5ba65b5938593b1939053b0436072b362b162b062b281a271a621a3217021b4909540b3a882b6b1767154b193b783b083867380739053b792b4926072b362))).map Grid.toRows)
private def box27768_13_gram21_run32 : Option (Grid 12) := box27768_13_gram21_run32Rows.map Grid.ofRows
private theorem box27768_13_gram21_run32_eq : (box27768_13_gram21_run0.bind (run row27768Orientation.signs 32 0xb593b563b36263b9b3a896b797b6ba65b365b764b593b562b3627632b781b281a621b490965063b8b3a882b686a5ba65b5938593b1939053b0436072b362b162b062b281a271a621a3217021b4909540b3a882b6b1767154b193b783b083867380739053b792b4926072b362)) = box27768_13_gram21_run32 := by decide +kernel

private def box27768_13_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram21_run32.bind (run row27768Orientation.signs 22 0xb593b563b36263b9b3a896b797b6ba65b365b764b593b562b3627632b781b281a621b490965063b8b3a882b6))).map Grid.toRows)
private def box27768_13_gram21_run64 : Option (Grid 12) := box27768_13_gram21_run64Rows.map Grid.ofRows
private theorem box27768_13_gram21_run64_eq : (box27768_13_gram21_run32.bind (run row27768Orientation.signs 22 0xb593b563b36263b9b3a896b797b6ba65b365b764b593b562b3627632b781b281a621b490965063b8b3a882b6)) = box27768_13_gram21_run64 := by decide +kernel

private theorem box27768_13_gram21_run : box27768_13_gram19_right.bind (run row27768Orientation.signs 86 0xb593b563b36263b9b3a896b797b6ba65b365b764b593b562b3627632b781b281a621b490965063b8b3a882b686a5ba65b5938593b1939053b0436072b362b162b062b281a271a621a3217021b4909540b3a882b6b1767154b193b783b083867380739053b792b4926072b362b162b062974298327632753287a182a1a271a3217321632170214350b3a8b26471549253647263526152605275327032a2714251a32173215321823052103210) = box27768_13_gram21_run64 :=
  run_from_eq row27768Orientation.signs 32 54 0xb593b563b36263b9b3a896b797b6ba65b365b764b593b562b3627632b781b281a621b490965063b8b3a882b686a5ba65b5938593b1939053b0436072b362b162b062b281a271a621a3217021b4909540b3a882b6b1767154b193b783b083867380739053b792b4926072b362b162b062974298327632753287a182a1a271a3217321632170214350b3a8b26471549253647263526152605275327032a2714251a32173215321823052103210 box27768_13_gram21_run0_eq (run_from_eq row27768Orientation.signs 32 22 0xb593b563b36263b9b3a896b797b6ba65b365b764b593b562b3627632b781b281a621b490965063b8b3a882b686a5ba65b5938593b1939053b0436072b362b162b062b281a271a621a3217021b4909540b3a882b6b1767154b193b783b083867380739053b792b4926072b362 box27768_13_gram21_run32_eq (box27768_13_gram21_run64_eq))

def box27768_13_gram21 : Tree 12 := .close 86 0xb593b563b36263b9b3a896b797b6ba65b365b764b593b562b3627632b781b281a621b490965063b8b3a882b686a5ba65b5938593b1939053b0436072b362b162b062b281a271a621a3217021b4909540b3a882b6b1767154b193b783b083867380739053b792b4926072b362b162b062974298327632753287a182a1a271a3217321632170214350b3a8b26471549253647263526152605275327032a2714251a32173215321823052103210
private theorem box27768_13_gram21_checked : box27768_13_gram21.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box27768_13_gram21_run (by decide +kernel)

def box27768_13_gram19 : Tree 12 := .split 6 0x954080a3a054905340519150 1 2 (51655760273845) box27768_13_gram20 box27768_13_gram21
private theorem box27768_13_gram19_checked : box27768_13_gram19.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram15_right = true :=
  Tree.checkToFrom_split_eq box27768_13_gram19_run box27768_13_gram19_left_eq box27768_13_gram19_right_eq box27768_13_gram20_checked box27768_13_gram21_checked

def box27768_13_gram15 : Tree 12 := .split 5 0x6372a3217321a0213210 0 5 (109971624169413) box27768_13_gram16 box27768_13_gram19
private theorem box27768_13_gram15_checked : box27768_13_gram15.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box27768_13_gram15_run box27768_13_gram15_left_eq box27768_13_gram15_right_eq box27768_13_gram16_checked box27768_13_gram19_checked

def box27768_13_gram13 : Tree 12 := .split 7 0x7354a0524350a054a03240515310 1 2 (43664604216673) box27768_13_gram14 box27768_13_gram15
private theorem box27768_13_gram13_checked : box27768_13_gram13.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box27768_13_gram13_run box27768_13_gram13_left_eq box27768_13_gram13_right_eq box27768_13_gram14_checked box27768_13_gram15_checked

def box27768_13_gram11 : Tree 12 := .split 8 0x73a2a452a3527642a271425132505210 0 5 (99621374350006) box27768_13_gram12 box27768_13_gram13
theorem box27768_13_gram11_checked : box27768_13_gram11.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box27768_13_gram11_run box27768_13_gram11_left_eq box27768_13_gram11_right_eq box27768_13_gram12_checked box27768_13_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
