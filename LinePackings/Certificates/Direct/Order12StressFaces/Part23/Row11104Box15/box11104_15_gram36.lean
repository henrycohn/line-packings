module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box15.Bounds

/-! # Gram checks for row 11104 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11104_15_gram36_run : box11104_15_gram35_left.bind (run row11104Orientation.signs 0 0x0) = box11104_15_gram35_left :=
  run_from_zero row11104Orientation.signs 0 box11104_15_gram35_left

private def box11104_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram35_left 0 0 3 4 (86994545776877) false).map Grid.toRows)
private def box11104_15_gram36_left : Option (Grid 12) := box11104_15_gram36_leftRows.map Grid.ofRows
private theorem box11104_15_gram36_left_eq : splitChild? row11104Orientation.signs box11104_15_gram35_left 0 0 3 4 (86994545776877) false = box11104_15_gram36_left := by decide +kernel

private def box11104_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram35_left 0 0 3 4 (86994545776877) true).map Grid.toRows)
private def box11104_15_gram36_right : Option (Grid 12) := box11104_15_gram36_rightRows.map Grid.ofRows
private theorem box11104_15_gram36_right_eq : splitChild? row11104Orientation.signs box11104_15_gram35_left 0 0 3 4 (86994545776877) true = box11104_15_gram36_right := by decide +kernel

private def box11104_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram36_left.bind (run row11104Orientation.signs 10 0x849081438043849091439043b397936490414031))).map Grid.toRows)
private def box11104_15_gram37_run0 : Option (Grid 12) := box11104_15_gram37_run0Rows.map Grid.ofRows
private theorem box11104_15_gram37_run0_eq : (box11104_15_gram36_left.bind (run row11104Orientation.signs 10 0x849081438043849091439043b397936490414031)) = box11104_15_gram37_run0 := by decide +kernel

private theorem box11104_15_gram37_run : box11104_15_gram36_left.bind (run row11104Orientation.signs 10 0x849081438043849091439043b397936490414031) = box11104_15_gram37_run0 :=
  box11104_15_gram37_run0_eq

private def box11104_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram37_run0 0 0 3 6 (40000726933122) false).map Grid.toRows)
private def box11104_15_gram37_left : Option (Grid 12) := box11104_15_gram37_leftRows.map Grid.ofRows
private theorem box11104_15_gram37_left_eq : splitChild? row11104Orientation.signs box11104_15_gram37_run0 0 0 3 6 (40000726933122) false = box11104_15_gram37_left := by decide +kernel

private def box11104_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram37_run0 0 0 3 6 (40000726933122) true).map Grid.toRows)
private def box11104_15_gram37_right : Option (Grid 12) := box11104_15_gram37_rightRows.map Grid.ofRows
private theorem box11104_15_gram37_right_eq : splitChild? row11104Orientation.signs box11104_15_gram37_run0 0 0 3 6 (40000726933122) true = box11104_15_gram37_right := by decide +kernel

private def box11104_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram37_left.bind (run row11104Orientation.signs 32 0x42ba60b7b276a285b6a4b2a4b0a4a653a253b4a2a342a042b480a840a340a0b9b276a285b6a4b2a4b0a4a964a864a653a342a042a340a285a840a042a341a285a840a042a2545463653282407240324054bab5845463726342636532b48032404263864384903240a0b9a674b0738043b6718490a7b9b397b197b09797644263716390313240743093649164b683b1836173746342637063864361436043))).map Grid.toRows)
private def box11104_15_gram38_run0 : Option (Grid 12) := box11104_15_gram38_run0Rows.map Grid.ofRows
private theorem box11104_15_gram38_run0_eq : (box11104_15_gram37_left.bind (run row11104Orientation.signs 32 0x42ba60b7b276a285b6a4b2a4b0a4a653a253b4a2a342a042b480a840a340a0b9b276a285b6a4b2a4b0a4a964a864a653a342a042a340a285a840a042a341a285a840a042a2545463653282407240324054bab5845463726342636532b48032404263864384903240a0b9a674b0738043b6718490a7b9b397b197b09797644263716390313240743093649164b683b1836173746342637063864361436043)) = box11104_15_gram38_run0 := by decide +kernel

private def box11104_15_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram38_run0.bind (run row11104Orientation.signs 32 0x42ba60b7b276a285b6a4b2a4b0a4a653a253b4a2a342a042b480a840a340a0b9b276a285b6a4b2a4b0a4a964a864a653a342a042a340a285a840a042a341a285a840a042a2545463653282407240324054bab5845463726342636532b480))).map Grid.toRows)
private def box11104_15_gram38_run32 : Option (Grid 12) := box11104_15_gram38_run32Rows.map Grid.ofRows
private theorem box11104_15_gram38_run32_eq : (box11104_15_gram38_run0.bind (run row11104Orientation.signs 32 0x42ba60b7b276a285b6a4b2a4b0a4a653a253b4a2a342a042b480a840a340a0b9b276a285b6a4b2a4b0a4a964a864a653a342a042a340a285a840a042a341a285a840a042a2545463653282407240324054bab5845463726342636532b480)) = box11104_15_gram38_run32 := by decide +kernel

private def box11104_15_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram38_run32.bind (run row11104Orientation.signs 15 0x42ba60b7b276a285b6a4b2a4b0a4a653a253b4a2a342a042b480a840a340))).map Grid.toRows)
private def box11104_15_gram38_run64 : Option (Grid 12) := box11104_15_gram38_run64Rows.map Grid.ofRows
private theorem box11104_15_gram38_run64_eq : (box11104_15_gram38_run32.bind (run row11104Orientation.signs 15 0x42ba60b7b276a285b6a4b2a4b0a4a653a253b4a2a342a042b480a840a340)) = box11104_15_gram38_run64 := by decide +kernel

private theorem box11104_15_gram38_run : box11104_15_gram37_left.bind (run row11104Orientation.signs 79 0x42ba60b7b276a285b6a4b2a4b0a4a653a253b4a2a342a042b480a840a340a0b9b276a285b6a4b2a4b0a4a964a864a653a342a042a340a285a840a042a341a285a840a042a2545463653282407240324054bab5845463726342636532b48032404263864384903240a0b9a674b0738043b6718490a7b9b397b197b09797644263716390313240743093649164b683b1836173746342637063864361436043) = box11104_15_gram38_run64 :=
  run_from_eq row11104Orientation.signs 32 47 0x42ba60b7b276a285b6a4b2a4b0a4a653a253b4a2a342a042b480a840a340a0b9b276a285b6a4b2a4b0a4a964a864a653a342a042a340a285a840a042a341a285a840a042a2545463653282407240324054bab5845463726342636532b48032404263864384903240a0b9a674b0738043b6718490a7b9b397b197b09797644263716390313240743093649164b683b1836173746342637063864361436043 box11104_15_gram38_run0_eq (run_from_eq row11104Orientation.signs 32 15 0x42ba60b7b276a285b6a4b2a4b0a4a653a253b4a2a342a042b480a840a340a0b9b276a285b6a4b2a4b0a4a964a864a653a342a042a340a285a840a042a341a285a840a042a2545463653282407240324054bab5845463726342636532b480 box11104_15_gram38_run32_eq (box11104_15_gram38_run64_eq))

private def box11104_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram38_run64 0 0 3 4 (77474850139664) false).map Grid.toRows)
private def box11104_15_gram38_left : Option (Grid 12) := box11104_15_gram38_leftRows.map Grid.ofRows
private theorem box11104_15_gram38_left_eq : splitChild? row11104Orientation.signs box11104_15_gram38_run64 0 0 3 4 (77474850139664) false = box11104_15_gram38_left := by decide +kernel

private def box11104_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram38_run64 0 0 3 4 (77474850139664) true).map Grid.toRows)
private def box11104_15_gram38_right : Option (Grid 12) := box11104_15_gram38_rightRows.map Grid.ofRows
private theorem box11104_15_gram38_right_eq : splitChild? row11104Orientation.signs box11104_15_gram38_run64 0 0 3 4 (77474850139664) true = box11104_15_gram38_right := by decide +kernel

private def box11104_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram38_left.bind (run row11104Orientation.signs 10 0xb2a3b243a243a3b2b4a2b3a2a3424360b2403240))).map Grid.toRows)
private def box11104_15_gram39_run0 : Option (Grid 12) := box11104_15_gram39_run0Rows.map Grid.ofRows
private theorem box11104_15_gram39_run0_eq : (box11104_15_gram38_left.bind (run row11104Orientation.signs 10 0xb2a3b243a243a3b2b4a2b3a2a3424360b2403240)) = box11104_15_gram39_run0 := by decide +kernel

private theorem box11104_15_gram39_run : box11104_15_gram38_left.bind (run row11104Orientation.signs 10 0xb2a3b243a243a3b2b4a2b3a2a3424360b2403240) = box11104_15_gram39_run0 :=
  box11104_15_gram39_run0_eq

def box11104_15_gram39 : Tree 12 := .close 10 0xb2a3b243a243a3b2b4a2b3a2a3424360b2403240
private theorem box11104_15_gram39_checked : box11104_15_gram39.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram38_left = true :=
  Tree.checkToFrom_close_eq box11104_15_gram39_run (by decide +kernel)

private def box11104_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram38_right.bind (run row11104Orientation.signs 1 0x4360))).map Grid.toRows)
private def box11104_15_gram40_run0 : Option (Grid 12) := box11104_15_gram40_run0Rows.map Grid.ofRows
private theorem box11104_15_gram40_run0_eq : (box11104_15_gram38_right.bind (run row11104Orientation.signs 1 0x4360)) = box11104_15_gram40_run0 := by decide +kernel

private theorem box11104_15_gram40_run : box11104_15_gram38_right.bind (run row11104Orientation.signs 1 0x4360) = box11104_15_gram40_run0 :=
  box11104_15_gram40_run0_eq

def box11104_15_gram40 : Tree 12 := .close 1 0x4360
private theorem box11104_15_gram40_checked : box11104_15_gram40.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram38_right = true :=
  Tree.checkToFrom_close_eq box11104_15_gram40_run (by decide +kernel)

def box11104_15_gram38 : Tree 12 := .split 79 0x42ba60b7b276a285b6a4b2a4b0a4a653a253b4a2a342a042b480a840a340a0b9b276a285b6a4b2a4b0a4a964a864a653a342a042a340a285a840a042a341a285a840a042a2545463653282407240324054bab5845463726342636532b48032404263864384903240a0b9a674b0738043b6718490a7b9b397b197b09797644263716390313240743093649164b683b1836173746342637063864361436043 3 4 (77474850139664) box11104_15_gram39 box11104_15_gram40
private theorem box11104_15_gram38_checked : box11104_15_gram38.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram37_left = true :=
  Tree.checkToFrom_split_eq box11104_15_gram38_run box11104_15_gram38_left_eq box11104_15_gram38_right_eq box11104_15_gram39_checked box11104_15_gram40_checked

private def box11104_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram37_right.bind (run row11104Orientation.signs 17 0x42633240a7b99764746342637561324074309364a254756354635163706360436532))).map Grid.toRows)
private def box11104_15_gram41_run0 : Option (Grid 12) := box11104_15_gram41_run0Rows.map Grid.ofRows
private theorem box11104_15_gram41_run0_eq : (box11104_15_gram37_right.bind (run row11104Orientation.signs 17 0x42633240a7b99764746342637561324074309364a254756354635163706360436532)) = box11104_15_gram41_run0 := by decide +kernel

private theorem box11104_15_gram41_run : box11104_15_gram37_right.bind (run row11104Orientation.signs 17 0x42633240a7b99764746342637561324074309364a254756354635163706360436532) = box11104_15_gram41_run0 :=
  box11104_15_gram41_run0_eq

private def box11104_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram41_run0 0 0 3 4 (77474850139664) false).map Grid.toRows)
private def box11104_15_gram41_left : Option (Grid 12) := box11104_15_gram41_leftRows.map Grid.ofRows
private theorem box11104_15_gram41_left_eq : splitChild? row11104Orientation.signs box11104_15_gram41_run0 0 0 3 4 (77474850139664) false = box11104_15_gram41_left := by decide +kernel

private def box11104_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram41_run0 0 0 3 4 (77474850139664) true).map Grid.toRows)
private def box11104_15_gram41_right : Option (Grid 12) := box11104_15_gram41_rightRows.map Grid.ofRows
private theorem box11104_15_gram41_right_eq : splitChild? row11104Orientation.signs box11104_15_gram41_run0 0 0 3 4 (77474850139664) true = box11104_15_gram41_right := by decide +kernel

private def box11104_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram41_left.bind (run row11104Orientation.signs 32 0x54ba54b7b597b4a5b5a475a49564b5737563546353426532b980b480324054bab09775a4b483b573b073756354634263904380437532653284903240a7b9b39775a49764936474635463726342637063904380436043653240313240))).map Grid.toRows)
private def box11104_15_gram42_run0 : Option (Grid 12) := box11104_15_gram42_run0Rows.map Grid.ofRows
private theorem box11104_15_gram42_run0_eq : (box11104_15_gram41_left.bind (run row11104Orientation.signs 32 0x54ba54b7b597b4a5b5a475a49564b5737563546353426532b980b480324054bab09775a4b483b573b073756354634263904380437532653284903240a7b9b39775a49764936474635463726342637063904380436043653240313240)) = box11104_15_gram42_run0 := by decide +kernel

private def box11104_15_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram42_run0.bind (run row11104Orientation.signs 14 0x54ba54b7b597b4a5b5a475a49564b5737563546353426532b980b480))).map Grid.toRows)
private def box11104_15_gram42_run32 : Option (Grid 12) := box11104_15_gram42_run32Rows.map Grid.ofRows
private theorem box11104_15_gram42_run32_eq : (box11104_15_gram42_run0.bind (run row11104Orientation.signs 14 0x54ba54b7b597b4a5b5a475a49564b5737563546353426532b980b480)) = box11104_15_gram42_run32 := by decide +kernel

private theorem box11104_15_gram42_run : box11104_15_gram41_left.bind (run row11104Orientation.signs 46 0x54ba54b7b597b4a5b5a475a49564b5737563546353426532b980b480324054bab09775a4b483b573b073756354634263904380437532653284903240a7b9b39775a49764936474635463726342637063904380436043653240313240) = box11104_15_gram42_run32 :=
  run_from_eq row11104Orientation.signs 32 14 0x54ba54b7b597b4a5b5a475a49564b5737563546353426532b980b480324054bab09775a4b483b573b073756354634263904380437532653284903240a7b9b39775a49764936474635463726342637063904380436043653240313240 box11104_15_gram42_run0_eq (box11104_15_gram42_run32_eq)

def box11104_15_gram42 : Tree 12 := .close 46 0x54ba54b7b597b4a5b5a475a49564b5737563546353426532b980b480324054bab09775a4b483b573b073756354634263904380437532653284903240a7b9b39775a49764936474635463726342637063904380436043653240313240
private theorem box11104_15_gram42_checked : box11104_15_gram42.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram41_left = true :=
  Tree.checkToFrom_close_eq box11104_15_gram42_run (by decide +kernel)

private def box11104_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram41_right.bind (run row11104Orientation.signs 32 0xb475746575b4b5a4b574b4a2b48075ba54baa7b9b297b097b285a285a964a864a7649264b5737563546372634263a653864382438043a3428490b980b480b097a253904375326532a3418490a3403240b397a197a097a67497649364b273b07374637263426370639243914390438043604340313240))).map Grid.toRows)
private def box11104_15_gram43_run0 : Option (Grid 12) := box11104_15_gram43_run0Rows.map Grid.ofRows
private theorem box11104_15_gram43_run0_eq : (box11104_15_gram41_right.bind (run row11104Orientation.signs 32 0xb475746575b4b5a4b574b4a2b48075ba54baa7b9b297b097b285a285a964a864a7649264b5737563546372634263a653864382438043a3428490b980b480b097a253904375326532a3418490a3403240b397a197a097a67497649364b273b07374637263426370639243914390438043604340313240)) = box11104_15_gram43_run0 := by decide +kernel

private def box11104_15_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram43_run0.bind (run row11104Orientation.signs 27 0xb475746575b4b5a4b574b4a2b48075ba54baa7b9b297b097b285a285a964a864a7649264b5737563546372634263a653864382438043))).map Grid.toRows)
private def box11104_15_gram43_run32 : Option (Grid 12) := box11104_15_gram43_run32Rows.map Grid.ofRows
private theorem box11104_15_gram43_run32_eq : (box11104_15_gram43_run0.bind (run row11104Orientation.signs 27 0xb475746575b4b5a4b574b4a2b48075ba54baa7b9b297b097b285a285a964a864a7649264b5737563546372634263a653864382438043)) = box11104_15_gram43_run32 := by decide +kernel

private theorem box11104_15_gram43_run : box11104_15_gram41_right.bind (run row11104Orientation.signs 59 0xb475746575b4b5a4b574b4a2b48075ba54baa7b9b297b097b285a285a964a864a7649264b5737563546372634263a653864382438043a3428490b980b480b097a253904375326532a3418490a3403240b397a197a097a67497649364b273b07374637263426370639243914390438043604340313240) = box11104_15_gram43_run32 :=
  run_from_eq row11104Orientation.signs 32 27 0xb475746575b4b5a4b574b4a2b48075ba54baa7b9b297b097b285a285a964a864a7649264b5737563546372634263a653864382438043a3428490b980b480b097a253904375326532a3418490a3403240b397a197a097a67497649364b273b07374637263426370639243914390438043604340313240 box11104_15_gram43_run0_eq (box11104_15_gram43_run32_eq)

def box11104_15_gram43 : Tree 12 := .close 59 0xb475746575b4b5a4b574b4a2b48075ba54baa7b9b297b097b285a285a964a864a7649264b5737563546372634263a653864382438043a3428490b980b480b097a253904375326532a3418490a3403240b397a197a097a67497649364b273b07374637263426370639243914390438043604340313240
private theorem box11104_15_gram43_checked : box11104_15_gram43.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram41_right = true :=
  Tree.checkToFrom_close_eq box11104_15_gram43_run (by decide +kernel)

def box11104_15_gram41 : Tree 12 := .split 17 0x42633240a7b99764746342637561324074309364a254756354635163706360436532 3 4 (77474850139664) box11104_15_gram42 box11104_15_gram43
private theorem box11104_15_gram41_checked : box11104_15_gram41.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram37_right = true :=
  Tree.checkToFrom_split_eq box11104_15_gram41_run box11104_15_gram41_left_eq box11104_15_gram41_right_eq box11104_15_gram42_checked box11104_15_gram43_checked

def box11104_15_gram37 : Tree 12 := .split 10 0x849081438043849091439043b397936490414031 3 6 (40000726933122) box11104_15_gram38 box11104_15_gram41
private theorem box11104_15_gram37_checked : box11104_15_gram37.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram36_left = true :=
  Tree.checkToFrom_split_eq box11104_15_gram37_run box11104_15_gram37_left_eq box11104_15_gram37_right_eq box11104_15_gram38_checked box11104_15_gram41_checked

private def box11104_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram36_right.bind (run row11104Orientation.signs 5 0xa2439243a34140313240))).map Grid.toRows)
private def box11104_15_gram44_run0 : Option (Grid 12) := box11104_15_gram44_run0Rows.map Grid.ofRows
private theorem box11104_15_gram44_run0_eq : (box11104_15_gram36_right.bind (run row11104Orientation.signs 5 0xa2439243a34140313240)) = box11104_15_gram44_run0 := by decide +kernel

private theorem box11104_15_gram44_run : box11104_15_gram36_right.bind (run row11104Orientation.signs 5 0xa2439243a34140313240) = box11104_15_gram44_run0 :=
  box11104_15_gram44_run0_eq

private def box11104_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram44_run0 0 0 3 6 (40000726933122) false).map Grid.toRows)
private def box11104_15_gram44_left : Option (Grid 12) := box11104_15_gram44_leftRows.map Grid.ofRows
private theorem box11104_15_gram44_left_eq : splitChild? row11104Orientation.signs box11104_15_gram44_run0 0 0 3 6 (40000726933122) false = box11104_15_gram44_left := by decide +kernel

private def box11104_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram44_run0 0 0 3 6 (40000726933122) true).map Grid.toRows)
private def box11104_15_gram44_right : Option (Grid 12) := box11104_15_gram44_rightRows.map Grid.ofRows
private theorem box11104_15_gram44_right_eq : splitChild? row11104Orientation.signs box11104_15_gram44_run0 0 0 3 6 (40000726933122) true = box11104_15_gram44_right := by decide +kernel

private def box11104_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram44_left.bind (run row11104Orientation.signs 2 0x63416173))).map Grid.toRows)
private def box11104_15_gram45_run0 : Option (Grid 12) := box11104_15_gram45_run0Rows.map Grid.ofRows
private theorem box11104_15_gram45_run0_eq : (box11104_15_gram44_left.bind (run row11104Orientation.signs 2 0x63416173)) = box11104_15_gram45_run0 := by decide +kernel

private theorem box11104_15_gram45_run : box11104_15_gram44_left.bind (run row11104Orientation.signs 2 0x63416173) = box11104_15_gram45_run0 :=
  box11104_15_gram45_run0_eq

def box11104_15_gram45 : Tree 12 := .close 2 0x63416173
private theorem box11104_15_gram45_checked : box11104_15_gram45.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram44_left = true :=
  Tree.checkToFrom_close_eq box11104_15_gram45_run (by decide +kernel)

private def box11104_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram44_right.bind (run row11104Orientation.signs 18 0x849090629264426332404263603232407430936487637563426370639243604393626532))).map Grid.toRows)
private def box11104_15_gram46_run0 : Option (Grid 12) := box11104_15_gram46_run0Rows.map Grid.ofRows
private theorem box11104_15_gram46_run0_eq : (box11104_15_gram44_right.bind (run row11104Orientation.signs 18 0x849090629264426332404263603232407430936487637563426370639243604393626532)) = box11104_15_gram46_run0 := by decide +kernel

private theorem box11104_15_gram46_run : box11104_15_gram44_right.bind (run row11104Orientation.signs 18 0x849090629264426332404263603232407430936487637563426370639243604393626532) = box11104_15_gram46_run0 :=
  box11104_15_gram46_run0_eq

private def box11104_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram46_run0 0 0 3 4 (96514241414089) false).map Grid.toRows)
private def box11104_15_gram46_left : Option (Grid 12) := box11104_15_gram46_leftRows.map Grid.ofRows
private theorem box11104_15_gram46_left_eq : splitChild? row11104Orientation.signs box11104_15_gram46_run0 0 0 3 4 (96514241414089) false = box11104_15_gram46_left := by decide +kernel

private def box11104_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram46_run0 0 0 3 4 (96514241414089) true).map Grid.toRows)
private def box11104_15_gram46_right : Option (Grid 12) := box11104_15_gram46_rightRows.map Grid.ofRows
private theorem box11104_15_gram46_right_eq : splitChild? row11104Orientation.signs box11104_15_gram46_run0 0 0 3 4 (96514241414089) true = box11104_15_gram46_right := by decide +kernel

private def box11104_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram46_left.bind (run row11104Orientation.signs 32 0x631060b7b6a4b0a4b4a2a042a632b671b480b180a340a240a0b9b297b097a285b1a4b0a4a964926472634263a342a042a632b980b480a840a3408240b097a097a285b0a4a674a0428490b980b480a84082403240a7b9b097a097a9644263a653a25381438043b042a0426532a3418490b4803240a197b097b285a674b673b573b273756372634263a2538243904380437561a3418490a3403240a7b9b397a197a097976493647463426351637063914361439043804360436532403132407430))).map Grid.toRows)
private def box11104_15_gram47_run0 : Option (Grid 12) := box11104_15_gram47_run0Rows.map Grid.ofRows
private theorem box11104_15_gram47_run0_eq : (box11104_15_gram46_left.bind (run row11104Orientation.signs 32 0x631060b7b6a4b0a4b4a2a042a632b671b480b180a340a240a0b9b297b097a285b1a4b0a4a964926472634263a342a042a632b980b480a840a3408240b097a097a285b0a4a674a0428490b980b480a84082403240a7b9b097a097a9644263a653a25381438043b042a0426532a3418490b4803240a197b097b285a674b673b573b273756372634263a2538243904380437561a3418490a3403240a7b9b397a197a097976493647463426351637063914361439043804360436532403132407430)) = box11104_15_gram47_run0 := by decide +kernel

private def box11104_15_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram47_run0.bind (run row11104Orientation.signs 32 0x631060b7b6a4b0a4b4a2a042a632b671b480b180a340a240a0b9b297b097a285b1a4b0a4a964926472634263a342a042a632b980b480a840a3408240b097a097a285b0a4a674a0428490b980b480a84082403240a7b9b097a097a9644263a653a25381438043b042a0426532a3418490b4803240a197b097b285a674b673b573))).map Grid.toRows)
private def box11104_15_gram47_run32 : Option (Grid 12) := box11104_15_gram47_run32Rows.map Grid.ofRows
private theorem box11104_15_gram47_run32_eq : (box11104_15_gram47_run0.bind (run row11104Orientation.signs 32 0x631060b7b6a4b0a4b4a2a042a632b671b480b180a340a240a0b9b297b097a285b1a4b0a4a964926472634263a342a042a632b980b480a840a3408240b097a097a285b0a4a674a0428490b980b480a84082403240a7b9b097a097a9644263a653a25381438043b042a0426532a3418490b4803240a197b097b285a674b673b573)) = box11104_15_gram47_run32 := by decide +kernel

private def box11104_15_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram47_run32.bind (run row11104Orientation.signs 32 0x631060b7b6a4b0a4b4a2a042a632b671b480b180a340a240a0b9b297b097a285b1a4b0a4a964926472634263a342a042a632b980b480a840a3408240b097a097))).map Grid.toRows)
private def box11104_15_gram47_run64 : Option (Grid 12) := box11104_15_gram47_run64Rows.map Grid.ofRows
private theorem box11104_15_gram47_run64_eq : (box11104_15_gram47_run32.bind (run row11104Orientation.signs 32 0x631060b7b6a4b0a4b4a2a042a632b671b480b180a340a240a0b9b297b097a285b1a4b0a4a964926472634263a342a042a632b980b480a840a3408240b097a097)) = box11104_15_gram47_run64 := by decide +kernel

private theorem box11104_15_gram47_run : box11104_15_gram46_left.bind (run row11104Orientation.signs 96 0x631060b7b6a4b0a4b4a2a042a632b671b480b180a340a240a0b9b297b097a285b1a4b0a4a964926472634263a342a042a632b980b480a840a3408240b097a097a285b0a4a674a0428490b980b480a84082403240a7b9b097a097a9644263a653a25381438043b042a0426532a3418490b4803240a197b097b285a674b673b573b273756372634263a2538243904380437561a3418490a3403240a7b9b397a197a097976493647463426351637063914361439043804360436532403132407430) = box11104_15_gram47_run64 :=
  run_from_eq row11104Orientation.signs 32 64 0x631060b7b6a4b0a4b4a2a042a632b671b480b180a340a240a0b9b297b097a285b1a4b0a4a964926472634263a342a042a632b980b480a840a3408240b097a097a285b0a4a674a0428490b980b480a84082403240a7b9b097a097a9644263a653a25381438043b042a0426532a3418490b4803240a197b097b285a674b673b573b273756372634263a2538243904380437561a3418490a3403240a7b9b397a197a097976493647463426351637063914361439043804360436532403132407430 box11104_15_gram47_run0_eq (run_from_eq row11104Orientation.signs 32 32 0x631060b7b6a4b0a4b4a2a042a632b671b480b180a340a240a0b9b297b097a285b1a4b0a4a964926472634263a342a042a632b980b480a840a3408240b097a097a285b0a4a674a0428490b980b480a84082403240a7b9b097a097a9644263a653a25381438043b042a0426532a3418490b4803240a197b097b285a674b673b573 box11104_15_gram47_run32_eq (box11104_15_gram47_run64_eq))

def box11104_15_gram47 : Tree 12 := .close 96 0x631060b7b6a4b0a4b4a2a042a632b671b480b180a340a240a0b9b297b097a285b1a4b0a4a964926472634263a342a042a632b980b480a840a3408240b097a097a285b0a4a674a0428490b980b480a84082403240a7b9b097a097a9644263a653a25381438043b042a0426532a3418490b4803240a197b097b285a674b673b573b273756372634263a2538243904380437561a3418490a3403240a7b9b397a197a097976493647463426351637063914361439043804360436532403132407430
private theorem box11104_15_gram47_checked : box11104_15_gram47.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram46_left = true :=
  Tree.checkToFrom_close_eq box11104_15_gram47_run (by decide +kernel)

private def box11104_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram46_right.bind (run row11104Orientation.signs 32 0x60b7b6a4b0a4b4a2a042a632b480a340b240a240b097a097a285b0a4a96497647483b4a2a632b6718731a7908490b980b480b180a940a840a340b240a2408240a7b9b097a097b0a4a67442638143b4a29062a0426032a7908490b980a7b9b297b097b285a285b980b480a940a84082403240b097a097b1a4b0a4976492647483b573726342639062a042a73287318490b480a940a3403240a7b9b097a097926472634263a2538243814380439062b042a0426032a3418490a9403240a197a0979264b27372634263a253a04390438043906260327561a34184903240a7b9b397a197917490749764936492647463426371635163706391436143604340313240))).map Grid.toRows)
private def box11104_15_gram48_run0 : Option (Grid 12) := box11104_15_gram48_run0Rows.map Grid.ofRows
private theorem box11104_15_gram48_run0_eq : (box11104_15_gram46_right.bind (run row11104Orientation.signs 32 0x60b7b6a4b0a4b4a2a042a632b480a340b240a240b097a097a285b0a4a96497647483b4a2a632b6718731a7908490b980b480b180a940a840a340b240a2408240a7b9b097a097b0a4a67442638143b4a29062a0426032a7908490b980a7b9b297b097b285a285b980b480a940a84082403240b097a097b1a4b0a4976492647483b573726342639062a042a73287318490b480a940a3403240a7b9b097a097926472634263a2538243814380439062b042a0426032a3418490a9403240a197a0979264b27372634263a253a04390438043906260327561a34184903240a7b9b397a197917490749764936492647463426371635163706391436143604340313240)) = box11104_15_gram48_run0 := by decide +kernel

private def box11104_15_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram48_run0.bind (run row11104Orientation.signs 32 0x60b7b6a4b0a4b4a2a042a632b480a340b240a240b097a097a285b0a4a96497647483b4a2a632b6718731a7908490b980b480b180a940a840a340b240a2408240a7b9b097a097b0a4a67442638143b4a29062a0426032a7908490b980a7b9b297b097b285a285b980b480a940a84082403240b097a097b1a4b0a4976492647483b573726342639062a042a73287318490b480a940a3403240a7b9b097a097926472634263a2538243814380439062b042a0426032a3418490a9403240a197a097))).map Grid.toRows)
private def box11104_15_gram48_run32 : Option (Grid 12) := box11104_15_gram48_run32Rows.map Grid.ofRows
private theorem box11104_15_gram48_run32_eq : (box11104_15_gram48_run0.bind (run row11104Orientation.signs 32 0x60b7b6a4b0a4b4a2a042a632b480a340b240a240b097a097a285b0a4a96497647483b4a2a632b6718731a7908490b980b480b180a940a840a340b240a2408240a7b9b097a097b0a4a67442638143b4a29062a0426032a7908490b980a7b9b297b097b285a285b980b480a940a84082403240b097a097b1a4b0a4976492647483b573726342639062a042a73287318490b480a940a3403240a7b9b097a097926472634263a2538243814380439062b042a0426032a3418490a9403240a197a097)) = box11104_15_gram48_run32 := by decide +kernel

private def box11104_15_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram48_run32.bind (run row11104Orientation.signs 32 0x60b7b6a4b0a4b4a2a042a632b480a340b240a240b097a097a285b0a4a96497647483b4a2a632b6718731a7908490b980b480b180a940a840a340b240a2408240a7b9b097a097b0a4a67442638143b4a29062a0426032a7908490b980a7b9b297b097b285a285b980b480a940a84082403240b097a097b1a4b0a4976492647483))).map Grid.toRows)
private def box11104_15_gram48_run64 : Option (Grid 12) := box11104_15_gram48_run64Rows.map Grid.ofRows
private theorem box11104_15_gram48_run64_eq : (box11104_15_gram48_run32.bind (run row11104Orientation.signs 32 0x60b7b6a4b0a4b4a2a042a632b480a340b240a240b097a097a285b0a4a96497647483b4a2a632b6718731a7908490b980b480b180a940a840a340b240a2408240a7b9b097a097b0a4a67442638143b4a29062a0426032a7908490b980a7b9b297b097b285a285b980b480a940a84082403240b097a097b1a4b0a4976492647483)) = box11104_15_gram48_run64 := by decide +kernel

private def box11104_15_gram48_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram48_run64.bind (run row11104Orientation.signs 32 0x60b7b6a4b0a4b4a2a042a632b480a340b240a240b097a097a285b0a4a96497647483b4a2a632b6718731a7908490b980b480b180a940a840a340b240a2408240))).map Grid.toRows)
private def box11104_15_gram48_run96 : Option (Grid 12) := box11104_15_gram48_run96Rows.map Grid.ofRows
private theorem box11104_15_gram48_run96_eq : (box11104_15_gram48_run64.bind (run row11104Orientation.signs 32 0x60b7b6a4b0a4b4a2a042a632b480a340b240a240b097a097a285b0a4a96497647483b4a2a632b6718731a7908490b980b480b180a940a840a340b240a2408240)) = box11104_15_gram48_run96 := by decide +kernel

private theorem box11104_15_gram48_run : box11104_15_gram46_right.bind (run row11104Orientation.signs 128 0x60b7b6a4b0a4b4a2a042a632b480a340b240a240b097a097a285b0a4a96497647483b4a2a632b6718731a7908490b980b480b180a940a840a340b240a2408240a7b9b097a097b0a4a67442638143b4a29062a0426032a7908490b980a7b9b297b097b285a285b980b480a940a84082403240b097a097b1a4b0a4976492647483b573726342639062a042a73287318490b480a940a3403240a7b9b097a097926472634263a2538243814380439062b042a0426032a3418490a9403240a197a0979264b27372634263a253a04390438043906260327561a34184903240a7b9b397a197917490749764936492647463426371635163706391436143604340313240) = box11104_15_gram48_run96 :=
  run_from_eq row11104Orientation.signs 32 96 0x60b7b6a4b0a4b4a2a042a632b480a340b240a240b097a097a285b0a4a96497647483b4a2a632b6718731a7908490b980b480b180a940a840a340b240a2408240a7b9b097a097b0a4a67442638143b4a29062a0426032a7908490b980a7b9b297b097b285a285b980b480a940a84082403240b097a097b1a4b0a4976492647483b573726342639062a042a73287318490b480a940a3403240a7b9b097a097926472634263a2538243814380439062b042a0426032a3418490a9403240a197a0979264b27372634263a253a04390438043906260327561a34184903240a7b9b397a197917490749764936492647463426371635163706391436143604340313240 box11104_15_gram48_run0_eq (run_from_eq row11104Orientation.signs 32 64 0x60b7b6a4b0a4b4a2a042a632b480a340b240a240b097a097a285b0a4a96497647483b4a2a632b6718731a7908490b980b480b180a940a840a340b240a2408240a7b9b097a097b0a4a67442638143b4a29062a0426032a7908490b980a7b9b297b097b285a285b980b480a940a84082403240b097a097b1a4b0a4976492647483b573726342639062a042a73287318490b480a940a3403240a7b9b097a097926472634263a2538243814380439062b042a0426032a3418490a9403240a197a097 box11104_15_gram48_run32_eq (run_from_eq row11104Orientation.signs 32 32 0x60b7b6a4b0a4b4a2a042a632b480a340b240a240b097a097a285b0a4a96497647483b4a2a632b6718731a7908490b980b480b180a940a840a340b240a2408240a7b9b097a097b0a4a67442638143b4a29062a0426032a7908490b980a7b9b297b097b285a285b980b480a940a84082403240b097a097b1a4b0a4976492647483 box11104_15_gram48_run64_eq (box11104_15_gram48_run96_eq)))

def box11104_15_gram48 : Tree 12 := .close 128 0x60b7b6a4b0a4b4a2a042a632b480a340b240a240b097a097a285b0a4a96497647483b4a2a632b6718731a7908490b980b480b180a940a840a340b240a2408240a7b9b097a097b0a4a67442638143b4a29062a0426032a7908490b980a7b9b297b097b285a285b980b480a940a84082403240b097a097b1a4b0a4976492647483b573726342639062a042a73287318490b480a940a3403240a7b9b097a097926472634263a2538243814380439062b042a0426032a3418490a9403240a197a0979264b27372634263a253a04390438043906260327561a34184903240a7b9b397a197917490749764936492647463426371635163706391436143604340313240
private theorem box11104_15_gram48_checked : box11104_15_gram48.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram46_right = true :=
  Tree.checkToFrom_close_eq box11104_15_gram48_run (by decide +kernel)

def box11104_15_gram46 : Tree 12 := .split 18 0x849090629264426332404263603232407430936487637563426370639243604393626532 3 4 (96514241414089) box11104_15_gram47 box11104_15_gram48
private theorem box11104_15_gram46_checked : box11104_15_gram46.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram44_right = true :=
  Tree.checkToFrom_split_eq box11104_15_gram46_run box11104_15_gram46_left_eq box11104_15_gram46_right_eq box11104_15_gram47_checked box11104_15_gram48_checked

def box11104_15_gram44 : Tree 12 := .split 5 0xa2439243a34140313240 3 6 (40000726933122) box11104_15_gram45 box11104_15_gram46
private theorem box11104_15_gram44_checked : box11104_15_gram44.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram36_right = true :=
  Tree.checkToFrom_split_eq box11104_15_gram44_run box11104_15_gram44_left_eq box11104_15_gram44_right_eq box11104_15_gram45_checked box11104_15_gram46_checked

def box11104_15_gram36 : Tree 12 := .split 0 0x0 3 4 (86994545776877) box11104_15_gram37 box11104_15_gram44
theorem box11104_15_gram36_checked : box11104_15_gram36.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram35_left = true :=
  Tree.checkToFrom_split_eq box11104_15_gram36_run box11104_15_gram36_left_eq box11104_15_gram36_right_eq box11104_15_gram37_checked box11104_15_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
