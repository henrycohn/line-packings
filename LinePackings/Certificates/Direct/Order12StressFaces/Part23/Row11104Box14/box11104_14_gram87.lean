module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box14.Bounds

/-! # Gram checks for row 11104 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11104_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram59_right.bind (run row11104Orientation.signs 2 0x87635163))).map Grid.toRows)
private def box11104_14_gram87_run0 : Option (Grid 12) := box11104_14_gram87_run0Rows.map Grid.ofRows
private theorem box11104_14_gram87_run0_eq : (box11104_14_gram59_right.bind (run row11104Orientation.signs 2 0x87635163)) = box11104_14_gram87_run0 := by decide +kernel

private theorem box11104_14_gram87_run : box11104_14_gram59_right.bind (run row11104Orientation.signs 2 0x87635163) = box11104_14_gram87_run0 :=
  box11104_14_gram87_run0_eq

private def box11104_14_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram87_run0 0 0 3 4 (47975763900004) false).map Grid.toRows)
private def box11104_14_gram87_left : Option (Grid 12) := box11104_14_gram87_leftRows.map Grid.ofRows
private theorem box11104_14_gram87_left_eq : splitChild? row11104Orientation.signs box11104_14_gram87_run0 0 0 3 4 (47975763900004) false = box11104_14_gram87_left := by decide +kernel

private def box11104_14_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram87_run0 0 0 3 4 (47975763900004) true).map Grid.toRows)
private def box11104_14_gram87_right : Option (Grid 12) := box11104_14_gram87_rightRows.map Grid.ofRows
private theorem box11104_14_gram87_right_eq : splitChild? row11104Orientation.signs box11104_14_gram87_run0 0 0 3 4 (47975763900004) true = box11104_14_gram87_right := by decide +kernel

private def box11104_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram87_left.bind (run row11104Orientation.signs 3 0x324065434031))).map Grid.toRows)
private def box11104_14_gram88_run0 : Option (Grid 12) := box11104_14_gram88_run0Rows.map Grid.ofRows
private theorem box11104_14_gram88_run0_eq : (box11104_14_gram87_left.bind (run row11104Orientation.signs 3 0x324065434031)) = box11104_14_gram88_run0 := by decide +kernel

private theorem box11104_14_gram88_run : box11104_14_gram87_left.bind (run row11104Orientation.signs 3 0x324065434031) = box11104_14_gram88_run0 :=
  box11104_14_gram88_run0_eq

private def box11104_14_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram88_run0 0 0 3 6 (100864747701553) false).map Grid.toRows)
private def box11104_14_gram88_left : Option (Grid 12) := box11104_14_gram88_leftRows.map Grid.ofRows
private theorem box11104_14_gram88_left_eq : splitChild? row11104Orientation.signs box11104_14_gram88_run0 0 0 3 6 (100864747701553) false = box11104_14_gram88_left := by decide +kernel

private def box11104_14_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram88_run0 0 0 3 6 (100864747701553) true).map Grid.toRows)
private def box11104_14_gram88_right : Option (Grid 12) := box11104_14_gram88_rightRows.map Grid.ofRows
private theorem box11104_14_gram88_right_eq : splitChild? row11104Orientation.signs box11104_14_gram88_run0 0 0 3 6 (100864747701553) true = box11104_14_gram88_right := by decide +kernel

private def box11104_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram88_left.bind (run row11104Orientation.signs 4 0x7562876372637163))).map Grid.toRows)
private def box11104_14_gram89_run0 : Option (Grid 12) := box11104_14_gram89_run0Rows.map Grid.ofRows
private theorem box11104_14_gram89_run0_eq : (box11104_14_gram88_left.bind (run row11104Orientation.signs 4 0x7562876372637163)) = box11104_14_gram89_run0 := by decide +kernel

private theorem box11104_14_gram89_run : box11104_14_gram88_left.bind (run row11104Orientation.signs 4 0x7562876372637163) = box11104_14_gram89_run0 :=
  box11104_14_gram89_run0_eq

private def box11104_14_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram89_run0 0 0 3 4 (38377063079357) false).map Grid.toRows)
private def box11104_14_gram89_left : Option (Grid 12) := box11104_14_gram89_leftRows.map Grid.ofRows
private theorem box11104_14_gram89_left_eq : splitChild? row11104Orientation.signs box11104_14_gram89_run0 0 0 3 4 (38377063079357) false = box11104_14_gram89_left := by decide +kernel

private def box11104_14_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram89_run0 0 0 3 4 (38377063079357) true).map Grid.toRows)
private def box11104_14_gram89_right : Option (Grid 12) := box11104_14_gram89_rightRows.map Grid.ofRows
private theorem box11104_14_gram89_right_eq : splitChild? row11104Orientation.signs box11104_14_gram89_run0 0 0 3 4 (38377063079357) true = box11104_14_gram89_right := by decide +kernel

private def box11104_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram89_left.bind (run row11104Orientation.signs 10 0x7561a7b997647463716351636143904174314031))).map Grid.toRows)
private def box11104_14_gram90_run0 : Option (Grid 12) := box11104_14_gram90_run0Rows.map Grid.ofRows
private theorem box11104_14_gram90_run0_eq : (box11104_14_gram89_left.bind (run row11104Orientation.signs 10 0x7561a7b997647463716351636143904174314031)) = box11104_14_gram90_run0 := by decide +kernel

private theorem box11104_14_gram90_run : box11104_14_gram89_left.bind (run row11104Orientation.signs 10 0x7561a7b997647463716351636143904174314031) = box11104_14_gram90_run0 :=
  box11104_14_gram90_run0_eq

private def box11104_14_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram90_run0 0 0 3 6 (95715720169921) false).map Grid.toRows)
private def box11104_14_gram90_left : Option (Grid 12) := box11104_14_gram90_leftRows.map Grid.ofRows
private theorem box11104_14_gram90_left_eq : splitChild? row11104Orientation.signs box11104_14_gram90_run0 0 0 3 6 (95715720169921) false = box11104_14_gram90_left := by decide +kernel

private def box11104_14_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram90_run0 0 0 3 6 (95715720169921) true).map Grid.toRows)
private def box11104_14_gram90_right : Option (Grid 12) := box11104_14_gram90_rightRows.map Grid.ofRows
private theorem box11104_14_gram90_right_eq : splitChild? row11104Orientation.signs box11104_14_gram90_run0 0 0 3 6 (95715720169921) true = box11104_14_gram90_right := by decide +kernel

private def box11104_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram90_left.bind (run row11104Orientation.signs 31 0x54bab5979543506254bab5976573954354ba75b88763879086438043b497b593b4938493706395439043a7b9a3b9b397a376a67497649364756374636043))).map Grid.toRows)
private def box11104_14_gram91_run0 : Option (Grid 12) := box11104_14_gram91_run0Rows.map Grid.ofRows
private theorem box11104_14_gram91_run0_eq : (box11104_14_gram90_left.bind (run row11104Orientation.signs 31 0x54bab5979543506254bab5976573954354ba75b88763879086438043b497b593b4938493706395439043a7b9a3b9b397a376a67497649364756374636043)) = box11104_14_gram91_run0 := by decide +kernel

private theorem box11104_14_gram91_run : box11104_14_gram90_left.bind (run row11104Orientation.signs 31 0x54bab5979543506254bab5976573954354ba75b88763879086438043b497b593b4938493706395439043a7b9a3b9b397a376a67497649364756374636043) = box11104_14_gram91_run0 :=
  box11104_14_gram91_run0_eq

private def box11104_14_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram91_run0 0 0 3 4 (33577712669033) false).map Grid.toRows)
private def box11104_14_gram91_left : Option (Grid 12) := box11104_14_gram91_leftRows.map Grid.ofRows
private theorem box11104_14_gram91_left_eq : splitChild? row11104Orientation.signs box11104_14_gram91_run0 0 0 3 4 (33577712669033) false = box11104_14_gram91_left := by decide +kernel

private def box11104_14_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram91_run0 0 0 3 4 (33577712669033) true).map Grid.toRows)
private def box11104_14_gram91_right : Option (Grid 12) := box11104_14_gram91_rightRows.map Grid.ofRows
private theorem box11104_14_gram91_right_eq : splitChild? row11104Orientation.signs box11104_14_gram91_run0 0 0 3 4 (33577712669033) true = box11104_14_gram91_right := by decide +kernel

private def box11104_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram91_left.bind (run row11104Orientation.signs 32 0x6085657375635043536250626052653265715170324075b853b842763276718387637063864381438043504350626052b571657172515170217054ba75b853b8b1a451a4b574a164a15487938493b4837263a6435043506272613261a34160315170326054bab398b597b497b397a397b19797649364a154b483b183657375637463716351637063954365438143614360434031))).map Grid.toRows)
private def box11104_14_gram92_run0 : Option (Grid 12) := box11104_14_gram92_run0Rows.map Grid.ofRows
private theorem box11104_14_gram92_run0_eq : (box11104_14_gram91_left.bind (run row11104Orientation.signs 32 0x6085657375635043536250626052653265715170324075b853b842763276718387637063864381438043504350626052b571657172515170217054ba75b853b8b1a451a4b574a164a15487938493b4837263a6435043506272613261a34160315170326054bab398b597b497b397a397b19797649364a154b483b183657375637463716351637063954365438143614360434031)) = box11104_14_gram92_run0 := by decide +kernel

private def box11104_14_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram92_run0.bind (run row11104Orientation.signs 32 0x6085657375635043536250626052653265715170324075b853b842763276718387637063864381438043504350626052b571657172515170217054ba75b853b8b1a451a4b574a164a15487938493b4837263a643))).map Grid.toRows)
private def box11104_14_gram92_run32 : Option (Grid 12) := box11104_14_gram92_run32Rows.map Grid.ofRows
private theorem box11104_14_gram92_run32_eq : (box11104_14_gram92_run0.bind (run row11104Orientation.signs 32 0x6085657375635043536250626052653265715170324075b853b842763276718387637063864381438043504350626052b571657172515170217054ba75b853b8b1a451a4b574a164a15487938493b4837263a643)) = box11104_14_gram92_run32 := by decide +kernel

private def box11104_14_gram92_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram92_run32.bind (run row11104Orientation.signs 10 0x6085657375635043536250626052653265715170))).map Grid.toRows)
private def box11104_14_gram92_run64 : Option (Grid 12) := box11104_14_gram92_run64Rows.map Grid.ofRows
private theorem box11104_14_gram92_run64_eq : (box11104_14_gram92_run32.bind (run row11104Orientation.signs 10 0x6085657375635043536250626052653265715170)) = box11104_14_gram92_run64 := by decide +kernel

private theorem box11104_14_gram92_run : box11104_14_gram91_left.bind (run row11104Orientation.signs 74 0x6085657375635043536250626052653265715170324075b853b842763276718387637063864381438043504350626052b571657172515170217054ba75b853b8b1a451a4b574a164a15487938493b4837263a6435043506272613261a34160315170326054bab398b597b497b397a397b19797649364a154b483b183657375637463716351637063954365438143614360434031) = box11104_14_gram92_run64 :=
  run_from_eq row11104Orientation.signs 32 42 0x6085657375635043536250626052653265715170324075b853b842763276718387637063864381438043504350626052b571657172515170217054ba75b853b8b1a451a4b574a164a15487938493b4837263a6435043506272613261a34160315170326054bab398b597b497b397a397b19797649364a154b483b183657375637463716351637063954365438143614360434031 box11104_14_gram92_run0_eq (run_from_eq row11104Orientation.signs 32 10 0x6085657375635043536250626052653265715170324075b853b842763276718387637063864381438043504350626052b571657172515170217054ba75b853b8b1a451a4b574a164a15487938493b4837263a643 box11104_14_gram92_run32_eq (box11104_14_gram92_run64_eq))

def box11104_14_gram92 : Tree 12 := .close 74 0x6085657375635043536250626052653265715170324075b853b842763276718387637063864381438043504350626052b571657172515170217054ba75b853b8b1a451a4b574a164a15487938493b4837263a6435043506272613261a34160315170326054bab398b597b497b397a397b19797649364a154b483b183657375637463716351637063954365438143614360434031
private theorem box11104_14_gram92_checked : box11104_14_gram92.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram91_left = true :=
  Tree.checkToFrom_close_eq box11104_14_gram92_run (by decide +kernel)

private def box11104_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram91_right.bind (run row11104Orientation.signs 24 0x30646053405350435362506260526532324054ba53b8b398b597b4979764936465737563746395436543604350434031))).map Grid.toRows)
private def box11104_14_gram93_run0 : Option (Grid 12) := box11104_14_gram93_run0Rows.map Grid.ofRows
private theorem box11104_14_gram93_run0_eq : (box11104_14_gram91_right.bind (run row11104Orientation.signs 24 0x30646053405350435362506260526532324054ba53b8b398b597b4979764936465737563746395436543604350434031)) = box11104_14_gram93_run0 := by decide +kernel

private theorem box11104_14_gram93_run : box11104_14_gram91_right.bind (run row11104Orientation.signs 24 0x30646053405350435362506260526532324054ba53b8b398b597b4979764936465737563746395436543604350434031) = box11104_14_gram93_run0 :=
  box11104_14_gram93_run0_eq

def box11104_14_gram93 : Tree 12 := .close 24 0x30646053405350435362506260526532324054ba53b8b398b597b4979764936465737563746395436543604350434031
private theorem box11104_14_gram93_checked : box11104_14_gram93.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram91_right = true :=
  Tree.checkToFrom_close_eq box11104_14_gram93_run (by decide +kernel)

def box11104_14_gram91 : Tree 12 := .split 31 0x54bab5979543506254bab5976573954354ba75b88763879086438043b497b593b4938493706395439043a7b9a3b9b397a376a67497649364756374636043 3 4 (33577712669033) box11104_14_gram92 box11104_14_gram93
private theorem box11104_14_gram91_checked : box11104_14_gram91.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram90_left = true :=
  Tree.checkToFrom_split_eq box11104_14_gram91_run box11104_14_gram91_left_eq box11104_14_gram91_right_eq box11104_14_gram92_checked box11104_14_gram93_checked

private def box11104_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram90_right.bind (run row11104Orientation.signs 32 0x321021b7b1973276b2a5b1a4a164a254a15454a372637163a643a2437251a34151702170b450534061303210b09742763276b0a5a1547063406350435062605272515170217054ba53b8a0975164b57365737563726370634063504350626052321054ba53b83265b57365735043217054ba75b887938763726371638643726187903210b497a3976194b593b49384939583b4839543914390432170a7b9b398b397a376a67497649364756374637263706365436043))).map Grid.toRows)
private def box11104_14_gram94_run0 : Option (Grid 12) := box11104_14_gram94_run0Rows.map Grid.ofRows
private theorem box11104_14_gram94_run0_eq : (box11104_14_gram90_right.bind (run row11104Orientation.signs 32 0x321021b7b1973276b2a5b1a4a164a254a15454a372637163a643a2437251a34151702170b450534061303210b09742763276b0a5a1547063406350435062605272515170217054ba53b8a0975164b57365737563726370634063504350626052321054ba53b83265b57365735043217054ba75b887938763726371638643726187903210b497a3976194b593b49384939583b4839543914390432170a7b9b398b397a376a67497649364756374637263706365436043)) = box11104_14_gram94_run0 := by decide +kernel

private def box11104_14_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram94_run0.bind (run row11104Orientation.signs 32 0x321021b7b1973276b2a5b1a4a164a254a15454a372637163a643a2437251a34151702170b450534061303210b09742763276b0a5a1547063406350435062605272515170217054ba53b8a0975164b57365737563726370634063504350626052321054ba53b83265b57365735043217054ba75b88793))).map Grid.toRows)
private def box11104_14_gram94_run32 : Option (Grid 12) := box11104_14_gram94_run32Rows.map Grid.ofRows
private theorem box11104_14_gram94_run32_eq : (box11104_14_gram94_run0.bind (run row11104Orientation.signs 32 0x321021b7b1973276b2a5b1a4a164a254a15454a372637163a643a2437251a34151702170b450534061303210b09742763276b0a5a1547063406350435062605272515170217054ba53b8a0975164b57365737563726370634063504350626052321054ba53b83265b57365735043217054ba75b88793)) = box11104_14_gram94_run32 := by decide +kernel

private def box11104_14_gram94_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram94_run32.bind (run row11104Orientation.signs 27 0x321021b7b1973276b2a5b1a4a164a254a15454a372637163a643a2437251a34151702170b450534061303210b09742763276b0a5a154))).map Grid.toRows)
private def box11104_14_gram94_run64 : Option (Grid 12) := box11104_14_gram94_run64Rows.map Grid.ofRows
private theorem box11104_14_gram94_run64_eq : (box11104_14_gram94_run32.bind (run row11104Orientation.signs 27 0x321021b7b1973276b2a5b1a4a164a254a15454a372637163a643a2437251a34151702170b450534061303210b09742763276b0a5a154)) = box11104_14_gram94_run64 := by decide +kernel

private theorem box11104_14_gram94_run : box11104_14_gram90_right.bind (run row11104Orientation.signs 91 0x321021b7b1973276b2a5b1a4a164a254a15454a372637163a643a2437251a34151702170b450534061303210b09742763276b0a5a1547063406350435062605272515170217054ba53b8a0975164b57365737563726370634063504350626052321054ba53b83265b57365735043217054ba75b887938763726371638643726187903210b497a3976194b593b49384939583b4839543914390432170a7b9b398b397a376a67497649364756374637263706365436043) = box11104_14_gram94_run64 :=
  run_from_eq row11104Orientation.signs 32 59 0x321021b7b1973276b2a5b1a4a164a254a15454a372637163a643a2437251a34151702170b450534061303210b09742763276b0a5a1547063406350435062605272515170217054ba53b8a0975164b57365737563726370634063504350626052321054ba53b83265b57365735043217054ba75b887938763726371638643726187903210b497a3976194b593b49384939583b4839543914390432170a7b9b398b397a376a67497649364756374637263706365436043 box11104_14_gram94_run0_eq (run_from_eq row11104Orientation.signs 32 27 0x321021b7b1973276b2a5b1a4a164a254a15454a372637163a643a2437251a34151702170b450534061303210b09742763276b0a5a1547063406350435062605272515170217054ba53b8a0975164b57365737563726370634063504350626052321054ba53b83265b57365735043217054ba75b88793 box11104_14_gram94_run32_eq (box11104_14_gram94_run64_eq))

def box11104_14_gram94 : Tree 12 := .close 91 0x321021b7b1973276b2a5b1a4a164a254a15454a372637163a643a2437251a34151702170b450534061303210b09742763276b0a5a1547063406350435062605272515170217054ba53b8a0975164b57365737563726370634063504350626052321054ba53b83265b57365735043217054ba75b887938763726371638643726187903210b497a3976194b593b49384939583b4839543914390432170a7b9b398b397a376a67497649364756374637263706365436043
private theorem box11104_14_gram94_checked : box11104_14_gram94.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram90_right = true :=
  Tree.checkToFrom_close_eq box11104_14_gram94_run (by decide +kernel)

def box11104_14_gram90 : Tree 12 := .split 10 0x7561a7b997647463716351636143904174314031 3 6 (95715720169921) box11104_14_gram91 box11104_14_gram94
private theorem box11104_14_gram90_checked : box11104_14_gram90.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram89_left = true :=
  Tree.checkToFrom_split_eq box11104_14_gram90_run box11104_14_gram90_left_eq box11104_14_gram90_right_eq box11104_14_gram91_checked box11104_14_gram94_checked

private def box11104_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram89_right.bind (run row11104Orientation.signs 32 0x764374b2b472b43272b9b2a5a254a24354baa397a375b483b5738490a3b975b8b497b297a376a674b56387539243b490a7b9b397b0979764b673b2737563746372634263904390626532756132407430b3989364b073706361436043a3414031))).map Grid.toRows)
private def box11104_14_gram95_run0 : Option (Grid 12) := box11104_14_gram95_run0Rows.map Grid.ofRows
private theorem box11104_14_gram95_run0_eq : (box11104_14_gram89_right.bind (run row11104Orientation.signs 32 0x764374b2b472b43272b9b2a5a254a24354baa397a375b483b5738490a3b975b8b497b297a376a674b56387539243b490a7b9b397b0979764b673b2737563746372634263904390626532756132407430b3989364b073706361436043a3414031)) = box11104_14_gram95_run0 := by decide +kernel

private def box11104_14_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram95_run0.bind (run row11104Orientation.signs 16 0x764374b2b472b43272b9b2a5a254a24354baa397a375b483b5738490a3b975b8))).map Grid.toRows)
private def box11104_14_gram95_run32 : Option (Grid 12) := box11104_14_gram95_run32Rows.map Grid.ofRows
private theorem box11104_14_gram95_run32_eq : (box11104_14_gram95_run0.bind (run row11104Orientation.signs 16 0x764374b2b472b43272b9b2a5a254a24354baa397a375b483b5738490a3b975b8)) = box11104_14_gram95_run32 := by decide +kernel

private theorem box11104_14_gram95_run : box11104_14_gram89_right.bind (run row11104Orientation.signs 48 0x764374b2b472b43272b9b2a5a254a24354baa397a375b483b5738490a3b975b8b497b297a376a674b56387539243b490a7b9b397b0979764b673b2737563746372634263904390626532756132407430b3989364b073706361436043a3414031) = box11104_14_gram95_run32 :=
  run_from_eq row11104Orientation.signs 32 16 0x764374b2b472b43272b9b2a5a254a24354baa397a375b483b5738490a3b975b8b497b297a376a674b56387539243b490a7b9b397b0979764b673b2737563746372634263904390626532756132407430b3989364b073706361436043a3414031 box11104_14_gram95_run0_eq (box11104_14_gram95_run32_eq)

def box11104_14_gram95 : Tree 12 := .close 48 0x764374b2b472b43272b9b2a5a254a24354baa397a375b483b5738490a3b975b8b497b297a376a674b56387539243b490a7b9b397b0979764b673b2737563746372634263904390626532756132407430b3989364b073706361436043a3414031
private theorem box11104_14_gram95_checked : box11104_14_gram95.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram89_right = true :=
  Tree.checkToFrom_close_eq box11104_14_gram95_run (by decide +kernel)

def box11104_14_gram89 : Tree 12 := .split 4 0x7562876372637163 3 4 (38377063079357) box11104_14_gram90 box11104_14_gram95
private theorem box11104_14_gram89_checked : box11104_14_gram89.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram88_left = true :=
  Tree.checkToFrom_split_eq box11104_14_gram89_run box11104_14_gram89_left_eq box11104_14_gram89_right_eq box11104_14_gram90_checked box11104_14_gram95_checked

private def box11104_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram88_right.bind (run row11104Orientation.signs 17 0x75b8b57375b88753746575637561b59395437562b398936487637263716351636543))).map Grid.toRows)
private def box11104_14_gram96_run0 : Option (Grid 12) := box11104_14_gram96_run0Rows.map Grid.ofRows
private theorem box11104_14_gram96_run0_eq : (box11104_14_gram88_right.bind (run row11104Orientation.signs 17 0x75b8b57375b88753746575637561b59395437562b398936487637263716351636543)) = box11104_14_gram96_run0 := by decide +kernel

private theorem box11104_14_gram96_run : box11104_14_gram88_right.bind (run row11104Orientation.signs 17 0x75b8b57375b88753746575637561b59395437562b398936487637263716351636543) = box11104_14_gram96_run0 :=
  box11104_14_gram96_run0_eq

private def box11104_14_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram96_run0 0 0 3 4 (38377063079357) false).map Grid.toRows)
private def box11104_14_gram96_left : Option (Grid 12) := box11104_14_gram96_leftRows.map Grid.ofRows
private theorem box11104_14_gram96_left_eq : splitChild? row11104Orientation.signs box11104_14_gram96_run0 0 0 3 4 (38377063079357) false = box11104_14_gram96_left := by decide +kernel

private def box11104_14_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram96_run0 0 0 3 4 (38377063079357) true).map Grid.toRows)
private def box11104_14_gram96_right : Option (Grid 12) := box11104_14_gram96_rightRows.map Grid.ofRows
private theorem box11104_14_gram96_right_eq : splitChild? row11104Orientation.signs box11104_14_gram96_run0 0 0 3 4 (38377063079357) true = box11104_14_gram96_right := by decide +kernel

private def box11104_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram96_left.bind (run row11104Orientation.signs 15 0x75b88753756353b88493b573756353b8b398b39797649364b57374636543))).map Grid.toRows)
private def box11104_14_gram97_run0 : Option (Grid 12) := box11104_14_gram97_run0Rows.map Grid.ofRows
private theorem box11104_14_gram97_run0_eq : (box11104_14_gram96_left.bind (run row11104Orientation.signs 15 0x75b88753756353b88493b573756353b8b398b39797649364b57374636543)) = box11104_14_gram97_run0 := by decide +kernel

private theorem box11104_14_gram97_run : box11104_14_gram96_left.bind (run row11104Orientation.signs 15 0x75b88753756353b88493b573756353b8b398b39797649364b57374636543) = box11104_14_gram97_run0 :=
  box11104_14_gram97_run0_eq

private def box11104_14_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram97_run0 0 0 3 6 (106013775233185) false).map Grid.toRows)
private def box11104_14_gram97_left : Option (Grid 12) := box11104_14_gram97_leftRows.map Grid.ofRows
private theorem box11104_14_gram97_left_eq : splitChild? row11104Orientation.signs box11104_14_gram97_run0 0 0 3 6 (106013775233185) false = box11104_14_gram97_left := by decide +kernel

private def box11104_14_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram97_run0 0 0 3 6 (106013775233185) true).map Grid.toRows)
private def box11104_14_gram97_right : Option (Grid 12) := box11104_14_gram97_rightRows.map Grid.ofRows
private theorem box11104_14_gram97_right_eq : splitChild? row11104Orientation.signs box11104_14_gram97_run0 0 0 3 6 (106013775233185) true = box11104_14_gram97_right := by decide +kernel

private def box11104_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram97_left.bind (run row11104Orientation.signs 26 0x40535043506254ba53b8b386b476b376b685b5736573864375b887938493b483b673756353b8b39797649364b573876374636043))).map Grid.toRows)
private def box11104_14_gram98_run0 : Option (Grid 12) := box11104_14_gram98_run0Rows.map Grid.ofRows
private theorem box11104_14_gram98_run0_eq : (box11104_14_gram97_left.bind (run row11104Orientation.signs 26 0x40535043506254ba53b8b386b476b376b685b5736573864375b887938493b483b673756353b8b39797649364b573876374636043)) = box11104_14_gram98_run0 := by decide +kernel

private theorem box11104_14_gram98_run : box11104_14_gram97_left.bind (run row11104Orientation.signs 26 0x40535043506254ba53b8b386b476b376b685b5736573864375b887938493b483b673756353b8b39797649364b573876374636043) = box11104_14_gram98_run0 :=
  box11104_14_gram98_run0_eq

def box11104_14_gram98 : Tree 12 := .close 26 0x40535043506254ba53b8b386b476b376b685b5736573864375b887938493b483b673756353b8b39797649364b573876374636043
private theorem box11104_14_gram98_checked : box11104_14_gram98.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram97_left = true :=
  Tree.checkToFrom_close_eq box11104_14_gram98_run (by decide +kernel)

private def box11104_14_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram97_right.bind (run row11104Orientation.signs 24 0x53b853b7b386b376b685b673b57365737563864375b853b8b398b397976493648793b573876375638463746386436543))).map Grid.toRows)
private def box11104_14_gram99_run0 : Option (Grid 12) := box11104_14_gram99_run0Rows.map Grid.ofRows
private theorem box11104_14_gram99_run0_eq : (box11104_14_gram97_right.bind (run row11104Orientation.signs 24 0x53b853b7b386b376b685b673b57365737563864375b853b8b398b397976493648793b573876375638463746386436543)) = box11104_14_gram99_run0 := by decide +kernel

private theorem box11104_14_gram99_run : box11104_14_gram97_right.bind (run row11104Orientation.signs 24 0x53b853b7b386b376b685b673b57365737563864375b853b8b398b397976493648793b573876375638463746386436543) = box11104_14_gram99_run0 :=
  box11104_14_gram99_run0_eq

def box11104_14_gram99 : Tree 12 := .close 24 0x53b853b7b386b376b685b673b57365737563864375b853b8b398b397976493648793b573876375638463746386436543
private theorem box11104_14_gram99_checked : box11104_14_gram99.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram97_right = true :=
  Tree.checkToFrom_close_eq box11104_14_gram99_run (by decide +kernel)

def box11104_14_gram97 : Tree 12 := .split 15 0x75b88753756353b88493b573756353b8b398b39797649364b57374636543 3 6 (106013775233185) box11104_14_gram98 box11104_14_gram99
private theorem box11104_14_gram97_checked : box11104_14_gram97.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram96_left = true :=
  Tree.checkToFrom_split_eq box11104_14_gram97_run box11104_14_gram97_left_eq box11104_14_gram97_right_eq box11104_14_gram98_checked box11104_14_gram99_checked

private def box11104_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram96_right.bind (run row11104Orientation.signs 24 0x32b7b2a5a25454a3b57372634263a2435432a3413240a3b953b8b398b397a197a376a674976493643264b57374634031))).map Grid.toRows)
private def box11104_14_gram100_run0 : Option (Grid 12) := box11104_14_gram100_run0Rows.map Grid.ofRows
private theorem box11104_14_gram100_run0_eq : (box11104_14_gram96_right.bind (run row11104Orientation.signs 24 0x32b7b2a5a25454a3b57372634263a2435432a3413240a3b953b8b398b397a197a376a674976493643264b57374634031)) = box11104_14_gram100_run0 := by decide +kernel

private theorem box11104_14_gram100_run : box11104_14_gram96_right.bind (run row11104Orientation.signs 24 0x32b7b2a5a25454a3b57372634263a2435432a3413240a3b953b8b398b397a197a376a674976493643264b57374634031) = box11104_14_gram100_run0 :=
  box11104_14_gram100_run0_eq

def box11104_14_gram100 : Tree 12 := .close 24 0x32b7b2a5a25454a3b57372634263a2435432a3413240a3b953b8b398b397a197a376a674976493643264b57374634031
private theorem box11104_14_gram100_checked : box11104_14_gram100.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram96_right = true :=
  Tree.checkToFrom_close_eq box11104_14_gram100_run (by decide +kernel)

def box11104_14_gram96 : Tree 12 := .split 17 0x75b8b57375b88753746575637561b59395437562b398936487637263716351636543 3 4 (38377063079357) box11104_14_gram97 box11104_14_gram100
private theorem box11104_14_gram96_checked : box11104_14_gram96.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram88_right = true :=
  Tree.checkToFrom_split_eq box11104_14_gram96_run box11104_14_gram96_left_eq box11104_14_gram96_right_eq box11104_14_gram97_checked box11104_14_gram100_checked

def box11104_14_gram88 : Tree 12 := .split 3 0x324065434031 3 6 (100864747701553) box11104_14_gram89 box11104_14_gram96
private theorem box11104_14_gram88_checked : box11104_14_gram88.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram87_left = true :=
  Tree.checkToFrom_split_eq box11104_14_gram88_run box11104_14_gram88_left_eq box11104_14_gram88_right_eq box11104_14_gram89_checked box11104_14_gram96_checked

private def box11104_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram87_right.bind (run row11104Orientation.signs 32 0x75b8875380438490b540b09775637063804360426532b4908490b09742637063906260427432752132407520b0989264b483b273b073726342632163706392439043504360323240b3989364846354636543604390414031))).map Grid.toRows)
private def box11104_14_gram101_run0 : Option (Grid 12) := box11104_14_gram101_run0Rows.map Grid.ofRows
private theorem box11104_14_gram101_run0_eq : (box11104_14_gram87_right.bind (run row11104Orientation.signs 32 0x75b8875380438490b540b09775637063804360426532b4908490b09742637063906260427432752132407520b0989264b483b273b073726342632163706392439043504360323240b3989364846354636543604390414031)) = box11104_14_gram101_run0 := by decide +kernel

private def box11104_14_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram101_run0.bind (run row11104Orientation.signs 12 0x75b8875380438490b540b09775637063804360426532b490))).map Grid.toRows)
private def box11104_14_gram101_run32 : Option (Grid 12) := box11104_14_gram101_run32Rows.map Grid.ofRows
private theorem box11104_14_gram101_run32_eq : (box11104_14_gram101_run0.bind (run row11104Orientation.signs 12 0x75b8875380438490b540b09775637063804360426532b490)) = box11104_14_gram101_run32 := by decide +kernel

private theorem box11104_14_gram101_run : box11104_14_gram87_right.bind (run row11104Orientation.signs 44 0x75b8875380438490b540b09775637063804360426532b4908490b09742637063906260427432752132407520b0989264b483b273b073726342632163706392439043504360323240b3989364846354636543604390414031) = box11104_14_gram101_run32 :=
  run_from_eq row11104Orientation.signs 32 12 0x75b8875380438490b540b09775637063804360426532b4908490b09742637063906260427432752132407520b0989264b483b273b073726342632163706392439043504360323240b3989364846354636543604390414031 box11104_14_gram101_run0_eq (box11104_14_gram101_run32_eq)

private def box11104_14_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram101_run32 0 0 3 6 (100864747701553) false).map Grid.toRows)
private def box11104_14_gram101_left : Option (Grid 12) := box11104_14_gram101_leftRows.map Grid.ofRows
private theorem box11104_14_gram101_left_eq : splitChild? row11104Orientation.signs box11104_14_gram101_run32 0 0 3 6 (100864747701553) false = box11104_14_gram101_left := by decide +kernel

private def box11104_14_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram101_run32 0 0 3 6 (100864747701553) true).map Grid.toRows)
private def box11104_14_gram101_right : Option (Grid 12) := box11104_14_gram101_rightRows.map Grid.ofRows
private theorem box11104_14_gram101_right_eq : splitChild? row11104Orientation.signs box11104_14_gram101_run32 0 0 3 6 (100864747701553) true = box11104_14_gram101_right := by decide +kernel

private def box11104_14_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram101_left.bind (run row11104Orientation.signs 32 0xb386b685b57386438043849075b8b386b685b573875386438043849075b88043849080439062603184909264b5738763756342636143804360439062653260318490))).map Grid.toRows)
private def box11104_14_gram102_run0 : Option (Grid 12) := box11104_14_gram102_run0Rows.map Grid.ofRows
private theorem box11104_14_gram102_run0_eq : (box11104_14_gram101_left.bind (run row11104Orientation.signs 32 0xb386b685b57386438043849075b8b386b685b573875386438043849075b88043849080439062603184909264b5738763756342636143804360439062653260318490)) = box11104_14_gram102_run0 := by decide +kernel

private def box11104_14_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram102_run0.bind (run row11104Orientation.signs 1 0xb386))).map Grid.toRows)
private def box11104_14_gram102_run32 : Option (Grid 12) := box11104_14_gram102_run32Rows.map Grid.ofRows
private theorem box11104_14_gram102_run32_eq : (box11104_14_gram102_run0.bind (run row11104Orientation.signs 1 0xb386)) = box11104_14_gram102_run32 := by decide +kernel

private theorem box11104_14_gram102_run : box11104_14_gram101_left.bind (run row11104Orientation.signs 33 0xb386b685b57386438043849075b8b386b685b573875386438043849075b88043849080439062603184909264b5738763756342636143804360439062653260318490) = box11104_14_gram102_run32 :=
  run_from_eq row11104Orientation.signs 32 1 0xb386b685b57386438043849075b8b386b685b573875386438043849075b88043849080439062603184909264b5738763756342636143804360439062653260318490 box11104_14_gram102_run0_eq (box11104_14_gram102_run32_eq)

private def box11104_14_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram102_run32 0 0 3 4 (57574464720651) false).map Grid.toRows)
private def box11104_14_gram102_left : Option (Grid 12) := box11104_14_gram102_leftRows.map Grid.ofRows
private theorem box11104_14_gram102_left_eq : splitChild? row11104Orientation.signs box11104_14_gram102_run32 0 0 3 4 (57574464720651) false = box11104_14_gram102_left := by decide +kernel

private def box11104_14_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram102_run32 0 0 3 4 (57574464720651) true).map Grid.toRows)
private def box11104_14_gram102_right : Option (Grid 12) := box11104_14_gram102_rightRows.map Grid.ofRows
private theorem box11104_14_gram102_right_eq : splitChild? row11104Orientation.signs box11104_14_gram102_run32 0 0 3 4 (57574464720651) true = box11104_14_gram102_right := by decide +kernel

private def box11104_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram102_left.bind (run row11104Orientation.signs 32 0xb683b653b543b472b372b34265325432324054ba72b953b8b497b397b297b386b476b685b2859764936492643264b483b5737563746372634263864382436532403184903240))).map Grid.toRows)
private def box11104_14_gram103_run0 : Option (Grid 12) := box11104_14_gram103_run0Rows.map Grid.ofRows
private theorem box11104_14_gram103_run0_eq : (box11104_14_gram102_left.bind (run row11104Orientation.signs 32 0xb683b653b543b472b372b34265325432324054ba72b953b8b497b397b297b386b476b685b2859764936492643264b483b5737563746372634263864382436532403184903240)) = box11104_14_gram103_run0 := by decide +kernel

private def box11104_14_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram103_run0.bind (run row11104Orientation.signs 3 0xb683b653b543))).map Grid.toRows)
private def box11104_14_gram103_run32 : Option (Grid 12) := box11104_14_gram103_run32Rows.map Grid.ofRows
private theorem box11104_14_gram103_run32_eq : (box11104_14_gram103_run0.bind (run row11104Orientation.signs 3 0xb683b653b543)) = box11104_14_gram103_run32 := by decide +kernel

private theorem box11104_14_gram103_run : box11104_14_gram102_left.bind (run row11104Orientation.signs 35 0xb683b653b543b472b372b34265325432324054ba72b953b8b497b397b297b386b476b685b2859764936492643264b483b5737563746372634263864382436532403184903240) = box11104_14_gram103_run32 :=
  run_from_eq row11104Orientation.signs 32 3 0xb683b653b543b472b372b34265325432324054ba72b953b8b497b397b297b386b476b685b2859764936492643264b483b5737563746372634263864382436532403184903240 box11104_14_gram103_run0_eq (box11104_14_gram103_run32_eq)

def box11104_14_gram103 : Tree 12 := .close 35 0xb683b653b543b472b372b34265325432324054ba72b953b8b497b397b297b386b476b685b2859764936492643264b483b5737563746372634263864382436532403184903240
private theorem box11104_14_gram103_checked : box11104_14_gram103.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram102_left = true :=
  Tree.checkToFrom_close_eq box11104_14_gram103_run (by decide +kernel)

private def box11104_14_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram102_right.bind (run row11104Orientation.signs 28 0xb172b152b142b432b13271325132213072b932b7b297b386b376b685b285976492643264b483b57384637463726342638643824384903240))).map Grid.toRows)
private def box11104_14_gram104_run0 : Option (Grid 12) := box11104_14_gram104_run0Rows.map Grid.ofRows
private theorem box11104_14_gram104_run0_eq : (box11104_14_gram102_right.bind (run row11104Orientation.signs 28 0xb172b152b142b432b13271325132213072b932b7b297b386b376b685b285976492643264b483b57384637463726342638643824384903240)) = box11104_14_gram104_run0 := by decide +kernel

private theorem box11104_14_gram104_run : box11104_14_gram102_right.bind (run row11104Orientation.signs 28 0xb172b152b142b432b13271325132213072b932b7b297b386b376b685b285976492643264b483b57384637463726342638643824384903240) = box11104_14_gram104_run0 :=
  box11104_14_gram104_run0_eq

def box11104_14_gram104 : Tree 12 := .close 28 0xb172b152b142b432b13271325132213072b932b7b297b386b376b685b285976492643264b483b57384637463726342638643824384903240
private theorem box11104_14_gram104_checked : box11104_14_gram104.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram102_right = true :=
  Tree.checkToFrom_close_eq box11104_14_gram104_run (by decide +kernel)

def box11104_14_gram102 : Tree 12 := .split 33 0xb386b685b57386438043849075b8b386b685b573875386438043849075b88043849080439062603184909264b5738763756342636143804360439062653260318490 3 4 (57574464720651) box11104_14_gram103 box11104_14_gram104
private theorem box11104_14_gram102_checked : box11104_14_gram102.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram101_left = true :=
  Tree.checkToFrom_split_eq box11104_14_gram102_run box11104_14_gram102_left_eq box11104_14_gram102_right_eq box11104_14_gram103_checked box11104_14_gram104_checked

private def box11104_14_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram101_right.bind (run row11104Orientation.signs 32 0x21b7b176b685b2856194b183b673b5737563726386438243914321439172b1426532713282314321b4908490213075b8b398b28593643264b483b183b573876375638463726342638163824390626532603260318490))).map Grid.toRows)
private def box11104_14_gram105_run0 : Option (Grid 12) := box11104_14_gram105_run0Rows.map Grid.ofRows
private theorem box11104_14_gram105_run0_eq : (box11104_14_gram101_right.bind (run row11104Orientation.signs 32 0x21b7b176b685b2856194b183b673b5737563726386438243914321439172b1426532713282314321b4908490213075b8b398b28593643264b483b183b573876375638463726342638163824390626532603260318490)) = box11104_14_gram105_run0 := by decide +kernel

private def box11104_14_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram105_run0.bind (run row11104Orientation.signs 11 0x21b7b176b685b2856194b183b673b573756372638643))).map Grid.toRows)
private def box11104_14_gram105_run32 : Option (Grid 12) := box11104_14_gram105_run32Rows.map Grid.ofRows
private theorem box11104_14_gram105_run32_eq : (box11104_14_gram105_run0.bind (run row11104Orientation.signs 11 0x21b7b176b685b2856194b183b673b573756372638643)) = box11104_14_gram105_run32 := by decide +kernel

private theorem box11104_14_gram105_run : box11104_14_gram101_right.bind (run row11104Orientation.signs 43 0x21b7b176b685b2856194b183b673b5737563726386438243914321439172b1426532713282314321b4908490213075b8b398b28593643264b483b183b573876375638463726342638163824390626532603260318490) = box11104_14_gram105_run32 :=
  run_from_eq row11104Orientation.signs 32 11 0x21b7b176b685b2856194b183b673b5737563726386438243914321439172b1426532713282314321b4908490213075b8b398b28593643264b483b183b573876375638463726342638163824390626532603260318490 box11104_14_gram105_run0_eq (box11104_14_gram105_run32_eq)

def box11104_14_gram105 : Tree 12 := .close 43 0x21b7b176b685b2856194b183b673b5737563726386438243914321439172b1426532713282314321b4908490213075b8b398b28593643264b483b183b573876375638463726342638163824390626532603260318490
private theorem box11104_14_gram105_checked : box11104_14_gram105.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram101_right = true :=
  Tree.checkToFrom_close_eq box11104_14_gram105_run (by decide +kernel)

def box11104_14_gram101 : Tree 12 := .split 44 0x75b8875380438490b540b09775637063804360426532b4908490b09742637063906260427432752132407520b0989264b483b273b073726342632163706392439043504360323240b3989364846354636543604390414031 3 6 (100864747701553) box11104_14_gram102 box11104_14_gram105
private theorem box11104_14_gram101_checked : box11104_14_gram101.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram87_right = true :=
  Tree.checkToFrom_split_eq box11104_14_gram101_run box11104_14_gram101_left_eq box11104_14_gram101_right_eq box11104_14_gram102_checked box11104_14_gram105_checked

def box11104_14_gram87 : Tree 12 := .split 2 0x87635163 3 4 (47975763900004) box11104_14_gram88 box11104_14_gram101
theorem box11104_14_gram87_checked : box11104_14_gram87.checkToFrom row11104Orientation.signs (fun _ => false) box11104_14_gram59_right = true :=
  Tree.checkToFrom_split_eq box11104_14_gram87_run box11104_14_gram87_left_eq box11104_14_gram87_right_eq box11104_14_gram88_checked box11104_14_gram101_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
