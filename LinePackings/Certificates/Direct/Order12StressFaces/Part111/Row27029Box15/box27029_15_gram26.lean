module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box15.Bounds

/-! # Gram checks for row 27029 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram25_left.bind (run row27029Orientation.signs 2 0xa053a3b8))).map Grid.toRows)
private def box27029_15_gram26_run0 : Option (Grid 12) := box27029_15_gram26_run0Rows.map Grid.ofRows
private theorem box27029_15_gram26_run0_eq : (box27029_15_gram25_left.bind (run row27029Orientation.signs 2 0xa053a3b8)) = box27029_15_gram26_run0 := by decide +kernel

private theorem box27029_15_gram26_run : box27029_15_gram25_left.bind (run row27029Orientation.signs 2 0xa053a3b8) = box27029_15_gram26_run0 :=
  box27029_15_gram26_run0_eq

private def box27029_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram26_run0 0 0 1 11 (109499246756312) false).map Grid.toRows)
private def box27029_15_gram26_left : Option (Grid 12) := box27029_15_gram26_leftRows.map Grid.ofRows
private theorem box27029_15_gram26_left_eq : splitChild? row27029Orientation.signs box27029_15_gram26_run0 0 0 1 11 (109499246756312) false = box27029_15_gram26_left := by decide +kernel

private def box27029_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram26_run0 0 0 1 11 (109499246756312) true).map Grid.toRows)
private def box27029_15_gram26_right : Option (Grid 12) := box27029_15_gram26_rightRows.map Grid.ofRows
private theorem box27029_15_gram26_right_eq : splitChild? row27029Orientation.signs box27029_15_gram26_run0 0 0 1 11 (109499246756312) true = box27029_15_gram26_right := by decide +kernel

private def box27029_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram26_left.bind (run row27029Orientation.signs 2 0xa051a1b5))).map Grid.toRows)
private def box27029_15_gram27_run0 : Option (Grid 12) := box27029_15_gram27_run0Rows.map Grid.ofRows
private theorem box27029_15_gram27_run0_eq : (box27029_15_gram26_left.bind (run row27029Orientation.signs 2 0xa051a1b5)) = box27029_15_gram27_run0 := by decide +kernel

private theorem box27029_15_gram27_run : box27029_15_gram26_left.bind (run row27029Orientation.signs 2 0xa051a1b5) = box27029_15_gram27_run0 :=
  box27029_15_gram27_run0_eq

private def box27029_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram27_run0 0 0 3 11 (-78836956046633) false).map Grid.toRows)
private def box27029_15_gram27_left : Option (Grid 12) := box27029_15_gram27_leftRows.map Grid.ofRows
private theorem box27029_15_gram27_left_eq : splitChild? row27029Orientation.signs box27029_15_gram27_run0 0 0 3 11 (-78836956046633) false = box27029_15_gram27_left := by decide +kernel

private def box27029_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram27_run0 0 0 3 11 (-78836956046633) true).map Grid.toRows)
private def box27029_15_gram27_right : Option (Grid 12) := box27029_15_gram27_rightRows.map Grid.ofRows
private theorem box27029_15_gram27_right_eq : splitChild? row27029Orientation.signs box27029_15_gram27_run0 0 0 3 11 (-78836956046633) true = box27029_15_gram27_right := by decide +kernel

private def box27029_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram27_left.bind (run row27029Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box27029_15_gram28_run0 : Option (Grid 12) := box27029_15_gram28_run0Rows.map Grid.ofRows
private theorem box27029_15_gram28_run0_eq : (box27029_15_gram27_left.bind (run row27029Orientation.signs 1 0xa3b8)) = box27029_15_gram28_run0 := by decide +kernel

private theorem box27029_15_gram28_run : box27029_15_gram27_left.bind (run row27029Orientation.signs 1 0xa3b8) = box27029_15_gram28_run0 :=
  box27029_15_gram28_run0_eq

private def box27029_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram28_run0 0 0 1 11 (99479285666999) false).map Grid.toRows)
private def box27029_15_gram28_left : Option (Grid 12) := box27029_15_gram28_leftRows.map Grid.ofRows
private theorem box27029_15_gram28_left_eq : splitChild? row27029Orientation.signs box27029_15_gram28_run0 0 0 1 11 (99479285666999) false = box27029_15_gram28_left := by decide +kernel

private def box27029_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram28_run0 0 0 1 11 (99479285666999) true).map Grid.toRows)
private def box27029_15_gram28_right : Option (Grid 12) := box27029_15_gram28_rightRows.map Grid.ofRows
private theorem box27029_15_gram28_right_eq : splitChild? row27029Orientation.signs box27029_15_gram28_run0 0 0 1 11 (99479285666999) true = box27029_15_gram28_right := by decide +kernel

private def box27029_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram28_left.bind (run row27029Orientation.signs 8 0xa0b1b451b0515431541053b150b1b031))).map Grid.toRows)
private def box27029_15_gram29_run0 : Option (Grid 12) := box27029_15_gram29_run0Rows.map Grid.ofRows
private theorem box27029_15_gram29_run0_eq : (box27029_15_gram28_left.bind (run row27029Orientation.signs 8 0xa0b1b451b0515431541053b150b1b031)) = box27029_15_gram29_run0 := by decide +kernel

private theorem box27029_15_gram29_run : box27029_15_gram28_left.bind (run row27029Orientation.signs 8 0xa0b1b451b0515431541053b150b1b031) = box27029_15_gram29_run0 :=
  box27029_15_gram29_run0_eq

private def box27029_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram29_run0 0 0 3 11 (-86997053395471) false).map Grid.toRows)
private def box27029_15_gram29_left : Option (Grid 12) := box27029_15_gram29_leftRows.map Grid.ofRows
private theorem box27029_15_gram29_left_eq : splitChild? row27029Orientation.signs box27029_15_gram29_run0 0 0 3 11 (-86997053395471) false = box27029_15_gram29_left := by decide +kernel

private def box27029_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram29_run0 0 0 3 11 (-86997053395471) true).map Grid.toRows)
private def box27029_15_gram29_right : Option (Grid 12) := box27029_15_gram29_rightRows.map Grid.ofRows
private theorem box27029_15_gram29_right_eq : splitChild? row27029Orientation.signs box27029_15_gram29_run0 0 0 3 11 (-86997053395471) true = box27029_15_gram29_right := by decide +kernel

private def box27029_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram29_left.bind (run row27029Orientation.signs 21 0xa043a0b1a341a4b8a3b8a1b584b3a053ba4350b1b431b031a4b0b4a0a3b8b053a05353b150b1b431b031))).map Grid.toRows)
private def box27029_15_gram30_run0 : Option (Grid 12) := box27029_15_gram30_run0Rows.map Grid.ofRows
private theorem box27029_15_gram30_run0_eq : (box27029_15_gram29_left.bind (run row27029Orientation.signs 21 0xa043a0b1a341a4b8a3b8a1b584b3a053ba4350b1b431b031a4b0b4a0a3b8b053a05353b150b1b431b031)) = box27029_15_gram30_run0 := by decide +kernel

private theorem box27029_15_gram30_run : box27029_15_gram29_left.bind (run row27029Orientation.signs 21 0xa043a0b1a341a4b8a3b8a1b584b3a053ba4350b1b431b031a4b0b4a0a3b8b053a05353b150b1b431b031) = box27029_15_gram30_run0 :=
  box27029_15_gram30_run0_eq

def box27029_15_gram30 : Tree 12 := .close 21 0xa043a0b1a341a4b8a3b8a1b584b3a053ba4350b1b431b031a4b0b4a0a3b8b053a05353b150b1b431b031
private theorem box27029_15_gram30_checked : box27029_15_gram30.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram29_left = true :=
  Tree.checkToFrom_close_eq box27029_15_gram30_run (by decide +kernel)

private def box27029_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram29_right.bind (run row27029Orientation.signs 22 0xba43a3b8ba75a875a3b485b3b753b7818541a3417341a4b874b874a5a4b384b354b381b3b75354b153b1b431))).map Grid.toRows)
private def box27029_15_gram31_run0 : Option (Grid 12) := box27029_15_gram31_run0Rows.map Grid.ofRows
private theorem box27029_15_gram31_run0_eq : (box27029_15_gram29_right.bind (run row27029Orientation.signs 22 0xba43a3b8ba75a875a3b485b3b753b7818541a3417341a4b874b874a5a4b384b354b381b3b75354b153b1b431)) = box27029_15_gram31_run0 := by decide +kernel

private theorem box27029_15_gram31_run : box27029_15_gram29_right.bind (run row27029Orientation.signs 22 0xba43a3b8ba75a875a3b485b3b753b7818541a3417341a4b874b874a5a4b384b354b381b3b75354b153b1b431) = box27029_15_gram31_run0 :=
  box27029_15_gram31_run0_eq

def box27029_15_gram31 : Tree 12 := .close 22 0xba43a3b8ba75a875a3b485b3b753b7818541a3417341a4b874b874a5a4b384b354b381b3b75354b153b1b431
private theorem box27029_15_gram31_checked : box27029_15_gram31.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram29_right = true :=
  Tree.checkToFrom_close_eq box27029_15_gram31_run (by decide +kernel)

def box27029_15_gram29 : Tree 12 := .split 8 0xa0b1b451b0515431541053b150b1b031 3 11 (-86997053395471) box27029_15_gram30 box27029_15_gram31
private theorem box27029_15_gram29_checked : box27029_15_gram29.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram28_left = true :=
  Tree.checkToFrom_split_eq box27029_15_gram29_run box27029_15_gram29_left_eq box27029_15_gram29_right_eq box27029_15_gram30_checked box27029_15_gram31_checked

private def box27029_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram28_right.bind (run row27029Orientation.signs 5 0xa0b150b1b781b051b031))).map Grid.toRows)
private def box27029_15_gram32_run0 : Option (Grid 12) := box27029_15_gram32_run0Rows.map Grid.ofRows
private theorem box27029_15_gram32_run0_eq : (box27029_15_gram28_right.bind (run row27029Orientation.signs 5 0xa0b150b1b781b051b031)) = box27029_15_gram32_run0 := by decide +kernel

private theorem box27029_15_gram32_run : box27029_15_gram28_right.bind (run row27029Orientation.signs 5 0xa0b150b1b781b051b031) = box27029_15_gram32_run0 :=
  box27029_15_gram32_run0_eq

private def box27029_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram32_run0 0 0 3 11 (-86997053395471) false).map Grid.toRows)
private def box27029_15_gram32_left : Option (Grid 12) := box27029_15_gram32_leftRows.map Grid.ofRows
private theorem box27029_15_gram32_left_eq : splitChild? row27029Orientation.signs box27029_15_gram32_run0 0 0 3 11 (-86997053395471) false = box27029_15_gram32_left := by decide +kernel

private def box27029_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram32_run0 0 0 3 11 (-86997053395471) true).map Grid.toRows)
private def box27029_15_gram32_right : Option (Grid 12) := box27029_15_gram32_rightRows.map Grid.ofRows
private theorem box27029_15_gram32_right_eq : splitChild? row27029Orientation.signs box27029_15_gram32_run0 0 0 3 11 (-86997053395471) true = box27029_15_gram32_right := by decide +kernel

private def box27029_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram32_left.bind (run row27029Orientation.signs 12 0xb076b7a5ba43a341a4b0b4a0a053b4515410a3b8b043b431))).map Grid.toRows)
private def box27029_15_gram33_run0 : Option (Grid 12) := box27029_15_gram33_run0Rows.map Grid.ofRows
private theorem box27029_15_gram33_run0_eq : (box27029_15_gram32_left.bind (run row27029Orientation.signs 12 0xb076b7a5ba43a341a4b0b4a0a053b4515410a3b8b043b431)) = box27029_15_gram33_run0 := by decide +kernel

private theorem box27029_15_gram33_run : box27029_15_gram32_left.bind (run row27029Orientation.signs 12 0xb076b7a5ba43a341a4b0b4a0a053b4515410a3b8b043b431) = box27029_15_gram33_run0 :=
  box27029_15_gram33_run0_eq

def box27029_15_gram33 : Tree 12 := .close 12 0xb076b7a5ba43a341a4b0b4a0a053b4515410a3b8b043b431
private theorem box27029_15_gram33_checked : box27029_15_gram33.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram32_left = true :=
  Tree.checkToFrom_close_eq box27029_15_gram33_run (by decide +kernel)

private def box27029_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram32_right.bind (run row27029Orientation.signs 25 0xa184a4b384b3b4a3a143a341a4b8a3b8a1b5ba43a341b431b410a4b384b3b031a4b0b4a0b410a3b8b053a053b04353b1b431))).map Grid.toRows)
private def box27029_15_gram34_run0 : Option (Grid 12) := box27029_15_gram34_run0Rows.map Grid.ofRows
private theorem box27029_15_gram34_run0_eq : (box27029_15_gram32_right.bind (run row27029Orientation.signs 25 0xa184a4b384b3b4a3a143a341a4b8a3b8a1b5ba43a341b431b410a4b384b3b031a4b0b4a0b410a3b8b053a053b04353b1b431)) = box27029_15_gram34_run0 := by decide +kernel

private theorem box27029_15_gram34_run : box27029_15_gram32_right.bind (run row27029Orientation.signs 25 0xa184a4b384b3b4a3a143a341a4b8a3b8a1b5ba43a341b431b410a4b384b3b031a4b0b4a0b410a3b8b053a053b04353b1b431) = box27029_15_gram34_run0 :=
  box27029_15_gram34_run0_eq

def box27029_15_gram34 : Tree 12 := .close 25 0xa184a4b384b3b4a3a143a341a4b8a3b8a1b5ba43a341b431b410a4b384b3b031a4b0b4a0b410a3b8b053a053b04353b1b431
private theorem box27029_15_gram34_checked : box27029_15_gram34.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box27029_15_gram34_run (by decide +kernel)

def box27029_15_gram32 : Tree 12 := .split 5 0xa0b150b1b781b051b031 3 11 (-86997053395471) box27029_15_gram33 box27029_15_gram34
private theorem box27029_15_gram32_checked : box27029_15_gram32.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box27029_15_gram32_run box27029_15_gram32_left_eq box27029_15_gram32_right_eq box27029_15_gram33_checked box27029_15_gram34_checked

def box27029_15_gram28 : Tree 12 := .split 1 0xa3b8 1 11 (99479285666999) box27029_15_gram29 box27029_15_gram32
private theorem box27029_15_gram28_checked : box27029_15_gram28.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram27_left = true :=
  Tree.checkToFrom_split_eq box27029_15_gram28_run box27029_15_gram28_left_eq box27029_15_gram28_right_eq box27029_15_gram29_checked box27029_15_gram32_checked

private theorem box27029_15_gram35_run : box27029_15_gram27_right.bind (run row27029Orientation.signs 0 0x0) = box27029_15_gram27_right :=
  run_from_zero row27029Orientation.signs 0 box27029_15_gram27_right

private def box27029_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram27_right 0 0 1 11 (99479285666999) false).map Grid.toRows)
private def box27029_15_gram35_left : Option (Grid 12) := box27029_15_gram35_leftRows.map Grid.ofRows
private theorem box27029_15_gram35_left_eq : splitChild? row27029Orientation.signs box27029_15_gram27_right 0 0 1 11 (99479285666999) false = box27029_15_gram35_left := by decide +kernel

private def box27029_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram27_right 0 0 1 11 (99479285666999) true).map Grid.toRows)
private def box27029_15_gram35_right : Option (Grid 12) := box27029_15_gram35_rightRows.map Grid.ofRows
private theorem box27029_15_gram35_right_eq : splitChild? row27029Orientation.signs box27029_15_gram27_right 0 0 1 11 (99479285666999) true = box27029_15_gram35_right := by decide +kernel

private def box27029_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram35_left.bind (run row27029Orientation.signs 32 0x54a0a4905410a0945094a4b395a3a0539062935260b15021213054103210a3b8619797a5ba75a394935495a3b75392539143935232b1a0b17621502161b021b054103210a3b86197b29697a573a5ba7560b4a39493549054b9a395a3b953b75392539143906293527621502121b05410321064a9a3b86197b29697a573a5ba75a394a6b3b9a395a3b953b7539253914393527621502161b021b06197b29697a573a563b460b4a394b9a395a3b953925391439352764276b132b14231321064a94295a6b361b395a361b021b042a9b29663b4b9a3b953a2539253321064a9a3b49354a6b395a395baa3b8ba75a175a3b463b493547481b751a34121b095ba64a9a4b874b871b574a5ba7593b4a4b384b354b1b781a451b251b431b410541021b581b3605253b150b1b751b451b031))).map Grid.toRows)
private def box27029_15_gram36_run0 : Option (Grid 12) := box27029_15_gram36_run0Rows.map Grid.ofRows
private theorem box27029_15_gram36_run0_eq : (box27029_15_gram35_left.bind (run row27029Orientation.signs 32 0x54a0a4905410a0945094a4b395a3a0539062935260b15021213054103210a3b8619797a5ba75a394935495a3b75392539143935232b1a0b17621502161b021b054103210a3b86197b29697a573a5ba7560b4a39493549054b9a395a3b953b75392539143906293527621502121b05410321064a9a3b86197b29697a573a5ba75a394a6b3b9a395a3b953b7539253914393527621502161b021b06197b29697a573a563b460b4a394b9a395a3b953925391439352764276b132b14231321064a94295a6b361b395a361b021b042a9b29663b4b9a3b953a2539253321064a9a3b49354a6b395a395baa3b8ba75a175a3b463b493547481b751a34121b095ba64a9a4b874b871b574a5ba7593b4a4b384b354b1b781a451b251b431b410541021b581b3605253b150b1b751b451b031)) = box27029_15_gram36_run0 := by decide +kernel

private def box27029_15_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram36_run0.bind (run row27029Orientation.signs 32 0x54a0a4905410a0945094a4b395a3a0539062935260b15021213054103210a3b8619797a5ba75a394935495a3b75392539143935232b1a0b17621502161b021b054103210a3b86197b29697a573a5ba7560b4a39493549054b9a395a3b953b75392539143906293527621502121b05410321064a9a3b86197b29697a573a5ba75a394a6b3b9a395a3b953b7539253914393527621502161b021b06197b29697a573a563b460b4a394b9a395a3b953925391439352764276b132b14231321064a94295a6b361b395a361b021b042a9b29663b4b9a3b953a2539253321064a9a3b49354a6b395a395baa3b8ba75a175))).map Grid.toRows)
private def box27029_15_gram36_run32 : Option (Grid 12) := box27029_15_gram36_run32Rows.map Grid.ofRows
private theorem box27029_15_gram36_run32_eq : (box27029_15_gram36_run0.bind (run row27029Orientation.signs 32 0x54a0a4905410a0945094a4b395a3a0539062935260b15021213054103210a3b8619797a5ba75a394935495a3b75392539143935232b1a0b17621502161b021b054103210a3b86197b29697a573a5ba7560b4a39493549054b9a395a3b953b75392539143906293527621502121b05410321064a9a3b86197b29697a573a5ba75a394a6b3b9a395a3b953b7539253914393527621502161b021b06197b29697a573a563b460b4a394b9a395a3b953925391439352764276b132b14231321064a94295a6b361b395a361b021b042a9b29663b4b9a3b953a2539253321064a9a3b49354a6b395a395baa3b8ba75a175)) = box27029_15_gram36_run32 := by decide +kernel

private def box27029_15_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram36_run32.bind (run row27029Orientation.signs 32 0x54a0a4905410a0945094a4b395a3a0539062935260b15021213054103210a3b8619797a5ba75a394935495a3b75392539143935232b1a0b17621502161b021b054103210a3b86197b29697a573a5ba7560b4a39493549054b9a395a3b953b75392539143906293527621502121b05410321064a9a3b86197b29697a573a5ba75a394a6b3b9a395a3b953b7539253914393527621502161b021b06197b29697a573a563b460b4a394b9a395a3b953))).map Grid.toRows)
private def box27029_15_gram36_run64 : Option (Grid 12) := box27029_15_gram36_run64Rows.map Grid.ofRows
private theorem box27029_15_gram36_run64_eq : (box27029_15_gram36_run32.bind (run row27029Orientation.signs 32 0x54a0a4905410a0945094a4b395a3a0539062935260b15021213054103210a3b8619797a5ba75a394935495a3b75392539143935232b1a0b17621502161b021b054103210a3b86197b29697a573a5ba7560b4a39493549054b9a395a3b953b75392539143906293527621502121b05410321064a9a3b86197b29697a573a5ba75a394a6b3b9a395a3b953b7539253914393527621502161b021b06197b29697a573a563b460b4a394b9a395a3b953)) = box27029_15_gram36_run64 := by decide +kernel

private def box27029_15_gram36_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram36_run64.bind (run row27029Orientation.signs 32 0x54a0a4905410a0945094a4b395a3a0539062935260b15021213054103210a3b8619797a5ba75a394935495a3b75392539143935232b1a0b17621502161b021b054103210a3b86197b29697a573a5ba7560b4a39493549054b9a395a3b953b75392539143906293527621502121b0))).map Grid.toRows)
private def box27029_15_gram36_run96 : Option (Grid 12) := box27029_15_gram36_run96Rows.map Grid.ofRows
private theorem box27029_15_gram36_run96_eq : (box27029_15_gram36_run64.bind (run row27029Orientation.signs 32 0x54a0a4905410a0945094a4b395a3a0539062935260b15021213054103210a3b8619797a5ba75a394935495a3b75392539143935232b1a0b17621502161b021b054103210a3b86197b29697a573a5ba7560b4a39493549054b9a395a3b953b75392539143906293527621502121b0)) = box27029_15_gram36_run96 := by decide +kernel

private def box27029_15_gram36_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram36_run96.bind (run row27029Orientation.signs 23 0x54a0a4905410a0945094a4b395a3a0539062935260b15021213054103210a3b8619797a5ba75a394935495a3b753))).map Grid.toRows)
private def box27029_15_gram36_run128 : Option (Grid 12) := box27029_15_gram36_run128Rows.map Grid.ofRows
private theorem box27029_15_gram36_run128_eq : (box27029_15_gram36_run96.bind (run row27029Orientation.signs 23 0x54a0a4905410a0945094a4b395a3a0539062935260b15021213054103210a3b8619797a5ba75a394935495a3b753)) = box27029_15_gram36_run128 := by decide +kernel

private theorem box27029_15_gram36_run : box27029_15_gram35_left.bind (run row27029Orientation.signs 151 0x54a0a4905410a0945094a4b395a3a0539062935260b15021213054103210a3b8619797a5ba75a394935495a3b75392539143935232b1a0b17621502161b021b054103210a3b86197b29697a573a5ba7560b4a39493549054b9a395a3b953b75392539143906293527621502121b05410321064a9a3b86197b29697a573a5ba75a394a6b3b9a395a3b953b7539253914393527621502161b021b06197b29697a573a563b460b4a394b9a395a3b953925391439352764276b132b14231321064a94295a6b361b395a361b021b042a9b29663b4b9a3b953a2539253321064a9a3b49354a6b395a395baa3b8ba75a175a3b463b493547481b751a34121b095ba64a9a4b874b871b574a5ba7593b4a4b384b354b1b781a451b251b431b410541021b581b3605253b150b1b751b451b031) = box27029_15_gram36_run128 :=
  run_from_eq row27029Orientation.signs 32 119 0x54a0a4905410a0945094a4b395a3a0539062935260b15021213054103210a3b8619797a5ba75a394935495a3b75392539143935232b1a0b17621502161b021b054103210a3b86197b29697a573a5ba7560b4a39493549054b9a395a3b953b75392539143906293527621502121b05410321064a9a3b86197b29697a573a5ba75a394a6b3b9a395a3b953b7539253914393527621502161b021b06197b29697a573a563b460b4a394b9a395a3b953925391439352764276b132b14231321064a94295a6b361b395a361b021b042a9b29663b4b9a3b953a2539253321064a9a3b49354a6b395a395baa3b8ba75a175a3b463b493547481b751a34121b095ba64a9a4b874b871b574a5ba7593b4a4b384b354b1b781a451b251b431b410541021b581b3605253b150b1b751b451b031 box27029_15_gram36_run0_eq (run_from_eq row27029Orientation.signs 32 87 0x54a0a4905410a0945094a4b395a3a0539062935260b15021213054103210a3b8619797a5ba75a394935495a3b75392539143935232b1a0b17621502161b021b054103210a3b86197b29697a573a5ba7560b4a39493549054b9a395a3b953b75392539143906293527621502121b05410321064a9a3b86197b29697a573a5ba75a394a6b3b9a395a3b953b7539253914393527621502161b021b06197b29697a573a563b460b4a394b9a395a3b953925391439352764276b132b14231321064a94295a6b361b395a361b021b042a9b29663b4b9a3b953a2539253321064a9a3b49354a6b395a395baa3b8ba75a175 box27029_15_gram36_run32_eq (run_from_eq row27029Orientation.signs 32 55 0x54a0a4905410a0945094a4b395a3a0539062935260b15021213054103210a3b8619797a5ba75a394935495a3b75392539143935232b1a0b17621502161b021b054103210a3b86197b29697a573a5ba7560b4a39493549054b9a395a3b953b75392539143906293527621502121b05410321064a9a3b86197b29697a573a5ba75a394a6b3b9a395a3b953b7539253914393527621502161b021b06197b29697a573a563b460b4a394b9a395a3b953 box27029_15_gram36_run64_eq (run_from_eq row27029Orientation.signs 32 23 0x54a0a4905410a0945094a4b395a3a0539062935260b15021213054103210a3b8619797a5ba75a394935495a3b75392539143935232b1a0b17621502161b021b054103210a3b86197b29697a573a5ba7560b4a39493549054b9a395a3b953b75392539143906293527621502121b0 box27029_15_gram36_run96_eq (box27029_15_gram36_run128_eq))))

def box27029_15_gram36 : Tree 12 := .close 151 0x54a0a4905410a0945094a4b395a3a0539062935260b15021213054103210a3b8619797a5ba75a394935495a3b75392539143935232b1a0b17621502161b021b054103210a3b86197b29697a573a5ba7560b4a39493549054b9a395a3b953b75392539143906293527621502121b05410321064a9a3b86197b29697a573a5ba75a394a6b3b9a395a3b953b7539253914393527621502161b021b06197b29697a573a563b460b4a394b9a395a3b953925391439352764276b132b14231321064a94295a6b361b395a361b021b042a9b29663b4b9a3b953a2539253321064a9a3b49354a6b395a395baa3b8ba75a175a3b463b493547481b751a34121b095ba64a9a4b874b871b574a5ba7593b4a4b384b354b1b781a451b251b431b410541021b581b3605253b150b1b751b451b031
private theorem box27029_15_gram36_checked : box27029_15_gram36.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram35_left = true :=
  Tree.checkToFrom_close_eq box27029_15_gram36_run (by decide +kernel)

private def box27029_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram35_right.bind (run row27029Orientation.signs 11 0xa341a4b884b3b431b410b053b451b0515041543153b1))).map Grid.toRows)
private def box27029_15_gram37_run0 : Option (Grid 12) := box27029_15_gram37_run0Rows.map Grid.ofRows
private theorem box27029_15_gram37_run0_eq : (box27029_15_gram35_right.bind (run row27029Orientation.signs 11 0xa341a4b884b3b431b410b053b451b0515041543153b1)) = box27029_15_gram37_run0 := by decide +kernel

private theorem box27029_15_gram37_run : box27029_15_gram35_right.bind (run row27029Orientation.signs 11 0xa341a4b884b3b431b410b053b451b0515041543153b1) = box27029_15_gram37_run0 :=
  box27029_15_gram37_run0_eq

private def box27029_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram37_run0 0 0 3 11 (-70676858697795) false).map Grid.toRows)
private def box27029_15_gram37_left : Option (Grid 12) := box27029_15_gram37_leftRows.map Grid.ofRows
private theorem box27029_15_gram37_left_eq : splitChild? row27029Orientation.signs box27029_15_gram37_run0 0 0 3 11 (-70676858697795) false = box27029_15_gram37_left := by decide +kernel

private def box27029_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram37_run0 0 0 3 11 (-70676858697795) true).map Grid.toRows)
private def box27029_15_gram37_right : Option (Grid 12) := box27029_15_gram37_rightRows.map Grid.ofRows
private theorem box27029_15_gram37_right_eq : splitChild? row27029Orientation.signs box27029_15_gram37_run0 0 0 3 11 (-70676858697795) true = box27029_15_gram37_right := by decide +kernel

private def box27029_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram37_left.bind (run row27029Orientation.signs 15 0xba43a3b8ba75a87585b3b783b753854173a5a3b484b354b354b153b1b431))).map Grid.toRows)
private def box27029_15_gram38_run0 : Option (Grid 12) := box27029_15_gram38_run0Rows.map Grid.ofRows
private theorem box27029_15_gram38_run0_eq : (box27029_15_gram37_left.bind (run row27029Orientation.signs 15 0xba43a3b8ba75a87585b3b783b753854173a5a3b484b354b354b153b1b431)) = box27029_15_gram38_run0 := by decide +kernel

private theorem box27029_15_gram38_run : box27029_15_gram37_left.bind (run row27029Orientation.signs 15 0xba43a3b8ba75a87585b3b783b753854173a5a3b484b354b354b153b1b431) = box27029_15_gram38_run0 :=
  box27029_15_gram38_run0_eq

def box27029_15_gram38 : Tree 12 := .close 15 0xba43a3b8ba75a87585b3b783b753854173a5a3b484b354b354b153b1b431
private theorem box27029_15_gram38_checked : box27029_15_gram38.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram37_left = true :=
  Tree.checkToFrom_close_eq box27029_15_gram38_run (by decide +kernel)

private def box27029_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram37_right.bind (run row27029Orientation.signs 32 0xa05454a3a0435041549090b6a3b460b49054a4b3b9a395a3a053905364a9a3b8ba75a875a3b4935485b395a3ba53b753904385b1b78173a5a3b493b495a454b381b3854354b153b150b1b431b031))).map Grid.toRows)
private def box27029_15_gram39_run0 : Option (Grid 12) := box27029_15_gram39_run0Rows.map Grid.ofRows
private theorem box27029_15_gram39_run0_eq : (box27029_15_gram37_right.bind (run row27029Orientation.signs 32 0xa05454a3a0435041549090b6a3b460b49054a4b3b9a395a3a053905364a9a3b8ba75a875a3b4935485b395a3ba53b753904385b1b78173a5a3b493b495a454b381b3854354b153b150b1b431b031)) = box27029_15_gram39_run0 := by decide +kernel

private def box27029_15_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram39_run0.bind (run row27029Orientation.signs 7 0xa05454a3a0435041549090b6a3b4))).map Grid.toRows)
private def box27029_15_gram39_run32 : Option (Grid 12) := box27029_15_gram39_run32Rows.map Grid.ofRows
private theorem box27029_15_gram39_run32_eq : (box27029_15_gram39_run0.bind (run row27029Orientation.signs 7 0xa05454a3a0435041549090b6a3b4)) = box27029_15_gram39_run32 := by decide +kernel

private theorem box27029_15_gram39_run : box27029_15_gram37_right.bind (run row27029Orientation.signs 39 0xa05454a3a0435041549090b6a3b460b49054a4b3b9a395a3a053905364a9a3b8ba75a875a3b4935485b395a3ba53b753904385b1b78173a5a3b493b495a454b381b3854354b153b150b1b431b031) = box27029_15_gram39_run32 :=
  run_from_eq row27029Orientation.signs 32 7 0xa05454a3a0435041549090b6a3b460b49054a4b3b9a395a3a053905364a9a3b8ba75a875a3b4935485b395a3ba53b753904385b1b78173a5a3b493b495a454b381b3854354b153b150b1b431b031 box27029_15_gram39_run0_eq (box27029_15_gram39_run32_eq)

def box27029_15_gram39 : Tree 12 := .close 39 0xa05454a3a0435041549090b6a3b460b49054a4b3b9a395a3a053905364a9a3b8ba75a875a3b4935485b395a3ba53b753904385b1b78173a5a3b493b495a454b381b3854354b153b150b1b431b031
private theorem box27029_15_gram39_checked : box27029_15_gram39.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram37_right = true :=
  Tree.checkToFrom_close_eq box27029_15_gram39_run (by decide +kernel)

def box27029_15_gram37 : Tree 12 := .split 11 0xa341a4b884b3b431b410b053b451b0515041543153b1 3 11 (-70676858697795) box27029_15_gram38 box27029_15_gram39
private theorem box27029_15_gram37_checked : box27029_15_gram37.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram35_right = true :=
  Tree.checkToFrom_split_eq box27029_15_gram37_run box27029_15_gram37_left_eq box27029_15_gram37_right_eq box27029_15_gram38_checked box27029_15_gram39_checked

def box27029_15_gram35 : Tree 12 := .split 0 0x0 1 11 (99479285666999) box27029_15_gram36 box27029_15_gram37
private theorem box27029_15_gram35_checked : box27029_15_gram35.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram27_right = true :=
  Tree.checkToFrom_split_eq box27029_15_gram35_run box27029_15_gram35_left_eq box27029_15_gram35_right_eq box27029_15_gram36_checked box27029_15_gram37_checked

def box27029_15_gram27 : Tree 12 := .split 2 0xa051a1b5 3 11 (-78836956046633) box27029_15_gram28 box27029_15_gram35
private theorem box27029_15_gram27_checked : box27029_15_gram27.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram26_left = true :=
  Tree.checkToFrom_split_eq box27029_15_gram27_run box27029_15_gram27_left_eq box27029_15_gram27_right_eq box27029_15_gram28_checked box27029_15_gram35_checked

private def box27029_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram26_right.bind (run row27029Orientation.signs 2 0xb781b051))).map Grid.toRows)
private def box27029_15_gram40_run0 : Option (Grid 12) := box27029_15_gram40_run0Rows.map Grid.ofRows
private theorem box27029_15_gram40_run0_eq : (box27029_15_gram26_right.bind (run row27029Orientation.signs 2 0xb781b051)) = box27029_15_gram40_run0 := by decide +kernel

private theorem box27029_15_gram40_run : box27029_15_gram26_right.bind (run row27029Orientation.signs 2 0xb781b051) = box27029_15_gram40_run0 :=
  box27029_15_gram40_run0_eq

private def box27029_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram40_run0 0 0 3 11 (-78836956046633) false).map Grid.toRows)
private def box27029_15_gram40_left : Option (Grid 12) := box27029_15_gram40_leftRows.map Grid.ofRows
private theorem box27029_15_gram40_left_eq : splitChild? row27029Orientation.signs box27029_15_gram40_run0 0 0 3 11 (-78836956046633) false = box27029_15_gram40_left := by decide +kernel

private def box27029_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram40_run0 0 0 3 11 (-78836956046633) true).map Grid.toRows)
private def box27029_15_gram40_right : Option (Grid 12) := box27029_15_gram40_rightRows.map Grid.ofRows
private theorem box27029_15_gram40_right_eq : splitChild? row27029Orientation.signs box27029_15_gram40_run0 0 0 3 11 (-78836956046633) true = box27029_15_gram40_right := by decide +kernel

private def box27029_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram40_left.bind (run row27029Orientation.signs 3 0xa053a051a3b8))).map Grid.toRows)
private def box27029_15_gram41_run0 : Option (Grid 12) := box27029_15_gram41_run0Rows.map Grid.ofRows
private theorem box27029_15_gram41_run0_eq : (box27029_15_gram40_left.bind (run row27029Orientation.signs 3 0xa053a051a3b8)) = box27029_15_gram41_run0 := by decide +kernel

private theorem box27029_15_gram41_run : box27029_15_gram40_left.bind (run row27029Orientation.signs 3 0xa053a051a3b8) = box27029_15_gram41_run0 :=
  box27029_15_gram41_run0_eq

private def box27029_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram41_run0 0 0 1 11 (119519207845625) false).map Grid.toRows)
private def box27029_15_gram41_left : Option (Grid 12) := box27029_15_gram41_leftRows.map Grid.ofRows
private theorem box27029_15_gram41_left_eq : splitChild? row27029Orientation.signs box27029_15_gram41_run0 0 0 1 11 (119519207845625) false = box27029_15_gram41_left := by decide +kernel

private def box27029_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram41_run0 0 0 1 11 (119519207845625) true).map Grid.toRows)
private def box27029_15_gram41_right : Option (Grid 12) := box27029_15_gram41_rightRows.map Grid.ofRows
private theorem box27029_15_gram41_right_eq : splitChild? row27029Orientation.signs box27029_15_gram41_run0 0 0 1 11 (119519207845625) true = box27029_15_gram41_right := by decide +kernel

private def box27029_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram41_left.bind (run row27029Orientation.signs 8 0xb451a341a4b05410a1b550b1b431b031))).map Grid.toRows)
private def box27029_15_gram42_run0 : Option (Grid 12) := box27029_15_gram42_run0Rows.map Grid.ofRows
private theorem box27029_15_gram42_run0_eq : (box27029_15_gram41_left.bind (run row27029Orientation.signs 8 0xb451a341a4b05410a1b550b1b431b031)) = box27029_15_gram42_run0 := by decide +kernel

private theorem box27029_15_gram42_run : box27029_15_gram41_left.bind (run row27029Orientation.signs 8 0xb451a341a4b05410a1b550b1b431b031) = box27029_15_gram42_run0 :=
  box27029_15_gram42_run0_eq

private def box27029_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram42_run0 0 0 3 11 (-86997053395471) false).map Grid.toRows)
private def box27029_15_gram42_left : Option (Grid 12) := box27029_15_gram42_leftRows.map Grid.ofRows
private theorem box27029_15_gram42_left_eq : splitChild? row27029Orientation.signs box27029_15_gram42_run0 0 0 3 11 (-86997053395471) false = box27029_15_gram42_left := by decide +kernel

private def box27029_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram42_run0 0 0 3 11 (-86997053395471) true).map Grid.toRows)
private def box27029_15_gram42_right : Option (Grid 12) := box27029_15_gram42_rightRows.map Grid.ofRows
private theorem box27029_15_gram42_right_eq : splitChild? row27029Orientation.signs box27029_15_gram42_run0 0 0 3 11 (-86997053395471) true = box27029_15_gram42_right := by decide +kernel

private def box27029_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram42_left.bind (run row27029Orientation.signs 10 0xa143a341a4b0a140a4b8a3b8a0b484b3b431b031))).map Grid.toRows)
private def box27029_15_gram43_run0 : Option (Grid 12) := box27029_15_gram43_run0Rows.map Grid.ofRows
private theorem box27029_15_gram43_run0_eq : (box27029_15_gram42_left.bind (run row27029Orientation.signs 10 0xa143a341a4b0a140a4b8a3b8a0b484b3b431b031)) = box27029_15_gram43_run0 := by decide +kernel

private theorem box27029_15_gram43_run : box27029_15_gram42_left.bind (run row27029Orientation.signs 10 0xa143a341a4b0a140a4b8a3b8a0b484b3b431b031) = box27029_15_gram43_run0 :=
  box27029_15_gram43_run0_eq

def box27029_15_gram43 : Tree 12 := .close 10 0xa143a341a4b0a140a4b8a3b8a0b484b3b431b031
private theorem box27029_15_gram43_checked : box27029_15_gram43.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram42_left = true :=
  Tree.checkToFrom_close_eq box27029_15_gram43_run (by decide +kernel)

private def box27029_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram42_right.bind (run row27029Orientation.signs 21 0x10a4a184a4b384b3b4a3ba83a043a3b4a4b3b451a341a1405410a4b350b1a341a140a0b4a4b3b043b431))).map Grid.toRows)
private def box27029_15_gram44_run0 : Option (Grid 12) := box27029_15_gram44_run0Rows.map Grid.ofRows
private theorem box27029_15_gram44_run0_eq : (box27029_15_gram42_right.bind (run row27029Orientation.signs 21 0x10a4a184a4b384b3b4a3ba83a043a3b4a4b3b451a341a1405410a4b350b1a341a140a0b4a4b3b043b431)) = box27029_15_gram44_run0 := by decide +kernel

private theorem box27029_15_gram44_run : box27029_15_gram42_right.bind (run row27029Orientation.signs 21 0x10a4a184a4b384b3b4a3ba83a043a3b4a4b3b451a341a1405410a4b350b1a341a140a0b4a4b3b043b431) = box27029_15_gram44_run0 :=
  box27029_15_gram44_run0_eq

def box27029_15_gram44 : Tree 12 := .close 21 0x10a4a184a4b384b3b4a3ba83a043a3b4a4b3b451a341a1405410a4b350b1a341a140a0b4a4b3b043b431
private theorem box27029_15_gram44_checked : box27029_15_gram44.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram42_right = true :=
  Tree.checkToFrom_close_eq box27029_15_gram44_run (by decide +kernel)

def box27029_15_gram42 : Tree 12 := .split 8 0xb451a341a4b05410a1b550b1b431b031 3 11 (-86997053395471) box27029_15_gram43 box27029_15_gram44
private theorem box27029_15_gram42_checked : box27029_15_gram42.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram41_left = true :=
  Tree.checkToFrom_split_eq box27029_15_gram42_run box27029_15_gram42_left_eq box27029_15_gram42_right_eq box27029_15_gram43_checked box27029_15_gram44_checked

private def box27029_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram41_right.bind (run row27029Orientation.signs 10 0xba43a341a4b0a1b0b4a0a0b4a05353b1b431b031))).map Grid.toRows)
private def box27029_15_gram45_run0 : Option (Grid 12) := box27029_15_gram45_run0Rows.map Grid.ofRows
private theorem box27029_15_gram45_run0_eq : (box27029_15_gram41_right.bind (run row27029Orientation.signs 10 0xba43a341a4b0a1b0b4a0a0b4a05353b1b431b031)) = box27029_15_gram45_run0 := by decide +kernel

private theorem box27029_15_gram45_run : box27029_15_gram41_right.bind (run row27029Orientation.signs 10 0xba43a341a4b0a1b0b4a0a0b4a05353b1b431b031) = box27029_15_gram45_run0 :=
  box27029_15_gram45_run0_eq

def box27029_15_gram45 : Tree 12 := .close 10 0xba43a341a4b0a1b0b4a0a0b4a05353b1b431b031
private theorem box27029_15_gram45_checked : box27029_15_gram45.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram41_right = true :=
  Tree.checkToFrom_close_eq box27029_15_gram45_run (by decide +kernel)

def box27029_15_gram41 : Tree 12 := .split 3 0xa053a051a3b8 1 11 (119519207845625) box27029_15_gram42 box27029_15_gram45
private theorem box27029_15_gram41_checked : box27029_15_gram41.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram40_left = true :=
  Tree.checkToFrom_split_eq box27029_15_gram41_run box27029_15_gram41_left_eq box27029_15_gram41_right_eq box27029_15_gram42_checked box27029_15_gram45_checked

private def box27029_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram40_right.bind (run row27029Orientation.signs 6 0xa051b05350b1a3b8b043b431))).map Grid.toRows)
private def box27029_15_gram46_run0 : Option (Grid 12) := box27029_15_gram46_run0Rows.map Grid.ofRows
private theorem box27029_15_gram46_run0_eq : (box27029_15_gram40_right.bind (run row27029Orientation.signs 6 0xa051b05350b1a3b8b043b431)) = box27029_15_gram46_run0 := by decide +kernel

private theorem box27029_15_gram46_run : box27029_15_gram40_right.bind (run row27029Orientation.signs 6 0xa051b05350b1a3b8b043b431) = box27029_15_gram46_run0 :=
  box27029_15_gram46_run0_eq

private def box27029_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram46_run0 0 0 1 11 (119519207845625) false).map Grid.toRows)
private def box27029_15_gram46_left : Option (Grid 12) := box27029_15_gram46_leftRows.map Grid.ofRows
private theorem box27029_15_gram46_left_eq : splitChild? row27029Orientation.signs box27029_15_gram46_run0 0 0 1 11 (119519207845625) false = box27029_15_gram46_left := by decide +kernel

private def box27029_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram46_run0 0 0 1 11 (119519207845625) true).map Grid.toRows)
private def box27029_15_gram46_right : Option (Grid 12) := box27029_15_gram46_rightRows.map Grid.ofRows
private theorem box27029_15_gram46_right_eq : splitChild? row27029Orientation.signs box27029_15_gram46_run0 0 0 1 11 (119519207845625) true = box27029_15_gram46_right := by decide +kernel

private def box27029_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram46_left.bind (run row27029Orientation.signs 4 0xb4515410a0b150b1))).map Grid.toRows)
private def box27029_15_gram47_run0 : Option (Grid 12) := box27029_15_gram47_run0Rows.map Grid.ofRows
private theorem box27029_15_gram47_run0_eq : (box27029_15_gram46_left.bind (run row27029Orientation.signs 4 0xb4515410a0b150b1)) = box27029_15_gram47_run0 := by decide +kernel

private theorem box27029_15_gram47_run : box27029_15_gram46_left.bind (run row27029Orientation.signs 4 0xb4515410a0b150b1) = box27029_15_gram47_run0 :=
  box27029_15_gram47_run0_eq

private def box27029_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram47_run0 0 0 3 11 (-70676858697795) false).map Grid.toRows)
private def box27029_15_gram47_left : Option (Grid 12) := box27029_15_gram47_leftRows.map Grid.ofRows
private theorem box27029_15_gram47_left_eq : splitChild? row27029Orientation.signs box27029_15_gram47_run0 0 0 3 11 (-70676858697795) false = box27029_15_gram47_left := by decide +kernel

private def box27029_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram47_run0 0 0 3 11 (-70676858697795) true).map Grid.toRows)
private def box27029_15_gram47_right : Option (Grid 12) := box27029_15_gram47_rightRows.map Grid.ofRows
private theorem box27029_15_gram47_right_eq : splitChild? row27029Orientation.signs box27029_15_gram47_run0 0 0 3 11 (-70676858697795) true = box27029_15_gram47_right := by decide +kernel

private def box27029_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram47_left.bind (run row27029Orientation.signs 11 0xb4518041a4b05410a3b873b8a0b484b350b1b431b031))).map Grid.toRows)
private def box27029_15_gram48_run0 : Option (Grid 12) := box27029_15_gram48_run0Rows.map Grid.ofRows
private theorem box27029_15_gram48_run0_eq : (box27029_15_gram47_left.bind (run row27029Orientation.signs 11 0xb4518041a4b05410a3b873b8a0b484b350b1b431b031)) = box27029_15_gram48_run0 := by decide +kernel

private theorem box27029_15_gram48_run : box27029_15_gram47_left.bind (run row27029Orientation.signs 11 0xb4518041a4b05410a3b873b8a0b484b350b1b431b031) = box27029_15_gram48_run0 :=
  box27029_15_gram48_run0_eq

private def box27029_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram48_run0 0 0 1 11 (114509227300968) false).map Grid.toRows)
private def box27029_15_gram48_left : Option (Grid 12) := box27029_15_gram48_leftRows.map Grid.ofRows
private theorem box27029_15_gram48_left_eq : splitChild? row27029Orientation.signs box27029_15_gram48_run0 0 0 1 11 (114509227300968) false = box27029_15_gram48_left := by decide +kernel

private def box27029_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram48_run0 0 0 1 11 (114509227300968) true).map Grid.toRows)
private def box27029_15_gram48_right : Option (Grid 12) := box27029_15_gram48_rightRows.map Grid.ofRows
private theorem box27029_15_gram48_right_eq : splitChild? row27029Orientation.signs box27029_15_gram48_run0 0 0 1 11 (114509227300968) true = box27029_15_gram48_right := by decide +kernel

private def box27029_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram48_left.bind (run row27029Orientation.signs 15 0xa043a4b8a3b8ba75a3b4a084a4b384b380b3b753a05353b150b1b431b031))).map Grid.toRows)
private def box27029_15_gram49_run0 : Option (Grid 12) := box27029_15_gram49_run0Rows.map Grid.ofRows
private theorem box27029_15_gram49_run0_eq : (box27029_15_gram48_left.bind (run row27029Orientation.signs 15 0xa043a4b8a3b8ba75a3b4a084a4b384b380b3b753a05353b150b1b431b031)) = box27029_15_gram49_run0 := by decide +kernel

private theorem box27029_15_gram49_run : box27029_15_gram48_left.bind (run row27029Orientation.signs 15 0xa043a4b8a3b8ba75a3b4a084a4b384b380b3b753a05353b150b1b431b031) = box27029_15_gram49_run0 :=
  box27029_15_gram49_run0_eq

def box27029_15_gram49 : Tree 12 := .close 15 0xa043a4b8a3b8ba75a3b4a084a4b384b380b3b753a05353b150b1b431b031
private theorem box27029_15_gram49_checked : box27029_15_gram49.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram48_left = true :=
  Tree.checkToFrom_close_eq box27029_15_gram49_run (by decide +kernel)

private def box27029_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram48_right.bind (run row27029Orientation.signs 17 0x73b8b7a573a5a3b4a4b3ba43b4515431a3505410a0b4a4b3a05353b150b1b431b031))).map Grid.toRows)
private def box27029_15_gram50_run0 : Option (Grid 12) := box27029_15_gram50_run0Rows.map Grid.ofRows
private theorem box27029_15_gram50_run0_eq : (box27029_15_gram48_right.bind (run row27029Orientation.signs 17 0x73b8b7a573a5a3b4a4b3ba43b4515431a3505410a0b4a4b3a05353b150b1b431b031)) = box27029_15_gram50_run0 := by decide +kernel

private theorem box27029_15_gram50_run : box27029_15_gram48_right.bind (run row27029Orientation.signs 17 0x73b8b7a573a5a3b4a4b3ba43b4515431a3505410a0b4a4b3a05353b150b1b431b031) = box27029_15_gram50_run0 :=
  box27029_15_gram50_run0_eq

def box27029_15_gram50 : Tree 12 := .close 17 0x73b8b7a573a5a3b4a4b3ba43b4515431a3505410a0b4a4b3a05353b150b1b431b031
private theorem box27029_15_gram50_checked : box27029_15_gram50.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram48_right = true :=
  Tree.checkToFrom_close_eq box27029_15_gram50_run (by decide +kernel)

def box27029_15_gram48 : Tree 12 := .split 11 0xb4518041a4b05410a3b873b8a0b484b350b1b431b031 1 11 (114509227300968) box27029_15_gram49 box27029_15_gram50
private theorem box27029_15_gram48_checked : box27029_15_gram48.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram47_left = true :=
  Tree.checkToFrom_split_eq box27029_15_gram48_run box27029_15_gram48_left_eq box27029_15_gram48_right_eq box27029_15_gram49_checked box27029_15_gram50_checked

private def box27029_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram47_right.bind (run row27029Orientation.signs 32 0x80a4a084a8b3a4b384b3b4a380a3a0438043a07270b1704174baa3b871b5ba75a875a3b485b3a4b374b3b783ba53a253a05385b173a5a3b481b381438541a4b884b354b353b1b431b031))).map Grid.toRows)
private def box27029_15_gram51_run0 : Option (Grid 12) := box27029_15_gram51_run0Rows.map Grid.ofRows
private theorem box27029_15_gram51_run0_eq : (box27029_15_gram47_right.bind (run row27029Orientation.signs 32 0x80a4a084a8b3a4b384b3b4a380a3a0438043a07270b1704174baa3b871b5ba75a875a3b485b3a4b374b3b783ba53a253a05385b173a5a3b481b381438541a4b884b354b353b1b431b031)) = box27029_15_gram51_run0 := by decide +kernel

private def box27029_15_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram51_run0.bind (run row27029Orientation.signs 5 0x80a4a084a8b3a4b384b3))).map Grid.toRows)
private def box27029_15_gram51_run32 : Option (Grid 12) := box27029_15_gram51_run32Rows.map Grid.ofRows
private theorem box27029_15_gram51_run32_eq : (box27029_15_gram51_run0.bind (run row27029Orientation.signs 5 0x80a4a084a8b3a4b384b3)) = box27029_15_gram51_run32 := by decide +kernel

private theorem box27029_15_gram51_run : box27029_15_gram47_right.bind (run row27029Orientation.signs 37 0x80a4a084a8b3a4b384b3b4a380a3a0438043a07270b1704174baa3b871b5ba75a875a3b485b3a4b374b3b783ba53a253a05385b173a5a3b481b381438541a4b884b354b353b1b431b031) = box27029_15_gram51_run32 :=
  run_from_eq row27029Orientation.signs 32 5 0x80a4a084a8b3a4b384b3b4a380a3a0438043a07270b1704174baa3b871b5ba75a875a3b485b3a4b374b3b783ba53a253a05385b173a5a3b481b381438541a4b884b354b353b1b431b031 box27029_15_gram51_run0_eq (box27029_15_gram51_run32_eq)

def box27029_15_gram51 : Tree 12 := .close 37 0x80a4a084a8b3a4b384b3b4a380a3a0438043a07270b1704174baa3b871b5ba75a875a3b485b3a4b374b3b783ba53a253a05385b173a5a3b481b381438541a4b884b354b353b1b431b031
private theorem box27029_15_gram51_checked : box27029_15_gram51.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram47_right = true :=
  Tree.checkToFrom_close_eq box27029_15_gram51_run (by decide +kernel)

def box27029_15_gram47 : Tree 12 := .split 4 0xb4515410a0b150b1 3 11 (-70676858697795) box27029_15_gram48 box27029_15_gram51
private theorem box27029_15_gram47_checked : box27029_15_gram47.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram46_left = true :=
  Tree.checkToFrom_split_eq box27029_15_gram47_run box27029_15_gram47_left_eq box27029_15_gram47_right_eq box27029_15_gram48_checked box27029_15_gram51_checked

private def box27029_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram46_right.bind (run row27029Orientation.signs 14 0xa4b3a341a175a4b3b451a4b0541073b871b550b1b781b051b431b031))).map Grid.toRows)
private def box27029_15_gram52_run0 : Option (Grid 12) := box27029_15_gram52_run0Rows.map Grid.ofRows
private theorem box27029_15_gram52_run0_eq : (box27029_15_gram46_right.bind (run row27029Orientation.signs 14 0xa4b3a341a175a4b3b451a4b0541073b871b550b1b781b051b431b031)) = box27029_15_gram52_run0 := by decide +kernel

private theorem box27029_15_gram52_run : box27029_15_gram46_right.bind (run row27029Orientation.signs 14 0xa4b3a341a175a4b3b451a4b0541073b871b550b1b781b051b431b031) = box27029_15_gram52_run0 :=
  box27029_15_gram52_run0_eq

private def box27029_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram52_run0 0 0 3 11 (-70676858697795) false).map Grid.toRows)
private def box27029_15_gram52_left : Option (Grid 12) := box27029_15_gram52_leftRows.map Grid.ofRows
private theorem box27029_15_gram52_left_eq : splitChild? row27029Orientation.signs box27029_15_gram52_run0 0 0 3 11 (-70676858697795) false = box27029_15_gram52_left := by decide +kernel

private def box27029_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram52_run0 0 0 3 11 (-70676858697795) true).map Grid.toRows)
private def box27029_15_gram52_right : Option (Grid 12) := box27029_15_gram52_rightRows.map Grid.ofRows
private theorem box27029_15_gram52_right_eq : splitChild? row27029Orientation.signs box27029_15_gram52_run0 0 0 3 11 (-70676858697795) true = box27029_15_gram52_right := by decide +kernel

private def box27029_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram52_left.bind (run row27029Orientation.signs 14 0xa184a4b384b3a1b3b4a3ba83a143a3b4a4b3b451a341a3b854b3b431))).map Grid.toRows)
private def box27029_15_gram53_run0 : Option (Grid 12) := box27029_15_gram53_run0Rows.map Grid.ofRows
private theorem box27029_15_gram53_run0_eq : (box27029_15_gram52_left.bind (run row27029Orientation.signs 14 0xa184a4b384b3a1b3b4a3ba83a143a3b4a4b3b451a341a3b854b3b431)) = box27029_15_gram53_run0 := by decide +kernel

private theorem box27029_15_gram53_run : box27029_15_gram52_left.bind (run row27029Orientation.signs 14 0xa184a4b384b3a1b3b4a3ba83a143a3b4a4b3b451a341a3b854b3b431) = box27029_15_gram53_run0 :=
  box27029_15_gram53_run0_eq

def box27029_15_gram53 : Tree 12 := .close 14 0xa184a4b384b3a1b3b4a3ba83a143a3b4a4b3b451a341a3b854b3b431
private theorem box27029_15_gram53_checked : box27029_15_gram53.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram52_left = true :=
  Tree.checkToFrom_close_eq box27029_15_gram53_run (by decide +kernel)

private def box27029_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram52_right.bind (run row27029Orientation.signs 32 0x87b5b7a585b3ba43b4515431a3b853b885a7ba75a8b3b78385baa3b873a5a3b4a8b3b4515410ba75a3b4b78350b1b451541073a5a3b4a4b3b05350b1a341a4b3b053b043a341b431))).map Grid.toRows)
private def box27029_15_gram54_run0 : Option (Grid 12) := box27029_15_gram54_run0Rows.map Grid.ofRows
private theorem box27029_15_gram54_run0_eq : (box27029_15_gram52_right.bind (run row27029Orientation.signs 32 0x87b5b7a585b3ba43b4515431a3b853b885a7ba75a8b3b78385baa3b873a5a3b4a8b3b4515410ba75a3b4b78350b1b451541073a5a3b4a4b3b05350b1a341a4b3b053b043a341b431)) = box27029_15_gram54_run0 := by decide +kernel

private def box27029_15_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram54_run0.bind (run row27029Orientation.signs 4 0x87b5b7a585b3ba43))).map Grid.toRows)
private def box27029_15_gram54_run32 : Option (Grid 12) := box27029_15_gram54_run32Rows.map Grid.ofRows
private theorem box27029_15_gram54_run32_eq : (box27029_15_gram54_run0.bind (run row27029Orientation.signs 4 0x87b5b7a585b3ba43)) = box27029_15_gram54_run32 := by decide +kernel

private theorem box27029_15_gram54_run : box27029_15_gram52_right.bind (run row27029Orientation.signs 36 0x87b5b7a585b3ba43b4515431a3b853b885a7ba75a8b3b78385baa3b873a5a3b4a8b3b4515410ba75a3b4b78350b1b451541073a5a3b4a4b3b05350b1a341a4b3b053b043a341b431) = box27029_15_gram54_run32 :=
  run_from_eq row27029Orientation.signs 32 4 0x87b5b7a585b3ba43b4515431a3b853b885a7ba75a8b3b78385baa3b873a5a3b4a8b3b4515410ba75a3b4b78350b1b451541073a5a3b4a4b3b05350b1a341a4b3b053b043a341b431 box27029_15_gram54_run0_eq (box27029_15_gram54_run32_eq)

def box27029_15_gram54 : Tree 12 := .close 36 0x87b5b7a585b3ba43b4515431a3b853b885a7ba75a8b3b78385baa3b873a5a3b4a8b3b4515410ba75a3b4b78350b1b451541073a5a3b4a4b3b05350b1a341a4b3b053b043a341b431
private theorem box27029_15_gram54_checked : box27029_15_gram54.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram52_right = true :=
  Tree.checkToFrom_close_eq box27029_15_gram54_run (by decide +kernel)

def box27029_15_gram52 : Tree 12 := .split 14 0xa4b3a341a175a4b3b451a4b0541073b871b550b1b781b051b431b031 3 11 (-70676858697795) box27029_15_gram53 box27029_15_gram54
private theorem box27029_15_gram52_checked : box27029_15_gram52.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram46_right = true :=
  Tree.checkToFrom_split_eq box27029_15_gram52_run box27029_15_gram52_left_eq box27029_15_gram52_right_eq box27029_15_gram53_checked box27029_15_gram54_checked

def box27029_15_gram46 : Tree 12 := .split 6 0xa051b05350b1a3b8b043b431 1 11 (119519207845625) box27029_15_gram47 box27029_15_gram52
private theorem box27029_15_gram46_checked : box27029_15_gram46.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram40_right = true :=
  Tree.checkToFrom_split_eq box27029_15_gram46_run box27029_15_gram46_left_eq box27029_15_gram46_right_eq box27029_15_gram47_checked box27029_15_gram52_checked

def box27029_15_gram40 : Tree 12 := .split 2 0xb781b051 3 11 (-78836956046633) box27029_15_gram41 box27029_15_gram46
private theorem box27029_15_gram40_checked : box27029_15_gram40.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box27029_15_gram40_run box27029_15_gram40_left_eq box27029_15_gram40_right_eq box27029_15_gram41_checked box27029_15_gram46_checked

def box27029_15_gram26 : Tree 12 := .split 2 0xa053a3b8 1 11 (109499246756312) box27029_15_gram27 box27029_15_gram40
theorem box27029_15_gram26_checked : box27029_15_gram26.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram25_left = true :=
  Tree.checkToFrom_split_eq box27029_15_gram26_run box27029_15_gram26_left_eq box27029_15_gram26_right_eq box27029_15_gram27_checked box27029_15_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
