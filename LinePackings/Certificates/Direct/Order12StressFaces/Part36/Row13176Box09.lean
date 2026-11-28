module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13176Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13176Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13176 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13176_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13176Pattern row13176Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box13176_9_start : Option (Grid 12) := box13176_9_startRows.map Grid.ofRows
private theorem box13176_9_start_eq : (some (angleStart row13176Pattern row13176Cuts (208221114021707, 208590549928640))) = box13176_9_start := by decide +kernel

private def box13176_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_9_start.bind (run row13176Orientation.signs 32 0xa25142514051213061ba60b8b0745074a15440714051327065a4b17451745074b154b05470549083403186b964b943b993b854b754a751a7a9b6a8b597b451a4a17487b3a072))).map Grid.toRows)
private def box13176_9_gram0_run0 : Option (Grid 12) := box13176_9_gram0_run0Rows.map Grid.ofRows
private theorem box13176_9_gram0_run0_eq : (box13176_9_start.bind (run row13176Orientation.signs 32 0xa25142514051213061ba60b8b0745074a15440714051327065a4b17451745074b154b05470549083403186b964b943b993b854b754a751a7a9b6a8b597b451a4a17487b3a072)) = box13176_9_gram0_run0 := by decide +kernel

private def box13176_9_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_9_gram0_run0.bind (run row13176Orientation.signs 3 0xa25142514051))).map Grid.toRows)
private def box13176_9_gram0_run32 : Option (Grid 12) := box13176_9_gram0_run32Rows.map Grid.ofRows
private theorem box13176_9_gram0_run32_eq : (box13176_9_gram0_run0.bind (run row13176Orientation.signs 3 0xa25142514051)) = box13176_9_gram0_run32 := by decide +kernel

private theorem box13176_9_gram0_run : box13176_9_start.bind (run row13176Orientation.signs 35 0xa25142514051213061ba60b8b0745074a15440714051327065a4b17451745074b154b05470549083403186b964b943b993b854b754a751a7a9b6a8b597b451a4a17487b3a072) = box13176_9_gram0_run32 :=
  run_from_eq row13176Orientation.signs 32 3 0xa25142514051213061ba60b8b0745074a15440714051327065a4b17451745074b154b05470549083403186b964b943b993b854b754a751a7a9b6a8b597b451a4a17487b3a072 box13176_9_gram0_run0_eq (box13176_9_gram0_run32_eq)

private def box13176_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_9_gram0_run32 0 0 1 6 (23151745837213) false).map Grid.toRows)
private def box13176_9_gram0_left : Option (Grid 12) := box13176_9_gram0_leftRows.map Grid.ofRows
private theorem box13176_9_gram0_left_eq : splitChild? row13176Orientation.signs box13176_9_gram0_run32 0 0 1 6 (23151745837213) false = box13176_9_gram0_left := by decide +kernel

private def box13176_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_9_gram0_run32 0 0 1 6 (23151745837213) true).map Grid.toRows)
private def box13176_9_gram0_right : Option (Grid 12) := box13176_9_gram0_rightRows.map Grid.ofRows
private theorem box13176_9_gram0_right_eq : splitChild? row13176Orientation.signs box13176_9_gram0_run32 0 0 1 6 (23151745837213) true = box13176_9_gram0_right := by decide +kernel

private def box13176_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_9_gram0_left.bind (run row13176Orientation.signs 32 0x4210409890a680a621a5a985a085608595a465a4a9745174a154718351a25062605286a165a1a8616451425161a860a8649897b6a28681a5a985a8758475826595a4a9745174a0547183506286a176a165a1a851405197b687b681a681a5a8656174506276a165a176516451))).map Grid.toRows)
private def box13176_9_gram1_run0 : Option (Grid 12) := box13176_9_gram1_run0Rows.map Grid.ofRows
private theorem box13176_9_gram1_run0_eq : (box13176_9_gram0_left.bind (run row13176Orientation.signs 32 0x4210409890a680a621a5a985a085608595a465a4a9745174a154718351a25062605286a165a1a8616451425161a860a8649897b6a28681a5a985a8758475826595a4a9745174a0547183506286a176a165a1a851405197b687b681a681a5a8656174506276a165a176516451)) = box13176_9_gram1_run0 := by decide +kernel

private def box13176_9_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_9_gram1_run0.bind (run row13176Orientation.signs 22 0x4210409890a680a621a5a985a085608595a465a4a9745174a154718351a25062605286a165a1a86164514251))).map Grid.toRows)
private def box13176_9_gram1_run32 : Option (Grid 12) := box13176_9_gram1_run32Rows.map Grid.ofRows
private theorem box13176_9_gram1_run32_eq : (box13176_9_gram1_run0.bind (run row13176Orientation.signs 22 0x4210409890a680a621a5a985a085608595a465a4a9745174a154718351a25062605286a165a1a86164514251)) = box13176_9_gram1_run32 := by decide +kernel

private theorem box13176_9_gram1_run : box13176_9_gram0_left.bind (run row13176Orientation.signs 54 0x4210409890a680a621a5a985a085608595a465a4a9745174a154718351a25062605286a165a1a8616451425161a860a8649897b6a28681a5a985a8758475826595a4a9745174a0547183506286a176a165a1a851405197b687b681a681a5a8656174506276a165a176516451) = box13176_9_gram1_run32 :=
  run_from_eq row13176Orientation.signs 32 22 0x4210409890a680a621a5a985a085608595a465a4a9745174a154718351a25062605286a165a1a8616451425161a860a8649897b6a28681a5a985a8758475826595a4a9745174a0547183506286a176a165a1a851405197b687b681a681a5a8656174506276a165a176516451 box13176_9_gram1_run0_eq (box13176_9_gram1_run32_eq)

def box13176_9_gram1 : Tree 12 := .close 54 0x4210409890a680a621a5a985a085608595a465a4a9745174a154718351a25062605286a165a1a8616451425161a860a8649897b6a28681a5a985a8758475826595a4a9745174a0547183506286a176a165a1a851405197b687b681a681a5a8656174506276a165a176516451
private theorem box13176_9_gram1_checked : box13176_9_gram1.checkToFrom row13176Orientation.signs (fun _ => false) box13176_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box13176_9_gram1_run (by decide +kernel)

private def box13176_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_9_gram0_right.bind (run row13176Orientation.signs 6 0x97b642a6a27676a576a164a1))).map Grid.toRows)
private def box13176_9_gram2_run0 : Option (Grid 12) := box13176_9_gram2_run0Rows.map Grid.ofRows
private theorem box13176_9_gram2_run0_eq : (box13176_9_gram0_right.bind (run row13176Orientation.signs 6 0x97b642a6a27676a576a164a1)) = box13176_9_gram2_run0 := by decide +kernel

private theorem box13176_9_gram2_run : box13176_9_gram0_right.bind (run row13176Orientation.signs 6 0x97b642a6a27676a576a164a1) = box13176_9_gram2_run0 :=
  box13176_9_gram2_run0_eq

private def box13176_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_9_gram2_run0 0 0 0 9 (-55934697397244) false).map Grid.toRows)
private def box13176_9_gram2_left : Option (Grid 12) := box13176_9_gram2_leftRows.map Grid.ofRows
private theorem box13176_9_gram2_left_eq : splitChild? row13176Orientation.signs box13176_9_gram2_run0 0 0 0 9 (-55934697397244) false = box13176_9_gram2_left := by decide +kernel

private def box13176_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_9_gram2_run0 0 0 0 9 (-55934697397244) true).map Grid.toRows)
private def box13176_9_gram2_right : Option (Grid 12) := box13176_9_gram2_rightRows.map Grid.ofRows
private theorem box13176_9_gram2_right_eq : splitChild? row13176Orientation.signs box13176_9_gram2_run0 0 0 0 9 (-55934697397244) true = box13176_9_gram2_right := by decide +kernel

private theorem box13176_9_gram3_run : box13176_9_gram2_left.bind (run row13176Orientation.signs 0 0x0) = box13176_9_gram2_left :=
  run_from_zero row13176Orientation.signs 0 box13176_9_gram2_left

private def box13176_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_9_gram2_left 0 0 2 4 (-36916623136376) false).map Grid.toRows)
private def box13176_9_gram3_left : Option (Grid 12) := box13176_9_gram3_leftRows.map Grid.ofRows
private theorem box13176_9_gram3_left_eq : splitChild? row13176Orientation.signs box13176_9_gram2_left 0 0 2 4 (-36916623136376) false = box13176_9_gram3_left := by decide +kernel

private def box13176_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_9_gram2_left 0 0 2 4 (-36916623136376) true).map Grid.toRows)
private def box13176_9_gram3_right : Option (Grid 12) := box13176_9_gram3_rightRows.map Grid.ofRows
private theorem box13176_9_gram3_right_eq : splitChild? row13176Orientation.signs box13176_9_gram2_left 0 0 2 4 (-36916623136376) true = box13176_9_gram3_right := by decide +kernel

private def box13176_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_9_gram3_left.bind (run row13176Orientation.signs 8 0x72a6a25442a6a276a25476a2a2512140))).map Grid.toRows)
private def box13176_9_gram4_run0 : Option (Grid 12) := box13176_9_gram4_run0Rows.map Grid.ofRows
private theorem box13176_9_gram4_run0_eq : (box13176_9_gram3_left.bind (run row13176Orientation.signs 8 0x72a6a25442a6a276a25476a2a2512140)) = box13176_9_gram4_run0 := by decide +kernel

private theorem box13176_9_gram4_run : box13176_9_gram3_left.bind (run row13176Orientation.signs 8 0x72a6a25442a6a276a25476a2a2512140) = box13176_9_gram4_run0 :=
  box13176_9_gram4_run0_eq

def box13176_9_gram4 : Tree 12 := .close 8 0x72a6a25442a6a276a25476a2a2512140
private theorem box13176_9_gram4_checked : box13176_9_gram4.checkToFrom row13176Orientation.signs (fun _ => false) box13176_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box13176_9_gram4_run (by decide +kernel)

private def box13176_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_9_gram3_right.bind (run row13176Orientation.signs 10 0x65a1652121306120321060b8b0a52154a0545042))).map Grid.toRows)
private def box13176_9_gram5_run0 : Option (Grid 12) := box13176_9_gram5_run0Rows.map Grid.ofRows
private theorem box13176_9_gram5_run0_eq : (box13176_9_gram3_right.bind (run row13176Orientation.signs 10 0x65a1652121306120321060b8b0a52154a0545042)) = box13176_9_gram5_run0 := by decide +kernel

private theorem box13176_9_gram5_run : box13176_9_gram3_right.bind (run row13176Orientation.signs 10 0x65a1652121306120321060b8b0a52154a0545042) = box13176_9_gram5_run0 :=
  box13176_9_gram5_run0_eq

def box13176_9_gram5 : Tree 12 := .close 10 0x65a1652121306120321060b8b0a52154a0545042
private theorem box13176_9_gram5_checked : box13176_9_gram5.checkToFrom row13176Orientation.signs (fun _ => false) box13176_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box13176_9_gram5_run (by decide +kernel)

def box13176_9_gram3 : Tree 12 := .split 0 0x0 2 4 (-36916623136376) box13176_9_gram4 box13176_9_gram5
private theorem box13176_9_gram3_checked : box13176_9_gram3.checkToFrom row13176Orientation.signs (fun _ => false) box13176_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box13176_9_gram3_run box13176_9_gram3_left_eq box13176_9_gram3_right_eq box13176_9_gram4_checked box13176_9_gram5_checked

private def box13176_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_9_gram2_right.bind (run row13176Orientation.signs 32 0x8094409390525041403193b850a892a69286a985437595a453745174a854a05471834310a9b853b850a8409882a581a5b875a8758475875487408475a25187908490213090b88475b074a054407132707093))).map Grid.toRows)
private def box13176_9_gram6_run0 : Option (Grid 12) := box13176_9_gram6_run0Rows.map Grid.ofRows
private theorem box13176_9_gram6_run0_eq : (box13176_9_gram2_right.bind (run row13176Orientation.signs 32 0x8094409390525041403193b850a892a69286a985437595a453745174a854a05471834310a9b853b850a8409882a581a5b875a8758475875487408475a25187908490213090b88475b074a054407132707093)) = box13176_9_gram6_run0 := by decide +kernel

private def box13176_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_9_gram6_run0.bind (run row13176Orientation.signs 9 0x8094409390525041403193b850a892a69286))).map Grid.toRows)
private def box13176_9_gram6_run32 : Option (Grid 12) := box13176_9_gram6_run32Rows.map Grid.ofRows
private theorem box13176_9_gram6_run32_eq : (box13176_9_gram6_run0.bind (run row13176Orientation.signs 9 0x8094409390525041403193b850a892a69286)) = box13176_9_gram6_run32 := by decide +kernel

private theorem box13176_9_gram6_run : box13176_9_gram2_right.bind (run row13176Orientation.signs 41 0x8094409390525041403193b850a892a69286a985437595a453745174a854a05471834310a9b853b850a8409882a581a5b875a8758475875487408475a25187908490213090b88475b074a054407132707093) = box13176_9_gram6_run32 :=
  run_from_eq row13176Orientation.signs 32 9 0x8094409390525041403193b850a892a69286a985437595a453745174a854a05471834310a9b853b850a8409882a581a5b875a8758475875487408475a25187908490213090b88475b074a054407132707093 box13176_9_gram6_run0_eq (box13176_9_gram6_run32_eq)

def box13176_9_gram6 : Tree 12 := .close 41 0x8094409390525041403193b850a892a69286a985437595a453745174a854a05471834310a9b853b850a8409882a581a5b875a8758475875487408475a25187908490213090b88475b074a054407132707093
private theorem box13176_9_gram6_checked : box13176_9_gram6.checkToFrom row13176Orientation.signs (fun _ => false) box13176_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box13176_9_gram6_run (by decide +kernel)

def box13176_9_gram2 : Tree 12 := .split 6 0x97b642a6a27676a576a164a1 0 9 (-55934697397244) box13176_9_gram3 box13176_9_gram6
private theorem box13176_9_gram2_checked : box13176_9_gram2.checkToFrom row13176Orientation.signs (fun _ => false) box13176_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box13176_9_gram2_run box13176_9_gram2_left_eq box13176_9_gram2_right_eq box13176_9_gram3_checked box13176_9_gram6_checked

def box13176_9_gram0 : Tree 12 := .split 35 0xa25142514051213061ba60b8b0745074a15440714051327065a4b17451745074b154b05470549083403186b964b943b993b854b754a751a7a9b6a8b597b451a4a17487b3a072 1 6 (23151745837213) box13176_9_gram1 box13176_9_gram2
private theorem box13176_9_gram0_checked : box13176_9_gram0.checkToFrom row13176Orientation.signs (fun _ => false) box13176_9_start = true :=
  Tree.checkToFrom_split_eq box13176_9_gram0_run box13176_9_gram0_left_eq box13176_9_gram0_right_eq box13176_9_gram1_checked box13176_9_gram2_checked

def box13176_9 : CoherenceTree 12 := .box box13176_9_gram0

theorem box13176_9_checked : box13176_9.withAngles row13176Pattern row13176Orientation.signs row13176Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13176Pattern) (s := row13176Orientation.signs) (cuts := row13176Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box13176_9_gram0)
    box13176_9_start_eq box13176_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
