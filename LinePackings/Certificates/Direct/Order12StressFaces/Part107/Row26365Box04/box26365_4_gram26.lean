module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box04.Bounds

/-! # Gram checks for row 26365 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_4_gram26_run : box26365_4_gram2_right.bind (run row26365Orientation.signs 0 0x0) = box26365_4_gram2_right :=
  run_from_zero row26365Orientation.signs 0 box26365_4_gram2_right

private def box26365_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram2_right 0 0 2 4 (-147453677689374) false).map Grid.toRows)
private def box26365_4_gram26_left : Option (Grid 12) := box26365_4_gram26_leftRows.map Grid.ofRows
private theorem box26365_4_gram26_left_eq : splitChild? row26365Orientation.signs box26365_4_gram2_right 0 0 2 4 (-147453677689374) false = box26365_4_gram26_left := by decide +kernel

private def box26365_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram2_right 0 0 2 4 (-147453677689374) true).map Grid.toRows)
private def box26365_4_gram26_right : Option (Grid 12) := box26365_4_gram26_rightRows.map Grid.ofRows
private theorem box26365_4_gram26_right_eq : splitChild? row26365Orientation.signs box26365_4_gram2_right 0 0 2 4 (-147453677689374) true = box26365_4_gram26_right := by decide +kernel

private def box26365_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram26_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_4_gram27_run0 : Option (Grid 12) := box26365_4_gram27_run0Rows.map Grid.ofRows
private theorem box26365_4_gram27_run0_eq : (box26365_4_gram26_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_4_gram27_run0 := by decide +kernel

private theorem box26365_4_gram27_run : box26365_4_gram26_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_4_gram27_run0 :=
  box26365_4_gram27_run0_eq

def box26365_4_gram27 : Tree 12 := .close 1 0x4120
private theorem box26365_4_gram27_checked : box26365_4_gram27.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram26_left = true :=
  Tree.checkToFrom_close_eq box26365_4_gram27_run (by decide +kernel)

private theorem box26365_4_gram28_run : box26365_4_gram26_right.bind (run row26365Orientation.signs 0 0x0) = box26365_4_gram26_right :=
  run_from_zero row26365Orientation.signs 0 box26365_4_gram26_right

private def box26365_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram26_right 0 0 2 9 (-135236266643703) false).map Grid.toRows)
private def box26365_4_gram28_left : Option (Grid 12) := box26365_4_gram28_leftRows.map Grid.ofRows
private theorem box26365_4_gram28_left_eq : splitChild? row26365Orientation.signs box26365_4_gram26_right 0 0 2 9 (-135236266643703) false = box26365_4_gram28_left := by decide +kernel

private def box26365_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram26_right 0 0 2 9 (-135236266643703) true).map Grid.toRows)
private def box26365_4_gram28_right : Option (Grid 12) := box26365_4_gram28_rightRows.map Grid.ofRows
private theorem box26365_4_gram28_right_eq : splitChild? row26365Orientation.signs box26365_4_gram26_right 0 0 2 9 (-135236266643703) true = box26365_4_gram28_right := by decide +kernel

private def box26365_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram28_left.bind (run row26365Orientation.signs 30 0xa297a186a16565a1a041a821a940a186a16565a1a261a041a821a186a16565a1a821a261a186a821a16565a1a261a186a821a297a165529374929042))).map Grid.toRows)
private def box26365_4_gram29_run0 : Option (Grid 12) := box26365_4_gram29_run0Rows.map Grid.ofRows
private theorem box26365_4_gram29_run0_eq : (box26365_4_gram28_left.bind (run row26365Orientation.signs 30 0xa297a186a16565a1a041a821a940a186a16565a1a261a041a821a186a16565a1a821a261a186a821a16565a1a261a186a821a297a165529374929042)) = box26365_4_gram29_run0 := by decide +kernel

private theorem box26365_4_gram29_run : box26365_4_gram28_left.bind (run row26365Orientation.signs 30 0xa297a186a16565a1a041a821a940a186a16565a1a261a041a821a186a16565a1a821a261a186a821a16565a1a261a186a821a297a165529374929042) = box26365_4_gram29_run0 :=
  box26365_4_gram29_run0_eq

private def box26365_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram29_run0 0 0 2 4 (-128863722256698) false).map Grid.toRows)
private def box26365_4_gram29_left : Option (Grid 12) := box26365_4_gram29_leftRows.map Grid.ofRows
private theorem box26365_4_gram29_left_eq : splitChild? row26365Orientation.signs box26365_4_gram29_run0 0 0 2 4 (-128863722256698) false = box26365_4_gram29_left := by decide +kernel

private def box26365_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram29_run0 0 0 2 4 (-128863722256698) true).map Grid.toRows)
private def box26365_4_gram29_right : Option (Grid 12) := box26365_4_gram29_rightRows.map Grid.ofRows
private theorem box26365_4_gram29_right_eq : splitChild? row26365Orientation.signs box26365_4_gram29_run0 0 0 2 4 (-128863722256698) true = box26365_4_gram29_right := by decide +kernel

private def box26365_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram29_left.bind (run row26365Orientation.signs 32 0xb392b382b972b932b281b321b1a9b29782a6b1a5b382b932b532a951a2515321b29782a6a165b382b93265a1a297b28782a6a165529387b2b38265a18761a951a25153219140a297b28782a67196a186a165529387b2907265a18761a951a251a82153219140a297b2877196a186a1655293709290727642704265a18761a951a2519041a821532191407120a2977196a186a1655293769274929072964271427042913265a1a251a8215321a94032402140))).map Grid.toRows)
private def box26365_4_gram30_run0 : Option (Grid 12) := box26365_4_gram30_run0Rows.map Grid.ofRows
private theorem box26365_4_gram30_run0_eq : (box26365_4_gram29_left.bind (run row26365Orientation.signs 32 0xb392b382b972b932b281b321b1a9b29782a6b1a5b382b932b532a951a2515321b29782a6a165b382b93265a1a297b28782a6a165529387b2b38265a18761a951a25153219140a297b28782a67196a186a165529387b2907265a18761a951a251a82153219140a297b2877196a186a1655293709290727642704265a18761a951a2519041a821532191407120a2977196a186a1655293769274929072964271427042913265a1a251a8215321a94032402140)) = box26365_4_gram30_run0 := by decide +kernel

private def box26365_4_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram30_run0.bind (run row26365Orientation.signs 32 0xb392b382b972b932b281b321b1a9b29782a6b1a5b382b932b532a951a2515321b29782a6a165b382b93265a1a297b28782a6a165529387b2b38265a18761a951a25153219140a297b28782a67196a186a165529387b2907265a18761a951a251a82153219140a297b2877196a186a1655293))).map Grid.toRows)
private def box26365_4_gram30_run32 : Option (Grid 12) := box26365_4_gram30_run32Rows.map Grid.ofRows
private theorem box26365_4_gram30_run32_eq : (box26365_4_gram30_run0.bind (run row26365Orientation.signs 32 0xb392b382b972b932b281b321b1a9b29782a6b1a5b382b932b532a951a2515321b29782a6a165b382b93265a1a297b28782a6a165529387b2b38265a18761a951a25153219140a297b28782a67196a186a165529387b2907265a18761a951a251a82153219140a297b2877196a186a1655293)) = box26365_4_gram30_run32 := by decide +kernel

private def box26365_4_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram30_run32.bind (run row26365Orientation.signs 25 0xb392b382b972b932b281b321b1a9b29782a6b1a5b382b932b532a951a2515321b29782a6a165b382b93265a1a297b28782a6))).map Grid.toRows)
private def box26365_4_gram30_run64 : Option (Grid 12) := box26365_4_gram30_run64Rows.map Grid.ofRows
private theorem box26365_4_gram30_run64_eq : (box26365_4_gram30_run32.bind (run row26365Orientation.signs 25 0xb392b382b972b932b281b321b1a9b29782a6b1a5b382b932b532a951a2515321b29782a6a165b382b93265a1a297b28782a6)) = box26365_4_gram30_run64 := by decide +kernel

private theorem box26365_4_gram30_run : box26365_4_gram29_left.bind (run row26365Orientation.signs 89 0xb392b382b972b932b281b321b1a9b29782a6b1a5b382b932b532a951a2515321b29782a6a165b382b93265a1a297b28782a6a165529387b2b38265a18761a951a25153219140a297b28782a67196a186a165529387b2907265a18761a951a251a82153219140a297b2877196a186a1655293709290727642704265a18761a951a2519041a821532191407120a2977196a186a1655293769274929072964271427042913265a1a251a8215321a94032402140) = box26365_4_gram30_run64 :=
  run_from_eq row26365Orientation.signs 32 57 0xb392b382b972b932b281b321b1a9b29782a6b1a5b382b932b532a951a2515321b29782a6a165b382b93265a1a297b28782a6a165529387b2b38265a18761a951a25153219140a297b28782a67196a186a165529387b2907265a18761a951a251a82153219140a297b2877196a186a1655293709290727642704265a18761a951a2519041a821532191407120a2977196a186a1655293769274929072964271427042913265a1a251a8215321a94032402140 box26365_4_gram30_run0_eq (run_from_eq row26365Orientation.signs 32 25 0xb392b382b972b932b281b321b1a9b29782a6b1a5b382b932b532a951a2515321b29782a6a165b382b93265a1a297b28782a6a165529387b2b38265a18761a951a25153219140a297b28782a67196a186a165529387b2907265a18761a951a251a82153219140a297b2877196a186a1655293 box26365_4_gram30_run32_eq (box26365_4_gram30_run64_eq))

def box26365_4_gram30 : Tree 12 := .close 89 0xb392b382b972b932b281b321b1a9b29782a6b1a5b382b932b532a951a2515321b29782a6a165b382b93265a1a297b28782a6a165529387b2b38265a18761a951a25153219140a297b28782a67196a186a165529387b2907265a18761a951a251a82153219140a297b2877196a186a1655293709290727642704265a18761a951a2519041a821532191407120a2977196a186a1655293769274929072964271427042913265a1a251a8215321a94032402140
private theorem box26365_4_gram30_checked : box26365_4_gram30.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram29_left = true :=
  Tree.checkToFrom_close_eq box26365_4_gram30_run (by decide +kernel)

private def box26365_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram29_right.bind (run row26365Orientation.signs 20 0xa297a16565a1a261a951a186a821a297a16565a1a261a951a186a821a297a9519130907270427492))).map Grid.toRows)
private def box26365_4_gram31_run0 : Option (Grid 12) := box26365_4_gram31_run0Rows.map Grid.ofRows
private theorem box26365_4_gram31_run0_eq : (box26365_4_gram29_right.bind (run row26365Orientation.signs 20 0xa297a16565a1a261a951a186a821a297a16565a1a261a951a186a821a297a9519130907270427492)) = box26365_4_gram31_run0 := by decide +kernel

private theorem box26365_4_gram31_run : box26365_4_gram29_right.bind (run row26365Orientation.signs 20 0xa297a16565a1a261a951a186a821a297a16565a1a261a951a186a821a297a9519130907270427492) = box26365_4_gram31_run0 :=
  box26365_4_gram31_run0_eq

private def box26365_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram31_run0 0 0 2 9 (-146969399315282) false).map Grid.toRows)
private def box26365_4_gram31_left : Option (Grid 12) := box26365_4_gram31_leftRows.map Grid.ofRows
private theorem box26365_4_gram31_left_eq : splitChild? row26365Orientation.signs box26365_4_gram31_run0 0 0 2 9 (-146969399315282) false = box26365_4_gram31_left := by decide +kernel

private def box26365_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram31_run0 0 0 2 9 (-146969399315282) true).map Grid.toRows)
private def box26365_4_gram31_right : Option (Grid 12) := box26365_4_gram31_rightRows.map Grid.ofRows
private theorem box26365_4_gram31_right_eq : splitChild? row26365Orientation.signs box26365_4_gram31_run0 0 0 2 9 (-146969399315282) true = box26365_4_gram31_right := by decide +kernel

private def box26365_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram31_left.bind (run row26365Orientation.signs 26 0xa297a742a251a186a821a297a165a74265a161942194a2519140a1862194907270429041a82191409130a2975293749290729642))).map Grid.toRows)
private def box26365_4_gram32_run0 : Option (Grid 12) := box26365_4_gram32_run0Rows.map Grid.ofRows
private theorem box26365_4_gram32_run0_eq : (box26365_4_gram31_left.bind (run row26365Orientation.signs 26 0xa297a742a251a186a821a297a165a74265a161942194a2519140a1862194907270429041a82191409130a2975293749290729642)) = box26365_4_gram32_run0 := by decide +kernel

private theorem box26365_4_gram32_run : box26365_4_gram31_left.bind (run row26365Orientation.signs 26 0xa297a742a251a186a821a297a165a74265a161942194a2519140a1862194907270429041a82191409130a2975293749290729642) = box26365_4_gram32_run0 :=
  box26365_4_gram32_run0_eq

private def box26365_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram32_run0 0 0 2 4 (-119568744540360) false).map Grid.toRows)
private def box26365_4_gram32_left : Option (Grid 12) := box26365_4_gram32_leftRows.map Grid.ofRows
private theorem box26365_4_gram32_left_eq : splitChild? row26365Orientation.signs box26365_4_gram32_run0 0 0 2 4 (-119568744540360) false = box26365_4_gram32_left := by decide +kernel

private def box26365_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram32_run0 0 0 2 4 (-119568744540360) true).map Grid.toRows)
private def box26365_4_gram32_right : Option (Grid 12) := box26365_4_gram32_rightRows.map Grid.ofRows
private theorem box26365_4_gram32_right_eq : splitChild? row26365Orientation.signs box26365_4_gram32_run0 0 0 2 4 (-119568744540360) true = box26365_4_gram32_right := by decide +kernel

private def box26365_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram32_left.bind (run row26365Orientation.signs 21 0xa186a1956194a962a951a2519140a297a18691a56194219452939072a962a74296427042a25132402140))).map Grid.toRows)
private def box26365_4_gram33_run0 : Option (Grid 12) := box26365_4_gram33_run0Rows.map Grid.ofRows
private theorem box26365_4_gram33_run0_eq : (box26365_4_gram32_left.bind (run row26365Orientation.signs 21 0xa186a1956194a962a951a2519140a297a18691a56194219452939072a962a74296427042a25132402140)) = box26365_4_gram33_run0 := by decide +kernel

private theorem box26365_4_gram33_run : box26365_4_gram32_left.bind (run row26365Orientation.signs 21 0xa186a1956194a962a951a2519140a297a18691a56194219452939072a962a74296427042a25132402140) = box26365_4_gram33_run0 :=
  box26365_4_gram33_run0_eq

def box26365_4_gram33 : Tree 12 := .close 21 0xa186a1956194a962a951a2519140a297a18691a56194219452939072a962a74296427042a25132402140
private theorem box26365_4_gram33_checked : box26365_4_gram33.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram32_left = true :=
  Tree.checkToFrom_close_eq box26365_4_gram33_run (by decide +kernel)

private def box26365_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram32_right.bind (run row26365Orientation.signs 2 0x94209042))).map Grid.toRows)
private def box26365_4_gram34_run0 : Option (Grid 12) := box26365_4_gram34_run0Rows.map Grid.ofRows
private theorem box26365_4_gram34_run0_eq : (box26365_4_gram32_right.bind (run row26365Orientation.signs 2 0x94209042)) = box26365_4_gram34_run0 := by decide +kernel

private theorem box26365_4_gram34_run : box26365_4_gram32_right.bind (run row26365Orientation.signs 2 0x94209042) = box26365_4_gram34_run0 :=
  box26365_4_gram34_run0_eq

def box26365_4_gram34 : Tree 12 := .close 2 0x94209042
private theorem box26365_4_gram34_checked : box26365_4_gram34.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram32_right = true :=
  Tree.checkToFrom_close_eq box26365_4_gram34_run (by decide +kernel)

def box26365_4_gram32 : Tree 12 := .split 26 0xa297a742a251a186a821a297a165a74265a161942194a2519140a1862194907270429041a82191409130a2975293749290729642 2 4 (-119568744540360) box26365_4_gram33 box26365_4_gram34
private theorem box26365_4_gram32_checked : box26365_4_gram32.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram31_left = true :=
  Tree.checkToFrom_split_eq box26365_4_gram32_run box26365_4_gram32_left_eq box26365_4_gram32_right_eq box26365_4_gram33_checked box26365_4_gram34_checked

private def box26365_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram31_right.bind (run row26365Orientation.signs 32 0x86a1a86181a6a186a1956194a9629642a951a251a82192409140a297a18661942194529390729642a951a8213290934092409140a297a186a16521947092907265a1a951a2519041a821914091307096a186219452937692609290729642a821))).map Grid.toRows)
private def box26365_4_gram35_run0 : Option (Grid 12) := box26365_4_gram35_run0Rows.map Grid.ofRows
private theorem box26365_4_gram35_run0_eq : (box26365_4_gram31_right.bind (run row26365Orientation.signs 32 0x86a1a86181a6a186a1956194a9629642a951a251a82192409140a297a18661942194529390729642a951a8213290934092409140a297a186a16521947092907265a1a951a2519041a821914091307096a186219452937692609290729642a821)) = box26365_4_gram35_run0 := by decide +kernel

private def box26365_4_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram35_run0.bind (run row26365Orientation.signs 16 0x86a1a86181a6a186a1956194a9629642a951a251a82192409140a297a1866194))).map Grid.toRows)
private def box26365_4_gram35_run32 : Option (Grid 12) := box26365_4_gram35_run32Rows.map Grid.ofRows
private theorem box26365_4_gram35_run32_eq : (box26365_4_gram35_run0.bind (run row26365Orientation.signs 16 0x86a1a86181a6a186a1956194a9629642a951a251a82192409140a297a1866194)) = box26365_4_gram35_run32 := by decide +kernel

private theorem box26365_4_gram35_run : box26365_4_gram31_right.bind (run row26365Orientation.signs 48 0x86a1a86181a6a186a1956194a9629642a951a251a82192409140a297a18661942194529390729642a951a8213290934092409140a297a186a16521947092907265a1a951a2519041a821914091307096a186219452937692609290729642a821) = box26365_4_gram35_run32 :=
  run_from_eq row26365Orientation.signs 32 16 0x86a1a86181a6a186a1956194a9629642a951a251a82192409140a297a18661942194529390729642a951a8213290934092409140a297a186a16521947092907265a1a951a2519041a821914091307096a186219452937692609290729642a821 box26365_4_gram35_run0_eq (box26365_4_gram35_run32_eq)

def box26365_4_gram35 : Tree 12 := .close 48 0x86a1a86181a6a186a1956194a9629642a951a251a82192409140a297a18661942194529390729642a951a8213290934092409140a297a186a16521947092907265a1a951a2519041a821914091307096a186219452937692609290729642a821
private theorem box26365_4_gram35_checked : box26365_4_gram35.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram31_right = true :=
  Tree.checkToFrom_close_eq box26365_4_gram35_run (by decide +kernel)

def box26365_4_gram31 : Tree 12 := .split 20 0xa297a16565a1a261a951a186a821a297a16565a1a261a951a186a821a297a9519130907270427492 2 9 (-146969399315282) box26365_4_gram32 box26365_4_gram35
private theorem box26365_4_gram31_checked : box26365_4_gram31.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram29_right = true :=
  Tree.checkToFrom_split_eq box26365_4_gram31_run box26365_4_gram31_left_eq box26365_4_gram31_right_eq box26365_4_gram32_checked box26365_4_gram35_checked

def box26365_4_gram29 : Tree 12 := .split 30 0xa297a186a16565a1a041a821a940a186a16565a1a261a041a821a186a16565a1a821a261a186a821a16565a1a261a186a821a297a165529374929042 2 4 (-128863722256698) box26365_4_gram30 box26365_4_gram31
private theorem box26365_4_gram29_checked : box26365_4_gram29.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram28_left = true :=
  Tree.checkToFrom_split_eq box26365_4_gram29_run box26365_4_gram29_left_eq box26365_4_gram29_right_eq box26365_4_gram30_checked box26365_4_gram31_checked

private def box26365_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram28_right.bind (run row26365Orientation.signs 32 0xa186a16565a1a251a821a186a16565a1a251a821a186a165529365a1a251a82132909140a186a1655293907265a1a251a82132907096a186a16576926092907265a1a251a82196407096a186a165529365a1a8213290a251a1865293769260929072a821329096407096a16590729041913070969072709676927492609296429042))).map Grid.toRows)
private def box26365_4_gram36_run0 : Option (Grid 12) := box26365_4_gram36_run0Rows.map Grid.ofRows
private theorem box26365_4_gram36_run0_eq : (box26365_4_gram28_right.bind (run row26365Orientation.signs 32 0xa186a16565a1a251a821a186a16565a1a251a821a186a165529365a1a251a82132909140a186a1655293907265a1a251a82132907096a186a16576926092907265a1a251a82196407096a186a165529365a1a8213290a251a1865293769260929072a821329096407096a16590729041913070969072709676927492609296429042)) = box26365_4_gram36_run0 := by decide +kernel

private def box26365_4_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram36_run0.bind (run row26365Orientation.signs 32 0xa186a16565a1a251a821a186a16565a1a251a821a186a165529365a1a251a82132909140a186a1655293907265a1a251a82132907096a186a16576926092907265a1))).map Grid.toRows)
private def box26365_4_gram36_run32 : Option (Grid 12) := box26365_4_gram36_run32Rows.map Grid.ofRows
private theorem box26365_4_gram36_run32_eq : (box26365_4_gram36_run0.bind (run row26365Orientation.signs 32 0xa186a16565a1a251a821a186a16565a1a251a821a186a165529365a1a251a82132909140a186a1655293907265a1a251a82132907096a186a16576926092907265a1)) = box26365_4_gram36_run32 := by decide +kernel

private def box26365_4_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram36_run32.bind (run row26365Orientation.signs 1 0xa186))).map Grid.toRows)
private def box26365_4_gram36_run64 : Option (Grid 12) := box26365_4_gram36_run64Rows.map Grid.ofRows
private theorem box26365_4_gram36_run64_eq : (box26365_4_gram36_run32.bind (run row26365Orientation.signs 1 0xa186)) = box26365_4_gram36_run64 := by decide +kernel

private theorem box26365_4_gram36_run : box26365_4_gram28_right.bind (run row26365Orientation.signs 65 0xa186a16565a1a251a821a186a16565a1a251a821a186a165529365a1a251a82132909140a186a1655293907265a1a251a82132907096a186a16576926092907265a1a251a82196407096a186a165529365a1a8213290a251a1865293769260929072a821329096407096a16590729041913070969072709676927492609296429042) = box26365_4_gram36_run64 :=
  run_from_eq row26365Orientation.signs 32 33 0xa186a16565a1a251a821a186a16565a1a251a821a186a165529365a1a251a82132909140a186a1655293907265a1a251a82132907096a186a16576926092907265a1a251a82196407096a186a165529365a1a8213290a251a1865293769260929072a821329096407096a16590729041913070969072709676927492609296429042 box26365_4_gram36_run0_eq (run_from_eq row26365Orientation.signs 32 1 0xa186a16565a1a251a821a186a16565a1a251a821a186a165529365a1a251a82132909140a186a1655293907265a1a251a82132907096a186a16576926092907265a1 box26365_4_gram36_run32_eq (box26365_4_gram36_run64_eq))

private def box26365_4_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram36_run64 0 0 2 4 (-128863722256698) false).map Grid.toRows)
private def box26365_4_gram36_left : Option (Grid 12) := box26365_4_gram36_leftRows.map Grid.ofRows
private theorem box26365_4_gram36_left_eq : splitChild? row26365Orientation.signs box26365_4_gram36_run64 0 0 2 4 (-128863722256698) false = box26365_4_gram36_left := by decide +kernel

private def box26365_4_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram36_run64 0 0 2 4 (-128863722256698) true).map Grid.toRows)
private def box26365_4_gram36_right : Option (Grid 12) := box26365_4_gram36_rightRows.map Grid.ofRows
private theorem box26365_4_gram36_right_eq : splitChild? row26365Orientation.signs box26365_4_gram36_run64 0 0 2 4 (-128863722256698) true = box26365_4_gram36_right := by decide +kernel

private def box26365_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram36_left.bind (run row26365Orientation.signs 18 0xa195a962a261a2519140a18691a5a19552939072a96296427042a951a251a82132402140))).map Grid.toRows)
private def box26365_4_gram37_run0 : Option (Grid 12) := box26365_4_gram37_run0Rows.map Grid.ofRows
private theorem box26365_4_gram37_run0_eq : (box26365_4_gram36_left.bind (run row26365Orientation.signs 18 0xa195a962a261a2519140a18691a5a19552939072a96296427042a951a251a82132402140)) = box26365_4_gram37_run0 := by decide +kernel

private theorem box26365_4_gram37_run : box26365_4_gram36_left.bind (run row26365Orientation.signs 18 0xa195a962a261a2519140a18691a5a19552939072a96296427042a951a251a82132402140) = box26365_4_gram37_run0 :=
  box26365_4_gram37_run0_eq

def box26365_4_gram37 : Tree 12 := .close 18 0xa195a962a261a2519140a18691a5a19552939072a96296427042a951a251a82132402140
private theorem box26365_4_gram37_checked : box26365_4_gram37.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram36_left = true :=
  Tree.checkToFrom_close_eq box26365_4_gram37_run (by decide +kernel)

private def box26365_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram36_right.bind (run row26365Orientation.signs 27 0xa195a194a953a962a251a3215321964093403240914021403210a386a376219473649072604263409140631070647492609296429042))).map Grid.toRows)
private def box26365_4_gram38_run0 : Option (Grid 12) := box26365_4_gram38_run0Rows.map Grid.ofRows
private theorem box26365_4_gram38_run0_eq : (box26365_4_gram36_right.bind (run row26365Orientation.signs 27 0xa195a194a953a962a251a3215321964093403240914021403210a386a376219473649072604263409140631070647492609296429042)) = box26365_4_gram38_run0 := by decide +kernel

private theorem box26365_4_gram38_run : box26365_4_gram36_right.bind (run row26365Orientation.signs 27 0xa195a194a953a962a251a3215321964093403240914021403210a386a376219473649072604263409140631070647492609296429042) = box26365_4_gram38_run0 :=
  box26365_4_gram38_run0_eq

def box26365_4_gram38 : Tree 12 := .close 27 0xa195a194a953a962a251a3215321964093403240914021403210a386a376219473649072604263409140631070647492609296429042
private theorem box26365_4_gram38_checked : box26365_4_gram38.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram36_right = true :=
  Tree.checkToFrom_close_eq box26365_4_gram38_run (by decide +kernel)

def box26365_4_gram36 : Tree 12 := .split 65 0xa186a16565a1a251a821a186a16565a1a251a821a186a165529365a1a251a82132909140a186a1655293907265a1a251a82132907096a186a16576926092907265a1a251a82196407096a186a165529365a1a8213290a251a1865293769260929072a821329096407096a16590729041913070969072709676927492609296429042 2 4 (-128863722256698) box26365_4_gram37 box26365_4_gram38
private theorem box26365_4_gram36_checked : box26365_4_gram36.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram28_right = true :=
  Tree.checkToFrom_split_eq box26365_4_gram36_run box26365_4_gram36_left_eq box26365_4_gram36_right_eq box26365_4_gram37_checked box26365_4_gram38_checked

def box26365_4_gram28 : Tree 12 := .split 0 0x0 2 9 (-135236266643703) box26365_4_gram29 box26365_4_gram36
private theorem box26365_4_gram28_checked : box26365_4_gram28.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram26_right = true :=
  Tree.checkToFrom_split_eq box26365_4_gram28_run box26365_4_gram28_left_eq box26365_4_gram28_right_eq box26365_4_gram29_checked box26365_4_gram36_checked

def box26365_4_gram26 : Tree 12 := .split 0 0x0 2 4 (-147453677689374) box26365_4_gram27 box26365_4_gram28
theorem box26365_4_gram26_checked : box26365_4_gram26.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box26365_4_gram26_run box26365_4_gram26_left_eq box26365_4_gram26_right_eq box26365_4_gram27_checked box26365_4_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
