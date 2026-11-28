module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box15.Bounds

/-! # Gram checks for row 27689 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_15_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram103_right.bind (run row27689Orientation.signs 1 0xa387))).map Grid.toRows)
private def box27689_15_gram127_run0 : Option (Grid 12) := box27689_15_gram127_run0Rows.map Grid.ofRows
private theorem box27689_15_gram127_run0_eq : (box27689_15_gram103_right.bind (run row27689Orientation.signs 1 0xa387)) = box27689_15_gram127_run0 := by decide +kernel

private theorem box27689_15_gram127_run : box27689_15_gram103_right.bind (run row27689Orientation.signs 1 0xa387) = box27689_15_gram127_run0 :=
  box27689_15_gram127_run0_eq

private def box27689_15_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram127_run0 0 0 1 7 (-51229974077356) false).map Grid.toRows)
private def box27689_15_gram127_left : Option (Grid 12) := box27689_15_gram127_leftRows.map Grid.ofRows
private theorem box27689_15_gram127_left_eq : splitChild? row27689Orientation.signs box27689_15_gram127_run0 0 0 1 7 (-51229974077356) false = box27689_15_gram127_left := by decide +kernel

private def box27689_15_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram127_run0 0 0 1 7 (-51229974077356) true).map Grid.toRows)
private def box27689_15_gram127_right : Option (Grid 12) := box27689_15_gram127_rightRows.map Grid.ofRows
private theorem box27689_15_gram127_right_eq : splitChild? row27689Orientation.signs box27689_15_gram127_run0 0 0 1 7 (-51229974077356) true = box27689_15_gram127_right := by decide +kernel

private def box27689_15_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram127_left.bind (run row27689Orientation.signs 9 0x504375212130321052a32173437182713271))).map Grid.toRows)
private def box27689_15_gram128_run0 : Option (Grid 12) := box27689_15_gram128_run0Rows.map Grid.ofRows
private theorem box27689_15_gram128_run0_eq : (box27689_15_gram127_left.bind (run row27689Orientation.signs 9 0x504375212130321052a32173437182713271)) = box27689_15_gram128_run0 := by decide +kernel

private theorem box27689_15_gram128_run : box27689_15_gram127_left.bind (run row27689Orientation.signs 9 0x504375212130321052a32173437182713271) = box27689_15_gram128_run0 :=
  box27689_15_gram128_run0_eq

private def box27689_15_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram128_run0 0 0 3 7 (110729809733630) false).map Grid.toRows)
private def box27689_15_gram128_left : Option (Grid 12) := box27689_15_gram128_leftRows.map Grid.ofRows
private theorem box27689_15_gram128_left_eq : splitChild? row27689Orientation.signs box27689_15_gram128_run0 0 0 3 7 (110729809733630) false = box27689_15_gram128_left := by decide +kernel

private def box27689_15_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram128_run0 0 0 3 7 (110729809733630) true).map Grid.toRows)
private def box27689_15_gram128_right : Option (Grid 12) := box27689_15_gram128_rightRows.map Grid.ofRows
private theorem box27689_15_gram128_right_eq : splitChild? row27689Orientation.signs box27689_15_gram128_run0 0 0 3 7 (110729809733630) true = box27689_15_gram128_right := by decide +kernel

private def box27689_15_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram128_left.bind (run row27689Orientation.signs 32 0xb375b1756175b193b573a273827381737621b576b3756175762132a02180b576617575a3b573a2738273a07380737153a05354715371435170517031762132a02180b375617575a3a2738273a07380737153a0535471537170517031762132a021806175a2738273a073762132a02180617575a3a273827380737153a05361525371705132a0218075a3a273827352738073a05353715031327075a353717051503175a3537143a7a38775a39173a0737031))).map Grid.toRows)
private def box27689_15_gram129_run0 : Option (Grid 12) := box27689_15_gram129_run0Rows.map Grid.ofRows
private theorem box27689_15_gram129_run0_eq : (box27689_15_gram128_left.bind (run row27689Orientation.signs 32 0xb375b1756175b193b573a273827381737621b576b3756175762132a02180b576617575a3b573a2738273a07380737153a05354715371435170517031762132a02180b375617575a3a2738273a07380737153a0535471537170517031762132a021806175a2738273a073762132a02180617575a3a273827380737153a05361525371705132a0218075a3a273827352738073a05353715031327075a353717051503175a3537143a7a38775a39173a0737031)) = box27689_15_gram129_run0 := by decide +kernel

private def box27689_15_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram129_run0.bind (run row27689Orientation.signs 32 0xb375b1756175b193b573a273827381737621b576b3756175762132a02180b576617575a3b573a2738273a07380737153a05354715371435170517031762132a02180b375617575a3a2738273a07380737153a0535471537170517031762132a021806175a2738273a073762132a021806175))).map Grid.toRows)
private def box27689_15_gram129_run32 : Option (Grid 12) := box27689_15_gram129_run32Rows.map Grid.ofRows
private theorem box27689_15_gram129_run32_eq : (box27689_15_gram129_run0.bind (run row27689Orientation.signs 32 0xb375b1756175b193b573a273827381737621b576b3756175762132a02180b576617575a3b573a2738273a07380737153a05354715371435170517031762132a02180b375617575a3a2738273a07380737153a0535471537170517031762132a021806175a2738273a073762132a021806175)) = box27689_15_gram129_run32 := by decide +kernel

private def box27689_15_gram129_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram129_run32.bind (run row27689Orientation.signs 25 0xb375b1756175b193b573a273827381737621b576b3756175762132a02180b576617575a3b573a2738273a07380737153a053))).map Grid.toRows)
private def box27689_15_gram129_run64 : Option (Grid 12) := box27689_15_gram129_run64Rows.map Grid.ofRows
private theorem box27689_15_gram129_run64_eq : (box27689_15_gram129_run32.bind (run row27689Orientation.signs 25 0xb375b1756175b193b573a273827381737621b576b3756175762132a02180b576617575a3b573a2738273a07380737153a053)) = box27689_15_gram129_run64 := by decide +kernel

private theorem box27689_15_gram129_run : box27689_15_gram128_left.bind (run row27689Orientation.signs 89 0xb375b1756175b193b573a273827381737621b576b3756175762132a02180b576617575a3b573a2738273a07380737153a05354715371435170517031762132a02180b375617575a3a2738273a07380737153a0535471537170517031762132a021806175a2738273a073762132a02180617575a3a273827380737153a05361525371705132a0218075a3a273827352738073a05353715031327075a353717051503175a3537143a7a38775a39173a0737031) = box27689_15_gram129_run64 :=
  run_from_eq row27689Orientation.signs 32 57 0xb375b1756175b193b573a273827381737621b576b3756175762132a02180b576617575a3b573a2738273a07380737153a05354715371435170517031762132a02180b375617575a3a2738273a07380737153a0535471537170517031762132a021806175a2738273a073762132a02180617575a3a273827380737153a05361525371705132a0218075a3a273827352738073a05353715031327075a353717051503175a3537143a7a38775a39173a0737031 box27689_15_gram129_run0_eq (run_from_eq row27689Orientation.signs 32 25 0xb375b1756175b193b573a273827381737621b576b3756175762132a02180b576617575a3b573a2738273a07380737153a05354715371435170517031762132a02180b375617575a3a2738273a07380737153a0535471537170517031762132a021806175a2738273a073762132a021806175 box27689_15_gram129_run32_eq (box27689_15_gram129_run64_eq))

private def box27689_15_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram129_run64 0 0 1 7 (-61686996719588) false).map Grid.toRows)
private def box27689_15_gram129_left : Option (Grid 12) := box27689_15_gram129_leftRows.map Grid.ofRows
private theorem box27689_15_gram129_left_eq : splitChild? row27689Orientation.signs box27689_15_gram129_run64 0 0 1 7 (-61686996719588) false = box27689_15_gram129_left := by decide +kernel

private def box27689_15_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram129_run64 0 0 1 7 (-61686996719588) true).map Grid.toRows)
private def box27689_15_gram129_right : Option (Grid 12) := box27689_15_gram129_rightRows.map Grid.ofRows
private theorem box27689_15_gram129_right_eq : splitChild? row27689Orientation.signs box27689_15_gram129_run64 0 0 1 7 (-61686996719588) true = box27689_15_gram129_right := by decide +kernel

private def box27689_15_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram129_left.bind (run row27689Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27689_15_gram130_run0 : Option (Grid 12) := box27689_15_gram130_run0Rows.map Grid.ofRows
private theorem box27689_15_gram130_run0_eq : (box27689_15_gram129_left.bind (run row27689Orientation.signs 1 0x7531)) = box27689_15_gram130_run0 := by decide +kernel

private theorem box27689_15_gram130_run : box27689_15_gram129_left.bind (run row27689Orientation.signs 1 0x7531) = box27689_15_gram130_run0 :=
  box27689_15_gram130_run0_eq

def box27689_15_gram130 : Tree 12 := .close 1 0x7531
private theorem box27689_15_gram130_checked : box27689_15_gram130.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram129_left = true :=
  Tree.checkToFrom_close_eq box27689_15_gram130_run (by decide +kernel)

private def box27689_15_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram129_right.bind (run row27689Orientation.signs 32 0xb781b741b490b480b17676856175b184b08475a385738073b07286b1b78185715371b261705140317621b4902180b176617575a3b193b083827381738073b072b78153714371b2614351705170314031762132a02180))).map Grid.toRows)
private def box27689_15_gram131_run0 : Option (Grid 12) := box27689_15_gram131_run0Rows.map Grid.ofRows
private theorem box27689_15_gram131_run0_eq : (box27689_15_gram129_right.bind (run row27689Orientation.signs 32 0xb781b741b490b480b17676856175b184b08475a385738073b07286b1b78185715371b261705140317621b4902180b176617575a3b193b083827381738073b072b78153714371b2614351705170314031762132a02180)) = box27689_15_gram131_run0 := by decide +kernel

private def box27689_15_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram131_run0.bind (run row27689Orientation.signs 11 0xb781b741b490b480b17676856175b184b08475a38573))).map Grid.toRows)
private def box27689_15_gram131_run32 : Option (Grid 12) := box27689_15_gram131_run32Rows.map Grid.ofRows
private theorem box27689_15_gram131_run32_eq : (box27689_15_gram131_run0.bind (run row27689Orientation.signs 11 0xb781b741b490b480b17676856175b184b08475a38573)) = box27689_15_gram131_run32 := by decide +kernel

private theorem box27689_15_gram131_run : box27689_15_gram129_right.bind (run row27689Orientation.signs 43 0xb781b741b490b480b17676856175b184b08475a385738073b07286b1b78185715371b261705140317621b4902180b176617575a3b193b083827381738073b072b78153714371b2614351705170314031762132a02180) = box27689_15_gram131_run32 :=
  run_from_eq row27689Orientation.signs 32 11 0xb781b741b490b480b17676856175b184b08475a385738073b07286b1b78185715371b261705140317621b4902180b176617575a3b193b083827381738073b072b78153714371b2614351705170314031762132a02180 box27689_15_gram131_run0_eq (box27689_15_gram131_run32_eq)

def box27689_15_gram131 : Tree 12 := .close 43 0xb781b741b490b480b17676856175b184b08475a385738073b07286b1b78185715371b261705140317621b4902180b176617575a3b193b083827381738073b072b78153714371b2614351705170314031762132a02180
private theorem box27689_15_gram131_checked : box27689_15_gram131.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram129_right = true :=
  Tree.checkToFrom_close_eq box27689_15_gram131_run (by decide +kernel)

def box27689_15_gram129 : Tree 12 := .split 89 0xb375b1756175b193b573a273827381737621b576b3756175762132a02180b576617575a3b573a2738273a07380737153a05354715371435170517031762132a02180b375617575a3a2738273a07380737153a0535471537170517031762132a021806175a2738273a073762132a02180617575a3a273827380737153a05361525371705132a0218075a3a273827352738073a05353715031327075a353717051503175a3537143a7a38775a39173a0737031 1 7 (-61686996719588) box27689_15_gram130 box27689_15_gram131
private theorem box27689_15_gram129_checked : box27689_15_gram129.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram128_left = true :=
  Tree.checkToFrom_split_eq box27689_15_gram129_run box27689_15_gram129_left_eq box27689_15_gram129_right_eq box27689_15_gram130_checked box27689_15_gram131_checked

private def box27689_15_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram128_right.bind (run row27689Orientation.signs 3 0xa37575a37531))).map Grid.toRows)
private def box27689_15_gram132_run0 : Option (Grid 12) := box27689_15_gram132_run0Rows.map Grid.ofRows
private theorem box27689_15_gram132_run0_eq : (box27689_15_gram128_right.bind (run row27689Orientation.signs 3 0xa37575a37531)) = box27689_15_gram132_run0 := by decide +kernel

private theorem box27689_15_gram132_run : box27689_15_gram128_right.bind (run row27689Orientation.signs 3 0xa37575a37531) = box27689_15_gram132_run0 :=
  box27689_15_gram132_run0_eq

def box27689_15_gram132 : Tree 12 := .close 3 0xa37575a37531
private theorem box27689_15_gram132_checked : box27689_15_gram132.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram128_right = true :=
  Tree.checkToFrom_close_eq box27689_15_gram132_run (by decide +kernel)

def box27689_15_gram128 : Tree 12 := .split 9 0x504375212130321052a32173437182713271 3 7 (110729809733630) box27689_15_gram129 box27689_15_gram132
private theorem box27689_15_gram128_checked : box27689_15_gram128.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram127_left = true :=
  Tree.checkToFrom_split_eq box27689_15_gram128_run box27689_15_gram128_left_eq box27689_15_gram128_right_eq box27689_15_gram129_checked box27689_15_gram132_checked

private def box27689_15_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram127_right.bind (run row27689Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27689_15_gram133_run0 : Option (Grid 12) := box27689_15_gram133_run0Rows.map Grid.ofRows
private theorem box27689_15_gram133_run0_eq : (box27689_15_gram127_right.bind (run row27689Orientation.signs 1 0x7541)) = box27689_15_gram133_run0 := by decide +kernel

private theorem box27689_15_gram133_run : box27689_15_gram127_right.bind (run row27689Orientation.signs 1 0x7541) = box27689_15_gram133_run0 :=
  box27689_15_gram133_run0_eq

private def box27689_15_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram133_run0 0 0 3 7 (110729809733630) false).map Grid.toRows)
private def box27689_15_gram133_left : Option (Grid 12) := box27689_15_gram133_leftRows.map Grid.ofRows
private theorem box27689_15_gram133_left_eq : splitChild? row27689Orientation.signs box27689_15_gram133_run0 0 0 3 7 (110729809733630) false = box27689_15_gram133_left := by decide +kernel

private def box27689_15_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram133_run0 0 0 3 7 (110729809733630) true).map Grid.toRows)
private def box27689_15_gram133_right : Option (Grid 12) := box27689_15_gram133_rightRows.map Grid.ofRows
private theorem box27689_15_gram133_right_eq : splitChild? row27689Orientation.signs box27689_15_gram133_run0 0 0 3 7 (110729809733630) true = box27689_15_gram133_right := by decide +kernel

private def box27689_15_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram133_left.bind (run row27689Orientation.signs 6 0x43a775a38273a471a387a187))).map Grid.toRows)
private def box27689_15_gram134_run0 : Option (Grid 12) := box27689_15_gram134_run0Rows.map Grid.ofRows
private theorem box27689_15_gram134_run0_eq : (box27689_15_gram133_left.bind (run row27689Orientation.signs 6 0x43a775a38273a471a387a187)) = box27689_15_gram134_run0 := by decide +kernel

private theorem box27689_15_gram134_run : box27689_15_gram133_left.bind (run row27689Orientation.signs 6 0x43a775a38273a471a387a187) = box27689_15_gram134_run0 :=
  box27689_15_gram134_run0_eq

private def box27689_15_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram134_run0 0 0 1 7 (-40553173015479) false).map Grid.toRows)
private def box27689_15_gram134_left : Option (Grid 12) := box27689_15_gram134_leftRows.map Grid.ofRows
private theorem box27689_15_gram134_left_eq : splitChild? row27689Orientation.signs box27689_15_gram134_run0 0 0 1 7 (-40553173015479) false = box27689_15_gram134_left := by decide +kernel

private def box27689_15_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram134_run0 0 0 1 7 (-40553173015479) true).map Grid.toRows)
private def box27689_15_gram134_right : Option (Grid 12) := box27689_15_gram134_rightRows.map Grid.ofRows
private theorem box27689_15_gram134_right_eq : splitChild? row27689Orientation.signs box27689_15_gram134_run0 0 0 1 7 (-40553173015479) true = box27689_15_gram134_right := by decide +kernel

private def box27689_15_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram134_left.bind (run row27689Orientation.signs 32 0xb09490a3a073a953b072b781b481b261b490a94095b7b576b1766175b193b083b072b781b261705176212180b176b375617575a3b193537182717621b576b37663756175b5738073705176212180617575a38073975363725371827170517621218061a5b38475a353718271a051954140312180a18775a38173807350739143547163715371437182717031))).map Grid.toRows)
private def box27689_15_gram135_run0 : Option (Grid 12) := box27689_15_gram135_run0Rows.map Grid.ofRows
private theorem box27689_15_gram135_run0_eq : (box27689_15_gram134_left.bind (run row27689Orientation.signs 32 0xb09490a3a073a953b072b781b481b261b490a94095b7b576b1766175b193b083b072b781b261705176212180b176b375617575a3b193537182717621b576b37663756175b5738073705176212180617575a38073975363725371827170517621218061a5b38475a353718271a051954140312180a18775a38173807350739143547163715371437182717031)) = box27689_15_gram135_run0 := by decide +kernel

private def box27689_15_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram135_run0.bind (run row27689Orientation.signs 32 0xb09490a3a073a953b072b781b481b261b490a94095b7b576b1766175b193b083b072b781b261705176212180b176b375617575a3b193537182717621b576b37663756175b573807370517621))).map Grid.toRows)
private def box27689_15_gram135_run32 : Option (Grid 12) := box27689_15_gram135_run32Rows.map Grid.ofRows
private theorem box27689_15_gram135_run32_eq : (box27689_15_gram135_run0.bind (run row27689Orientation.signs 32 0xb09490a3a073a953b072b781b481b261b490a94095b7b576b1766175b193b083b072b781b261705176212180b176b375617575a3b193537182717621b576b37663756175b573807370517621)) = box27689_15_gram135_run32 := by decide +kernel

private def box27689_15_gram135_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram135_run32.bind (run row27689Orientation.signs 6 0xb09490a3a073a953b072b781))).map Grid.toRows)
private def box27689_15_gram135_run64 : Option (Grid 12) := box27689_15_gram135_run64Rows.map Grid.ofRows
private theorem box27689_15_gram135_run64_eq : (box27689_15_gram135_run32.bind (run row27689Orientation.signs 6 0xb09490a3a073a953b072b781)) = box27689_15_gram135_run64 := by decide +kernel

private theorem box27689_15_gram135_run : box27689_15_gram134_left.bind (run row27689Orientation.signs 70 0xb09490a3a073a953b072b781b481b261b490a94095b7b576b1766175b193b083b072b781b261705176212180b176b375617575a3b193537182717621b576b37663756175b5738073705176212180617575a38073975363725371827170517621218061a5b38475a353718271a051954140312180a18775a38173807350739143547163715371437182717031) = box27689_15_gram135_run64 :=
  run_from_eq row27689Orientation.signs 32 38 0xb09490a3a073a953b072b781b481b261b490a94095b7b576b1766175b193b083b072b781b261705176212180b176b375617575a3b193537182717621b576b37663756175b5738073705176212180617575a38073975363725371827170517621218061a5b38475a353718271a051954140312180a18775a38173807350739143547163715371437182717031 box27689_15_gram135_run0_eq (run_from_eq row27689Orientation.signs 32 6 0xb09490a3a073a953b072b781b481b261b490a94095b7b576b1766175b193b083b072b781b261705176212180b176b375617575a3b193537182717621b576b37663756175b573807370517621 box27689_15_gram135_run32_eq (box27689_15_gram135_run64_eq))

def box27689_15_gram135 : Tree 12 := .close 70 0xb09490a3a073a953b072b781b481b261b490a94095b7b576b1766175b193b083b072b781b261705176212180b176b375617575a3b193537182717621b576b37663756175b5738073705176212180617575a38073975363725371827170517621218061a5b38475a353718271a051954140312180a18775a38173807350739143547163715371437182717031
private theorem box27689_15_gram135_checked : box27689_15_gram135.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram134_left = true :=
  Tree.checkToFrom_close_eq box27689_15_gram135_run (by decide +kernel)

private def box27689_15_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram134_right.bind (run row27689Orientation.signs 5 0x80318174817380737031))).map Grid.toRows)
private def box27689_15_gram136_run0 : Option (Grid 12) := box27689_15_gram136_run0Rows.map Grid.ofRows
private theorem box27689_15_gram136_run0_eq : (box27689_15_gram134_right.bind (run row27689Orientation.signs 5 0x80318174817380737031)) = box27689_15_gram136_run0 := by decide +kernel

private theorem box27689_15_gram136_run : box27689_15_gram134_right.bind (run row27689Orientation.signs 5 0x80318174817380737031) = box27689_15_gram136_run0 :=
  box27689_15_gram136_run0_eq

def box27689_15_gram136 : Tree 12 := .close 5 0x80318174817380737031
private theorem box27689_15_gram136_checked : box27689_15_gram136.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram134_right = true :=
  Tree.checkToFrom_close_eq box27689_15_gram136_run (by decide +kernel)

def box27689_15_gram134 : Tree 12 := .split 6 0x43a775a38273a471a387a187 1 7 (-40553173015479) box27689_15_gram135 box27689_15_gram136
private theorem box27689_15_gram134_checked : box27689_15_gram134.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram133_left = true :=
  Tree.checkToFrom_split_eq box27689_15_gram134_run box27689_15_gram134_left_eq box27689_15_gram134_right_eq box27689_15_gram135_checked box27689_15_gram136_checked

private def box27689_15_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram133_right.bind (run row27689Orientation.signs 16 0x75a353718271218075a35371a051a387a18775a3827381738073504343717031))).map Grid.toRows)
private def box27689_15_gram137_run0 : Option (Grid 12) := box27689_15_gram137_run0Rows.map Grid.ofRows
private theorem box27689_15_gram137_run0_eq : (box27689_15_gram133_right.bind (run row27689Orientation.signs 16 0x75a353718271218075a35371a051a387a18775a3827381738073504343717031)) = box27689_15_gram137_run0 := by decide +kernel

private theorem box27689_15_gram137_run : box27689_15_gram133_right.bind (run row27689Orientation.signs 16 0x75a353718271218075a35371a051a387a18775a3827381738073504343717031) = box27689_15_gram137_run0 :=
  box27689_15_gram137_run0_eq

private def box27689_15_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram137_run0 0 0 1 7 (-40553173015479) false).map Grid.toRows)
private def box27689_15_gram137_left : Option (Grid 12) := box27689_15_gram137_leftRows.map Grid.ofRows
private theorem box27689_15_gram137_left_eq : splitChild? row27689Orientation.signs box27689_15_gram137_run0 0 0 1 7 (-40553173015479) false = box27689_15_gram137_left := by decide +kernel

private def box27689_15_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram137_run0 0 0 1 7 (-40553173015479) true).map Grid.toRows)
private def box27689_15_gram137_right : Option (Grid 12) := box27689_15_gram137_rightRows.map Grid.ofRows
private theorem box27689_15_gram137_right_eq : splitChild? row27689Orientation.signs box27689_15_gram137_run0 0 0 1 7 (-40553173015479) true = box27689_15_gram137_right := by decide +kernel

private def box27689_15_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram137_left.bind (run row27689Orientation.signs 32 0xb187b1766175b76575a3b593b78153717621218095b7b197b576b376b1766375617595a375a380739753957153718271705176212180a9409740b197617575a3b57380739753a45391439043537182714351a05170514051954154315031762121806320a18761a575a354a38173a0738073a453a1539143547163715371437182717051703150312180))).map Grid.toRows)
private def box27689_15_gram138_run0 : Option (Grid 12) := box27689_15_gram138_run0Rows.map Grid.ofRows
private theorem box27689_15_gram138_run0_eq : (box27689_15_gram137_left.bind (run row27689Orientation.signs 32 0xb187b1766175b76575a3b593b78153717621218095b7b197b576b376b1766375617595a375a380739753957153718271705176212180a9409740b197617575a3b57380739753a45391439043537182714351a05170514051954154315031762121806320a18761a575a354a38173a0738073a453a1539143547163715371437182717051703150312180)) = box27689_15_gram138_run0 := by decide +kernel

private def box27689_15_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram138_run0.bind (run row27689Orientation.signs 32 0xb187b1766175b76575a3b593b78153717621218095b7b197b576b376b1766375617595a375a380739753957153718271705176212180a9409740b197617575a3b57380739753a4539143))).map Grid.toRows)
private def box27689_15_gram138_run32 : Option (Grid 12) := box27689_15_gram138_run32Rows.map Grid.ofRows
private theorem box27689_15_gram138_run32_eq : (box27689_15_gram138_run0.bind (run row27689Orientation.signs 32 0xb187b1766175b76575a3b593b78153717621218095b7b197b576b376b1766375617595a375a380739753957153718271705176212180a9409740b197617575a3b57380739753a4539143)) = box27689_15_gram138_run32 := by decide +kernel

private def box27689_15_gram138_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram138_run32.bind (run row27689Orientation.signs 5 0xb187b1766175b76575a3))).map Grid.toRows)
private def box27689_15_gram138_run64 : Option (Grid 12) := box27689_15_gram138_run64Rows.map Grid.ofRows
private theorem box27689_15_gram138_run64_eq : (box27689_15_gram138_run32.bind (run row27689Orientation.signs 5 0xb187b1766175b76575a3)) = box27689_15_gram138_run64 := by decide +kernel

private theorem box27689_15_gram138_run : box27689_15_gram137_left.bind (run row27689Orientation.signs 69 0xb187b1766175b76575a3b593b78153717621218095b7b197b576b376b1766375617595a375a380739753957153718271705176212180a9409740b197617575a3b57380739753a45391439043537182714351a05170514051954154315031762121806320a18761a575a354a38173a0738073a453a1539143547163715371437182717051703150312180) = box27689_15_gram138_run64 :=
  run_from_eq row27689Orientation.signs 32 37 0xb187b1766175b76575a3b593b78153717621218095b7b197b576b376b1766375617595a375a380739753957153718271705176212180a9409740b197617575a3b57380739753a45391439043537182714351a05170514051954154315031762121806320a18761a575a354a38173a0738073a453a1539143547163715371437182717051703150312180 box27689_15_gram138_run0_eq (run_from_eq row27689Orientation.signs 32 5 0xb187b1766175b76575a3b593b78153717621218095b7b197b576b376b1766375617595a375a380739753957153718271705176212180a9409740b197617575a3b57380739753a4539143 box27689_15_gram138_run32_eq (box27689_15_gram138_run64_eq))

def box27689_15_gram138 : Tree 12 := .close 69 0xb187b1766175b76575a3b593b78153717621218095b7b197b576b376b1766375617595a375a380739753957153718271705176212180a9409740b197617575a3b57380739753a45391439043537182714351a05170514051954154315031762121806320a18761a575a354a38173a0738073a453a1539143547163715371437182717051703150312180
private theorem box27689_15_gram138_checked : box27689_15_gram138.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram137_left = true :=
  Tree.checkToFrom_close_eq box27689_15_gram138_run (by decide +kernel)

private def box27689_15_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram137_right.bind (run row27689Orientation.signs 4 0x8031817480737031))).map Grid.toRows)
private def box27689_15_gram139_run0 : Option (Grid 12) := box27689_15_gram139_run0Rows.map Grid.ofRows
private theorem box27689_15_gram139_run0_eq : (box27689_15_gram137_right.bind (run row27689Orientation.signs 4 0x8031817480737031)) = box27689_15_gram139_run0 := by decide +kernel

private theorem box27689_15_gram139_run : box27689_15_gram137_right.bind (run row27689Orientation.signs 4 0x8031817480737031) = box27689_15_gram139_run0 :=
  box27689_15_gram139_run0_eq

def box27689_15_gram139 : Tree 12 := .close 4 0x8031817480737031
private theorem box27689_15_gram139_checked : box27689_15_gram139.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram137_right = true :=
  Tree.checkToFrom_close_eq box27689_15_gram139_run (by decide +kernel)

def box27689_15_gram137 : Tree 12 := .split 16 0x75a353718271218075a35371a051a387a18775a3827381738073504343717031 1 7 (-40553173015479) box27689_15_gram138 box27689_15_gram139
private theorem box27689_15_gram137_checked : box27689_15_gram137.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram133_right = true :=
  Tree.checkToFrom_split_eq box27689_15_gram137_run box27689_15_gram137_left_eq box27689_15_gram137_right_eq box27689_15_gram138_checked box27689_15_gram139_checked

def box27689_15_gram133 : Tree 12 := .split 1 0x7541 3 7 (110729809733630) box27689_15_gram134 box27689_15_gram137
private theorem box27689_15_gram133_checked : box27689_15_gram133.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram127_right = true :=
  Tree.checkToFrom_split_eq box27689_15_gram133_run box27689_15_gram133_left_eq box27689_15_gram133_right_eq box27689_15_gram134_checked box27689_15_gram137_checked

def box27689_15_gram127 : Tree 12 := .split 1 0xa387 1 7 (-51229974077356) box27689_15_gram128 box27689_15_gram133
theorem box27689_15_gram127_checked : box27689_15_gram127.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram103_right = true :=
  Tree.checkToFrom_split_eq box27689_15_gram127_run box27689_15_gram127_left_eq box27689_15_gram127_right_eq box27689_15_gram128_checked box27689_15_gram133_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
