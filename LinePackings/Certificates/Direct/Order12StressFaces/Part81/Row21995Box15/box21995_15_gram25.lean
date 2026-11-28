module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.Bounds

/-! # Gram checks for row 21995 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram9_right.bind (run row21995Orientation.signs 8 0x21303210b352b2512130321021505310))).map Grid.toRows)
private def box21995_15_gram25_run0 : Option (Grid 12) := box21995_15_gram25_run0Rows.map Grid.ofRows
private theorem box21995_15_gram25_run0_eq : (box21995_15_gram9_right.bind (run row21995Orientation.signs 8 0x21303210b352b2512130321021505310)) = box21995_15_gram25_run0 := by decide +kernel

private theorem box21995_15_gram25_run : box21995_15_gram9_right.bind (run row21995Orientation.signs 8 0x21303210b352b2512130321021505310) = box21995_15_gram25_run0 :=
  box21995_15_gram25_run0_eq

private def box21995_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram25_run0 0 0 1 11 (61926785565965) false).map Grid.toRows)
private def box21995_15_gram25_left : Option (Grid 12) := box21995_15_gram25_leftRows.map Grid.ofRows
private theorem box21995_15_gram25_left_eq : splitChild? row21995Orientation.signs box21995_15_gram25_run0 0 0 1 11 (61926785565965) false = box21995_15_gram25_left := by decide +kernel

private def box21995_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram25_run0 0 0 1 11 (61926785565965) true).map Grid.toRows)
private def box21995_15_gram25_right : Option (Grid 12) := box21995_15_gram25_rightRows.map Grid.ofRows
private theorem box21995_15_gram25_right_eq : splitChild? row21995Orientation.signs box21995_15_gram25_run0 0 0 1 11 (61926785565965) true = box21995_15_gram25_right := by decide +kernel

private def box21995_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram25_left.bind (run row21995Orientation.signs 5 0xb310a1b8a8b2b251b051))).map Grid.toRows)
private def box21995_15_gram26_run0 : Option (Grid 12) := box21995_15_gram26_run0Rows.map Grid.ofRows
private theorem box21995_15_gram26_run0_eq : (box21995_15_gram25_left.bind (run row21995Orientation.signs 5 0xb310a1b8a8b2b251b051)) = box21995_15_gram26_run0 := by decide +kernel

private theorem box21995_15_gram26_run : box21995_15_gram25_left.bind (run row21995Orientation.signs 5 0xb310a1b8a8b2b251b051) = box21995_15_gram26_run0 :=
  box21995_15_gram26_run0_eq

private def box21995_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram26_run0 0 0 0 5 (182839308731581) false).map Grid.toRows)
private def box21995_15_gram26_left : Option (Grid 12) := box21995_15_gram26_leftRows.map Grid.ofRows
private theorem box21995_15_gram26_left_eq : splitChild? row21995Orientation.signs box21995_15_gram26_run0 0 0 0 5 (182839308731581) false = box21995_15_gram26_left := by decide +kernel

private def box21995_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram26_run0 0 0 0 5 (182839308731581) true).map Grid.toRows)
private def box21995_15_gram26_right : Option (Grid 12) := box21995_15_gram26_rightRows.map Grid.ofRows
private theorem box21995_15_gram26_right_eq : splitChild? row21995Orientation.signs box21995_15_gram26_run0 0 0 0 5 (182839308731581) true = box21995_15_gram26_right := by decide +kernel

private def box21995_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram26_left.bind (run row21995Orientation.signs 25 0xb4a14051a3b8a1b59083a532a8b1a2b1a1b598b3a3b2b352a532b2a33210a3b88053a3b254b1a2b1b351b251b05121505310))).map Grid.toRows)
private def box21995_15_gram27_run0 : Option (Grid 12) := box21995_15_gram27_run0Rows.map Grid.ofRows
private theorem box21995_15_gram27_run0_eq : (box21995_15_gram26_left.bind (run row21995Orientation.signs 25 0xb4a14051a3b8a1b59083a532a8b1a2b1a1b598b3a3b2b352a532b2a33210a3b88053a3b254b1a2b1b351b251b05121505310)) = box21995_15_gram27_run0 := by decide +kernel

private theorem box21995_15_gram27_run : box21995_15_gram26_left.bind (run row21995Orientation.signs 25 0xb4a14051a3b8a1b59083a532a8b1a2b1a1b598b3a3b2b352a532b2a33210a3b88053a3b254b1a2b1b351b251b05121505310) = box21995_15_gram27_run0 :=
  box21995_15_gram27_run0_eq

private def box21995_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram27_run0 0 0 1 11 (56585049963904) false).map Grid.toRows)
private def box21995_15_gram27_left : Option (Grid 12) := box21995_15_gram27_leftRows.map Grid.ofRows
private theorem box21995_15_gram27_left_eq : splitChild? row21995Orientation.signs box21995_15_gram27_run0 0 0 1 11 (56585049963904) false = box21995_15_gram27_left := by decide +kernel

private def box21995_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram27_run0 0 0 1 11 (56585049963904) true).map Grid.toRows)
private def box21995_15_gram27_right : Option (Grid 12) := box21995_15_gram27_rightRows.map Grid.ofRows
private theorem box21995_15_gram27_right_eq : splitChild? row21995Orientation.signs box21995_15_gram27_run0 0 0 1 11 (56585049963904) true = box21995_15_gram27_right := by decide +kernel

private def box21995_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram27_left.bind (run row21995Orientation.signs 32 0x91646193914363a243a2a2b194314231432191b09460a640a3b8a1b8429692a3908343a2b35298b1a2b142b1a0b140b1b4a19431423191b0b490946081baa3b8a1b8a1b598b3b2a390a3a3b243a2a2b142b1a0b140b1b351b251b051a051))).map Grid.toRows)
private def box21995_15_gram28_run0 : Option (Grid 12) := box21995_15_gram28_run0Rows.map Grid.ofRows
private theorem box21995_15_gram28_run0_eq : (box21995_15_gram27_left.bind (run row21995Orientation.signs 32 0x91646193914363a243a2a2b194314231432191b09460a640a3b8a1b8429692a3908343a2b35298b1a2b142b1a0b140b1b4a19431423191b0b490946081baa3b8a1b8a1b598b3b2a390a3a3b243a2a2b142b1a0b140b1b351b251b051a051)) = box21995_15_gram28_run0 := by decide +kernel

private def box21995_15_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram28_run0.bind (run row21995Orientation.signs 15 0x91646193914363a243a2a2b194314231432191b09460a640a3b8a1b84296))).map Grid.toRows)
private def box21995_15_gram28_run32 : Option (Grid 12) := box21995_15_gram28_run32Rows.map Grid.ofRows
private theorem box21995_15_gram28_run32_eq : (box21995_15_gram28_run0.bind (run row21995Orientation.signs 15 0x91646193914363a243a2a2b194314231432191b09460a640a3b8a1b84296)) = box21995_15_gram28_run32 := by decide +kernel

private theorem box21995_15_gram28_run : box21995_15_gram27_left.bind (run row21995Orientation.signs 47 0x91646193914363a243a2a2b194314231432191b09460a640a3b8a1b8429692a3908343a2b35298b1a2b142b1a0b140b1b4a19431423191b0b490946081baa3b8a1b8a1b598b3b2a390a3a3b243a2a2b142b1a0b140b1b351b251b051a051) = box21995_15_gram28_run32 :=
  run_from_eq row21995Orientation.signs 32 15 0x91646193914363a243a2a2b194314231432191b09460a640a3b8a1b8429692a3908343a2b35298b1a2b142b1a0b140b1b4a19431423191b0b490946081baa3b8a1b8a1b598b3b2a390a3a3b243a2a2b142b1a0b140b1b351b251b051a051 box21995_15_gram28_run0_eq (box21995_15_gram28_run32_eq)

def box21995_15_gram28 : Tree 12 := .close 47 0x91646193914363a243a2a2b194314231432191b09460a640a3b8a1b8429692a3908343a2b35298b1a2b142b1a0b140b1b4a19431423191b0b490946081baa3b8a1b8a1b598b3b2a390a3a3b243a2a2b142b1a0b140b1b351b251b051a051
private theorem box21995_15_gram28_checked : box21995_15_gram28.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram27_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram28_run (by decide +kernel)

private def box21995_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram27_right.bind (run row21995Orientation.signs 32 0x8261864182418631823161b0b69086402130321084ba81ba63b9a1b84296219681b461a49264a16492a39083a243914363a243a2a342a63284b1a2b1b48143519431423191b061b0b690b49094609840b640a64084ba63b9a1b84296a1b481b480b492a3908343a2a34298b184b154b1a2b1a0b140b14351423194b091b0b4a0b4909460b64084ba81baa1b84296a1b592a39083a3b243a2a53298b154b1a2b142b1a0b140b1423194b091b0b4a0b490946081baa3b8a1b8a1b598b3b2a3908343a2a532a2b142b1a0b140b194b0b4a0b4909460b31081baa3b8a1b8a1b598b39083a3b2a53298b1a2b1a0b140b1b4a1b351b251b051a05194b091b0))).map Grid.toRows)
private def box21995_15_gram29_run0 : Option (Grid 12) := box21995_15_gram29_run0Rows.map Grid.ofRows
private theorem box21995_15_gram29_run0_eq : (box21995_15_gram27_right.bind (run row21995Orientation.signs 32 0x8261864182418631823161b0b69086402130321084ba81ba63b9a1b84296219681b461a49264a16492a39083a243914363a243a2a342a63284b1a2b1b48143519431423191b061b0b690b49094609840b640a64084ba63b9a1b84296a1b481b480b492a3908343a2a34298b184b154b1a2b1a0b140b14351423194b091b0b4a0b4909460b64084ba81baa1b84296a1b592a39083a3b243a2a53298b154b1a2b142b1a0b140b1423194b091b0b4a0b490946081baa3b8a1b8a1b598b3b2a3908343a2a532a2b142b1a0b140b194b0b4a0b4909460b31081baa3b8a1b8a1b598b39083a3b2a53298b1a2b1a0b140b1b4a1b351b251b051a05194b091b0)) = box21995_15_gram29_run0 := by decide +kernel

private def box21995_15_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram29_run0.bind (run row21995Orientation.signs 32 0x8261864182418631823161b0b69086402130321084ba81ba63b9a1b84296219681b461a49264a16492a39083a243914363a243a2a342a63284b1a2b1b48143519431423191b061b0b690b49094609840b640a64084ba63b9a1b84296a1b481b480b492a3908343a2a34298b184b154b1a2b1a0b140b14351423194b091b0b4a0b4909460b64084ba81baa1b84296a1b592a39083a3b243a2a53298b154b1a2b142b1a0b140b1423194b091b0b4a0b490946081baa3b8a1b8a1b598b3))).map Grid.toRows)
private def box21995_15_gram29_run32 : Option (Grid 12) := box21995_15_gram29_run32Rows.map Grid.ofRows
private theorem box21995_15_gram29_run32_eq : (box21995_15_gram29_run0.bind (run row21995Orientation.signs 32 0x8261864182418631823161b0b69086402130321084ba81ba63b9a1b84296219681b461a49264a16492a39083a243914363a243a2a342a63284b1a2b1b48143519431423191b061b0b690b49094609840b640a64084ba63b9a1b84296a1b481b480b492a3908343a2a34298b184b154b1a2b1a0b140b14351423194b091b0b4a0b4909460b64084ba81baa1b84296a1b592a39083a3b243a2a53298b154b1a2b142b1a0b140b1423194b091b0b4a0b490946081baa3b8a1b8a1b598b3)) = box21995_15_gram29_run32 := by decide +kernel

private def box21995_15_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram29_run32.bind (run row21995Orientation.signs 32 0x8261864182418631823161b0b69086402130321084ba81ba63b9a1b84296219681b461a49264a16492a39083a243914363a243a2a342a63284b1a2b1b48143519431423191b061b0b690b49094609840b640a64084ba63b9a1b84296a1b481b480b492a3908343a2a34298b184b154b1a2b1a0b140b14351423194b0))).map Grid.toRows)
private def box21995_15_gram29_run64 : Option (Grid 12) := box21995_15_gram29_run64Rows.map Grid.ofRows
private theorem box21995_15_gram29_run64_eq : (box21995_15_gram29_run32.bind (run row21995Orientation.signs 32 0x8261864182418631823161b0b69086402130321084ba81ba63b9a1b84296219681b461a49264a16492a39083a243914363a243a2a342a63284b1a2b1b48143519431423191b061b0b690b49094609840b640a64084ba63b9a1b84296a1b481b480b492a3908343a2a34298b184b154b1a2b1a0b140b14351423194b0)) = box21995_15_gram29_run64 := by decide +kernel

private def box21995_15_gram29_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram29_run64.bind (run row21995Orientation.signs 30 0x8261864182418631823161b0b69086402130321084ba81ba63b9a1b84296219681b461a49264a16492a39083a243914363a243a2a342a63284b1a2b1))).map Grid.toRows)
private def box21995_15_gram29_run96 : Option (Grid 12) := box21995_15_gram29_run96Rows.map Grid.ofRows
private theorem box21995_15_gram29_run96_eq : (box21995_15_gram29_run64.bind (run row21995Orientation.signs 30 0x8261864182418631823161b0b69086402130321084ba81ba63b9a1b84296219681b461a49264a16492a39083a243914363a243a2a342a63284b1a2b1)) = box21995_15_gram29_run96 := by decide +kernel

private theorem box21995_15_gram29_run : box21995_15_gram27_right.bind (run row21995Orientation.signs 126 0x8261864182418631823161b0b69086402130321084ba81ba63b9a1b84296219681b461a49264a16492a39083a243914363a243a2a342a63284b1a2b1b48143519431423191b061b0b690b49094609840b640a64084ba63b9a1b84296a1b481b480b492a3908343a2a34298b184b154b1a2b1a0b140b14351423194b091b0b4a0b4909460b64084ba81baa1b84296a1b592a39083a3b243a2a53298b154b1a2b142b1a0b140b1423194b091b0b4a0b490946081baa3b8a1b8a1b598b3b2a3908343a2a532a2b142b1a0b140b194b0b4a0b4909460b31081baa3b8a1b8a1b598b39083a3b2a53298b1a2b1a0b140b1b4a1b351b251b051a05194b091b0) = box21995_15_gram29_run96 :=
  run_from_eq row21995Orientation.signs 32 94 0x8261864182418631823161b0b69086402130321084ba81ba63b9a1b84296219681b461a49264a16492a39083a243914363a243a2a342a63284b1a2b1b48143519431423191b061b0b690b49094609840b640a64084ba63b9a1b84296a1b481b480b492a3908343a2a34298b184b154b1a2b1a0b140b14351423194b091b0b4a0b4909460b64084ba81baa1b84296a1b592a39083a3b243a2a53298b154b1a2b142b1a0b140b1423194b091b0b4a0b490946081baa3b8a1b8a1b598b3b2a3908343a2a532a2b142b1a0b140b194b0b4a0b4909460b31081baa3b8a1b8a1b598b39083a3b2a53298b1a2b1a0b140b1b4a1b351b251b051a05194b091b0 box21995_15_gram29_run0_eq (run_from_eq row21995Orientation.signs 32 62 0x8261864182418631823161b0b69086402130321084ba81ba63b9a1b84296219681b461a49264a16492a39083a243914363a243a2a342a63284b1a2b1b48143519431423191b061b0b690b49094609840b640a64084ba63b9a1b84296a1b481b480b492a3908343a2a34298b184b154b1a2b1a0b140b14351423194b091b0b4a0b4909460b64084ba81baa1b84296a1b592a39083a3b243a2a53298b154b1a2b142b1a0b140b1423194b091b0b4a0b490946081baa3b8a1b8a1b598b3 box21995_15_gram29_run32_eq (run_from_eq row21995Orientation.signs 32 30 0x8261864182418631823161b0b69086402130321084ba81ba63b9a1b84296219681b461a49264a16492a39083a243914363a243a2a342a63284b1a2b1b48143519431423191b061b0b690b49094609840b640a64084ba63b9a1b84296a1b481b480b492a3908343a2a34298b184b154b1a2b1a0b140b14351423194b0 box21995_15_gram29_run64_eq (box21995_15_gram29_run96_eq)))

def box21995_15_gram29 : Tree 12 := .close 126 0x8261864182418631823161b0b69086402130321084ba81ba63b9a1b84296219681b461a49264a16492a39083a243914363a243a2a342a63284b1a2b1b48143519431423191b061b0b690b49094609840b640a64084ba63b9a1b84296a1b481b480b492a3908343a2a34298b184b154b1a2b1a0b140b14351423194b091b0b4a0b4909460b64084ba81baa1b84296a1b592a39083a3b243a2a53298b154b1a2b142b1a0b140b1423194b091b0b4a0b490946081baa3b8a1b8a1b598b3b2a3908343a2a532a2b142b1a0b140b194b0b4a0b4909460b31081baa3b8a1b8a1b598b39083a3b2a53298b1a2b1a0b140b1b4a1b351b251b051a05194b091b0
private theorem box21995_15_gram29_checked : box21995_15_gram29.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram27_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram29_run (by decide +kernel)

def box21995_15_gram27 : Tree 12 := .split 25 0xb4a14051a3b8a1b59083a532a8b1a2b1a1b598b3a3b2b352a532b2a33210a3b88053a3b254b1a2b1b351b251b05121505310 1 11 (56585049963904) box21995_15_gram28 box21995_15_gram29
private theorem box21995_15_gram27_checked : box21995_15_gram27.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram26_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram27_run box21995_15_gram27_left_eq box21995_15_gram27_right_eq box21995_15_gram28_checked box21995_15_gram29_checked

private def box21995_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram26_right.bind (run row21995Orientation.signs 22 0x43a2a3b898b3b2a3b352a8b1a3b8a1b5b2a3b352a5323210a3b88053a3b2a2b142b1b351b251b05121505310))).map Grid.toRows)
private def box21995_15_gram30_run0 : Option (Grid 12) := box21995_15_gram30_run0Rows.map Grid.ofRows
private theorem box21995_15_gram30_run0_eq : (box21995_15_gram26_right.bind (run row21995Orientation.signs 22 0x43a2a3b898b3b2a3b352a8b1a3b8a1b5b2a3b352a5323210a3b88053a3b2a2b142b1b351b251b05121505310)) = box21995_15_gram30_run0 := by decide +kernel

private theorem box21995_15_gram30_run : box21995_15_gram26_right.bind (run row21995Orientation.signs 22 0x43a2a3b898b3b2a3b352a8b1a3b8a1b5b2a3b352a5323210a3b88053a3b2a2b142b1b351b251b05121505310) = box21995_15_gram30_run0 :=
  box21995_15_gram30_run0_eq

private def box21995_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram30_run0 0 0 1 11 (56585049963904) false).map Grid.toRows)
private def box21995_15_gram30_left : Option (Grid 12) := box21995_15_gram30_leftRows.map Grid.ofRows
private theorem box21995_15_gram30_left_eq : splitChild? row21995Orientation.signs box21995_15_gram30_run0 0 0 1 11 (56585049963904) false = box21995_15_gram30_left := by decide +kernel

private def box21995_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram30_run0 0 0 1 11 (56585049963904) true).map Grid.toRows)
private def box21995_15_gram30_right : Option (Grid 12) := box21995_15_gram30_rightRows.map Grid.ofRows
private theorem box21995_15_gram30_right_eq : splitChild? row21995Orientation.signs box21995_15_gram30_run0 0 0 1 11 (56585049963904) true = box21995_15_gram30_right := by decide +kernel

private def box21995_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram30_left.bind (run row21995Orientation.signs 31 0xa241429621b5b2a392a3a3b2a132a2b1b251943191b0b3103210a3b8a1b521b5b2a390a3a3b2a0b243a2b352a532a132a2b142b1a0b1b351b251b0514231))).map Grid.toRows)
private def box21995_15_gram31_run0 : Option (Grid 12) := box21995_15_gram31_run0Rows.map Grid.ofRows
private theorem box21995_15_gram31_run0_eq : (box21995_15_gram30_left.bind (run row21995Orientation.signs 31 0xa241429621b5b2a392a3a3b2a132a2b1b251943191b0b3103210a3b8a1b521b5b2a390a3a3b2a0b243a2b352a532a132a2b142b1a0b1b351b251b0514231)) = box21995_15_gram31_run0 := by decide +kernel

private theorem box21995_15_gram31_run : box21995_15_gram30_left.bind (run row21995Orientation.signs 31 0xa241429621b5b2a392a3a3b2a132a2b1b251943191b0b3103210a3b8a1b521b5b2a390a3a3b2a0b243a2b352a532a132a2b142b1a0b1b351b251b0514231) = box21995_15_gram31_run0 :=
  box21995_15_gram31_run0_eq

def box21995_15_gram31 : Tree 12 := .close 31 0xa241429621b5b2a392a3a3b2a132a2b1b251943191b0b3103210a3b8a1b521b5b2a390a3a3b2a0b243a2b352a532a132a2b142b1a0b1b351b251b0514231
private theorem box21995_15_gram31_checked : box21995_15_gram31.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram30_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram31_run (by decide +kernel)

private def box21995_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram30_right.bind (run row21995Orientation.signs 32 0x219661a4926492a342a3a193a943a243914343a2a342a632a2b1435194314231946063b94296a1b492a3908343a2a34254b1a2b140b14351423194b091b061b0b4a0b690b4909460b640a3b8429698b392a39083a3b243a2a13254b1a2b142b1a0b140b194b0b4a0b4909460b310a3b8a1b898b3908398b1a0b140b1b4a1b351b251b051a05191b0))).map Grid.toRows)
private def box21995_15_gram32_run0 : Option (Grid 12) := box21995_15_gram32_run0Rows.map Grid.ofRows
private theorem box21995_15_gram32_run0_eq : (box21995_15_gram30_right.bind (run row21995Orientation.signs 32 0x219661a4926492a342a3a193a943a243914343a2a342a632a2b1435194314231946063b94296a1b492a3908343a2a34254b1a2b140b14351423194b091b061b0b4a0b690b4909460b640a3b8429698b392a39083a3b243a2a13254b1a2b142b1a0b140b194b0b4a0b4909460b310a3b8a1b898b3908398b1a0b140b1b4a1b351b251b051a05191b0)) = box21995_15_gram32_run0 := by decide +kernel

private def box21995_15_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram32_run0.bind (run row21995Orientation.signs 32 0x219661a4926492a342a3a193a943a243914343a2a342a632a2b1435194314231946063b94296a1b492a3908343a2a34254b1a2b140b14351423194b091b061b0b4a0b690b4909460))).map Grid.toRows)
private def box21995_15_gram32_run32 : Option (Grid 12) := box21995_15_gram32_run32Rows.map Grid.ofRows
private theorem box21995_15_gram32_run32_eq : (box21995_15_gram32_run0.bind (run row21995Orientation.signs 32 0x219661a4926492a342a3a193a943a243914343a2a342a632a2b1435194314231946063b94296a1b492a3908343a2a34254b1a2b140b14351423194b091b061b0b4a0b690b4909460)) = box21995_15_gram32_run32 := by decide +kernel

private def box21995_15_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram32_run32.bind (run row21995Orientation.signs 4 0x219661a4926492a3))).map Grid.toRows)
private def box21995_15_gram32_run64 : Option (Grid 12) := box21995_15_gram32_run64Rows.map Grid.ofRows
private theorem box21995_15_gram32_run64_eq : (box21995_15_gram32_run32.bind (run row21995Orientation.signs 4 0x219661a4926492a3)) = box21995_15_gram32_run64 := by decide +kernel

private theorem box21995_15_gram32_run : box21995_15_gram30_right.bind (run row21995Orientation.signs 68 0x219661a4926492a342a3a193a943a243914343a2a342a632a2b1435194314231946063b94296a1b492a3908343a2a34254b1a2b140b14351423194b091b061b0b4a0b690b4909460b640a3b8429698b392a39083a3b243a2a13254b1a2b142b1a0b140b194b0b4a0b4909460b310a3b8a1b898b3908398b1a0b140b1b4a1b351b251b051a05191b0) = box21995_15_gram32_run64 :=
  run_from_eq row21995Orientation.signs 32 36 0x219661a4926492a342a3a193a943a243914343a2a342a632a2b1435194314231946063b94296a1b492a3908343a2a34254b1a2b140b14351423194b091b061b0b4a0b690b4909460b640a3b8429698b392a39083a3b243a2a13254b1a2b142b1a0b140b194b0b4a0b4909460b310a3b8a1b898b3908398b1a0b140b1b4a1b351b251b051a05191b0 box21995_15_gram32_run0_eq (run_from_eq row21995Orientation.signs 32 4 0x219661a4926492a342a3a193a943a243914343a2a342a632a2b1435194314231946063b94296a1b492a3908343a2a34254b1a2b140b14351423194b091b061b0b4a0b690b4909460 box21995_15_gram32_run32_eq (box21995_15_gram32_run64_eq))

def box21995_15_gram32 : Tree 12 := .close 68 0x219661a4926492a342a3a193a943a243914343a2a342a632a2b1435194314231946063b94296a1b492a3908343a2a34254b1a2b140b14351423194b091b061b0b4a0b690b4909460b640a3b8429698b392a39083a3b243a2a13254b1a2b142b1a0b140b194b0b4a0b4909460b310a3b8a1b898b3908398b1a0b140b1b4a1b351b251b051a05191b0
private theorem box21995_15_gram32_checked : box21995_15_gram32.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram30_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram32_run (by decide +kernel)

def box21995_15_gram30 : Tree 12 := .split 22 0x43a2a3b898b3b2a3b352a8b1a3b8a1b5b2a3b352a5323210a3b88053a3b2a2b142b1b351b251b05121505310 1 11 (56585049963904) box21995_15_gram31 box21995_15_gram32
private theorem box21995_15_gram30_checked : box21995_15_gram30.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram30_run box21995_15_gram30_left_eq box21995_15_gram30_right_eq box21995_15_gram31_checked box21995_15_gram32_checked

def box21995_15_gram26 : Tree 12 := .split 5 0xb310a1b8a8b2b251b051 0 5 (182839308731581) box21995_15_gram27 box21995_15_gram30
private theorem box21995_15_gram26_checked : box21995_15_gram26.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram25_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram26_run box21995_15_gram26_left_eq box21995_15_gram26_right_eq box21995_15_gram27_checked box21995_15_gram30_checked

private def box21995_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram25_right.bind (run row21995Orientation.signs 11 0xa1b8a8b1a1b5a532a2b1a1b8a8b2a3b254b1b351b251))).map Grid.toRows)
private def box21995_15_gram33_run0 : Option (Grid 12) := box21995_15_gram33_run0Rows.map Grid.ofRows
private theorem box21995_15_gram33_run0_eq : (box21995_15_gram25_right.bind (run row21995Orientation.signs 11 0xa1b8a8b1a1b5a532a2b1a1b8a8b2a3b254b1b351b251)) = box21995_15_gram33_run0 := by decide +kernel

private theorem box21995_15_gram33_run : box21995_15_gram25_right.bind (run row21995Orientation.signs 11 0xa1b8a8b1a1b5a532a2b1a1b8a8b2a3b254b1b351b251) = box21995_15_gram33_run0 :=
  box21995_15_gram33_run0_eq

private def box21995_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram33_run0 0 0 0 5 (182839308731581) false).map Grid.toRows)
private def box21995_15_gram33_left : Option (Grid 12) := box21995_15_gram33_leftRows.map Grid.ofRows
private theorem box21995_15_gram33_left_eq : splitChild? row21995Orientation.signs box21995_15_gram33_run0 0 0 0 5 (182839308731581) false = box21995_15_gram33_left := by decide +kernel

private def box21995_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram33_run0 0 0 0 5 (182839308731581) true).map Grid.toRows)
private def box21995_15_gram33_right : Option (Grid 12) := box21995_15_gram33_rightRows.map Grid.ofRows
private theorem box21995_15_gram33_right_eq : splitChild? row21995Orientation.signs box21995_15_gram33_run0 0 0 0 5 (182839308731581) true = box21995_15_gram33_right := by decide +kernel

private def box21995_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram33_left.bind (run row21995Orientation.signs 13 0xb460321082538053a3b2a0b2b351b251b0514051542121505310))).map Grid.toRows)
private def box21995_15_gram34_run0 : Option (Grid 12) := box21995_15_gram34_run0Rows.map Grid.ofRows
private theorem box21995_15_gram34_run0_eq : (box21995_15_gram33_left.bind (run row21995Orientation.signs 13 0xb460321082538053a3b2a0b2b351b251b0514051542121505310)) = box21995_15_gram34_run0 := by decide +kernel

private theorem box21995_15_gram34_run : box21995_15_gram33_left.bind (run row21995Orientation.signs 13 0xb460321082538053a3b2a0b2b351b251b0514051542121505310) = box21995_15_gram34_run0 :=
  box21995_15_gram34_run0_eq

private def box21995_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram34_run0 0 0 1 11 (67268521168026) false).map Grid.toRows)
private def box21995_15_gram34_left : Option (Grid 12) := box21995_15_gram34_leftRows.map Grid.ofRows
private theorem box21995_15_gram34_left_eq : splitChild? row21995Orientation.signs box21995_15_gram34_run0 0 0 1 11 (67268521168026) false = box21995_15_gram34_left := by decide +kernel

private def box21995_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram34_run0 0 0 1 11 (67268521168026) true).map Grid.toRows)
private def box21995_15_gram34_right : Option (Grid 12) := box21995_15_gram34_rightRows.map Grid.ofRows
private theorem box21995_15_gram34_right_eq : splitChild? row21995Orientation.signs box21995_15_gram34_run0 0 0 1 11 (67268521168026) true = box21995_15_gram34_right := by decide +kernel

private def box21995_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram34_left.bind (run row21995Orientation.signs 32 0x43626341423163b943b8b481b4909460b64084ba908384b140b1b481b4909460984084ba40b1b48194b0b490946084ba40b1435194b0b4a0b46084b154b140b161b0b4a0b690b460908340b1849194b091b0b4a0b690b490946098b3908384a2a2b1a0b140b1b4a1b310a1b8a1b598b3a532a8b1a2b142b1b351b251b051))).map Grid.toRows)
private def box21995_15_gram35_run0 : Option (Grid 12) := box21995_15_gram35_run0Rows.map Grid.ofRows
private theorem box21995_15_gram35_run0_eq : (box21995_15_gram34_left.bind (run row21995Orientation.signs 32 0x43626341423163b943b8b481b4909460b64084ba908384b140b1b481b4909460984084ba40b1b48194b0b490946084ba40b1435194b0b4a0b46084b154b140b161b0b4a0b690b460908340b1849194b091b0b4a0b690b490946098b3908384a2a2b1a0b140b1b4a1b310a1b8a1b598b3a532a8b1a2b142b1b351b251b051)) = box21995_15_gram35_run0 := by decide +kernel

private def box21995_15_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram35_run0.bind (run row21995Orientation.signs 31 0x43626341423163b943b8b481b4909460b64084ba908384b140b1b481b4909460984084ba40b1b48194b0b490946084ba40b1435194b0b4a0b46084b154b1))).map Grid.toRows)
private def box21995_15_gram35_run32 : Option (Grid 12) := box21995_15_gram35_run32Rows.map Grid.ofRows
private theorem box21995_15_gram35_run32_eq : (box21995_15_gram35_run0.bind (run row21995Orientation.signs 31 0x43626341423163b943b8b481b4909460b64084ba908384b140b1b481b4909460984084ba40b1b48194b0b490946084ba40b1435194b0b4a0b46084b154b1)) = box21995_15_gram35_run32 := by decide +kernel

private theorem box21995_15_gram35_run : box21995_15_gram34_left.bind (run row21995Orientation.signs 63 0x43626341423163b943b8b481b4909460b64084ba908384b140b1b481b4909460984084ba40b1b48194b0b490946084ba40b1435194b0b4a0b46084b154b140b161b0b4a0b690b460908340b1849194b091b0b4a0b690b490946098b3908384a2a2b1a0b140b1b4a1b310a1b8a1b598b3a532a8b1a2b142b1b351b251b051) = box21995_15_gram35_run32 :=
  run_from_eq row21995Orientation.signs 32 31 0x43626341423163b943b8b481b4909460b64084ba908384b140b1b481b4909460984084ba40b1b48194b0b490946084ba40b1435194b0b4a0b46084b154b140b161b0b4a0b690b460908340b1849194b091b0b4a0b690b490946098b3908384a2a2b1a0b140b1b4a1b310a1b8a1b598b3a532a8b1a2b142b1b351b251b051 box21995_15_gram35_run0_eq (box21995_15_gram35_run32_eq)

def box21995_15_gram35 : Tree 12 := .close 63 0x43626341423163b943b8b481b4909460b64084ba908384b140b1b481b4909460984084ba40b1b48194b0b490946084ba40b1435194b0b4a0b46084b154b140b161b0b4a0b690b460908340b1849194b091b0b4a0b690b490946098b3908384a2a2b1a0b140b1b4a1b310a1b8a1b598b3a532a8b1a2b142b1b351b251b051
private theorem box21995_15_gram35_checked : box21995_15_gram35.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram34_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram35_run (by decide +kernel)

private def box21995_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram34_right.bind (run row21995Orientation.signs 32 0x84ba40b1b481b46084ba40b1b481b46084ba40b1b481b46084ba40b1b481b46084ba84b140b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b46040b1849194b091b0b4a0b690b4609460908340b1b4a0b690b4909460a3b898b3908384a2a8b1a2b1a0b140b1b4a0b310a1b8a1b598b3a532a2b142b1a0b1b351b251b051))).map Grid.toRows)
private def box21995_15_gram36_run0 : Option (Grid 12) := box21995_15_gram36_run0Rows.map Grid.ofRows
private theorem box21995_15_gram36_run0_eq : (box21995_15_gram34_right.bind (run row21995Orientation.signs 32 0x84ba40b1b481b46084ba40b1b481b46084ba40b1b481b46084ba40b1b481b46084ba84b140b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b46040b1849194b091b0b4a0b690b4609460908340b1b4a0b690b4909460a3b898b3908384a2a8b1a2b1a0b140b1b4a0b310a1b8a1b598b3a532a2b142b1a0b1b351b251b051)) = box21995_15_gram36_run0 := by decide +kernel

private def box21995_15_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram36_run0.bind (run row21995Orientation.signs 32 0x84ba40b1b481b46084ba40b1b481b46084ba40b1b481b46084ba40b1b481b46084ba84b140b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b46040b18491))).map Grid.toRows)
private def box21995_15_gram36_run32 : Option (Grid 12) := box21995_15_gram36_run32Rows.map Grid.ofRows
private theorem box21995_15_gram36_run32_eq : (box21995_15_gram36_run0.bind (run row21995Orientation.signs 32 0x84ba40b1b481b46084ba40b1b481b46084ba40b1b481b46084ba40b1b481b46084ba84b140b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b46040b18491)) = box21995_15_gram36_run32 := by decide +kernel

private theorem box21995_15_gram36_run : box21995_15_gram34_right.bind (run row21995Orientation.signs 64 0x84ba40b1b481b46084ba40b1b481b46084ba40b1b481b46084ba40b1b481b46084ba84b140b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b46040b1849194b091b0b4a0b690b4609460908340b1b4a0b690b4909460a3b898b3908384a2a8b1a2b1a0b140b1b4a0b310a1b8a1b598b3a532a2b142b1a0b1b351b251b051) = box21995_15_gram36_run32 :=
  run_from_eq row21995Orientation.signs 32 32 0x84ba40b1b481b46084ba40b1b481b46084ba40b1b481b46084ba40b1b481b46084ba84b140b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b46040b1849194b091b0b4a0b690b4609460908340b1b4a0b690b4909460a3b898b3908384a2a8b1a2b1a0b140b1b4a0b310a1b8a1b598b3a532a2b142b1a0b1b351b251b051 box21995_15_gram36_run0_eq (box21995_15_gram36_run32_eq)

private def box21995_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram36_run32 0 0 0 5 (180153353839795) false).map Grid.toRows)
private def box21995_15_gram36_left : Option (Grid 12) := box21995_15_gram36_leftRows.map Grid.ofRows
private theorem box21995_15_gram36_left_eq : splitChild? row21995Orientation.signs box21995_15_gram36_run32 0 0 0 5 (180153353839795) false = box21995_15_gram36_left := by decide +kernel

private def box21995_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram36_run32 0 0 0 5 (180153353839795) true).map Grid.toRows)
private def box21995_15_gram36_right : Option (Grid 12) := box21995_15_gram36_rightRows.map Grid.ofRows
private theorem box21995_15_gram36_right_eq : splitChild? row21995Orientation.signs box21995_15_gram36_run32 0 0 0 5 (180153353839795) true = box21995_15_gram36_right := by decide +kernel

private def box21995_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram36_left.bind (run row21995Orientation.signs 32 0xb8a4849343a2a342a8b1b4819841a241432194b0b490946084ba81baa1b84296a1b481b440b1b48194b091b0b4a0b490946084baa0b3928390838253a04242b140b1b481b4909460321084baa3b898b39083805340b1b481b351b05194b0b46021505310))).map Grid.toRows)
private def box21995_15_gram37_run0 : Option (Grid 12) := box21995_15_gram37_run0Rows.map Grid.ofRows
private theorem box21995_15_gram37_run0_eq : (box21995_15_gram36_left.bind (run row21995Orientation.signs 32 0xb8a4849343a2a342a8b1b4819841a241432194b0b490946084ba81baa1b84296a1b481b440b1b48194b091b0b4a0b490946084baa0b3928390838253a04242b140b1b481b4909460321084baa3b898b39083805340b1b481b351b05194b0b46021505310)) = box21995_15_gram37_run0 := by decide +kernel

private def box21995_15_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram37_run0.bind (run row21995Orientation.signs 18 0xb8a4849343a2a342a8b1b4819841a241432194b0b490946084ba81baa1b84296a1b481b4))).map Grid.toRows)
private def box21995_15_gram37_run32 : Option (Grid 12) := box21995_15_gram37_run32Rows.map Grid.ofRows
private theorem box21995_15_gram37_run32_eq : (box21995_15_gram37_run0.bind (run row21995Orientation.signs 18 0xb8a4849343a2a342a8b1b4819841a241432194b0b490946084ba81baa1b84296a1b481b4)) = box21995_15_gram37_run32 := by decide +kernel

private theorem box21995_15_gram37_run : box21995_15_gram36_left.bind (run row21995Orientation.signs 50 0xb8a4849343a2a342a8b1b4819841a241432194b0b490946084ba81baa1b84296a1b481b440b1b48194b091b0b4a0b490946084baa0b3928390838253a04242b140b1b481b4909460321084baa3b898b39083805340b1b481b351b05194b0b46021505310) = box21995_15_gram37_run32 :=
  run_from_eq row21995Orientation.signs 32 18 0xb8a4849343a2a342a8b1b4819841a241432194b0b490946084ba81baa1b84296a1b481b440b1b48194b091b0b4a0b490946084baa0b3928390838253a04242b140b1b481b4909460321084baa3b898b39083805340b1b481b351b05194b0b46021505310 box21995_15_gram37_run0_eq (box21995_15_gram37_run32_eq)

def box21995_15_gram37 : Tree 12 := .close 50 0xb8a4849343a2a342a8b1b4819841a241432194b0b490946084ba81baa1b84296a1b481b440b1b48194b091b0b4a0b490946084baa0b3928390838253a04242b140b1b481b4909460321084baa3b898b39083805340b1b481b351b05194b0b46021505310
private theorem box21995_15_gram37_checked : box21995_15_gram37.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram36_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram37_run (by decide +kernel)

private def box21995_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram36_right.bind (run row21995Orientation.signs 32 0xb264b4a342a3a24343a2a34242314321b690b4604296a2b392839083825343a294b0b4a0b6903210a3b898b3a0b39083805340b1b481b351b251b05121505310))).map Grid.toRows)
private def box21995_15_gram38_run0 : Option (Grid 12) := box21995_15_gram38_run0Rows.map Grid.ofRows
private theorem box21995_15_gram38_run0_eq : (box21995_15_gram36_right.bind (run row21995Orientation.signs 32 0xb264b4a342a3a24343a2a34242314321b690b4604296a2b392839083825343a294b0b4a0b6903210a3b898b3a0b39083805340b1b481b351b251b05121505310)) = box21995_15_gram38_run0 := by decide +kernel

private theorem box21995_15_gram38_run : box21995_15_gram36_right.bind (run row21995Orientation.signs 32 0xb264b4a342a3a24343a2a34242314321b690b4604296a2b392839083825343a294b0b4a0b6903210a3b898b3a0b39083805340b1b481b351b251b05121505310) = box21995_15_gram38_run0 :=
  box21995_15_gram38_run0_eq

def box21995_15_gram38 : Tree 12 := .close 32 0xb264b4a342a3a24343a2a34242314321b690b4604296a2b392839083825343a294b0b4a0b6903210a3b898b3a0b39083805340b1b481b351b251b05121505310
private theorem box21995_15_gram38_checked : box21995_15_gram38.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram36_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram38_run (by decide +kernel)

def box21995_15_gram36 : Tree 12 := .split 64 0x84ba40b1b481b46084ba40b1b481b46084ba40b1b481b46084ba40b1b481b46084ba84b140b1b4a0b46040b1b4a0b46040b1b4a0b46040b1b4a0b46040b1849194b091b0b4a0b690b4609460908340b1b4a0b690b4909460a3b898b3908384a2a8b1a2b1a0b140b1b4a0b310a1b8a1b598b3a532a2b142b1a0b1b351b251b051 0 5 (180153353839795) box21995_15_gram37 box21995_15_gram38
private theorem box21995_15_gram36_checked : box21995_15_gram36.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram34_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram36_run box21995_15_gram36_left_eq box21995_15_gram36_right_eq box21995_15_gram37_checked box21995_15_gram38_checked

def box21995_15_gram34 : Tree 12 := .split 13 0xb460321082538053a3b2a0b2b351b251b0514051542121505310 1 11 (67268521168026) box21995_15_gram35 box21995_15_gram36
private theorem box21995_15_gram34_checked : box21995_15_gram34.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram33_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram34_run box21995_15_gram34_left_eq box21995_15_gram34_right_eq box21995_15_gram35_checked box21995_15_gram36_checked

private def box21995_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram33_right.bind (run row21995Orientation.signs 15 0xb4a0b460321082538053a3b2a0b2a0b1b351b251b0514051542121505310))).map Grid.toRows)
private def box21995_15_gram39_run0 : Option (Grid 12) := box21995_15_gram39_run0Rows.map Grid.ofRows
private theorem box21995_15_gram39_run0_eq : (box21995_15_gram33_right.bind (run row21995Orientation.signs 15 0xb4a0b460321082538053a3b2a0b2a0b1b351b251b0514051542121505310)) = box21995_15_gram39_run0 := by decide +kernel

private theorem box21995_15_gram39_run : box21995_15_gram33_right.bind (run row21995Orientation.signs 15 0xb4a0b460321082538053a3b2a0b2a0b1b351b251b0514051542121505310) = box21995_15_gram39_run0 :=
  box21995_15_gram39_run0_eq

private def box21995_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram39_run0 0 0 1 11 (67268521168026) false).map Grid.toRows)
private def box21995_15_gram39_left : Option (Grid 12) := box21995_15_gram39_leftRows.map Grid.ofRows
private theorem box21995_15_gram39_left_eq : splitChild? row21995Orientation.signs box21995_15_gram39_run0 0 0 1 11 (67268521168026) false = box21995_15_gram39_left := by decide +kernel

private def box21995_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram39_run0 0 0 1 11 (67268521168026) true).map Grid.toRows)
private def box21995_15_gram39_right : Option (Grid 12) := box21995_15_gram39_rightRows.map Grid.ofRows
private theorem box21995_15_gram39_right_eq : splitChild? row21995Orientation.signs box21995_15_gram39_run0 0 0 1 11 (67268521168026) true = box21995_15_gram39_right := by decide +kernel

private def box21995_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram39_left.bind (run row21995Orientation.signs 32 0x8231824084ba81baa1b84296a1b481b492a3a243a34240b1b4814351423194b0b490946084ba43b8429692a39083a34284b154b1a2b140b1b4814351423194b0b4a0b4909460984084ba4296a16443a254b142b140b1a6b094b061b0b4a0b690b49094609283908340b1849194b091b0b4a0b4909460a3b898b39083a3b284a2a8b1a2b1a0b140b1b4a0b310a1b8a1b598b3a0b140b1b351b251b051))).map Grid.toRows)
private def box21995_15_gram40_run0 : Option (Grid 12) := box21995_15_gram40_run0Rows.map Grid.ofRows
private theorem box21995_15_gram40_run0_eq : (box21995_15_gram39_left.bind (run row21995Orientation.signs 32 0x8231824084ba81baa1b84296a1b481b492a3a243a34240b1b4814351423194b0b490946084ba43b8429692a39083a34284b154b1a2b140b1b4814351423194b0b4a0b4909460984084ba4296a16443a254b142b140b1a6b094b061b0b4a0b690b49094609283908340b1849194b091b0b4a0b4909460a3b898b39083a3b284a2a8b1a2b1a0b140b1b4a0b310a1b8a1b598b3a0b140b1b351b251b051)) = box21995_15_gram40_run0 := by decide +kernel

private def box21995_15_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram40_run0.bind (run row21995Orientation.signs 32 0x8231824084ba81baa1b84296a1b481b492a3a243a34240b1b4814351423194b0b490946084ba43b8429692a39083a34284b154b1a2b140b1b4814351423194b0b4a0b4909460984084ba4296a16443a254b142b140b1a6b094b061b0))).map Grid.toRows)
private def box21995_15_gram40_run32 : Option (Grid 12) := box21995_15_gram40_run32Rows.map Grid.ofRows
private theorem box21995_15_gram40_run32_eq : (box21995_15_gram40_run0.bind (run row21995Orientation.signs 32 0x8231824084ba81baa1b84296a1b481b492a3a243a34240b1b4814351423194b0b490946084ba43b8429692a39083a34284b154b1a2b140b1b4814351423194b0b4a0b4909460984084ba4296a16443a254b142b140b1a6b094b061b0)) = box21995_15_gram40_run32 := by decide +kernel

private def box21995_15_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram40_run32.bind (run row21995Orientation.signs 14 0x8231824084ba81baa1b84296a1b481b492a3a243a34240b1b4814351))).map Grid.toRows)
private def box21995_15_gram40_run64 : Option (Grid 12) := box21995_15_gram40_run64Rows.map Grid.ofRows
private theorem box21995_15_gram40_run64_eq : (box21995_15_gram40_run32.bind (run row21995Orientation.signs 14 0x8231824084ba81baa1b84296a1b481b492a3a243a34240b1b4814351)) = box21995_15_gram40_run64 := by decide +kernel

private theorem box21995_15_gram40_run : box21995_15_gram39_left.bind (run row21995Orientation.signs 78 0x8231824084ba81baa1b84296a1b481b492a3a243a34240b1b4814351423194b0b490946084ba43b8429692a39083a34284b154b1a2b140b1b4814351423194b0b4a0b4909460984084ba4296a16443a254b142b140b1a6b094b061b0b4a0b690b49094609283908340b1849194b091b0b4a0b4909460a3b898b39083a3b284a2a8b1a2b1a0b140b1b4a0b310a1b8a1b598b3a0b140b1b351b251b051) = box21995_15_gram40_run64 :=
  run_from_eq row21995Orientation.signs 32 46 0x8231824084ba81baa1b84296a1b481b492a3a243a34240b1b4814351423194b0b490946084ba43b8429692a39083a34284b154b1a2b140b1b4814351423194b0b4a0b4909460984084ba4296a16443a254b142b140b1a6b094b061b0b4a0b690b49094609283908340b1849194b091b0b4a0b4909460a3b898b39083a3b284a2a8b1a2b1a0b140b1b4a0b310a1b8a1b598b3a0b140b1b351b251b051 box21995_15_gram40_run0_eq (run_from_eq row21995Orientation.signs 32 14 0x8231824084ba81baa1b84296a1b481b492a3a243a34240b1b4814351423194b0b490946084ba43b8429692a39083a34284b154b1a2b140b1b4814351423194b0b4a0b4909460984084ba4296a16443a254b142b140b1a6b094b061b0 box21995_15_gram40_run32_eq (box21995_15_gram40_run64_eq))

def box21995_15_gram40 : Tree 12 := .close 78 0x8231824084ba81baa1b84296a1b481b492a3a243a34240b1b4814351423194b0b490946084ba43b8429692a39083a34284b154b1a2b140b1b4814351423194b0b4a0b4909460984084ba4296a16443a254b142b140b1a6b094b061b0b4a0b690b49094609283908340b1849194b091b0b4a0b4909460a3b898b39083a3b284a2a8b1a2b1a0b140b1b4a0b310a1b8a1b598b3a0b140b1b351b251b051
private theorem box21995_15_gram40_checked : box21995_15_gram40.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram39_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram40_run (by decide +kernel)

private def box21995_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram39_right.bind (run row21995Orientation.signs 32 0x8043436263414231803184ba81ba63b943b8a1b8a1b481b4b4814351b4909460b64084ba40b1b481b490946084ba54b140b1b481b490946084ba84b140b194b0b4a0b46040b1b4a0b690b460908340b1849194b091b061b0b4a0b690b490946098b3908384a2a8b1a2b1a0b140b1b4a0b310a1b8a1b598b3a532a2b142b1a0b140b1b351b251b051))).map Grid.toRows)
private def box21995_15_gram41_run0 : Option (Grid 12) := box21995_15_gram41_run0Rows.map Grid.ofRows
private theorem box21995_15_gram41_run0_eq : (box21995_15_gram39_right.bind (run row21995Orientation.signs 32 0x8043436263414231803184ba81ba63b943b8a1b8a1b481b4b4814351b4909460b64084ba40b1b481b490946084ba54b140b1b481b490946084ba84b140b194b0b4a0b46040b1b4a0b690b460908340b1849194b091b061b0b4a0b690b490946098b3908384a2a8b1a2b1a0b140b1b4a0b310a1b8a1b598b3a532a2b142b1a0b140b1b351b251b051)) = box21995_15_gram41_run0 := by decide +kernel

private def box21995_15_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram41_run0.bind (run row21995Orientation.signs 32 0x8043436263414231803184ba81ba63b943b8a1b8a1b481b4b4814351b4909460b64084ba40b1b481b490946084ba54b140b1b481b490946084ba84b140b194b0b4a0b46040b1b4a0))).map Grid.toRows)
private def box21995_15_gram41_run32 : Option (Grid 12) := box21995_15_gram41_run32Rows.map Grid.ofRows
private theorem box21995_15_gram41_run32_eq : (box21995_15_gram41_run0.bind (run row21995Orientation.signs 32 0x8043436263414231803184ba81ba63b943b8a1b8a1b481b4b4814351b4909460b64084ba40b1b481b490946084ba54b140b1b481b490946084ba84b140b194b0b4a0b46040b1b4a0)) = box21995_15_gram41_run32 := by decide +kernel

private def box21995_15_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram41_run32.bind (run row21995Orientation.signs 4 0x8043436263414231))).map Grid.toRows)
private def box21995_15_gram41_run64 : Option (Grid 12) := box21995_15_gram41_run64Rows.map Grid.ofRows
private theorem box21995_15_gram41_run64_eq : (box21995_15_gram41_run32.bind (run row21995Orientation.signs 4 0x8043436263414231)) = box21995_15_gram41_run64 := by decide +kernel

private theorem box21995_15_gram41_run : box21995_15_gram39_right.bind (run row21995Orientation.signs 68 0x8043436263414231803184ba81ba63b943b8a1b8a1b481b4b4814351b4909460b64084ba40b1b481b490946084ba54b140b1b481b490946084ba84b140b194b0b4a0b46040b1b4a0b690b460908340b1849194b091b061b0b4a0b690b490946098b3908384a2a8b1a2b1a0b140b1b4a0b310a1b8a1b598b3a532a2b142b1a0b140b1b351b251b051) = box21995_15_gram41_run64 :=
  run_from_eq row21995Orientation.signs 32 36 0x8043436263414231803184ba81ba63b943b8a1b8a1b481b4b4814351b4909460b64084ba40b1b481b490946084ba54b140b1b481b490946084ba84b140b194b0b4a0b46040b1b4a0b690b460908340b1849194b091b061b0b4a0b690b490946098b3908384a2a8b1a2b1a0b140b1b4a0b310a1b8a1b598b3a532a2b142b1a0b140b1b351b251b051 box21995_15_gram41_run0_eq (run_from_eq row21995Orientation.signs 32 4 0x8043436263414231803184ba81ba63b943b8a1b8a1b481b4b4814351b4909460b64084ba40b1b481b490946084ba54b140b1b481b490946084ba84b140b194b0b4a0b46040b1b4a0 box21995_15_gram41_run32_eq (box21995_15_gram41_run64_eq))

def box21995_15_gram41 : Tree 12 := .close 68 0x8043436263414231803184ba81ba63b943b8a1b8a1b481b4b4814351b4909460b64084ba40b1b481b490946084ba54b140b1b481b490946084ba84b140b194b0b4a0b46040b1b4a0b690b460908340b1849194b091b061b0b4a0b690b490946098b3908384a2a8b1a2b1a0b140b1b4a0b310a1b8a1b598b3a532a2b142b1a0b140b1b351b251b051
private theorem box21995_15_gram41_checked : box21995_15_gram41.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram39_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram41_run (by decide +kernel)

def box21995_15_gram39 : Tree 12 := .split 15 0xb4a0b460321082538053a3b2a0b2a0b1b351b251b0514051542121505310 1 11 (67268521168026) box21995_15_gram40 box21995_15_gram41
private theorem box21995_15_gram39_checked : box21995_15_gram39.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram33_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram39_run box21995_15_gram39_left_eq box21995_15_gram39_right_eq box21995_15_gram40_checked box21995_15_gram41_checked

def box21995_15_gram33 : Tree 12 := .split 11 0xa1b8a8b1a1b5a532a2b1a1b8a8b2a3b254b1b351b251 0 5 (182839308731581) box21995_15_gram34 box21995_15_gram39
private theorem box21995_15_gram33_checked : box21995_15_gram33.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram33_run box21995_15_gram33_left_eq box21995_15_gram33_right_eq box21995_15_gram34_checked box21995_15_gram39_checked

def box21995_15_gram25 : Tree 12 := .split 8 0x21303210b352b2512130321021505310 1 11 (61926785565965) box21995_15_gram26 box21995_15_gram33
theorem box21995_15_gram25_checked : box21995_15_gram25.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram25_run box21995_15_gram25_left_eq box21995_15_gram25_right_eq box21995_15_gram26_checked box21995_15_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
