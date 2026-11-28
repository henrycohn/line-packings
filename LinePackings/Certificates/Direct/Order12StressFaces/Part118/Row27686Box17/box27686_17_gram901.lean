module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram900_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_17_gram901_run0 : Option (Grid 12) := box27686_17_gram901_run0Rows.map Grid.ofRows
private theorem box27686_17_gram901_run0_eq : (box27686_17_gram900_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_17_gram901_run0 := by decide +kernel

private theorem box27686_17_gram901_run : box27686_17_gram900_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_17_gram901_run0 :=
  box27686_17_gram901_run0_eq

private def box27686_17_gram901_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram901_run0 0 0 1 10 (91901038730146) false).map Grid.toRows)
private def box27686_17_gram901_left : Option (Grid 12) := box27686_17_gram901_leftRows.map Grid.ofRows
private theorem box27686_17_gram901_left_eq : splitChild? row27686Orientation.signs box27686_17_gram901_run0 0 0 1 10 (91901038730146) false = box27686_17_gram901_left := by decide +kernel

private def box27686_17_gram901_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram901_run0 0 0 1 10 (91901038730146) true).map Grid.toRows)
private def box27686_17_gram901_right : Option (Grid 12) := box27686_17_gram901_rightRows.map Grid.ofRows
private theorem box27686_17_gram901_right_eq : splitChild? row27686Orientation.signs box27686_17_gram901_run0 0 0 1 10 (91901038730146) true = box27686_17_gram901_right := by decide +kernel

private def box27686_17_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram901_left.bind (run row27686Orientation.signs 32 0xa187a18471848174817387a1a481a47184718741849098407184819391738173807387a14081847187418490984084a79174819397838173807387a1a4814081873184a084909840917481939783408184a0849091809830917497838173807387a1a081a051983081738073507387a175a1a471))).map Grid.toRows)
private def box27686_17_gram902_run0 : Option (Grid 12) := box27686_17_gram902_run0Rows.map Grid.ofRows
private theorem box27686_17_gram902_run0_eq : (box27686_17_gram901_left.bind (run row27686Orientation.signs 32 0xa187a18471848174817387a1a481a47184718741849098407184819391738173807387a14081847187418490984084a79174819397838173807387a1a4814081873184a084909840917481939783408184a0849091809830917497838173807387a1a081a051983081738073507387a175a1a471)) = box27686_17_gram902_run0 := by decide +kernel

private def box27686_17_gram902_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram902_run0.bind (run row27686Orientation.signs 26 0xa187a18471848174817387a1a481a47184718741849098407184819391738173807387a14081847187418490984084a791748193))).map Grid.toRows)
private def box27686_17_gram902_run32 : Option (Grid 12) := box27686_17_gram902_run32Rows.map Grid.ofRows
private theorem box27686_17_gram902_run32_eq : (box27686_17_gram902_run0.bind (run row27686Orientation.signs 26 0xa187a18471848174817387a1a481a47184718741849098407184819391738173807387a14081847187418490984084a791748193)) = box27686_17_gram902_run32 := by decide +kernel

private theorem box27686_17_gram902_run : box27686_17_gram901_left.bind (run row27686Orientation.signs 58 0xa187a18471848174817387a1a481a47184718741849098407184819391738173807387a14081847187418490984084a79174819397838173807387a1a4814081873184a084909840917481939783408184a0849091809830917497838173807387a1a081a051983081738073507387a175a1a471) = box27686_17_gram902_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0xa187a18471848174817387a1a481a47184718741849098407184819391738173807387a14081847187418490984084a79174819397838173807387a1a4814081873184a084909840917481939783408184a0849091809830917497838173807387a1a081a051983081738073507387a175a1a471 box27686_17_gram902_run0_eq (box27686_17_gram902_run32_eq)

def box27686_17_gram902 : Tree 12 := .close 58 0xa187a18471848174817387a1a481a47184718741849098407184819391738173807387a14081847187418490984084a79174819397838173807387a1a4814081873184a084909840917481939783408184a0849091809830917497838173807387a1a081a051983081738073507387a175a1a471
private theorem box27686_17_gram902_checked : box27686_17_gram902.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram901_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram902_run (by decide +kernel)

private def box27686_17_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram901_right.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_17_gram903_run0 : Option (Grid 12) := box27686_17_gram903_run0Rows.map Grid.ofRows
private theorem box27686_17_gram903_run0_eq : (box27686_17_gram901_right.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_17_gram903_run0 := by decide +kernel

private theorem box27686_17_gram903_run : box27686_17_gram901_right.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_17_gram903_run0 :=
  box27686_17_gram903_run0_eq

private def box27686_17_gram903_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram903_run0 0 0 3 7 (99804057662636) false).map Grid.toRows)
private def box27686_17_gram903_left : Option (Grid 12) := box27686_17_gram903_leftRows.map Grid.ofRows
private theorem box27686_17_gram903_left_eq : splitChild? row27686Orientation.signs box27686_17_gram903_run0 0 0 3 7 (99804057662636) false = box27686_17_gram903_left := by decide +kernel

private def box27686_17_gram903_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram903_run0 0 0 3 7 (99804057662636) true).map Grid.toRows)
private def box27686_17_gram903_right : Option (Grid 12) := box27686_17_gram903_rightRows.map Grid.ofRows
private theorem box27686_17_gram903_right_eq : splitChild? row27686Orientation.signs box27686_17_gram903_run0 0 0 3 7 (99804057662636) true = box27686_17_gram903_right := by decide +kernel

private def box27686_17_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram903_left.bind (run row27686Orientation.signs 6 0x4031437143a75073a3717031))).map Grid.toRows)
private def box27686_17_gram904_run0 : Option (Grid 12) := box27686_17_gram904_run0Rows.map Grid.ofRows
private theorem box27686_17_gram904_run0_eq : (box27686_17_gram903_left.bind (run row27686Orientation.signs 6 0x4031437143a75073a3717031)) = box27686_17_gram904_run0 := by decide +kernel

private theorem box27686_17_gram904_run : box27686_17_gram903_left.bind (run row27686Orientation.signs 6 0x4031437143a75073a3717031) = box27686_17_gram904_run0 :=
  box27686_17_gram904_run0_eq

private def box27686_17_gram904_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram904_run0 0 0 1 10 (103422215487222) false).map Grid.toRows)
private def box27686_17_gram904_left : Option (Grid 12) := box27686_17_gram904_leftRows.map Grid.ofRows
private theorem box27686_17_gram904_left_eq : splitChild? row27686Orientation.signs box27686_17_gram904_run0 0 0 1 10 (103422215487222) false = box27686_17_gram904_left := by decide +kernel

private def box27686_17_gram904_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram904_run0 0 0 1 10 (103422215487222) true).map Grid.toRows)
private def box27686_17_gram904_right : Option (Grid 12) := box27686_17_gram904_rightRows.map Grid.ofRows
private theorem box27686_17_gram904_right_eq : splitChild? row27686Orientation.signs box27686_17_gram904_run0 0 0 1 10 (103422215487222) true = box27686_17_gram904_right := by decide +kernel

private def box27686_17_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram904_left.bind (run row27686Orientation.signs 13 0x917497839183817387a1873181939173917497839830807387a1))).map Grid.toRows)
private def box27686_17_gram905_run0 : Option (Grid 12) := box27686_17_gram905_run0Rows.map Grid.ofRows
private theorem box27686_17_gram905_run0_eq : (box27686_17_gram904_left.bind (run row27686Orientation.signs 13 0x917497839183817387a1873181939173917497839830807387a1)) = box27686_17_gram905_run0 := by decide +kernel

private theorem box27686_17_gram905_run : box27686_17_gram904_left.bind (run row27686Orientation.signs 13 0x917497839183817387a1873181939173917497839830807387a1) = box27686_17_gram905_run0 :=
  box27686_17_gram905_run0_eq

def box27686_17_gram905 : Tree 12 := .close 13 0x917497839183817387a1873181939173917497839830807387a1
private theorem box27686_17_gram905_checked : box27686_17_gram905.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram904_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram905_run (by decide +kernel)

private def box27686_17_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram904_right.bind (run row27686Orientation.signs 32 0xb065b094b45350436072b562b06252a150a1b4814381b281a081708140818471547182715271534190318031602184902180b398b19843a782a7b597b197a487a387718491748193978391838173807387a175a154a1b781847197318731903180317031849098407194b184917481939783b183917387a1408195718471973190318490b3989174b78397838173807387a198408193917340818471917497838273807387a18193917384909174978384a0983084a7807387a187a3a073a471a371a051))).map Grid.toRows)
private def box27686_17_gram906_run0 : Option (Grid 12) := box27686_17_gram906_run0Rows.map Grid.ofRows
private theorem box27686_17_gram906_run0_eq : (box27686_17_gram904_right.bind (run row27686Orientation.signs 32 0xb065b094b45350436072b562b06252a150a1b4814381b281a081708140818471547182715271534190318031602184902180b398b19843a782a7b597b197a487a387718491748193978391838173807387a175a154a1b781847197318731903180317031849098407194b184917481939783b183917387a1408195718471973190318490b3989174b78397838173807387a198408193917340818471917497838273807387a18193917384909174978384a0983084a7807387a187a3a073a471a371a051)) = box27686_17_gram906_run0 := by decide +kernel

private def box27686_17_gram906_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram906_run0.bind (run row27686Orientation.signs 32 0xb065b094b45350436072b562b06252a150a1b4814381b281a081708140818471547182715271534190318031602184902180b398b19843a782a7b597b197a487a387718491748193978391838173807387a175a154a1b781847197318731903180317031849098407194b184917481939783b183917387a1408195718471973190318490))).map Grid.toRows)
private def box27686_17_gram906_run32 : Option (Grid 12) := box27686_17_gram906_run32Rows.map Grid.ofRows
private theorem box27686_17_gram906_run32_eq : (box27686_17_gram906_run0.bind (run row27686Orientation.signs 32 0xb065b094b45350436072b562b06252a150a1b4814381b281a081708140818471547182715271534190318031602184902180b398b19843a782a7b597b197a487a387718491748193978391838173807387a175a154a1b781847197318731903180317031849098407194b184917481939783b183917387a1408195718471973190318490)) = box27686_17_gram906_run32 := by decide +kernel

private def box27686_17_gram906_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram906_run32.bind (run row27686Orientation.signs 32 0xb065b094b45350436072b562b06252a150a1b4814381b281a081708140818471547182715271534190318031602184902180b398b19843a782a7b597b197a487a3877184))).map Grid.toRows)
private def box27686_17_gram906_run64 : Option (Grid 12) := box27686_17_gram906_run64Rows.map Grid.ofRows
private theorem box27686_17_gram906_run64_eq : (box27686_17_gram906_run32.bind (run row27686Orientation.signs 32 0xb065b094b45350436072b562b06252a150a1b4814381b281a081708140818471547182715271534190318031602184902180b398b19843a782a7b597b197a487a3877184)) = box27686_17_gram906_run64 := by decide +kernel

private def box27686_17_gram906_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram906_run64.bind (run row27686Orientation.signs 2 0xb065b094))).map Grid.toRows)
private def box27686_17_gram906_run96 : Option (Grid 12) := box27686_17_gram906_run96Rows.map Grid.ofRows
private theorem box27686_17_gram906_run96_eq : (box27686_17_gram906_run64.bind (run row27686Orientation.signs 2 0xb065b094)) = box27686_17_gram906_run96 := by decide +kernel

private theorem box27686_17_gram906_run : box27686_17_gram904_right.bind (run row27686Orientation.signs 98 0xb065b094b45350436072b562b06252a150a1b4814381b281a081708140818471547182715271534190318031602184902180b398b19843a782a7b597b197a487a387718491748193978391838173807387a175a154a1b781847197318731903180317031849098407194b184917481939783b183917387a1408195718471973190318490b3989174b78397838173807387a198408193917340818471917497838273807387a18193917384909174978384a0983084a7807387a187a3a073a471a371a051) = box27686_17_gram906_run96 :=
  run_from_eq row27686Orientation.signs 32 66 0xb065b094b45350436072b562b06252a150a1b4814381b281a081708140818471547182715271534190318031602184902180b398b19843a782a7b597b197a487a387718491748193978391838173807387a175a154a1b781847197318731903180317031849098407194b184917481939783b183917387a1408195718471973190318490b3989174b78397838173807387a198408193917340818471917497838273807387a18193917384909174978384a0983084a7807387a187a3a073a471a371a051 box27686_17_gram906_run0_eq (run_from_eq row27686Orientation.signs 32 34 0xb065b094b45350436072b562b06252a150a1b4814381b281a081708140818471547182715271534190318031602184902180b398b19843a782a7b597b197a487a387718491748193978391838173807387a175a154a1b781847197318731903180317031849098407194b184917481939783b183917387a1408195718471973190318490 box27686_17_gram906_run32_eq (run_from_eq row27686Orientation.signs 32 2 0xb065b094b45350436072b562b06252a150a1b4814381b281a081708140818471547182715271534190318031602184902180b398b19843a782a7b597b197a487a3877184 box27686_17_gram906_run64_eq (box27686_17_gram906_run96_eq)))

def box27686_17_gram906 : Tree 12 := .close 98 0xb065b094b45350436072b562b06252a150a1b4814381b281a081708140818471547182715271534190318031602184902180b398b19843a782a7b597b197a487a387718491748193978391838173807387a175a154a1b781847197318731903180317031849098407194b184917481939783b183917387a1408195718471973190318490b3989174b78397838173807387a198408193917340818471917497838273807387a18193917384909174978384a0983084a7807387a187a3a073a471a371a051
private theorem box27686_17_gram906_checked : box27686_17_gram906.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram904_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram906_run (by decide +kernel)

def box27686_17_gram904 : Tree 12 := .split 6 0x4031437143a75073a3717031 1 10 (103422215487222) box27686_17_gram905 box27686_17_gram906
private theorem box27686_17_gram904_checked : box27686_17_gram904.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram903_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram904_run box27686_17_gram904_left_eq box27686_17_gram904_right_eq box27686_17_gram905_checked box27686_17_gram906_checked

private def box27686_17_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram903_right.bind (run row27686Orientation.signs 3 0x507387317031))).map Grid.toRows)
private def box27686_17_gram907_run0 : Option (Grid 12) := box27686_17_gram907_run0Rows.map Grid.ofRows
private theorem box27686_17_gram907_run0_eq : (box27686_17_gram903_right.bind (run row27686Orientation.signs 3 0x507387317031)) = box27686_17_gram907_run0 := by decide +kernel

private theorem box27686_17_gram907_run : box27686_17_gram903_right.bind (run row27686Orientation.signs 3 0x507387317031) = box27686_17_gram907_run0 :=
  box27686_17_gram907_run0_eq

private def box27686_17_gram907_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram907_run0 0 0 1 10 (103422215487222) false).map Grid.toRows)
private def box27686_17_gram907_left : Option (Grid 12) := box27686_17_gram907_leftRows.map Grid.ofRows
private theorem box27686_17_gram907_left_eq : splitChild? row27686Orientation.signs box27686_17_gram907_run0 0 0 1 10 (103422215487222) false = box27686_17_gram907_left := by decide +kernel

private def box27686_17_gram907_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram907_run0 0 0 1 10 (103422215487222) true).map Grid.toRows)
private def box27686_17_gram907_right : Option (Grid 12) := box27686_17_gram907_rightRows.map Grid.ofRows
private theorem box27686_17_gram907_right_eq : splitChild? row27686Orientation.signs box27686_17_gram907_run0 0 0 1 10 (103422215487222) true = box27686_17_gram907_right := by decide +kernel

private def box27686_17_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram907_left.bind (run row27686Orientation.signs 32 0x8174817387a18490984071949174819397839173807387a14081847187419031849091809840917497838173807387a1408184a0849098308173a073807387a1a471a371a051))).map Grid.toRows)
private def box27686_17_gram908_run0 : Option (Grid 12) := box27686_17_gram908_run0Rows.map Grid.ofRows
private theorem box27686_17_gram908_run0_eq : (box27686_17_gram907_left.bind (run row27686Orientation.signs 32 0x8174817387a18490984071949174819397839173807387a14081847187419031849091809840917497838173807387a1408184a0849098308173a073807387a1a471a371a051)) = box27686_17_gram908_run0 := by decide +kernel

private def box27686_17_gram908_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram908_run0.bind (run row27686Orientation.signs 3 0x8174817387a1))).map Grid.toRows)
private def box27686_17_gram908_run32 : Option (Grid 12) := box27686_17_gram908_run32Rows.map Grid.ofRows
private theorem box27686_17_gram908_run32_eq : (box27686_17_gram908_run0.bind (run row27686Orientation.signs 3 0x8174817387a1)) = box27686_17_gram908_run32 := by decide +kernel

private theorem box27686_17_gram908_run : box27686_17_gram907_left.bind (run row27686Orientation.signs 35 0x8174817387a18490984071949174819397839173807387a14081847187419031849091809840917497838173807387a1408184a0849098308173a073807387a1a471a371a051) = box27686_17_gram908_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x8174817387a18490984071949174819397839173807387a14081847187419031849091809840917497838173807387a1408184a0849098308173a073807387a1a471a371a051 box27686_17_gram908_run0_eq (box27686_17_gram908_run32_eq)

def box27686_17_gram908 : Tree 12 := .close 35 0x8174817387a18490984071949174819397839173807387a14081847187419031849091809840917497838173807387a1408184a0849098308173a073807387a1a471a371a051
private theorem box27686_17_gram908_checked : box27686_17_gram908.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram907_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram908_run (by decide +kernel)

private def box27686_17_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram907_right.bind (run row27686Orientation.signs 3 0x87a3a371a051))).map Grid.toRows)
private def box27686_17_gram909_run0 : Option (Grid 12) := box27686_17_gram909_run0Rows.map Grid.ofRows
private theorem box27686_17_gram909_run0_eq : (box27686_17_gram907_right.bind (run row27686Orientation.signs 3 0x87a3a371a051)) = box27686_17_gram909_run0 := by decide +kernel

private theorem box27686_17_gram909_run : box27686_17_gram907_right.bind (run row27686Orientation.signs 3 0x87a3a371a051) = box27686_17_gram909_run0 :=
  box27686_17_gram909_run0_eq

private def box27686_17_gram909_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram909_run0 0 0 1 7 (-57337508458919) false).map Grid.toRows)
private def box27686_17_gram909_left : Option (Grid 12) := box27686_17_gram909_leftRows.map Grid.ofRows
private theorem box27686_17_gram909_left_eq : splitChild? row27686Orientation.signs box27686_17_gram909_run0 0 0 1 7 (-57337508458919) false = box27686_17_gram909_left := by decide +kernel

private def box27686_17_gram909_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram909_run0 0 0 1 7 (-57337508458919) true).map Grid.toRows)
private def box27686_17_gram909_right : Option (Grid 12) := box27686_17_gram909_rightRows.map Grid.ofRows
private theorem box27686_17_gram909_right_eq : splitChild? row27686Orientation.signs box27686_17_gram909_run0 0 0 1 7 (-57337508458919) true = box27686_17_gram909_right := by decide +kernel

private def box27686_17_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram909_left.bind (run row27686Orientation.signs 15 0x8094408184a084908173807387a1403187a38493a073a471a37143717031))).map Grid.toRows)
private def box27686_17_gram910_run0 : Option (Grid 12) := box27686_17_gram910_run0Rows.map Grid.ofRows
private theorem box27686_17_gram910_run0_eq : (box27686_17_gram909_left.bind (run row27686Orientation.signs 15 0x8094408184a084908173807387a1403187a38493a073a471a37143717031)) = box27686_17_gram910_run0 := by decide +kernel

private theorem box27686_17_gram910_run : box27686_17_gram909_left.bind (run row27686Orientation.signs 15 0x8094408184a084908173807387a1403187a38493a073a471a37143717031) = box27686_17_gram910_run0 :=
  box27686_17_gram910_run0_eq

def box27686_17_gram910 : Tree 12 := .close 15 0x8094408184a084908173807387a1403187a38493a073a471a37143717031
private theorem box27686_17_gram910_checked : box27686_17_gram910.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram909_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram910_run (by decide +kernel)

private def box27686_17_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram909_right.bind (run row27686Orientation.signs 32 0x52b6b281827187312180b19882a7b597b1978193827391738173807387a1b781957197319840b198b197b184917497839173817387a1b7819731873184a0b184819384909174b7939783b1838173807387a1b39881939174978387a1984081935273917484939783403184a03270984084a7a0738073914387a175a1a471a3714371))).map Grid.toRows)
private def box27686_17_gram911_run0 : Option (Grid 12) := box27686_17_gram911_run0Rows.map Grid.ofRows
private theorem box27686_17_gram911_run0_eq : (box27686_17_gram909_right.bind (run row27686Orientation.signs 32 0x52b6b281827187312180b19882a7b597b1978193827391738173807387a1b781957197319840b198b197b184917497839173817387a1b7819731873184a0b184819384909174b7939783b1838173807387a1b39881939174978387a1984081935273917484939783403184a03270984084a7a0738073914387a175a1a471a3714371)) = box27686_17_gram911_run0 := by decide +kernel

private def box27686_17_gram911_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram911_run0.bind (run row27686Orientation.signs 32 0x52b6b281827187312180b19882a7b597b1978193827391738173807387a1b781957197319840b198b197b184917497839173817387a1b7819731873184a0b1848193))).map Grid.toRows)
private def box27686_17_gram911_run32 : Option (Grid 12) := box27686_17_gram911_run32Rows.map Grid.ofRows
private theorem box27686_17_gram911_run32_eq : (box27686_17_gram911_run0.bind (run row27686Orientation.signs 32 0x52b6b281827187312180b19882a7b597b1978193827391738173807387a1b781957197319840b198b197b184917497839173817387a1b7819731873184a0b1848193)) = box27686_17_gram911_run32 := by decide +kernel

private def box27686_17_gram911_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram911_run32.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_17_gram911_run64 : Option (Grid 12) := box27686_17_gram911_run64Rows.map Grid.ofRows
private theorem box27686_17_gram911_run64_eq : (box27686_17_gram911_run32.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_17_gram911_run64 := by decide +kernel

private theorem box27686_17_gram911_run : box27686_17_gram909_right.bind (run row27686Orientation.signs 65 0x52b6b281827187312180b19882a7b597b1978193827391738173807387a1b781957197319840b198b197b184917497839173817387a1b7819731873184a0b184819384909174b7939783b1838173807387a1b39881939174978387a1984081935273917484939783403184a03270984084a7a0738073914387a175a1a471a3714371) = box27686_17_gram911_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x52b6b281827187312180b19882a7b597b1978193827391738173807387a1b781957197319840b198b197b184917497839173817387a1b7819731873184a0b184819384909174b7939783b1838173807387a1b39881939174978387a1984081935273917484939783403184a03270984084a7a0738073914387a175a1a471a3714371 box27686_17_gram911_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x52b6b281827187312180b19882a7b597b1978193827391738173807387a1b781957197319840b198b197b184917497839173817387a1b7819731873184a0b1848193 box27686_17_gram911_run32_eq (box27686_17_gram911_run64_eq))

def box27686_17_gram911 : Tree 12 := .close 65 0x52b6b281827187312180b19882a7b597b1978193827391738173807387a1b781957197319840b198b197b184917497839173817387a1b7819731873184a0b184819384909174b7939783b1838173807387a1b39881939174978387a1984081935273917484939783403184a03270984084a7a0738073914387a175a1a471a3714371
private theorem box27686_17_gram911_checked : box27686_17_gram911.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram909_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram911_run (by decide +kernel)

def box27686_17_gram909 : Tree 12 := .split 3 0x87a3a371a051 1 7 (-57337508458919) box27686_17_gram910 box27686_17_gram911
private theorem box27686_17_gram909_checked : box27686_17_gram909.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram907_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram909_run box27686_17_gram909_left_eq box27686_17_gram909_right_eq box27686_17_gram910_checked box27686_17_gram911_checked

def box27686_17_gram907 : Tree 12 := .split 3 0x507387317031 1 10 (103422215487222) box27686_17_gram908 box27686_17_gram909
private theorem box27686_17_gram907_checked : box27686_17_gram907.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram903_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram907_run box27686_17_gram907_left_eq box27686_17_gram907_right_eq box27686_17_gram908_checked box27686_17_gram909_checked

def box27686_17_gram903 : Tree 12 := .split 2 0x75a1a471 3 7 (99804057662636) box27686_17_gram904 box27686_17_gram907
private theorem box27686_17_gram903_checked : box27686_17_gram903.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram901_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram903_run box27686_17_gram903_left_eq box27686_17_gram903_right_eq box27686_17_gram904_checked box27686_17_gram907_checked

def box27686_17_gram901 : Tree 12 := .split 2 0x84717031 1 10 (91901038730146) box27686_17_gram902 box27686_17_gram903
theorem box27686_17_gram901_checked : box27686_17_gram901.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram900_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram901_run box27686_17_gram901_left_eq box27686_17_gram901_right_eq box27686_17_gram902_checked box27686_17_gram903_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
