module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box12.Bounds

/-! # Gram checks for row 21998 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21998_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram35_right.bind (run row21998Orientation.signs 3 0x918081308410))).map Grid.toRows)
private def box21998_12_gram45_run0 : Option (Grid 12) := box21998_12_gram45_run0Rows.map Grid.ofRows
private theorem box21998_12_gram45_run0_eq : (box21998_12_gram35_right.bind (run row21998Orientation.signs 3 0x918081308410)) = box21998_12_gram45_run0 := by decide +kernel

private theorem box21998_12_gram45_run : box21998_12_gram35_right.bind (run row21998Orientation.signs 3 0x918081308410) = box21998_12_gram45_run0 :=
  box21998_12_gram45_run0_eq

private def box21998_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram45_run0 0 0 2 8 (95018334641481) false).map Grid.toRows)
private def box21998_12_gram45_left : Option (Grid 12) := box21998_12_gram45_leftRows.map Grid.ofRows
private theorem box21998_12_gram45_left_eq : splitChild? row21998Orientation.signs box21998_12_gram45_run0 0 0 2 8 (95018334641481) false = box21998_12_gram45_left := by decide +kernel

private def box21998_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram45_run0 0 0 2 8 (95018334641481) true).map Grid.toRows)
private def box21998_12_gram45_right : Option (Grid 12) := box21998_12_gram45_rightRows.map Grid.ofRows
private theorem box21998_12_gram45_right_eq : splitChild? row21998Orientation.signs box21998_12_gram45_run0 0 0 2 8 (95018334641481) true = box21998_12_gram45_right := by decide +kernel

private def box21998_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram45_left.bind (run row21998Orientation.signs 5 0x71827190978373827082))).map Grid.toRows)
private def box21998_12_gram46_run0 : Option (Grid 12) := box21998_12_gram46_run0Rows.map Grid.ofRows
private theorem box21998_12_gram46_run0_eq : (box21998_12_gram45_left.bind (run row21998Orientation.signs 5 0x71827190978373827082)) = box21998_12_gram46_run0 := by decide +kernel

private theorem box21998_12_gram46_run : box21998_12_gram45_left.bind (run row21998Orientation.signs 5 0x71827190978373827082) = box21998_12_gram46_run0 :=
  box21998_12_gram46_run0_eq

private def box21998_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram46_run0 0 0 0 8 (197469429152210) false).map Grid.toRows)
private def box21998_12_gram46_left : Option (Grid 12) := box21998_12_gram46_leftRows.map Grid.ofRows
private theorem box21998_12_gram46_left_eq : splitChild? row21998Orientation.signs box21998_12_gram46_run0 0 0 0 8 (197469429152210) false = box21998_12_gram46_left := by decide +kernel

private def box21998_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram46_run0 0 0 0 8 (197469429152210) true).map Grid.toRows)
private def box21998_12_gram46_right : Option (Grid 12) := box21998_12_gram46_rightRows.map Grid.ofRows
private theorem box21998_12_gram46_right_eq : splitChild? row21998Orientation.signs box21998_12_gram46_run0 0 0 0 8 (197469429152210) true = box21998_12_gram46_right := by decide +kernel

private def box21998_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram46_left.bind (run row21998Orientation.signs 32 0x8691409161909460607240919460768286914091946040919460409161909460a8976072768286914091978171906190946060727682869176919781719061909130b0939083708297818130))).map Grid.toRows)
private def box21998_12_gram47_run0 : Option (Grid 12) := box21998_12_gram47_run0Rows.map Grid.ofRows
private theorem box21998_12_gram47_run0_eq : (box21998_12_gram46_left.bind (run row21998Orientation.signs 32 0x8691409161909460607240919460768286914091946040919460409161909460a8976072768286914091978171906190946060727682869176919781719061909130b0939083708297818130)) = box21998_12_gram47_run0 := by decide +kernel

private def box21998_12_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram47_run0.bind (run row21998Orientation.signs 6 0x869140916190946060724091))).map Grid.toRows)
private def box21998_12_gram47_run32 : Option (Grid 12) := box21998_12_gram47_run32Rows.map Grid.ofRows
private theorem box21998_12_gram47_run32_eq : (box21998_12_gram47_run0.bind (run row21998Orientation.signs 6 0x869140916190946060724091)) = box21998_12_gram47_run32 := by decide +kernel

private theorem box21998_12_gram47_run : box21998_12_gram46_left.bind (run row21998Orientation.signs 38 0x8691409161909460607240919460768286914091946040919460409161909460a8976072768286914091978171906190946060727682869176919781719061909130b0939083708297818130) = box21998_12_gram47_run32 :=
  run_from_eq row21998Orientation.signs 32 6 0x8691409161909460607240919460768286914091946040919460409161909460a8976072768286914091978171906190946060727682869176919781719061909130b0939083708297818130 box21998_12_gram47_run0_eq (box21998_12_gram47_run32_eq)

private def box21998_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram47_run32 0 0 2 8 (84757374914995) false).map Grid.toRows)
private def box21998_12_gram47_left : Option (Grid 12) := box21998_12_gram47_leftRows.map Grid.ofRows
private theorem box21998_12_gram47_left_eq : splitChild? row21998Orientation.signs box21998_12_gram47_run32 0 0 2 8 (84757374914995) false = box21998_12_gram47_left := by decide +kernel

private def box21998_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram47_run32 0 0 2 8 (84757374914995) true).map Grid.toRows)
private def box21998_12_gram47_right : Option (Grid 12) := box21998_12_gram47_rightRows.map Grid.ofRows
private theorem box21998_12_gram47_right_eq : splitChild? row21998Orientation.signs box21998_12_gram47_run32 0 0 2 8 (84757374914995) true = box21998_12_gram47_right := by decide +kernel

private def box21998_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram47_left.bind (run row21998Orientation.signs 32 0x97b5b7a47532749197819571b49071909460321074bab4a7b4972187b7a47194b042b732749140919781428194718471b4907190946074bab4a74287b7a47194b2536072b73284917491409197815371b490946074bab4a7b7a47194b25376827491409197815371b4a08690b4907190946074baa087b0926072a842b7328491409197814231b49043909460a2874296b253b09276828691439140915371719061909460a897b253607275324091978153717190946021309283768273827082409132809460))).map Grid.toRows)
private def box21998_12_gram48_run0 : Option (Grid 12) := box21998_12_gram48_run0Rows.map Grid.ofRows
private theorem box21998_12_gram48_run0_eq : (box21998_12_gram47_left.bind (run row21998Orientation.signs 32 0x97b5b7a47532749197819571b49071909460321074bab4a7b4972187b7a47194b042b732749140919781428194718471b4907190946074bab4a74287b7a47194b2536072b73284917491409197815371b490946074bab4a7b7a47194b25376827491409197815371b4a08690b4907190946074baa087b0926072a842b7328491409197814231b49043909460a2874296b253b09276828691439140915371719061909460a897b253607275324091978153717190946021309283768273827082409132809460)) = box21998_12_gram48_run0 := by decide +kernel

private def box21998_12_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram48_run0.bind (run row21998Orientation.signs 32 0x97b5b7a47532749197819571b49071909460321074bab4a7b4972187b7a47194b042b732749140919781428194718471b4907190946074bab4a74287b7a47194b2536072b73284917491409197815371b490946074bab4a7b7a47194b25376827491409197815371b4a08690b4907190946074baa087b0926072a842b7328491409197814231))).map Grid.toRows)
private def box21998_12_gram48_run32 : Option (Grid 12) := box21998_12_gram48_run32Rows.map Grid.ofRows
private theorem box21998_12_gram48_run32_eq : (box21998_12_gram48_run0.bind (run row21998Orientation.signs 32 0x97b5b7a47532749197819571b49071909460321074bab4a7b4972187b7a47194b042b732749140919781428194718471b4907190946074bab4a74287b7a47194b2536072b73284917491409197815371b490946074bab4a7b7a47194b25376827491409197815371b4a08690b4907190946074baa087b0926072a842b7328491409197814231)) = box21998_12_gram48_run32 := by decide +kernel

private def box21998_12_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram48_run32.bind (run row21998Orientation.signs 32 0x97b5b7a47532749197819571b49071909460321074bab4a7b4972187b7a47194b042b732749140919781428194718471b4907190946074bab4a74287b7a47194b2536072b732))).map Grid.toRows)
private def box21998_12_gram48_run64 : Option (Grid 12) := box21998_12_gram48_run64Rows.map Grid.ofRows
private theorem box21998_12_gram48_run64_eq : (box21998_12_gram48_run32.bind (run row21998Orientation.signs 32 0x97b5b7a47532749197819571b49071909460321074bab4a7b4972187b7a47194b042b732749140919781428194718471b4907190946074bab4a74287b7a47194b2536072b732)) = box21998_12_gram48_run64 := by decide +kernel

private def box21998_12_gram48_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram48_run64.bind (run row21998Orientation.signs 3 0x97b5b7a47532))).map Grid.toRows)
private def box21998_12_gram48_run96 : Option (Grid 12) := box21998_12_gram48_run96Rows.map Grid.ofRows
private theorem box21998_12_gram48_run96_eq : (box21998_12_gram48_run64.bind (run row21998Orientation.signs 3 0x97b5b7a47532)) = box21998_12_gram48_run96 := by decide +kernel

private theorem box21998_12_gram48_run : box21998_12_gram47_left.bind (run row21998Orientation.signs 99 0x97b5b7a47532749197819571b49071909460321074bab4a7b4972187b7a47194b042b732749140919781428194718471b4907190946074bab4a74287b7a47194b2536072b73284917491409197815371b490946074bab4a7b7a47194b25376827491409197815371b4a08690b4907190946074baa087b0926072a842b7328491409197814231b49043909460a2874296b253b09276828691439140915371719061909460a897b253607275324091978153717190946021309283768273827082409132809460) = box21998_12_gram48_run96 :=
  run_from_eq row21998Orientation.signs 32 67 0x97b5b7a47532749197819571b49071909460321074bab4a7b4972187b7a47194b042b732749140919781428194718471b4907190946074bab4a74287b7a47194b2536072b73284917491409197815371b490946074bab4a7b7a47194b25376827491409197815371b4a08690b4907190946074baa087b0926072a842b7328491409197814231b49043909460a2874296b253b09276828691439140915371719061909460a897b253607275324091978153717190946021309283768273827082409132809460 box21998_12_gram48_run0_eq (run_from_eq row21998Orientation.signs 32 35 0x97b5b7a47532749197819571b49071909460321074bab4a7b4972187b7a47194b042b732749140919781428194718471b4907190946074bab4a74287b7a47194b2536072b73284917491409197815371b490946074bab4a7b7a47194b25376827491409197815371b4a08690b4907190946074baa087b0926072a842b7328491409197814231 box21998_12_gram48_run32_eq (run_from_eq row21998Orientation.signs 32 3 0x97b5b7a47532749197819571b49071909460321074bab4a7b4972187b7a47194b042b732749140919781428194718471b4907190946074bab4a74287b7a47194b2536072b732 box21998_12_gram48_run64_eq (box21998_12_gram48_run96_eq)))

def box21998_12_gram48 : Tree 12 := .close 99 0x97b5b7a47532749197819571b49071909460321074bab4a7b4972187b7a47194b042b732749140919781428194718471b4907190946074bab4a74287b7a47194b2536072b73284917491409197815371b490946074bab4a7b7a47194b25376827491409197815371b4a08690b4907190946074baa087b0926072a842b7328491409197814231b49043909460a2874296b253b09276828691439140915371719061909460a897b253607275324091978153717190946021309283768273827082409132809460
private theorem box21998_12_gram48_checked : box21998_12_gram48.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram47_left = true :=
  Tree.checkToFrom_close_eq box21998_12_gram48_run (by decide +kernel)

private def box21998_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram47_right.bind (run row21998Orientation.signs 32 0x42b9b4a74287b7a4b73284919471b4a0b4907490946074baa097a087b2536072a842b7328491409197815371b051b49071909460b198a2874296b2537682a842b83284914291409197815371b051869071909460b198b2536072b832409197815371719094602130a28742969283b253768273827082409132809460))).map Grid.toRows)
private def box21998_12_gram49_run0 : Option (Grid 12) := box21998_12_gram49_run0Rows.map Grid.ofRows
private theorem box21998_12_gram49_run0_eq : (box21998_12_gram47_right.bind (run row21998Orientation.signs 32 0x42b9b4a74287b7a4b73284919471b4a0b4907490946074baa097a087b2536072a842b7328491409197815371b051b49071909460b198a2874296b2537682a842b83284914291409197815371b051869071909460b198b2536072b832409197815371719094602130a28742969283b253768273827082409132809460)) = box21998_12_gram49_run0 := by decide +kernel

private def box21998_12_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram49_run0.bind (run row21998Orientation.signs 30 0x42b9b4a74287b7a4b73284919471b4a0b4907490946074baa097a087b2536072a842b7328491409197815371b051b49071909460b198a2874296b253))).map Grid.toRows)
private def box21998_12_gram49_run32 : Option (Grid 12) := box21998_12_gram49_run32Rows.map Grid.ofRows
private theorem box21998_12_gram49_run32_eq : (box21998_12_gram49_run0.bind (run row21998Orientation.signs 30 0x42b9b4a74287b7a4b73284919471b4a0b4907490946074baa097a087b2536072a842b7328491409197815371b051b49071909460b198a2874296b253)) = box21998_12_gram49_run32 := by decide +kernel

private theorem box21998_12_gram49_run : box21998_12_gram47_right.bind (run row21998Orientation.signs 62 0x42b9b4a74287b7a4b73284919471b4a0b4907490946074baa097a087b2536072a842b7328491409197815371b051b49071909460b198a2874296b2537682a842b83284914291409197815371b051869071909460b198b2536072b832409197815371719094602130a28742969283b253768273827082409132809460) = box21998_12_gram49_run32 :=
  run_from_eq row21998Orientation.signs 32 30 0x42b9b4a74287b7a4b73284919471b4a0b4907490946074baa097a087b2536072a842b7328491409197815371b051b49071909460b198a2874296b2537682a842b83284914291409197815371b051869071909460b198b2536072b832409197815371719094602130a28742969283b253768273827082409132809460 box21998_12_gram49_run0_eq (box21998_12_gram49_run32_eq)

def box21998_12_gram49 : Tree 12 := .close 62 0x42b9b4a74287b7a4b73284919471b4a0b4907490946074baa097a087b2536072a842b7328491409197815371b051b49071909460b198a2874296b2537682a842b83284914291409197815371b051869071909460b198b2536072b832409197815371719094602130a28742969283b253768273827082409132809460
private theorem box21998_12_gram49_checked : box21998_12_gram49.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram47_right = true :=
  Tree.checkToFrom_close_eq box21998_12_gram49_run (by decide +kernel)

def box21998_12_gram47 : Tree 12 := .split 38 0x8691409161909460607240919460768286914091946040919460409161909460a8976072768286914091978171906190946060727682869176919781719061909130b0939083708297818130 2 8 (84757374914995) box21998_12_gram48 box21998_12_gram49
private theorem box21998_12_gram47_checked : box21998_12_gram47.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram46_left = true :=
  Tree.checkToFrom_split_eq box21998_12_gram47_run box21998_12_gram47_left_eq box21998_12_gram47_right_eq box21998_12_gram48_checked box21998_12_gram49_checked

private def box21998_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram46_right.bind (run row21998Orientation.signs 30 0x60727032869140916190946032107382607270322130321076827382213032108691769197817190619091302130321021839083b253328082308130))).map Grid.toRows)
private def box21998_12_gram50_run0 : Option (Grid 12) := box21998_12_gram50_run0Rows.map Grid.ofRows
private theorem box21998_12_gram50_run0_eq : (box21998_12_gram46_right.bind (run row21998Orientation.signs 30 0x60727032869140916190946032107382607270322130321076827382213032108691769197817190619091302130321021839083b253328082308130)) = box21998_12_gram50_run0 := by decide +kernel

private theorem box21998_12_gram50_run : box21998_12_gram46_right.bind (run row21998Orientation.signs 30 0x60727032869140916190946032107382607270322130321076827382213032108691769197817190619091302130321021839083b253328082308130) = box21998_12_gram50_run0 :=
  box21998_12_gram50_run0_eq

private def box21998_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram50_run0 0 0 2 8 (89022403536334) false).map Grid.toRows)
private def box21998_12_gram50_left : Option (Grid 12) := box21998_12_gram50_leftRows.map Grid.ofRows
private theorem box21998_12_gram50_left_eq : splitChild? row21998Orientation.signs box21998_12_gram50_run0 0 0 2 8 (89022403536334) false = box21998_12_gram50_left := by decide +kernel

private def box21998_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram50_run0 0 0 2 8 (89022403536334) true).map Grid.toRows)
private def box21998_12_gram50_right : Option (Grid 12) := box21998_12_gram50_rightRows.map Grid.ofRows
private theorem box21998_12_gram50_right_eq : splitChild? row21998Orientation.signs box21998_12_gram50_run0 0 0 2 8 (89022403536334) true = box21998_12_gram50_right := by decide +kernel

private def box21998_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram50_left.bind (run row21998Orientation.signs 28 0x74bab73274919781b4907190946091309083b253b0927382718260728032409194609130813021303210b093928321839083768270828032))).map Grid.toRows)
private def box21998_12_gram51_run0 : Option (Grid 12) := box21998_12_gram51_run0Rows.map Grid.ofRows
private theorem box21998_12_gram51_run0_eq : (box21998_12_gram50_left.bind (run row21998Orientation.signs 28 0x74bab73274919781b4907190946091309083b253b0927382718260728032409194609130813021303210b093928321839083768270828032)) = box21998_12_gram51_run0 := by decide +kernel

private theorem box21998_12_gram51_run : box21998_12_gram50_left.bind (run row21998Orientation.signs 28 0x74bab73274919781b4907190946091309083b253b0927382718260728032409194609130813021303210b093928321839083768270828032) = box21998_12_gram51_run0 :=
  box21998_12_gram51_run0_eq

def box21998_12_gram51 : Tree 12 := .close 28 0x74bab73274919781b4907190946091309083b253b0927382718260728032409194609130813021303210b093928321839083768270828032
private theorem box21998_12_gram51_checked : box21998_12_gram51.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram50_left = true :=
  Tree.checkToFrom_close_eq box21998_12_gram51_run (by decide +kernel)

private def box21998_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram50_right.bind (run row21998Orientation.signs 32 0x8074708284724072849174914091978142818471946074ba428771946072b73280328491749140919781b4909460321074bab09276827382b732869142914091b49061909460213032102183b253b09260724091537171909460813092837682738271827082803240919460))).map Grid.toRows)
private def box21998_12_gram52_run0 : Option (Grid 12) := box21998_12_gram52_run0Rows.map Grid.ofRows
private theorem box21998_12_gram52_run0_eq : (box21998_12_gram50_right.bind (run row21998Orientation.signs 32 0x8074708284724072849174914091978142818471946074ba428771946072b73280328491749140919781b4909460321074bab09276827382b732869142914091b49061909460213032102183b253b09260724091537171909460813092837682738271827082803240919460)) = box21998_12_gram52_run0 := by decide +kernel

private def box21998_12_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram52_run0.bind (run row21998Orientation.signs 22 0x8074708284724072849174914091978142818471946074ba428771946072b73280328491749140919781b490))).map Grid.toRows)
private def box21998_12_gram52_run32 : Option (Grid 12) := box21998_12_gram52_run32Rows.map Grid.ofRows
private theorem box21998_12_gram52_run32_eq : (box21998_12_gram52_run0.bind (run row21998Orientation.signs 22 0x8074708284724072849174914091978142818471946074ba428771946072b73280328491749140919781b490)) = box21998_12_gram52_run32 := by decide +kernel

private theorem box21998_12_gram52_run : box21998_12_gram50_right.bind (run row21998Orientation.signs 54 0x8074708284724072849174914091978142818471946074ba428771946072b73280328491749140919781b4909460321074bab09276827382b732869142914091b49061909460213032102183b253b09260724091537171909460813092837682738271827082803240919460) = box21998_12_gram52_run32 :=
  run_from_eq row21998Orientation.signs 32 22 0x8074708284724072849174914091978142818471946074ba428771946072b73280328491749140919781b4909460321074bab09276827382b732869142914091b49061909460213032102183b253b09260724091537171909460813092837682738271827082803240919460 box21998_12_gram52_run0_eq (box21998_12_gram52_run32_eq)

def box21998_12_gram52 : Tree 12 := .close 54 0x8074708284724072849174914091978142818471946074ba428771946072b73280328491749140919781b4909460321074bab09276827382b732869142914091b49061909460213032102183b253b09260724091537171909460813092837682738271827082803240919460
private theorem box21998_12_gram52_checked : box21998_12_gram52.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram50_right = true :=
  Tree.checkToFrom_close_eq box21998_12_gram52_run (by decide +kernel)

def box21998_12_gram50 : Tree 12 := .split 30 0x60727032869140916190946032107382607270322130321076827382213032108691769197817190619091302130321021839083b253328082308130 2 8 (89022403536334) box21998_12_gram51 box21998_12_gram52
private theorem box21998_12_gram50_checked : box21998_12_gram50.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram46_right = true :=
  Tree.checkToFrom_split_eq box21998_12_gram50_run box21998_12_gram50_left_eq box21998_12_gram50_right_eq box21998_12_gram51_checked box21998_12_gram52_checked

def box21998_12_gram46 : Tree 12 := .split 5 0x71827190978373827082 0 8 (197469429152210) box21998_12_gram47 box21998_12_gram50
private theorem box21998_12_gram46_checked : box21998_12_gram46.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram45_left = true :=
  Tree.checkToFrom_split_eq box21998_12_gram46_run box21998_12_gram46_left_eq box21998_12_gram46_right_eq box21998_12_gram47_checked box21998_12_gram50_checked

private def box21998_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram45_right.bind (run row21998Orientation.signs 1 0x7182))).map Grid.toRows)
private def box21998_12_gram53_run0 : Option (Grid 12) := box21998_12_gram53_run0Rows.map Grid.ofRows
private theorem box21998_12_gram53_run0_eq : (box21998_12_gram45_right.bind (run row21998Orientation.signs 1 0x7182)) = box21998_12_gram53_run0 := by decide +kernel

private theorem box21998_12_gram53_run : box21998_12_gram45_right.bind (run row21998Orientation.signs 1 0x7182) = box21998_12_gram53_run0 :=
  box21998_12_gram53_run0_eq

private def box21998_12_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram53_run0 0 0 0 8 (197469429152210) false).map Grid.toRows)
private def box21998_12_gram53_left : Option (Grid 12) := box21998_12_gram53_leftRows.map Grid.ofRows
private theorem box21998_12_gram53_left_eq : splitChild? row21998Orientation.signs box21998_12_gram53_run0 0 0 0 8 (197469429152210) false = box21998_12_gram53_left := by decide +kernel

private def box21998_12_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram53_run0 0 0 0 8 (197469429152210) true).map Grid.toRows)
private def box21998_12_gram53_right : Option (Grid 12) := box21998_12_gram53_rightRows.map Grid.ofRows
private theorem box21998_12_gram53_right_eq : splitChild? row21998Orientation.signs box21998_12_gram53_run0 0 0 0 8 (197469429152210) true = box21998_12_gram53_right := by decide +kernel

private def box21998_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram53_left.bind (run row21998Orientation.signs 18 0x7691978171909781719086919781619091307185b0939083718270828532328021808130))).map Grid.toRows)
private def box21998_12_gram54_run0 : Option (Grid 12) := box21998_12_gram54_run0Rows.map Grid.ofRows
private theorem box21998_12_gram54_run0_eq : (box21998_12_gram53_left.bind (run row21998Orientation.signs 18 0x7691978171909781719086919781619091307185b0939083718270828532328021808130)) = box21998_12_gram54_run0 := by decide +kernel

private theorem box21998_12_gram54_run : box21998_12_gram53_left.bind (run row21998Orientation.signs 18 0x7691978171909781719086919781619091307185b0939083718270828532328021808130) = box21998_12_gram54_run0 :=
  box21998_12_gram54_run0_eq

private def box21998_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram54_run0 0 0 2 8 (105279294367967) false).map Grid.toRows)
private def box21998_12_gram54_left : Option (Grid 12) := box21998_12_gram54_leftRows.map Grid.ofRows
private theorem box21998_12_gram54_left_eq : splitChild? row21998Orientation.signs box21998_12_gram54_run0 0 0 2 8 (105279294367967) false = box21998_12_gram54_left := by decide +kernel

private def box21998_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram54_run0 0 0 2 8 (105279294367967) true).map Grid.toRows)
private def box21998_12_gram54_right : Option (Grid 12) := box21998_12_gram54_rightRows.map Grid.ofRows
private theorem box21998_12_gram54_right_eq : splitChild? row21998Orientation.signs box21998_12_gram54_run0 0 0 2 8 (105279294367967) true = box21998_12_gram54_right := by decide +kernel

private def box21998_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram54_left.bind (run row21998Orientation.signs 32 0x918681746174716476828672847284918690749061909460764074ba42966072b73240919781b490749071909460b2537682409197815371b051869071909460b1986072b8329283b2537682738270823280))).map Grid.toRows)
private def box21998_12_gram55_run0 : Option (Grid 12) := box21998_12_gram55_run0Rows.map Grid.ofRows
private theorem box21998_12_gram55_run0_eq : (box21998_12_gram54_left.bind (run row21998Orientation.signs 32 0x918681746174716476828672847284918690749061909460764074ba42966072b73240919781b490749071909460b2537682409197815371b051869071909460b1986072b8329283b2537682738270823280)) = box21998_12_gram55_run0 := by decide +kernel

private def box21998_12_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram55_run0.bind (run row21998Orientation.signs 9 0x918681746174716476828672847284918690))).map Grid.toRows)
private def box21998_12_gram55_run32 : Option (Grid 12) := box21998_12_gram55_run32Rows.map Grid.ofRows
private theorem box21998_12_gram55_run32_eq : (box21998_12_gram55_run0.bind (run row21998Orientation.signs 9 0x918681746174716476828672847284918690)) = box21998_12_gram55_run32 := by decide +kernel

private theorem box21998_12_gram55_run : box21998_12_gram54_left.bind (run row21998Orientation.signs 41 0x918681746174716476828672847284918690749061909460764074ba42966072b73240919781b490749071909460b2537682409197815371b051869071909460b1986072b8329283b2537682738270823280) = box21998_12_gram55_run32 :=
  run_from_eq row21998Orientation.signs 32 9 0x918681746174716476828672847284918690749061909460764074ba42966072b73240919781b490749071909460b2537682409197815371b051869071909460b1986072b8329283b2537682738270823280 box21998_12_gram55_run0_eq (box21998_12_gram55_run32_eq)

def box21998_12_gram55 : Tree 12 := .close 41 0x918681746174716476828672847284918690749061909460764074ba42966072b73240919781b490749071909460b2537682409197815371b051869071909460b1986072b8329283b2537682738270823280
private theorem box21998_12_gram55_checked : box21998_12_gram55.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram54_left = true :=
  Tree.checkToFrom_close_eq box21998_12_gram55_run (by decide +kernel)

private def box21998_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram54_right.bind (run row21998Orientation.signs 23 0x76828691409161909460607240919460768286914091619094606072b051b1987682b832769197817190b2537082))).map Grid.toRows)
private def box21998_12_gram56_run0 : Option (Grid 12) := box21998_12_gram56_run0Rows.map Grid.ofRows
private theorem box21998_12_gram56_run0_eq : (box21998_12_gram54_right.bind (run row21998Orientation.signs 23 0x76828691409161909460607240919460768286914091619094606072b051b1987682b832769197817190b2537082)) = box21998_12_gram56_run0 := by decide +kernel

private theorem box21998_12_gram56_run : box21998_12_gram54_right.bind (run row21998Orientation.signs 23 0x76828691409161909460607240919460768286914091619094606072b051b1987682b832769197817190b2537082) = box21998_12_gram56_run0 :=
  box21998_12_gram56_run0_eq

private def box21998_12_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram56_run0 0 0 0 8 (191908868763995) false).map Grid.toRows)
private def box21998_12_gram56_left : Option (Grid 12) := box21998_12_gram56_leftRows.map Grid.ofRows
private theorem box21998_12_gram56_left_eq : splitChild? row21998Orientation.signs box21998_12_gram56_run0 0 0 0 8 (191908868763995) false = box21998_12_gram56_left := by decide +kernel

private def box21998_12_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram56_run0 0 0 0 8 (191908868763995) true).map Grid.toRows)
private def box21998_12_gram56_right : Option (Grid 12) := box21998_12_gram56_rightRows.map Grid.ofRows
private theorem box21998_12_gram56_right_eq : splitChild? row21998Orientation.signs box21998_12_gram56_run0 0 0 0 8 (191908868763995) true = box21998_12_gram56_right := by decide +kernel

private def box21998_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram56_left.bind (run row21998Orientation.signs 27 0x764074ba76826072b73240918690b490749094607385b09391839083b253768273827082607240915321869032802180946081308520))).map Grid.toRows)
private def box21998_12_gram57_run0 : Option (Grid 12) := box21998_12_gram57_run0Rows.map Grid.ofRows
private theorem box21998_12_gram57_run0_eq : (box21998_12_gram56_left.bind (run row21998Orientation.signs 27 0x764074ba76826072b73240918690b490749094607385b09391839083b253768273827082607240915321869032802180946081308520)) = box21998_12_gram57_run0 := by decide +kernel

private theorem box21998_12_gram57_run : box21998_12_gram56_left.bind (run row21998Orientation.signs 27 0x764074ba76826072b73240918690b490749094607385b09391839083b253768273827082607240915321869032802180946081308520) = box21998_12_gram57_run0 :=
  box21998_12_gram57_run0_eq

def box21998_12_gram57 : Tree 12 := .close 27 0x764074ba76826072b73240918690b490749094607385b09391839083b253768273827082607240915321869032802180946081308520
private theorem box21998_12_gram57_checked : box21998_12_gram57.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram56_left = true :=
  Tree.checkToFrom_close_eq box21998_12_gram57_run (by decide +kernel)

private def box21998_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram56_right.bind (run row21998Orientation.signs 21 0x74bab732b49074909460b2536072409197815371b05194609130b1989183908373827082607232808130))).map Grid.toRows)
private def box21998_12_gram58_run0 : Option (Grid 12) := box21998_12_gram58_run0Rows.map Grid.ofRows
private theorem box21998_12_gram58_run0_eq : (box21998_12_gram56_right.bind (run row21998Orientation.signs 21 0x74bab732b49074909460b2536072409197815371b05194609130b1989183908373827082607232808130)) = box21998_12_gram58_run0 := by decide +kernel

private theorem box21998_12_gram58_run : box21998_12_gram56_right.bind (run row21998Orientation.signs 21 0x74bab732b49074909460b2536072409197815371b05194609130b1989183908373827082607232808130) = box21998_12_gram58_run0 :=
  box21998_12_gram58_run0_eq

def box21998_12_gram58 : Tree 12 := .close 21 0x74bab732b49074909460b2536072409197815371b05194609130b1989183908373827082607232808130
private theorem box21998_12_gram58_checked : box21998_12_gram58.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram56_right = true :=
  Tree.checkToFrom_close_eq box21998_12_gram58_run (by decide +kernel)

def box21998_12_gram56 : Tree 12 := .split 23 0x76828691409161909460607240919460768286914091619094606072b051b1987682b832769197817190b2537082 0 8 (191908868763995) box21998_12_gram57 box21998_12_gram58
private theorem box21998_12_gram56_checked : box21998_12_gram56.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram54_right = true :=
  Tree.checkToFrom_split_eq box21998_12_gram56_run box21998_12_gram56_left_eq box21998_12_gram56_right_eq box21998_12_gram57_checked box21998_12_gram58_checked

def box21998_12_gram54 : Tree 12 := .split 18 0x7691978171909781719086919781619091307185b0939083718270828532328021808130 2 8 (105279294367967) box21998_12_gram55 box21998_12_gram56
private theorem box21998_12_gram54_checked : box21998_12_gram54.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram53_left = true :=
  Tree.checkToFrom_split_eq box21998_12_gram54_run box21998_12_gram54_left_eq box21998_12_gram54_right_eq box21998_12_gram55_checked box21998_12_gram56_checked

private def box21998_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram53_right.bind (run row21998Orientation.signs 10 0x7691978171909781719061909130908370828130))).map Grid.toRows)
private def box21998_12_gram59_run0 : Option (Grid 12) := box21998_12_gram59_run0Rows.map Grid.ofRows
private theorem box21998_12_gram59_run0_eq : (box21998_12_gram53_right.bind (run row21998Orientation.signs 10 0x7691978171909781719061909130908370828130)) = box21998_12_gram59_run0 := by decide +kernel

private theorem box21998_12_gram59_run : box21998_12_gram53_right.bind (run row21998Orientation.signs 10 0x7691978171909781719061909130908370828130) = box21998_12_gram59_run0 :=
  box21998_12_gram59_run0_eq

private def box21998_12_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram59_run0 0 0 2 8 (105279294367967) false).map Grid.toRows)
private def box21998_12_gram59_left : Option (Grid 12) := box21998_12_gram59_leftRows.map Grid.ofRows
private theorem box21998_12_gram59_left_eq : splitChild? row21998Orientation.signs box21998_12_gram59_run0 0 0 2 8 (105279294367967) false = box21998_12_gram59_left := by decide +kernel

private def box21998_12_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram59_run0 0 0 2 8 (105279294367967) true).map Grid.toRows)
private def box21998_12_gram59_right : Option (Grid 12) := box21998_12_gram59_rightRows.map Grid.ofRows
private theorem box21998_12_gram59_right_eq : splitChild? row21998Orientation.signs box21998_12_gram59_run0 0 0 2 8 (105279294367967) true = box21998_12_gram59_right := by decide +kernel

private def box21998_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram59_left.bind (run row21998Orientation.signs 28 0x409194604091619094606072768286914091619094606072a8977682869140919781b051719061909460b1986072b832b253768270823280))).map Grid.toRows)
private def box21998_12_gram60_run0 : Option (Grid 12) := box21998_12_gram60_run0Rows.map Grid.ofRows
private theorem box21998_12_gram60_run0_eq : (box21998_12_gram59_left.bind (run row21998Orientation.signs 28 0x409194604091619094606072768286914091619094606072a8977682869140919781b051719061909460b1986072b832b253768270823280)) = box21998_12_gram60_run0 := by decide +kernel

private theorem box21998_12_gram60_run : box21998_12_gram59_left.bind (run row21998Orientation.signs 28 0x409194604091619094606072768286914091619094606072a8977682869140919781b051719061909460b1986072b832b253768270823280) = box21998_12_gram60_run0 :=
  box21998_12_gram60_run0_eq

private def box21998_12_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram60_run0 0 0 0 8 (203029989540425) false).map Grid.toRows)
private def box21998_12_gram60_left : Option (Grid 12) := box21998_12_gram60_leftRows.map Grid.ofRows
private theorem box21998_12_gram60_left_eq : splitChild? row21998Orientation.signs box21998_12_gram60_run0 0 0 0 8 (203029989540425) false = box21998_12_gram60_left := by decide +kernel

private def box21998_12_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram60_run0 0 0 0 8 (203029989540425) true).map Grid.toRows)
private def box21998_12_gram60_right : Option (Grid 12) := box21998_12_gram60_rightRows.map Grid.ofRows
private theorem box21998_12_gram60_right_eq : splitChild? row21998Orientation.signs box21998_12_gram60_run0 0 0 0 8 (203029989540425) true = box21998_12_gram60_right := by decide +kernel

private def box21998_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram60_left.bind (run row21998Orientation.signs 32 0x40b9b098b8a7b4a7b7a4a87484918471b4a0b4907490946074baa097a087b0926072a842b732849140919781b49071909460a2874296b093928391839083b25376827382708286914091328094608130))).map Grid.toRows)
private def box21998_12_gram61_run0 : Option (Grid 12) := box21998_12_gram61_run0Rows.map Grid.ofRows
private theorem box21998_12_gram61_run0_eq : (box21998_12_gram60_left.bind (run row21998Orientation.signs 32 0x40b9b098b8a7b4a7b7a4a87484918471b4a0b4907490946074baa097a087b0926072a842b732849140919781b49071909460a2874296b093928391839083b25376827382708286914091328094608130)) = box21998_12_gram61_run0 := by decide +kernel

private def box21998_12_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram61_run0.bind (run row21998Orientation.signs 8 0x40b9b098b8a7b4a7b7a4a87484918471))).map Grid.toRows)
private def box21998_12_gram61_run32 : Option (Grid 12) := box21998_12_gram61_run32Rows.map Grid.ofRows
private theorem box21998_12_gram61_run32_eq : (box21998_12_gram61_run0.bind (run row21998Orientation.signs 8 0x40b9b098b8a7b4a7b7a4a87484918471)) = box21998_12_gram61_run32 := by decide +kernel

private theorem box21998_12_gram61_run : box21998_12_gram60_left.bind (run row21998Orientation.signs 40 0x40b9b098b8a7b4a7b7a4a87484918471b4a0b4907490946074baa097a087b0926072a842b732849140919781b49071909460a2874296b093928391839083b25376827382708286914091328094608130) = box21998_12_gram61_run32 :=
  run_from_eq row21998Orientation.signs 32 8 0x40b9b098b8a7b4a7b7a4a87484918471b4a0b4907490946074baa097a087b0926072a842b732849140919781b49071909460a2874296b093928391839083b25376827382708286914091328094608130 box21998_12_gram61_run0_eq (box21998_12_gram61_run32_eq)

def box21998_12_gram61 : Tree 12 := .close 40 0x40b9b098b8a7b4a7b7a4a87484918471b4a0b4907490946074baa097a087b0926072a842b732849140919781b49071909460a2874296b093928391839083b25376827382708286914091328094608130
private theorem box21998_12_gram61_checked : box21998_12_gram61.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram60_left = true :=
  Tree.checkToFrom_close_eq box21998_12_gram61_run (by decide +kernel)

private def box21998_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram60_right.bind (run row21998Orientation.signs 32 0x764074ba76826072b73286914091b490749061909460b253b09276826072869140915371719061909460928391839083b25376827382708286914091328094608130))).map Grid.toRows)
private def box21998_12_gram62_run0 : Option (Grid 12) := box21998_12_gram62_run0Rows.map Grid.ofRows
private theorem box21998_12_gram62_run0_eq : (box21998_12_gram60_right.bind (run row21998Orientation.signs 32 0x764074ba76826072b73286914091b490749061909460b253b09276826072869140915371719061909460928391839083b25376827382708286914091328094608130)) = box21998_12_gram62_run0 := by decide +kernel

private def box21998_12_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram62_run0.bind (run row21998Orientation.signs 1 0x7640))).map Grid.toRows)
private def box21998_12_gram62_run32 : Option (Grid 12) := box21998_12_gram62_run32Rows.map Grid.ofRows
private theorem box21998_12_gram62_run32_eq : (box21998_12_gram62_run0.bind (run row21998Orientation.signs 1 0x7640)) = box21998_12_gram62_run32 := by decide +kernel

private theorem box21998_12_gram62_run : box21998_12_gram60_right.bind (run row21998Orientation.signs 33 0x764074ba76826072b73286914091b490749061909460b253b09276826072869140915371719061909460928391839083b25376827382708286914091328094608130) = box21998_12_gram62_run32 :=
  run_from_eq row21998Orientation.signs 32 1 0x764074ba76826072b73286914091b490749061909460b253b09276826072869140915371719061909460928391839083b25376827382708286914091328094608130 box21998_12_gram62_run0_eq (box21998_12_gram62_run32_eq)

def box21998_12_gram62 : Tree 12 := .close 33 0x764074ba76826072b73286914091b490749061909460b253b09276826072869140915371719061909460928391839083b25376827382708286914091328094608130
private theorem box21998_12_gram62_checked : box21998_12_gram62.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram60_right = true :=
  Tree.checkToFrom_close_eq box21998_12_gram62_run (by decide +kernel)

def box21998_12_gram60 : Tree 12 := .split 28 0x409194604091619094606072768286914091619094606072a8977682869140919781b051719061909460b1986072b832b253768270823280 0 8 (203029989540425) box21998_12_gram61 box21998_12_gram62
private theorem box21998_12_gram60_checked : box21998_12_gram60.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram59_left = true :=
  Tree.checkToFrom_split_eq box21998_12_gram60_run box21998_12_gram60_left_eq box21998_12_gram60_right_eq box21998_12_gram61_checked box21998_12_gram62_checked

private def box21998_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram59_right.bind (run row21998Orientation.signs 25 0x60724091946076828691409161909460607240919460768286914091619094606072b051b1987682b8328691b25370823280))).map Grid.toRows)
private def box21998_12_gram63_run0 : Option (Grid 12) := box21998_12_gram63_run0Rows.map Grid.ofRows
private theorem box21998_12_gram63_run0_eq : (box21998_12_gram59_right.bind (run row21998Orientation.signs 25 0x60724091946076828691409161909460607240919460768286914091619094606072b051b1987682b8328691b25370823280)) = box21998_12_gram63_run0 := by decide +kernel

private theorem box21998_12_gram63_run : box21998_12_gram59_right.bind (run row21998Orientation.signs 25 0x60724091946076828691409161909460607240919460768286914091619094606072b051b1987682b8328691b25370823280) = box21998_12_gram63_run0 :=
  box21998_12_gram63_run0_eq

private def box21998_12_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram63_run0 0 0 0 8 (203029989540425) false).map Grid.toRows)
private def box21998_12_gram63_left : Option (Grid 12) := box21998_12_gram63_leftRows.map Grid.ofRows
private theorem box21998_12_gram63_left_eq : splitChild? row21998Orientation.signs box21998_12_gram63_run0 0 0 0 8 (203029989540425) false = box21998_12_gram63_left := by decide +kernel

private def box21998_12_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram63_run0 0 0 0 8 (203029989540425) true).map Grid.toRows)
private def box21998_12_gram63_right : Option (Grid 12) := box21998_12_gram63_rightRows.map Grid.ofRows
private theorem box21998_12_gram63_right_eq : splitChild? row21998Orientation.signs box21998_12_gram63_run0 0 0 0 8 (203029989540425) true = box21998_12_gram63_right := by decide +kernel

private def box21998_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram63_left.bind (run row21998Orientation.signs 32 0x80747064768260728691849140919471847174907190619094609740764074ba76826072b7328491409197818690b4907490719094609130b0939083b25376827382708286914091328094608130))).map Grid.toRows)
private def box21998_12_gram64_run0 : Option (Grid 12) := box21998_12_gram64_run0Rows.map Grid.ofRows
private theorem box21998_12_gram64_run0_eq : (box21998_12_gram63_left.bind (run row21998Orientation.signs 32 0x80747064768260728691849140919471847174907190619094609740764074ba76826072b7328491409197818690b4907490719094609130b0939083b25376827382708286914091328094608130)) = box21998_12_gram64_run0 := by decide +kernel

private def box21998_12_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram64_run0.bind (run row21998Orientation.signs 7 0x8074706476826072869184914091))).map Grid.toRows)
private def box21998_12_gram64_run32 : Option (Grid 12) := box21998_12_gram64_run32Rows.map Grid.ofRows
private theorem box21998_12_gram64_run32_eq : (box21998_12_gram64_run0.bind (run row21998Orientation.signs 7 0x8074706476826072869184914091)) = box21998_12_gram64_run32 := by decide +kernel

private theorem box21998_12_gram64_run : box21998_12_gram63_left.bind (run row21998Orientation.signs 39 0x80747064768260728691849140919471847174907190619094609740764074ba76826072b7328491409197818690b4907490719094609130b0939083b25376827382708286914091328094608130) = box21998_12_gram64_run32 :=
  run_from_eq row21998Orientation.signs 32 7 0x80747064768260728691849140919471847174907190619094609740764074ba76826072b7328491409197818690b4907490719094609130b0939083b25376827382708286914091328094608130 box21998_12_gram64_run0_eq (box21998_12_gram64_run32_eq)

def box21998_12_gram64 : Tree 12 := .close 39 0x80747064768260728691849140919471847174907190619094609740764074ba76826072b7328491409197818690b4907490719094609130b0939083b25376827382708286914091328094608130
private theorem box21998_12_gram64_checked : box21998_12_gram64.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram63_left = true :=
  Tree.checkToFrom_close_eq box21998_12_gram64_run (by decide +kernel)

private def box21998_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram63_right.bind (run row21998Orientation.signs 24 0x764074ba6072b7324091b49074909460b2537682607286914091b05161909460b1989183908373827082b83232808130))).map Grid.toRows)
private def box21998_12_gram65_run0 : Option (Grid 12) := box21998_12_gram65_run0Rows.map Grid.ofRows
private theorem box21998_12_gram65_run0_eq : (box21998_12_gram63_right.bind (run row21998Orientation.signs 24 0x764074ba6072b7324091b49074909460b2537682607286914091b05161909460b1989183908373827082b83232808130)) = box21998_12_gram65_run0 := by decide +kernel

private theorem box21998_12_gram65_run : box21998_12_gram63_right.bind (run row21998Orientation.signs 24 0x764074ba6072b7324091b49074909460b2537682607286914091b05161909460b1989183908373827082b83232808130) = box21998_12_gram65_run0 :=
  box21998_12_gram65_run0_eq

def box21998_12_gram65 : Tree 12 := .close 24 0x764074ba6072b7324091b49074909460b2537682607286914091b05161909460b1989183908373827082b83232808130
private theorem box21998_12_gram65_checked : box21998_12_gram65.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram63_right = true :=
  Tree.checkToFrom_close_eq box21998_12_gram65_run (by decide +kernel)

def box21998_12_gram63 : Tree 12 := .split 25 0x60724091946076828691409161909460607240919460768286914091619094606072b051b1987682b8328691b25370823280 0 8 (203029989540425) box21998_12_gram64 box21998_12_gram65
private theorem box21998_12_gram63_checked : box21998_12_gram63.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram59_right = true :=
  Tree.checkToFrom_split_eq box21998_12_gram63_run box21998_12_gram63_left_eq box21998_12_gram63_right_eq box21998_12_gram64_checked box21998_12_gram65_checked

def box21998_12_gram59 : Tree 12 := .split 10 0x7691978171909781719061909130908370828130 2 8 (105279294367967) box21998_12_gram60 box21998_12_gram63
private theorem box21998_12_gram59_checked : box21998_12_gram59.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram53_right = true :=
  Tree.checkToFrom_split_eq box21998_12_gram59_run box21998_12_gram59_left_eq box21998_12_gram59_right_eq box21998_12_gram60_checked box21998_12_gram63_checked

def box21998_12_gram53 : Tree 12 := .split 1 0x7182 0 8 (197469429152210) box21998_12_gram54 box21998_12_gram59
private theorem box21998_12_gram53_checked : box21998_12_gram53.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram45_right = true :=
  Tree.checkToFrom_split_eq box21998_12_gram53_run box21998_12_gram53_left_eq box21998_12_gram53_right_eq box21998_12_gram54_checked box21998_12_gram59_checked

def box21998_12_gram45 : Tree 12 := .split 3 0x918081308410 2 8 (95018334641481) box21998_12_gram46 box21998_12_gram53
theorem box21998_12_gram45_checked : box21998_12_gram45.checkToFrom row21998Orientation.signs (fun _ => false) box21998_12_gram35_right = true :=
  Tree.checkToFrom_split_eq box21998_12_gram45_run box21998_12_gram45_left_eq box21998_12_gram45_right_eq box21998_12_gram46_checked box21998_12_gram53_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
