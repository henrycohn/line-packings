module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box08.Bounds

/-! # Gram checks for row 21998 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21998_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram3_right.bind (run row21998Orientation.signs 2 0x82308410))).map Grid.toRows)
private def box21998_8_gram11_run0 : Option (Grid 12) := box21998_8_gram11_run0Rows.map Grid.ofRows
private theorem box21998_8_gram11_run0_eq : (box21998_8_gram3_right.bind (run row21998Orientation.signs 2 0x82308410)) = box21998_8_gram11_run0 := by decide +kernel

private theorem box21998_8_gram11_run : box21998_8_gram3_right.bind (run row21998Orientation.signs 2 0x82308410) = box21998_8_gram11_run0 :=
  box21998_8_gram11_run0_eq

private def box21998_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram11_run0 0 0 2 8 (70935612350658) false).map Grid.toRows)
private def box21998_8_gram11_left : Option (Grid 12) := box21998_8_gram11_leftRows.map Grid.ofRows
private theorem box21998_8_gram11_left_eq : splitChild? row21998Orientation.signs box21998_8_gram11_run0 0 0 2 8 (70935612350658) false = box21998_8_gram11_left := by decide +kernel

private def box21998_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram11_run0 0 0 2 8 (70935612350658) true).map Grid.toRows)
private def box21998_8_gram11_right : Option (Grid 12) := box21998_8_gram11_rightRows.map Grid.ofRows
private theorem box21998_8_gram11_right_eq : splitChild? row21998Orientation.signs box21998_8_gram11_run0 0 0 2 8 (70935612350658) true = box21998_8_gram11_right := by decide +kernel

private def box21998_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram11_left.bind (run row21998Orientation.signs 8 0x73989783739891809460908373828032))).map Grid.toRows)
private def box21998_8_gram12_run0 : Option (Grid 12) := box21998_8_gram12_run0Rows.map Grid.ofRows
private theorem box21998_8_gram12_run0_eq : (box21998_8_gram11_left.bind (run row21998Orientation.signs 8 0x73989783739891809460908373828032)) = box21998_8_gram12_run0 := by decide +kernel

private theorem box21998_8_gram12_run : box21998_8_gram11_left.bind (run row21998Orientation.signs 8 0x73989783739891809460908373828032) = box21998_8_gram12_run0 :=
  box21998_8_gram12_run0_eq

private def box21998_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram12_run0 0 0 2 8 (50509769018568) false).map Grid.toRows)
private def box21998_8_gram12_left : Option (Grid 12) := box21998_8_gram12_leftRows.map Grid.ofRows
private theorem box21998_8_gram12_left_eq : splitChild? row21998Orientation.signs box21998_8_gram12_run0 0 0 2 8 (50509769018568) false = box21998_8_gram12_left := by decide +kernel

private def box21998_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram12_run0 0 0 2 8 (50509769018568) true).map Grid.toRows)
private def box21998_8_gram12_right : Option (Grid 12) := box21998_8_gram12_rightRows.map Grid.ofRows
private theorem box21998_8_gram12_right_eq : splitChild? row21998Orientation.signs box21998_8_gram12_run0 0 0 2 8 (50509769018568) true = box21998_8_gram12_right := by decide +kernel

private def box21998_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram12_left.bind (run row21998Orientation.signs 32 0xb064b093908360b2b092b682b3828032409192812180946091308130213032b9b4a7b28692b3b79392839083b253b38273826072b832b73280327491409197815371b6907690719094609130813074ba32b9b3987398b097b0939083b253b482b3827382b832b73280328491409197819281719032802180946091308130b39873984296978392839083b2537682b38273827082b8328032))).map Grid.toRows)
private def box21998_8_gram13_run0 : Option (Grid 12) := box21998_8_gram13_run0Rows.map Grid.ofRows
private theorem box21998_8_gram13_run0_eq : (box21998_8_gram12_left.bind (run row21998Orientation.signs 32 0xb064b093908360b2b092b682b3828032409192812180946091308130213032b9b4a7b28692b3b79392839083b253b38273826072b832b73280327491409197815371b6907690719094609130813074ba32b9b3987398b097b0939083b253b482b3827382b832b73280328491409197819281719032802180946091308130b39873984296978392839083b2537682b38273827082b8328032)) = box21998_8_gram13_run0 := by decide +kernel

private def box21998_8_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram13_run0.bind (run row21998Orientation.signs 32 0xb064b093908360b2b092b682b3828032409192812180946091308130213032b9b4a7b28692b3b79392839083b253b38273826072b832b73280327491409197815371b6907690719094609130813074ba32b9b3987398b097))).map Grid.toRows)
private def box21998_8_gram13_run32 : Option (Grid 12) := box21998_8_gram13_run32Rows.map Grid.ofRows
private theorem box21998_8_gram13_run32_eq : (box21998_8_gram13_run0.bind (run row21998Orientation.signs 32 0xb064b093908360b2b092b682b3828032409192812180946091308130213032b9b4a7b28692b3b79392839083b253b38273826072b832b73280327491409197815371b6907690719094609130813074ba32b9b3987398b097)) = box21998_8_gram13_run32 := by decide +kernel

private def box21998_8_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram13_run32.bind (run row21998Orientation.signs 12 0xb064b093908360b2b092b682b38280324091928121809460))).map Grid.toRows)
private def box21998_8_gram13_run64 : Option (Grid 12) := box21998_8_gram13_run64Rows.map Grid.ofRows
private theorem box21998_8_gram13_run64_eq : (box21998_8_gram13_run32.bind (run row21998Orientation.signs 12 0xb064b093908360b2b092b682b38280324091928121809460)) = box21998_8_gram13_run64 := by decide +kernel

private theorem box21998_8_gram13_run : box21998_8_gram12_left.bind (run row21998Orientation.signs 76 0xb064b093908360b2b092b682b3828032409192812180946091308130213032b9b4a7b28692b3b79392839083b253b38273826072b832b73280327491409197815371b6907690719094609130813074ba32b9b3987398b097b0939083b253b482b3827382b832b73280328491409197819281719032802180946091308130b39873984296978392839083b2537682b38273827082b8328032) = box21998_8_gram13_run64 :=
  run_from_eq row21998Orientation.signs 32 44 0xb064b093908360b2b092b682b3828032409192812180946091308130213032b9b4a7b28692b3b79392839083b253b38273826072b832b73280327491409197815371b6907690719094609130813074ba32b9b3987398b097b0939083b253b482b3827382b832b73280328491409197819281719032802180946091308130b39873984296978392839083b2537682b38273827082b8328032 box21998_8_gram13_run0_eq (run_from_eq row21998Orientation.signs 32 12 0xb064b093908360b2b092b682b3828032409192812180946091308130213032b9b4a7b28692b3b79392839083b253b38273826072b832b73280327491409197815371b6907690719094609130813074ba32b9b3987398b097 box21998_8_gram13_run32_eq (box21998_8_gram13_run64_eq))

def box21998_8_gram13 : Tree 12 := .close 76 0xb064b093908360b2b092b682b3828032409192812180946091308130213032b9b4a7b28692b3b79392839083b253b38273826072b832b73280327491409197815371b6907690719094609130813074ba32b9b3987398b097b0939083b253b482b3827382b832b73280328491409197819281719032802180946091308130b39873984296978392839083b2537682b38273827082b8328032
private theorem box21998_8_gram13_checked : box21998_8_gram13.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box21998_8_gram13_run (by decide +kernel)

private def box21998_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram12_right.bind (run row21998Orientation.signs 17 0x71909781719097817190978171909781719097817190913091808130908370828032))).map Grid.toRows)
private def box21998_8_gram14_run0 : Option (Grid 12) := box21998_8_gram14_run0Rows.map Grid.ofRows
private theorem box21998_8_gram14_run0_eq : (box21998_8_gram12_right.bind (run row21998Orientation.signs 17 0x71909781719097817190978171909781719097817190913091808130908370828032)) = box21998_8_gram14_run0 := by decide +kernel

private theorem box21998_8_gram14_run : box21998_8_gram12_right.bind (run row21998Orientation.signs 17 0x71909781719097817190978171909781719097817190913091808130908370828032) = box21998_8_gram14_run0 :=
  box21998_8_gram14_run0_eq

private def box21998_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram14_run0 0 0 0 8 (180790972231521) false).map Grid.toRows)
private def box21998_8_gram14_left : Option (Grid 12) := box21998_8_gram14_leftRows.map Grid.ofRows
private theorem box21998_8_gram14_left_eq : splitChild? row21998Orientation.signs box21998_8_gram14_run0 0 0 0 8 (180790972231521) false = box21998_8_gram14_left := by decide +kernel

private def box21998_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram14_run0 0 0 0 8 (180790972231521) true).map Grid.toRows)
private def box21998_8_gram14_right : Option (Grid 12) := box21998_8_gram14_rightRows.map Grid.ofRows
private theorem box21998_8_gram14_right_eq : splitChild? row21998Orientation.signs box21998_8_gram14_run0 0 0 0 8 (180790972231521) true = box21998_8_gram14_right := by decide +kernel

private def box21998_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram14_left.bind (run row21998Orientation.signs 32 0x974074bab482b7328491709140919781947142b0719094607398b4a784a7a8974287b7a47194a9748491749140919781946074bab4a784a77194b7324091b790b49074907190946074ba73984296b7324091b490946040919781b051719094607398b198a89740919781719094609130b09392839083b2537382b83232808130))).map Grid.toRows)
private def box21998_8_gram15_run0 : Option (Grid 12) := box21998_8_gram15_run0Rows.map Grid.ofRows
private theorem box21998_8_gram15_run0_eq : (box21998_8_gram14_left.bind (run row21998Orientation.signs 32 0x974074bab482b7328491709140919781947142b0719094607398b4a784a7a8974287b7a47194a9748491749140919781946074bab4a784a77194b7324091b790b49074907190946074ba73984296b7324091b490946040919781b051719094607398b198a89740919781719094609130b09392839083b2537382b83232808130)) = box21998_8_gram15_run0 := by decide +kernel

private def box21998_8_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram15_run0.bind (run row21998Orientation.signs 32 0x974074bab482b7328491709140919781947142b0719094607398b4a784a7a8974287b7a47194a9748491749140919781946074bab4a784a77194b7324091b790))).map Grid.toRows)
private def box21998_8_gram15_run32 : Option (Grid 12) := box21998_8_gram15_run32Rows.map Grid.ofRows
private theorem box21998_8_gram15_run32_eq : (box21998_8_gram15_run0.bind (run row21998Orientation.signs 32 0x974074bab482b7328491709140919781947142b0719094607398b4a784a7a8974287b7a47194a9748491749140919781946074bab4a784a77194b7324091b790)) = box21998_8_gram15_run32 := by decide +kernel

private theorem box21998_8_gram15_run : box21998_8_gram14_left.bind (run row21998Orientation.signs 64 0x974074bab482b7328491709140919781947142b0719094607398b4a784a7a8974287b7a47194a9748491749140919781946074bab4a784a77194b7324091b790b49074907190946074ba73984296b7324091b490946040919781b051719094607398b198a89740919781719094609130b09392839083b2537382b83232808130) = box21998_8_gram15_run32 :=
  run_from_eq row21998Orientation.signs 32 32 0x974074bab482b7328491709140919781947142b0719094607398b4a784a7a8974287b7a47194a9748491749140919781946074bab4a784a77194b7324091b790b49074907190946074ba73984296b7324091b490946040919781b051719094607398b198a89740919781719094609130b09392839083b2537382b83232808130 box21998_8_gram15_run0_eq (box21998_8_gram15_run32_eq)

def box21998_8_gram15 : Tree 12 := .close 64 0x974074bab482b7328491709140919781947142b0719094607398b4a784a7a8974287b7a47194a9748491749140919781946074bab4a784a77194b7324091b790b49074907190946074ba73984296b7324091b490946040919781b051719094607398b198a89740919781719094609130b09392839083b2537382b83232808130
private theorem box21998_8_gram15_checked : box21998_8_gram15.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box21998_8_gram15_run (by decide +kernel)

private def box21998_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram14_right.bind (run row21998Orientation.signs 32 0x74b974a9a9b794b7b4a7b7a4a974b73274919781b4a07190b460946091308130321074baa097a087b09321839083b253b392b092b682b48273826072b832b732803284914091978153714231b6904390719094609130813021303210a8974296b093928321839083b253b092768273826072803276914391409197819281719061909460913081302130321021839083b2537682618270826082803297813280218082308130))).map Grid.toRows)
private def box21998_8_gram16_run0 : Option (Grid 12) := box21998_8_gram16_run0Rows.map Grid.ofRows
private theorem box21998_8_gram16_run0_eq : (box21998_8_gram14_right.bind (run row21998Orientation.signs 32 0x74b974a9a9b794b7b4a7b7a4a974b73274919781b4a07190b460946091308130321074baa097a087b09321839083b253b392b092b682b48273826072b832b732803284914091978153714231b6904390719094609130813021303210a8974296b093928321839083b253b092768273826072803276914391409197819281719061909460913081302130321021839083b2537682618270826082803297813280218082308130)) = box21998_8_gram16_run0 := by decide +kernel

private def box21998_8_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram16_run0.bind (run row21998Orientation.signs 32 0x74b974a9a9b794b7b4a7b7a4a974b73274919781b4a07190b460946091308130321074baa097a087b09321839083b253b392b092b682b48273826072b832b732803284914091978153714231b6904390719094609130813021303210a8974296b09392832183))).map Grid.toRows)
private def box21998_8_gram16_run32 : Option (Grid 12) := box21998_8_gram16_run32Rows.map Grid.ofRows
private theorem box21998_8_gram16_run32_eq : (box21998_8_gram16_run0.bind (run row21998Orientation.signs 32 0x74b974a9a9b794b7b4a7b7a4a974b73274919781b4a07190b460946091308130321074baa097a087b09321839083b253b392b092b682b48273826072b832b732803284914091978153714231b6904390719094609130813021303210a8974296b09392832183)) = box21998_8_gram16_run32 := by decide +kernel

private def box21998_8_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram16_run32.bind (run row21998Orientation.signs 19 0x74b974a9a9b794b7b4a7b7a4a974b73274919781b4a07190b460946091308130321074baa097))).map Grid.toRows)
private def box21998_8_gram16_run64 : Option (Grid 12) := box21998_8_gram16_run64Rows.map Grid.ofRows
private theorem box21998_8_gram16_run64_eq : (box21998_8_gram16_run32.bind (run row21998Orientation.signs 19 0x74b974a9a9b794b7b4a7b7a4a974b73274919781b4a07190b460946091308130321074baa097)) = box21998_8_gram16_run64 := by decide +kernel

private theorem box21998_8_gram16_run : box21998_8_gram14_right.bind (run row21998Orientation.signs 83 0x74b974a9a9b794b7b4a7b7a4a974b73274919781b4a07190b460946091308130321074baa097a087b09321839083b253b392b092b682b48273826072b832b732803284914091978153714231b6904390719094609130813021303210a8974296b093928321839083b253b092768273826072803276914391409197819281719061909460913081302130321021839083b2537682618270826082803297813280218082308130) = box21998_8_gram16_run64 :=
  run_from_eq row21998Orientation.signs 32 51 0x74b974a9a9b794b7b4a7b7a4a974b73274919781b4a07190b460946091308130321074baa097a087b09321839083b253b392b092b682b48273826072b832b732803284914091978153714231b6904390719094609130813021303210a8974296b093928321839083b253b092768273826072803276914391409197819281719061909460913081302130321021839083b2537682618270826082803297813280218082308130 box21998_8_gram16_run0_eq (run_from_eq row21998Orientation.signs 32 19 0x74b974a9a9b794b7b4a7b7a4a974b73274919781b4a07190b460946091308130321074baa097a087b09321839083b253b392b092b682b48273826072b832b732803284914091978153714231b6904390719094609130813021303210a8974296b09392832183 box21998_8_gram16_run32_eq (box21998_8_gram16_run64_eq))

def box21998_8_gram16 : Tree 12 := .close 83 0x74b974a9a9b794b7b4a7b7a4a974b73274919781b4a07190b460946091308130321074baa097a087b09321839083b253b392b092b682b48273826072b832b732803284914091978153714231b6904390719094609130813021303210a8974296b093928321839083b253b092768273826072803276914391409197819281719061909460913081302130321021839083b2537682618270826082803297813280218082308130
private theorem box21998_8_gram16_checked : box21998_8_gram16.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box21998_8_gram16_run (by decide +kernel)

def box21998_8_gram14 : Tree 12 := .split 17 0x71909781719097817190978171909781719097817190913091808130908370828032 0 8 (180790972231521) box21998_8_gram15 box21998_8_gram16
private theorem box21998_8_gram14_checked : box21998_8_gram14.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box21998_8_gram14_run box21998_8_gram14_left_eq box21998_8_gram14_right_eq box21998_8_gram15_checked box21998_8_gram16_checked

def box21998_8_gram12 : Tree 12 := .split 8 0x73989783739891809460908373828032 2 8 (50509769018568) box21998_8_gram13 box21998_8_gram14
private theorem box21998_8_gram12_checked : box21998_8_gram12.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box21998_8_gram12_run box21998_8_gram12_left_eq box21998_8_gram12_right_eq box21998_8_gram13_checked box21998_8_gram14_checked

private def box21998_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram11_right.bind (run row21998Orientation.signs 2 0x97837382))).map Grid.toRows)
private def box21998_8_gram17_run0 : Option (Grid 12) := box21998_8_gram17_run0Rows.map Grid.ofRows
private theorem box21998_8_gram17_run0_eq : (box21998_8_gram11_right.bind (run row21998Orientation.signs 2 0x97837382)) = box21998_8_gram17_run0 := by decide +kernel

private theorem box21998_8_gram17_run : box21998_8_gram11_right.bind (run row21998Orientation.signs 2 0x97837382) = box21998_8_gram17_run0 :=
  box21998_8_gram17_run0_eq

private def box21998_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram17_run0 0 0 0 8 (184542985463034) false).map Grid.toRows)
private def box21998_8_gram17_left : Option (Grid 12) := box21998_8_gram17_leftRows.map Grid.ofRows
private theorem box21998_8_gram17_left_eq : splitChild? row21998Orientation.signs box21998_8_gram17_run0 0 0 0 8 (184542985463034) false = box21998_8_gram17_left := by decide +kernel

private def box21998_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram17_run0 0 0 0 8 (184542985463034) true).map Grid.toRows)
private def box21998_8_gram17_right : Option (Grid 12) := box21998_8_gram17_rightRows.map Grid.ofRows
private theorem box21998_8_gram17_right_eq : splitChild? row21998Orientation.signs box21998_8_gram17_run0 0 0 0 8 (184542985463034) true = box21998_8_gram17_right := by decide +kernel

private def box21998_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram17_left.bind (run row21998Orientation.signs 5 0x9130b093908391808130))).map Grid.toRows)
private def box21998_8_gram18_run0 : Option (Grid 12) := box21998_8_gram18_run0Rows.map Grid.ofRows
private theorem box21998_8_gram18_run0_eq : (box21998_8_gram17_left.bind (run row21998Orientation.signs 5 0x9130b093908391808130)) = box21998_8_gram18_run0 := by decide +kernel

private theorem box21998_8_gram18_run : box21998_8_gram17_left.bind (run row21998Orientation.signs 5 0x9130b093908391808130) = box21998_8_gram18_run0 :=
  box21998_8_gram18_run0_eq

private def box21998_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram18_run0 0 0 2 8 (91361455682748) false).map Grid.toRows)
private def box21998_8_gram18_left : Option (Grid 12) := box21998_8_gram18_leftRows.map Grid.ofRows
private theorem box21998_8_gram18_left_eq : splitChild? row21998Orientation.signs box21998_8_gram18_run0 0 0 2 8 (91361455682748) false = box21998_8_gram18_left := by decide +kernel

private def box21998_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram18_run0 0 0 2 8 (91361455682748) true).map Grid.toRows)
private def box21998_8_gram18_right : Option (Grid 12) := box21998_8_gram18_rightRows.map Grid.ofRows
private theorem box21998_8_gram18_right_eq : splitChild? row21998Orientation.signs box21998_8_gram18_run0 0 0 2 8 (91361455682748) true = box21998_8_gram18_right := by decide +kernel

private def box21998_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram18_left.bind (run row21998Orientation.signs 14 0x719097814091b05171909460b198b832409194607082409132809460))).map Grid.toRows)
private def box21998_8_gram19_run0 : Option (Grid 12) := box21998_8_gram19_run0Rows.map Grid.ofRows
private theorem box21998_8_gram19_run0_eq : (box21998_8_gram18_left.bind (run row21998Orientation.signs 14 0x719097814091b05171909460b198b832409194607082409132809460)) = box21998_8_gram19_run0 := by decide +kernel

private theorem box21998_8_gram19_run : box21998_8_gram18_left.bind (run row21998Orientation.signs 14 0x719097814091b05171909460b198b832409194607082409132809460) = box21998_8_gram19_run0 :=
  box21998_8_gram19_run0_eq

private def box21998_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram19_run0 0 0 0 8 (173258075044097) false).map Grid.toRows)
private def box21998_8_gram19_left : Option (Grid 12) := box21998_8_gram19_leftRows.map Grid.ofRows
private theorem box21998_8_gram19_left_eq : splitChild? row21998Orientation.signs box21998_8_gram19_run0 0 0 0 8 (173258075044097) false = box21998_8_gram19_left := by decide +kernel

private def box21998_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram19_run0 0 0 0 8 (173258075044097) true).map Grid.toRows)
private def box21998_8_gram19_right : Option (Grid 12) := box21998_8_gram19_rightRows.map Grid.ofRows
private theorem box21998_8_gram19_right_eq : splitChild? row21998Orientation.signs box21998_8_gram19_run0 0 0 0 8 (173258075044097) true = box21998_8_gram19_right := by decide +kernel

private def box21998_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram19_left.bind (run row21998Orientation.signs 22 0x764074ba76826072b73240917690b490749094609130b0939083b25373827082608297815321328021808130))).map Grid.toRows)
private def box21998_8_gram20_run0 : Option (Grid 12) := box21998_8_gram20_run0Rows.map Grid.ofRows
private theorem box21998_8_gram20_run0_eq : (box21998_8_gram19_left.bind (run row21998Orientation.signs 22 0x764074ba76826072b73240917690b490749094609130b0939083b25373827082608297815321328021808130)) = box21998_8_gram20_run0 := by decide +kernel

private theorem box21998_8_gram20_run : box21998_8_gram19_left.bind (run row21998Orientation.signs 22 0x764074ba76826072b73240917690b490749094609130b0939083b25373827082608297815321328021808130) = box21998_8_gram20_run0 :=
  box21998_8_gram20_run0_eq

def box21998_8_gram20 : Tree 12 := .close 22 0x764074ba76826072b73240917690b490749094609130b0939083b25373827082608297815321328021808130
private theorem box21998_8_gram20_checked : box21998_8_gram20.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box21998_8_gram20_run (by decide +kernel)

private def box21998_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram19_right.bind (run row21998Orientation.signs 24 0x74bab490749094606072b732769140919781b0517190619094609130b19891839083b253738270826082978132808130))).map Grid.toRows)
private def box21998_8_gram21_run0 : Option (Grid 12) := box21998_8_gram21_run0Rows.map Grid.ofRows
private theorem box21998_8_gram21_run0_eq : (box21998_8_gram19_right.bind (run row21998Orientation.signs 24 0x74bab490749094606072b732769140919781b0517190619094609130b19891839083b253738270826082978132808130)) = box21998_8_gram21_run0 := by decide +kernel

private theorem box21998_8_gram21_run : box21998_8_gram19_right.bind (run row21998Orientation.signs 24 0x74bab490749094606072b732769140919781b0517190619094609130b19891839083b253738270826082978132808130) = box21998_8_gram21_run0 :=
  box21998_8_gram21_run0_eq

def box21998_8_gram21 : Tree 12 := .close 24 0x74bab490749094606072b732769140919781b0517190619094609130b19891839083b253738270826082978132808130
private theorem box21998_8_gram21_checked : box21998_8_gram21.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box21998_8_gram21_run (by decide +kernel)

def box21998_8_gram19 : Tree 12 := .split 14 0x719097814091b05171909460b198b832409194607082409132809460 0 8 (173258075044097) box21998_8_gram20 box21998_8_gram21
private theorem box21998_8_gram19_checked : box21998_8_gram19.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram18_left = true :=
  Tree.checkToFrom_split_eq box21998_8_gram19_run box21998_8_gram19_left_eq box21998_8_gram19_right_eq box21998_8_gram20_checked box21998_8_gram21_checked

private def box21998_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram18_right.bind (run row21998Orientation.signs 9 0x4091b0519460b198b8324091946040919460))).map Grid.toRows)
private def box21998_8_gram22_run0 : Option (Grid 12) := box21998_8_gram22_run0Rows.map Grid.ofRows
private theorem box21998_8_gram22_run0_eq : (box21998_8_gram18_right.bind (run row21998Orientation.signs 9 0x4091b0519460b198b8324091946040919460)) = box21998_8_gram22_run0 := by decide +kernel

private theorem box21998_8_gram22_run : box21998_8_gram18_right.bind (run row21998Orientation.signs 9 0x4091b0519460b198b8324091946040919460) = box21998_8_gram22_run0 :=
  box21998_8_gram22_run0_eq

private def box21998_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram22_run0 0 0 0 8 (173258075044097) false).map Grid.toRows)
private def box21998_8_gram22_left : Option (Grid 12) := box21998_8_gram22_leftRows.map Grid.ofRows
private theorem box21998_8_gram22_left_eq : splitChild? row21998Orientation.signs box21998_8_gram22_run0 0 0 0 8 (173258075044097) false = box21998_8_gram22_left := by decide +kernel

private def box21998_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram22_run0 0 0 0 8 (173258075044097) true).map Grid.toRows)
private def box21998_8_gram22_right : Option (Grid 12) := box21998_8_gram22_rightRows.map Grid.ofRows
private theorem box21998_8_gram22_right_eq : splitChild? row21998Orientation.signs box21998_8_gram22_run0 0 0 0 8 (173258075044097) true = box21998_8_gram22_right := by decide +kernel

private def box21998_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram22_left.bind (run row21998Orientation.signs 23 0x764074ba7682b732409186907690b49074909780946091307385b0939083b2537382708232518531532121808130))).map Grid.toRows)
private def box21998_8_gram23_run0 : Option (Grid 12) := box21998_8_gram23_run0Rows.map Grid.ofRows
private theorem box21998_8_gram23_run0_eq : (box21998_8_gram22_left.bind (run row21998Orientation.signs 23 0x764074ba7682b732409186907690b49074909780946091307385b0939083b2537382708232518531532121808130)) = box21998_8_gram23_run0 := by decide +kernel

private theorem box21998_8_gram23_run : box21998_8_gram22_left.bind (run row21998Orientation.signs 23 0x764074ba7682b732409186907690b49074909780946091307385b0939083b2537382708232518531532121808130) = box21998_8_gram23_run0 :=
  box21998_8_gram23_run0_eq

def box21998_8_gram23 : Tree 12 := .close 23 0x764074ba7682b732409186907690b49074909780946091307385b0939083b2537382708232518531532121808130
private theorem box21998_8_gram23_checked : box21998_8_gram23.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram22_left = true :=
  Tree.checkToFrom_close_eq box21998_8_gram23_run (by decide +kernel)

private def box21998_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram22_right.bind (run row21998Orientation.signs 25 0x74bab732b4907490946040919781b05194609130b198718591839083b253738271827082b832852153213280218081308520))).map Grid.toRows)
private def box21998_8_gram24_run0 : Option (Grid 12) := box21998_8_gram24_run0Rows.map Grid.ofRows
private theorem box21998_8_gram24_run0_eq : (box21998_8_gram22_right.bind (run row21998Orientation.signs 25 0x74bab732b4907490946040919781b05194609130b198718591839083b253738271827082b832852153213280218081308520)) = box21998_8_gram24_run0 := by decide +kernel

private theorem box21998_8_gram24_run : box21998_8_gram22_right.bind (run row21998Orientation.signs 25 0x74bab732b4907490946040919781b05194609130b198718591839083b253738271827082b832852153213280218081308520) = box21998_8_gram24_run0 :=
  box21998_8_gram24_run0_eq

def box21998_8_gram24 : Tree 12 := .close 25 0x74bab732b4907490946040919781b05194609130b198718591839083b253738271827082b832852153213280218081308520
private theorem box21998_8_gram24_checked : box21998_8_gram24.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram22_right = true :=
  Tree.checkToFrom_close_eq box21998_8_gram24_run (by decide +kernel)

def box21998_8_gram22 : Tree 12 := .split 9 0x4091b0519460b198b8324091946040919460 0 8 (173258075044097) box21998_8_gram23 box21998_8_gram24
private theorem box21998_8_gram22_checked : box21998_8_gram22.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram18_right = true :=
  Tree.checkToFrom_split_eq box21998_8_gram22_run box21998_8_gram22_left_eq box21998_8_gram22_right_eq box21998_8_gram23_checked box21998_8_gram24_checked

def box21998_8_gram18 : Tree 12 := .split 5 0x9130b093908391808130 2 8 (91361455682748) box21998_8_gram19 box21998_8_gram22
private theorem box21998_8_gram18_checked : box21998_8_gram18.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram17_left = true :=
  Tree.checkToFrom_split_eq box21998_8_gram18_run box21998_8_gram18_left_eq box21998_8_gram18_right_eq box21998_8_gram19_checked box21998_8_gram22_checked

private def box21998_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram17_right.bind (run row21998Orientation.signs 5 0x61909130908391808130))).map Grid.toRows)
private def box21998_8_gram25_run0 : Option (Grid 12) := box21998_8_gram25_run0Rows.map Grid.ofRows
private theorem box21998_8_gram25_run0_eq : (box21998_8_gram17_right.bind (run row21998Orientation.signs 5 0x61909130908391808130)) = box21998_8_gram25_run0 := by decide +kernel

private theorem box21998_8_gram25_run : box21998_8_gram17_right.bind (run row21998Orientation.signs 5 0x61909130908391808130) = box21998_8_gram25_run0 :=
  box21998_8_gram25_run0_eq

private def box21998_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram25_run0 0 0 2 8 (91361455682748) false).map Grid.toRows)
private def box21998_8_gram25_left : Option (Grid 12) := box21998_8_gram25_leftRows.map Grid.ofRows
private theorem box21998_8_gram25_left_eq : splitChild? row21998Orientation.signs box21998_8_gram25_run0 0 0 2 8 (91361455682748) false = box21998_8_gram25_left := by decide +kernel

private def box21998_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram25_run0 0 0 2 8 (91361455682748) true).map Grid.toRows)
private def box21998_8_gram25_right : Option (Grid 12) := box21998_8_gram25_rightRows.map Grid.ofRows
private theorem box21998_8_gram25_right_eq : splitChild? row21998Orientation.signs box21998_8_gram25_run0 0 0 2 8 (91361455682748) true = box21998_8_gram25_right := by decide +kernel

private def box21998_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram25_left.bind (run row21998Orientation.signs 11 0x71902130978171909781719097817190768270823280))).map Grid.toRows)
private def box21998_8_gram26_run0 : Option (Grid 12) := box21998_8_gram26_run0Rows.map Grid.ofRows
private theorem box21998_8_gram26_run0_eq : (box21998_8_gram25_left.bind (run row21998Orientation.signs 11 0x71902130978171909781719097817190768270823280)) = box21998_8_gram26_run0 := by decide +kernel

private theorem box21998_8_gram26_run : box21998_8_gram25_left.bind (run row21998Orientation.signs 11 0x71902130978171909781719097817190768270823280) = box21998_8_gram26_run0 :=
  box21998_8_gram26_run0_eq

private def box21998_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram26_run0 0 0 0 8 (195827895881971) false).map Grid.toRows)
private def box21998_8_gram26_left : Option (Grid 12) := box21998_8_gram26_leftRows.map Grid.ofRows
private theorem box21998_8_gram26_left_eq : splitChild? row21998Orientation.signs box21998_8_gram26_run0 0 0 0 8 (195827895881971) false = box21998_8_gram26_left := by decide +kernel

private def box21998_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram26_run0 0 0 0 8 (195827895881971) true).map Grid.toRows)
private def box21998_8_gram26_right : Option (Grid 12) := box21998_8_gram26_rightRows.map Grid.ofRows
private theorem box21998_8_gram26_right_eq : splitChild? row21998Orientation.signs box21998_8_gram26_run0 0 0 0 8 (195827895881971) true = box21998_8_gram26_right := by decide +kernel

private def box21998_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram26_left.bind (run row21998Orientation.signs 32 0x218771848174716484728491749142919471423143907190946074ba4091b4906190946060724091b0519460b19876826072b832b73276914091978171906190946091302130b093928321839083b25373827082978132808130))).map Grid.toRows)
private def box21998_8_gram27_run0 : Option (Grid 12) := box21998_8_gram27_run0Rows.map Grid.ofRows
private theorem box21998_8_gram27_run0_eq : (box21998_8_gram26_left.bind (run row21998Orientation.signs 32 0x218771848174716484728491749142919471423143907190946074ba4091b4906190946060724091b0519460b19876826072b832b73276914091978171906190946091302130b093928321839083b25373827082978132808130)) = box21998_8_gram27_run0 := by decide +kernel

private def box21998_8_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram27_run0.bind (run row21998Orientation.signs 13 0x2187718481747164847284917491429194714231439071909460))).map Grid.toRows)
private def box21998_8_gram27_run32 : Option (Grid 12) := box21998_8_gram27_run32Rows.map Grid.ofRows
private theorem box21998_8_gram27_run32_eq : (box21998_8_gram27_run0.bind (run row21998Orientation.signs 13 0x2187718481747164847284917491429194714231439071909460)) = box21998_8_gram27_run32 := by decide +kernel

private theorem box21998_8_gram27_run : box21998_8_gram26_left.bind (run row21998Orientation.signs 45 0x218771848174716484728491749142919471423143907190946074ba4091b4906190946060724091b0519460b19876826072b832b73276914091978171906190946091302130b093928321839083b25373827082978132808130) = box21998_8_gram27_run32 :=
  run_from_eq row21998Orientation.signs 32 13 0x218771848174716484728491749142919471423143907190946074ba4091b4906190946060724091b0519460b19876826072b832b73276914091978171906190946091302130b093928321839083b25373827082978132808130 box21998_8_gram27_run0_eq (box21998_8_gram27_run32_eq)

def box21998_8_gram27 : Tree 12 := .close 45 0x218771848174716484728491749142919471423143907190946074ba4091b4906190946060724091b0519460b19876826072b832b73276914091978171906190946091302130b093928321839083b25373827082978132808130
private theorem box21998_8_gram27_checked : box21998_8_gram27.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box21998_8_gram27_run (by decide +kernel)

private def box21998_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram26_right.bind (run row21998Orientation.signs 32 0x74909470976094609740764074ba76826072b73270328691749140919781b4907190619094603210b253b092738271826072409192819460913021303210928321839083b2537682708276919781328082308130))).map Grid.toRows)
private def box21998_8_gram28_run0 : Option (Grid 12) := box21998_8_gram28_run0Rows.map Grid.ofRows
private theorem box21998_8_gram28_run0_eq : (box21998_8_gram26_right.bind (run row21998Orientation.signs 32 0x74909470976094609740764074ba76826072b73270328691749140919781b4907190619094603210b253b092738271826072409192819460913021303210928321839083b2537682708276919781328082308130)) = box21998_8_gram28_run0 := by decide +kernel

private def box21998_8_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram28_run0.bind (run row21998Orientation.signs 10 0x74909470976094609740764074ba76826072b732))).map Grid.toRows)
private def box21998_8_gram28_run32 : Option (Grid 12) := box21998_8_gram28_run32Rows.map Grid.ofRows
private theorem box21998_8_gram28_run32_eq : (box21998_8_gram28_run0.bind (run row21998Orientation.signs 10 0x74909470976094609740764074ba76826072b732)) = box21998_8_gram28_run32 := by decide +kernel

private theorem box21998_8_gram28_run : box21998_8_gram26_right.bind (run row21998Orientation.signs 42 0x74909470976094609740764074ba76826072b73270328691749140919781b4907190619094603210b253b092738271826072409192819460913021303210928321839083b2537682708276919781328082308130) = box21998_8_gram28_run32 :=
  run_from_eq row21998Orientation.signs 32 10 0x74909470976094609740764074ba76826072b73270328691749140919781b4907190619094603210b253b092738271826072409192819460913021303210928321839083b2537682708276919781328082308130 box21998_8_gram28_run0_eq (box21998_8_gram28_run32_eq)

def box21998_8_gram28 : Tree 12 := .close 42 0x74909470976094609740764074ba76826072b73270328691749140919781b4907190619094603210b253b092738271826072409192819460913021303210928321839083b2537682708276919781328082308130
private theorem box21998_8_gram28_checked : box21998_8_gram28.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram26_right = true :=
  Tree.checkToFrom_close_eq box21998_8_gram28_run (by decide +kernel)

def box21998_8_gram26 : Tree 12 := .split 11 0x71902130978171909781719097817190768270823280 0 8 (195827895881971) box21998_8_gram27 box21998_8_gram28
private theorem box21998_8_gram26_checked : box21998_8_gram26.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram25_left = true :=
  Tree.checkToFrom_split_eq box21998_8_gram26_run box21998_8_gram26_left_eq box21998_8_gram26_right_eq box21998_8_gram27_checked box21998_8_gram28_checked

private def box21998_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram25_right.bind (run row21998Orientation.signs 2 0x71907082))).map Grid.toRows)
private def box21998_8_gram29_run0 : Option (Grid 12) := box21998_8_gram29_run0Rows.map Grid.ofRows
private theorem box21998_8_gram29_run0_eq : (box21998_8_gram25_right.bind (run row21998Orientation.signs 2 0x71907082)) = box21998_8_gram29_run0 := by decide +kernel

private theorem box21998_8_gram29_run : box21998_8_gram25_right.bind (run row21998Orientation.signs 2 0x71907082) = box21998_8_gram29_run0 :=
  box21998_8_gram29_run0_eq

private def box21998_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram29_run0 0 0 0 8 (195827895881971) false).map Grid.toRows)
private def box21998_8_gram29_left : Option (Grid 12) := box21998_8_gram29_leftRows.map Grid.ofRows
private theorem box21998_8_gram29_left_eq : splitChild? row21998Orientation.signs box21998_8_gram29_run0 0 0 0 8 (195827895881971) false = box21998_8_gram29_left := by decide +kernel

private def box21998_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram29_run0 0 0 0 8 (195827895881971) true).map Grid.toRows)
private def box21998_8_gram29_right : Option (Grid 12) := box21998_8_gram29_rightRows.map Grid.ofRows
private theorem box21998_8_gram29_right_eq : splitChild? row21998Orientation.signs box21998_8_gram29_run0 0 0 0 8 (195827895881971) true = box21998_8_gram29_right := by decide +kernel

private def box21998_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram29_left.bind (run row21998Orientation.signs 24 0x40919460409194607691409197817190946040919781b05171909460b198b8329130b0939083b2537182708232808130))).map Grid.toRows)
private def box21998_8_gram30_run0 : Option (Grid 12) := box21998_8_gram30_run0Rows.map Grid.ofRows
private theorem box21998_8_gram30_run0_eq : (box21998_8_gram29_left.bind (run row21998Orientation.signs 24 0x40919460409194607691409197817190946040919781b05171909460b198b8329130b0939083b2537182708232808130)) = box21998_8_gram30_run0 := by decide +kernel

private theorem box21998_8_gram30_run : box21998_8_gram29_left.bind (run row21998Orientation.signs 24 0x40919460409194607691409197817190946040919781b05171909460b198b8329130b0939083b2537182708232808130) = box21998_8_gram30_run0 :=
  box21998_8_gram30_run0_eq

private def box21998_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram30_run0 0 0 2 8 (101574377348793) false).map Grid.toRows)
private def box21998_8_gram30_left : Option (Grid 12) := box21998_8_gram30_leftRows.map Grid.ofRows
private theorem box21998_8_gram30_left_eq : splitChild? row21998Orientation.signs box21998_8_gram30_run0 0 0 2 8 (101574377348793) false = box21998_8_gram30_left := by decide +kernel

private def box21998_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram30_run0 0 0 2 8 (101574377348793) true).map Grid.toRows)
private def box21998_8_gram30_right : Option (Grid 12) := box21998_8_gram30_rightRows.map Grid.ofRows
private theorem box21998_8_gram30_right_eq : splitChild? row21998Orientation.signs box21998_8_gram30_run0 0 0 2 8 (101574377348793) true = box21998_8_gram30_right := by decide +kernel

private def box21998_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram30_left.bind (run row21998Orientation.signs 22 0x706440917641749071906190946074ba6072b73240919781b490719094607682738270826082409132809460))).map Grid.toRows)
private def box21998_8_gram31_run0 : Option (Grid 12) := box21998_8_gram31_run0Rows.map Grid.ofRows
private theorem box21998_8_gram31_run0_eq : (box21998_8_gram30_left.bind (run row21998Orientation.signs 22 0x706440917641749071906190946074ba6072b73240919781b490719094607682738270826082409132809460)) = box21998_8_gram31_run0 := by decide +kernel

private theorem box21998_8_gram31_run : box21998_8_gram30_left.bind (run row21998Orientation.signs 22 0x706440917641749071906190946074ba6072b73240919781b490719094607682738270826082409132809460) = box21998_8_gram31_run0 :=
  box21998_8_gram31_run0_eq

def box21998_8_gram31 : Tree 12 := .close 22 0x706440917641749071906190946074ba6072b73240919781b490719094607682738270826082409132809460
private theorem box21998_8_gram31_checked : box21998_8_gram31.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram30_left = true :=
  Tree.checkToFrom_close_eq box21998_8_gram31_run (by decide +kernel)

private def box21998_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram30_right.bind (run row21998Orientation.signs 8 0x74bab7327491b4909460607276827382))).map Grid.toRows)
private def box21998_8_gram32_run0 : Option (Grid 12) := box21998_8_gram32_run0Rows.map Grid.ofRows
private theorem box21998_8_gram32_run0_eq : (box21998_8_gram30_right.bind (run row21998Orientation.signs 8 0x74bab7327491b4909460607276827382)) = box21998_8_gram32_run0 := by decide +kernel

private theorem box21998_8_gram32_run : box21998_8_gram30_right.bind (run row21998Orientation.signs 8 0x74bab7327491b4909460607276827382) = box21998_8_gram32_run0 :=
  box21998_8_gram32_run0_eq

def box21998_8_gram32 : Tree 12 := .close 8 0x74bab7327491b4909460607276827382
private theorem box21998_8_gram32_checked : box21998_8_gram32.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram30_right = true :=
  Tree.checkToFrom_close_eq box21998_8_gram32_run (by decide +kernel)

def box21998_8_gram30 : Tree 12 := .split 24 0x40919460409194607691409197817190946040919781b05171909460b198b8329130b0939083b2537182708232808130 2 8 (101574377348793) box21998_8_gram31 box21998_8_gram32
private theorem box21998_8_gram30_checked : box21998_8_gram30.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram29_left = true :=
  Tree.checkToFrom_split_eq box21998_8_gram30_run box21998_8_gram30_left_eq box21998_8_gram30_right_eq box21998_8_gram31_checked box21998_8_gram32_checked

private def box21998_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram29_right.bind (run row21998Orientation.signs 32 0x9781974171909460974074ba719440919781b4907190946074ba4091b49094606072b051b1987682b832b7328691769197817190619091309083b25373827082978132808130))).map Grid.toRows)
private def box21998_8_gram33_run0 : Option (Grid 12) := box21998_8_gram33_run0Rows.map Grid.ofRows
private theorem box21998_8_gram33_run0_eq : (box21998_8_gram29_right.bind (run row21998Orientation.signs 32 0x9781974171909460974074ba719440919781b4907190946074ba4091b49094606072b051b1987682b832b7328691769197817190619091309083b25373827082978132808130)) = box21998_8_gram33_run0 := by decide +kernel

private def box21998_8_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram33_run0.bind (run row21998Orientation.signs 3 0x978197417190))).map Grid.toRows)
private def box21998_8_gram33_run32 : Option (Grid 12) := box21998_8_gram33_run32Rows.map Grid.ofRows
private theorem box21998_8_gram33_run32_eq : (box21998_8_gram33_run0.bind (run row21998Orientation.signs 3 0x978197417190)) = box21998_8_gram33_run32 := by decide +kernel

private theorem box21998_8_gram33_run : box21998_8_gram29_right.bind (run row21998Orientation.signs 35 0x9781974171909460974074ba719440919781b4907190946074ba4091b49094606072b051b1987682b832b7328691769197817190619091309083b25373827082978132808130) = box21998_8_gram33_run32 :=
  run_from_eq row21998Orientation.signs 32 3 0x9781974171909460974074ba719440919781b4907190946074ba4091b49094606072b051b1987682b832b7328691769197817190619091309083b25373827082978132808130 box21998_8_gram33_run0_eq (box21998_8_gram33_run32_eq)

def box21998_8_gram33 : Tree 12 := .close 35 0x9781974171909460974074ba719440919781b4907190946074ba4091b49094606072b051b1987682b832b7328691769197817190619091309083b25373827082978132808130
private theorem box21998_8_gram33_checked : box21998_8_gram33.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram29_right = true :=
  Tree.checkToFrom_close_eq box21998_8_gram33_run (by decide +kernel)

def box21998_8_gram29 : Tree 12 := .split 2 0x71907082 0 8 (195827895881971) box21998_8_gram30 box21998_8_gram33
private theorem box21998_8_gram29_checked : box21998_8_gram29.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram25_right = true :=
  Tree.checkToFrom_split_eq box21998_8_gram29_run box21998_8_gram29_left_eq box21998_8_gram29_right_eq box21998_8_gram30_checked box21998_8_gram33_checked

def box21998_8_gram25 : Tree 12 := .split 5 0x61909130908391808130 2 8 (91361455682748) box21998_8_gram26 box21998_8_gram29
private theorem box21998_8_gram25_checked : box21998_8_gram25.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram17_right = true :=
  Tree.checkToFrom_split_eq box21998_8_gram25_run box21998_8_gram25_left_eq box21998_8_gram25_right_eq box21998_8_gram26_checked box21998_8_gram29_checked

def box21998_8_gram17 : Tree 12 := .split 2 0x97837382 0 8 (184542985463034) box21998_8_gram18 box21998_8_gram25
private theorem box21998_8_gram17_checked : box21998_8_gram17.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box21998_8_gram17_run box21998_8_gram17_left_eq box21998_8_gram17_right_eq box21998_8_gram18_checked box21998_8_gram25_checked

def box21998_8_gram11 : Tree 12 := .split 2 0x82308410 2 8 (70935612350658) box21998_8_gram12 box21998_8_gram17
theorem box21998_8_gram11_checked : box21998_8_gram11.checkToFrom row21998Orientation.signs (fun _ => false) box21998_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box21998_8_gram11_run box21998_8_gram11_left_eq box21998_8_gram11_right_eq box21998_8_gram12_checked box21998_8_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
