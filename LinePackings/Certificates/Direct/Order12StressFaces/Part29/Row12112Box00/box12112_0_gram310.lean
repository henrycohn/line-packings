module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box00.Bounds

/-! # Gram checks for row 12112 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_0_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram238_right.bind (run row12112Orientation.signs 20 0x32107283813282312130321081322130321082312130321021303210213032102130321072302130))).map Grid.toRows)
private def box12112_0_gram310_run0 : Option (Grid 12) := box12112_0_gram310_run0Rows.map Grid.ofRows
private theorem box12112_0_gram310_run0_eq : (box12112_0_gram238_right.bind (run row12112Orientation.signs 20 0x32107283813282312130321081322130321082312130321021303210213032102130321072302130)) = box12112_0_gram310_run0 := by decide +kernel

private theorem box12112_0_gram310_run : box12112_0_gram238_right.bind (run row12112Orientation.signs 20 0x32107283813282312130321081322130321082312130321021303210213032102130321072302130) = box12112_0_gram310_run0 :=
  box12112_0_gram310_run0_eq

private def box12112_0_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram310_run0 0 0 3 6 (58091849134409) false).map Grid.toRows)
private def box12112_0_gram310_left : Option (Grid 12) := box12112_0_gram310_leftRows.map Grid.ofRows
private theorem box12112_0_gram310_left_eq : splitChild? row12112Orientation.signs box12112_0_gram310_run0 0 0 3 6 (58091849134409) false = box12112_0_gram310_left := by decide +kernel

private def box12112_0_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram310_run0 0 0 3 6 (58091849134409) true).map Grid.toRows)
private def box12112_0_gram310_right : Option (Grid 12) := box12112_0_gram310_rightRows.map Grid.ofRows
private theorem box12112_0_gram310_right_eq : splitChild? row12112Orientation.signs box12112_0_gram310_run0 0 0 3 6 (58091849134409) true = box12112_0_gram310_right := by decide +kernel

private def box12112_0_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram310_left.bind (run row12112Orientation.signs 10 0x7032728586927521513292715120506365326032))).map Grid.toRows)
private def box12112_0_gram311_run0 : Option (Grid 12) := box12112_0_gram311_run0Rows.map Grid.ofRows
private theorem box12112_0_gram311_run0_eq : (box12112_0_gram310_left.bind (run row12112Orientation.signs 10 0x7032728586927521513292715120506365326032)) = box12112_0_gram311_run0 := by decide +kernel

private theorem box12112_0_gram311_run : box12112_0_gram310_left.bind (run row12112Orientation.signs 10 0x7032728586927521513292715120506365326032) = box12112_0_gram311_run0 :=
  box12112_0_gram311_run0_eq

private def box12112_0_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram311_run0 0 0 3 6 (33778390474814) false).map Grid.toRows)
private def box12112_0_gram311_left : Option (Grid 12) := box12112_0_gram311_leftRows.map Grid.ofRows
private theorem box12112_0_gram311_left_eq : splitChild? row12112Orientation.signs box12112_0_gram311_run0 0 0 3 6 (33778390474814) false = box12112_0_gram311_left := by decide +kernel

private def box12112_0_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram311_run0 0 0 3 6 (33778390474814) true).map Grid.toRows)
private def box12112_0_gram311_right : Option (Grid 12) := box12112_0_gram311_rightRows.map Grid.ofRows
private theorem box12112_0_gram311_right_eq : splitChild? row12112Orientation.signs box12112_0_gram311_run0 0 0 3 6 (33778390474814) true = box12112_0_gram311_right := by decide +kernel

private def box12112_0_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram311_left.bind (run row12112Orientation.signs 32 0x4296619480638491869064808163806390314031869091838132439190718231903191837183816370326194726364807683869090717032726340317683439186909362927190719031918393628632613260326130))).map Grid.toRows)
private def box12112_0_gram312_run0 : Option (Grid 12) := box12112_0_gram312_run0Rows.map Grid.ofRows
private theorem box12112_0_gram312_run0_eq : (box12112_0_gram311_left.bind (run row12112Orientation.signs 32 0x4296619480638491869064808163806390314031869091838132439190718231903191837183816370326194726364807683869090717032726340317683439186909362927190719031918393628632613260326130)) = box12112_0_gram312_run0 := by decide +kernel

private def box12112_0_gram312_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram312_run0.bind (run row12112Orientation.signs 11 0x42966194806384918690648081638063903140318690))).map Grid.toRows)
private def box12112_0_gram312_run32 : Option (Grid 12) := box12112_0_gram312_run32Rows.map Grid.ofRows
private theorem box12112_0_gram312_run32_eq : (box12112_0_gram312_run0.bind (run row12112Orientation.signs 11 0x42966194806384918690648081638063903140318690)) = box12112_0_gram312_run32 := by decide +kernel

private theorem box12112_0_gram312_run : box12112_0_gram311_left.bind (run row12112Orientation.signs 43 0x4296619480638491869064808163806390314031869091838132439190718231903191837183816370326194726364807683869090717032726340317683439186909362927190719031918393628632613260326130) = box12112_0_gram312_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x4296619480638491869064808163806390314031869091838132439190718231903191837183816370326194726364807683869090717032726340317683439186909362927190719031918393628632613260326130 box12112_0_gram312_run0_eq (box12112_0_gram312_run32_eq)

private def box12112_0_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram312_run32 0 0 2 8 (-129150091553934) false).map Grid.toRows)
private def box12112_0_gram312_left : Option (Grid 12) := box12112_0_gram312_leftRows.map Grid.ofRows
private theorem box12112_0_gram312_left_eq : splitChild? row12112Orientation.signs box12112_0_gram312_run32 0 0 2 8 (-129150091553934) false = box12112_0_gram312_left := by decide +kernel

private def box12112_0_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram312_run32 0 0 2 8 (-129150091553934) true).map Grid.toRows)
private def box12112_0_gram312_right : Option (Grid 12) := box12112_0_gram312_rightRows.map Grid.ofRows
private theorem box12112_0_gram312_right_eq : splitChild? row12112Orientation.signs box12112_0_gram312_run32 0 0 2 8 (-129150091553934) true = box12112_0_gram312_right := by decide +kernel

private def box12112_0_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram312_left.bind (run row12112Orientation.signs 2 0x90868632))).map Grid.toRows)
private def box12112_0_gram313_run0 : Option (Grid 12) := box12112_0_gram313_run0Rows.map Grid.ofRows
private theorem box12112_0_gram313_run0_eq : (box12112_0_gram312_left.bind (run row12112Orientation.signs 2 0x90868632)) = box12112_0_gram313_run0 := by decide +kernel

private theorem box12112_0_gram313_run : box12112_0_gram312_left.bind (run row12112Orientation.signs 2 0x90868632) = box12112_0_gram313_run0 :=
  box12112_0_gram313_run0_eq

def box12112_0_gram313 : Tree 12 := .close 2 0x90868632
private theorem box12112_0_gram313_checked : box12112_0_gram313.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram312_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram313_run (by decide +kernel)

private def box12112_0_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram312_right.bind (run row12112Orientation.signs 14 0x96416430619491834063936281326132603240316321432164804210))).map Grid.toRows)
private def box12112_0_gram314_run0 : Option (Grid 12) := box12112_0_gram314_run0Rows.map Grid.ofRows
private theorem box12112_0_gram314_run0_eq : (box12112_0_gram312_right.bind (run row12112Orientation.signs 14 0x96416430619491834063936281326132603240316321432164804210)) = box12112_0_gram314_run0 := by decide +kernel

private theorem box12112_0_gram314_run : box12112_0_gram312_right.bind (run row12112Orientation.signs 14 0x96416430619491834063936281326132603240316321432164804210) = box12112_0_gram314_run0 :=
  box12112_0_gram314_run0_eq

def box12112_0_gram314 : Tree 12 := .close 14 0x96416430619491834063936281326132603240316321432164804210
private theorem box12112_0_gram314_checked : box12112_0_gram314.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram312_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram314_run (by decide +kernel)

def box12112_0_gram312 : Tree 12 := .split 43 0x4296619480638491869064808163806390314031869091838132439190718231903191837183816370326194726364807683869090717032726340317683439186909362927190719031918393628632613260326130 2 8 (-129150091553934) box12112_0_gram313 box12112_0_gram314
private theorem box12112_0_gram312_checked : box12112_0_gram312.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram311_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram312_run box12112_0_gram312_left_eq box12112_0_gram312_right_eq box12112_0_gram313_checked box12112_0_gram314_checked

private def box12112_0_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram311_right.bind (run row12112Orientation.signs 8 0xa721a251a1949183b263936290626032))).map Grid.toRows)
private def box12112_0_gram315_run0 : Option (Grid 12) := box12112_0_gram315_run0Rows.map Grid.ofRows
private theorem box12112_0_gram315_run0_eq : (box12112_0_gram311_right.bind (run row12112Orientation.signs 8 0xa721a251a1949183b263936290626032)) = box12112_0_gram315_run0 := by decide +kernel

private theorem box12112_0_gram315_run : box12112_0_gram311_right.bind (run row12112Orientation.signs 8 0xa721a251a1949183b263936290626032) = box12112_0_gram315_run0 :=
  box12112_0_gram315_run0_eq

private def box12112_0_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram315_run0 0 0 2 8 (-131484092805988) false).map Grid.toRows)
private def box12112_0_gram315_left : Option (Grid 12) := box12112_0_gram315_leftRows.map Grid.ofRows
private theorem box12112_0_gram315_left_eq : splitChild? row12112Orientation.signs box12112_0_gram315_run0 0 0 2 8 (-131484092805988) false = box12112_0_gram315_left := by decide +kernel

private def box12112_0_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram315_run0 0 0 2 8 (-131484092805988) true).map Grid.toRows)
private def box12112_0_gram315_right : Option (Grid 12) := box12112_0_gram315_rightRows.map Grid.ofRows
private theorem box12112_0_gram315_right_eq : splitChild? row12112Orientation.signs box12112_0_gram315_run0 0 0 2 8 (-131484092805988) true = box12112_0_gram315_right := by decide +kernel

private def box12112_0_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram315_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_0_gram316_run0 : Option (Grid 12) := box12112_0_gram316_run0Rows.map Grid.ofRows
private theorem box12112_0_gram316_run0_eq : (box12112_0_gram315_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_0_gram316_run0 := by decide +kernel

private theorem box12112_0_gram316_run : box12112_0_gram315_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_0_gram316_run0 :=
  box12112_0_gram316_run0_eq

def box12112_0_gram316 : Tree 12 := .close 1 0x8032
private theorem box12112_0_gram316_checked : box12112_0_gram316.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram315_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram316_run (by decide +kernel)

private def box12112_0_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram315_right.bind (run row12112Orientation.signs 32 0x214343626432427174214321423074ba4296b432643274314031432142104296b263b3726480b263b37240318690b263b37243919071b263b372936270329271728591838132))).map Grid.toRows)
private def box12112_0_gram317_run0 : Option (Grid 12) := box12112_0_gram317_run0Rows.map Grid.ofRows
private theorem box12112_0_gram317_run0_eq : (box12112_0_gram315_right.bind (run row12112Orientation.signs 32 0x214343626432427174214321423074ba4296b432643274314031432142104296b263b3726480b263b37240318690b263b37243919071b263b372936270329271728591838132)) = box12112_0_gram317_run0 := by decide +kernel

private def box12112_0_gram317_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram317_run0.bind (run row12112Orientation.signs 3 0x214343626432))).map Grid.toRows)
private def box12112_0_gram317_run32 : Option (Grid 12) := box12112_0_gram317_run32Rows.map Grid.ofRows
private theorem box12112_0_gram317_run32_eq : (box12112_0_gram317_run0.bind (run row12112Orientation.signs 3 0x214343626432)) = box12112_0_gram317_run32 := by decide +kernel

private theorem box12112_0_gram317_run : box12112_0_gram315_right.bind (run row12112Orientation.signs 35 0x214343626432427174214321423074ba4296b432643274314031432142104296b263b3726480b263b37240318690b263b37243919071b263b372936270329271728591838132) = box12112_0_gram317_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x214343626432427174214321423074ba4296b432643274314031432142104296b263b3726480b263b37240318690b263b37243919071b263b372936270329271728591838132 box12112_0_gram317_run0_eq (box12112_0_gram317_run32_eq)

def box12112_0_gram317 : Tree 12 := .close 35 0x214343626432427174214321423074ba4296b432643274314031432142104296b263b3726480b263b37240318690b263b37243919071b263b372936270329271728591838132
private theorem box12112_0_gram317_checked : box12112_0_gram317.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram315_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram317_run (by decide +kernel)

def box12112_0_gram315 : Tree 12 := .split 8 0xa721a251a1949183b263936290626032 2 8 (-131484092805988) box12112_0_gram316 box12112_0_gram317
private theorem box12112_0_gram315_checked : box12112_0_gram315.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram311_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram315_run box12112_0_gram315_left_eq box12112_0_gram315_right_eq box12112_0_gram316_checked box12112_0_gram317_checked

def box12112_0_gram311 : Tree 12 := .split 10 0x7032728586927521513292715120506365326032 3 6 (33778390474814) box12112_0_gram312 box12112_0_gram315
private theorem box12112_0_gram311_checked : box12112_0_gram311.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram310_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram311_run box12112_0_gram311_left_eq box12112_0_gram311_right_eq box12112_0_gram312_checked box12112_0_gram315_checked

private def box12112_0_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram310_right.bind (run row12112Orientation.signs 8 0x72857521513292715162653261326130))).map Grid.toRows)
private def box12112_0_gram318_run0 : Option (Grid 12) := box12112_0_gram318_run0Rows.map Grid.ofRows
private theorem box12112_0_gram318_run0_eq : (box12112_0_gram310_right.bind (run row12112Orientation.signs 8 0x72857521513292715162653261326130)) = box12112_0_gram318_run0 := by decide +kernel

private theorem box12112_0_gram318_run : box12112_0_gram310_right.bind (run row12112Orientation.signs 8 0x72857521513292715162653261326130) = box12112_0_gram318_run0 :=
  box12112_0_gram318_run0_eq

private def box12112_0_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram318_run0 0 0 3 6 (82405307794004) false).map Grid.toRows)
private def box12112_0_gram318_left : Option (Grid 12) := box12112_0_gram318_leftRows.map Grid.ofRows
private theorem box12112_0_gram318_left_eq : splitChild? row12112Orientation.signs box12112_0_gram318_run0 0 0 3 6 (82405307794004) false = box12112_0_gram318_left := by decide +kernel

private def box12112_0_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram318_run0 0 0 3 6 (82405307794004) true).map Grid.toRows)
private def box12112_0_gram318_right : Option (Grid 12) := box12112_0_gram318_rightRows.map Grid.ofRows
private theorem box12112_0_gram318_right_eq : splitChild? row12112Orientation.signs box12112_0_gram318_run0 0 0 3 6 (82405307794004) true = box12112_0_gram318_right := by decide +kernel

private def box12112_0_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram318_left.bind (run row12112Orientation.signs 27 0x632161946432432142304296643240314321421042964031648043914031869093624391927190718673706393629162906261326032))).map Grid.toRows)
private def box12112_0_gram319_run0 : Option (Grid 12) := box12112_0_gram319_run0Rows.map Grid.ofRows
private theorem box12112_0_gram319_run0_eq : (box12112_0_gram318_left.bind (run row12112Orientation.signs 27 0x632161946432432142304296643240314321421042964031648043914031869093624391927190718673706393629162906261326032)) = box12112_0_gram319_run0 := by decide +kernel

private theorem box12112_0_gram319_run : box12112_0_gram318_left.bind (run row12112Orientation.signs 27 0x632161946432432142304296643240314321421042964031648043914031869093624391927190718673706393629162906261326032) = box12112_0_gram319_run0 :=
  box12112_0_gram319_run0_eq

def box12112_0_gram319 : Tree 12 := .close 27 0x632161946432432142304296643240314321421042964031648043914031869093624391927190718673706393629162906261326032
private theorem box12112_0_gram319_checked : box12112_0_gram319.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram318_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram319_run (by decide +kernel)

private def box12112_0_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram318_right.bind (run row12112Orientation.signs 32 0xb241b4214296b1a5b563b263b372b172b362b432432164304230b263b3724031432142104296b263b37264804031869043919071b120a194b263b06370638653936291629062653261326032))).map Grid.toRows)
private def box12112_0_gram320_run0 : Option (Grid 12) := box12112_0_gram320_run0Rows.map Grid.ofRows
private theorem box12112_0_gram320_run0_eq : (box12112_0_gram318_right.bind (run row12112Orientation.signs 32 0xb241b4214296b1a5b563b263b372b172b362b432432164304230b263b3724031432142104296b263b37264804031869043919071b120a194b263b06370638653936291629062653261326032)) = box12112_0_gram320_run0 := by decide +kernel

private def box12112_0_gram320_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram320_run0.bind (run row12112Orientation.signs 6 0xb241b4214296b1a5b563b263))).map Grid.toRows)
private def box12112_0_gram320_run32 : Option (Grid 12) := box12112_0_gram320_run32Rows.map Grid.ofRows
private theorem box12112_0_gram320_run32_eq : (box12112_0_gram320_run0.bind (run row12112Orientation.signs 6 0xb241b4214296b1a5b563b263)) = box12112_0_gram320_run32 := by decide +kernel

private theorem box12112_0_gram320_run : box12112_0_gram318_right.bind (run row12112Orientation.signs 38 0xb241b4214296b1a5b563b263b372b172b362b432432164304230b263b3724031432142104296b263b37264804031869043919071b120a194b263b06370638653936291629062653261326032) = box12112_0_gram320_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb241b4214296b1a5b563b263b372b172b362b432432164304230b263b3724031432142104296b263b37264804031869043919071b120a194b263b06370638653936291629062653261326032 box12112_0_gram320_run0_eq (box12112_0_gram320_run32_eq)

def box12112_0_gram320 : Tree 12 := .close 38 0xb241b4214296b1a5b563b263b372b172b362b432432164304230b263b3724031432142104296b263b37264804031869043919071b120a194b263b06370638653936291629062653261326032
private theorem box12112_0_gram320_checked : box12112_0_gram320.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram318_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram320_run (by decide +kernel)

def box12112_0_gram318 : Tree 12 := .split 8 0x72857521513292715162653261326130 3 6 (82405307794004) box12112_0_gram319 box12112_0_gram320
private theorem box12112_0_gram318_checked : box12112_0_gram318.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram310_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram318_run box12112_0_gram318_left_eq box12112_0_gram318_right_eq box12112_0_gram319_checked box12112_0_gram320_checked

def box12112_0_gram310 : Tree 12 := .split 20 0x32107283813282312130321081322130321082312130321021303210213032102130321072302130 3 6 (58091849134409) box12112_0_gram311 box12112_0_gram318
theorem box12112_0_gram310_checked : box12112_0_gram310.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram238_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram310_run box12112_0_gram310_left_eq box12112_0_gram310_right_eq box12112_0_gram311_checked box12112_0_gram318_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
