module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box14.Bounds

/-! # Gram checks for row 27679 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_14_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram47_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27679_14_gram153_run0 : Option (Grid 12) := box27679_14_gram153_run0Rows.map Grid.ofRows
private theorem box27679_14_gram153_run0_eq : (box27679_14_gram47_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_14_gram153_run0 := by decide +kernel

private theorem box27679_14_gram153_run : box27679_14_gram47_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_14_gram153_run0 :=
  box27679_14_gram153_run0_eq

private def box27679_14_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram153_run0 0 0 1 7 (-118251461499702) false).map Grid.toRows)
private def box27679_14_gram153_left : Option (Grid 12) := box27679_14_gram153_leftRows.map Grid.ofRows
private theorem box27679_14_gram153_left_eq : splitChild? row27679Orientation.signs box27679_14_gram153_run0 0 0 1 7 (-118251461499702) false = box27679_14_gram153_left := by decide +kernel

private def box27679_14_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram153_run0 0 0 1 7 (-118251461499702) true).map Grid.toRows)
private def box27679_14_gram153_right : Option (Grid 12) := box27679_14_gram153_rightRows.map Grid.ofRows
private theorem box27679_14_gram153_right_eq : splitChild? row27679Orientation.signs box27679_14_gram153_run0 0 0 1 7 (-118251461499702) true = box27679_14_gram153_right := by decide +kernel

private def box27679_14_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram153_left.bind (run row27679Orientation.signs 1 0x4173))).map Grid.toRows)
private def box27679_14_gram154_run0 : Option (Grid 12) := box27679_14_gram154_run0Rows.map Grid.ofRows
private theorem box27679_14_gram154_run0_eq : (box27679_14_gram153_left.bind (run row27679Orientation.signs 1 0x4173)) = box27679_14_gram154_run0 := by decide +kernel

private theorem box27679_14_gram154_run : box27679_14_gram153_left.bind (run row27679Orientation.signs 1 0x4173) = box27679_14_gram154_run0 :=
  box27679_14_gram154_run0_eq

def box27679_14_gram154 : Tree 12 := .close 1 0x4173
private theorem box27679_14_gram154_checked : box27679_14_gram154.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram153_left = true :=
  Tree.checkToFrom_close_eq box27679_14_gram154_run (by decide +kernel)

private theorem box27679_14_gram155_run : box27679_14_gram153_right.bind (run row27679Orientation.signs 0 0x0) = box27679_14_gram153_right :=
  run_from_zero row27679Orientation.signs 0 box27679_14_gram153_right

private def box27679_14_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram153_right 0 0 1 7 (-107344212822840) false).map Grid.toRows)
private def box27679_14_gram155_left : Option (Grid 12) := box27679_14_gram155_leftRows.map Grid.ofRows
private theorem box27679_14_gram155_left_eq : splitChild? row27679Orientation.signs box27679_14_gram153_right 0 0 1 7 (-107344212822840) false = box27679_14_gram155_left := by decide +kernel

private def box27679_14_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram153_right 0 0 1 7 (-107344212822840) true).map Grid.toRows)
private def box27679_14_gram155_right : Option (Grid 12) := box27679_14_gram155_rightRows.map Grid.ofRows
private theorem box27679_14_gram155_right_eq : splitChild? row27679Orientation.signs box27679_14_gram153_right 0 0 1 7 (-107344212822840) true = box27679_14_gram155_right := by decide +kernel

private def box27679_14_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram155_left.bind (run row27679Orientation.signs 1 0x4173))).map Grid.toRows)
private def box27679_14_gram156_run0 : Option (Grid 12) := box27679_14_gram156_run0Rows.map Grid.ofRows
private theorem box27679_14_gram156_run0_eq : (box27679_14_gram155_left.bind (run row27679Orientation.signs 1 0x4173)) = box27679_14_gram156_run0 := by decide +kernel

private theorem box27679_14_gram156_run : box27679_14_gram155_left.bind (run row27679Orientation.signs 1 0x4173) = box27679_14_gram156_run0 :=
  box27679_14_gram156_run0_eq

def box27679_14_gram156 : Tree 12 := .close 1 0x4173
private theorem box27679_14_gram156_checked : box27679_14_gram156.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram155_left = true :=
  Tree.checkToFrom_close_eq box27679_14_gram156_run (by decide +kernel)

private def box27679_14_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram155_right.bind (run row27679Orientation.signs 12 0x75a3b0839043804370314031a397a387b783974343717341))).map Grid.toRows)
private def box27679_14_gram157_run0 : Option (Grid 12) := box27679_14_gram157_run0Rows.map Grid.ofRows
private theorem box27679_14_gram157_run0_eq : (box27679_14_gram155_right.bind (run row27679Orientation.signs 12 0x75a3b0839043804370314031a397a387b783974343717341)) = box27679_14_gram157_run0 := by decide +kernel

private theorem box27679_14_gram157_run : box27679_14_gram155_right.bind (run row27679Orientation.signs 12 0x75a3b0839043804370314031a397a387b783974343717341) = box27679_14_gram157_run0 :=
  box27679_14_gram157_run0_eq

private def box27679_14_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram157_run0 0 0 3 4 (169802277744784) false).map Grid.toRows)
private def box27679_14_gram157_left : Option (Grid 12) := box27679_14_gram157_leftRows.map Grid.ofRows
private theorem box27679_14_gram157_left_eq : splitChild? row27679Orientation.signs box27679_14_gram157_run0 0 0 3 4 (169802277744784) false = box27679_14_gram157_left := by decide +kernel

private def box27679_14_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram157_run0 0 0 3 4 (169802277744784) true).map Grid.toRows)
private def box27679_14_gram157_right : Option (Grid 12) := box27679_14_gram157_rightRows.map Grid.ofRows
private theorem box27679_14_gram157_right_eq : splitChild? row27679Orientation.signs box27679_14_gram157_run0 0 0 3 4 (169802277744784) true = box27679_14_gram157_right := by decide +kernel

private def box27679_14_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram157_left.bind (run row27679Orientation.signs 32 0x75ba5296b58452737532957185715471537175ba5296b58452737532957185715471537175bab5a75296b584527375329571857154715371852175ba529652737532b57195715371b790b490b19075ba5296b08452737532b57195715371b790b49075ba529652737532b5719571b19075ba5296b584b0845273753295718571547153715431b790b49075ba5296b584b084527375329571857154715371b790b49075ba5296b584b0845273957185715471b790b49075bab084b571b790b490b190927075bab08482732173b57182719731b790b490b19032709740b084b1938193847398439743914390438043704354314031b490))).map Grid.toRows)
private def box27679_14_gram158_run0 : Option (Grid 12) := box27679_14_gram158_run0Rows.map Grid.ofRows
private theorem box27679_14_gram158_run0_eq : (box27679_14_gram157_left.bind (run row27679Orientation.signs 32 0x75ba5296b58452737532957185715471537175ba5296b58452737532957185715471537175bab5a75296b584527375329571857154715371852175ba529652737532b57195715371b790b490b19075ba5296b08452737532b57195715371b790b49075ba529652737532b5719571b19075ba5296b584b0845273753295718571547153715431b790b49075ba5296b584b084527375329571857154715371b790b49075ba5296b584b0845273957185715471b790b49075bab084b571b790b490b190927075bab08482732173b57182719731b790b490b19032709740b084b1938193847398439743914390438043704354314031b490)) = box27679_14_gram158_run0 := by decide +kernel

private def box27679_14_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram158_run0.bind (run row27679Orientation.signs 32 0x75ba5296b58452737532957185715471537175ba5296b58452737532957185715471537175bab5a75296b584527375329571857154715371852175ba529652737532b57195715371b790b490b19075ba5296b08452737532b57195715371b790b49075ba529652737532b5719571b19075ba5296b584b0845273753295718571547153715431b790b49075ba5296b584b084527375329571857154715371b790b49075ba5296b584b0845273957185715471b790b490))).map Grid.toRows)
private def box27679_14_gram158_run32 : Option (Grid 12) := box27679_14_gram158_run32Rows.map Grid.ofRows
private theorem box27679_14_gram158_run32_eq : (box27679_14_gram158_run0.bind (run row27679Orientation.signs 32 0x75ba5296b58452737532957185715471537175ba5296b58452737532957185715471537175bab5a75296b584527375329571857154715371852175ba529652737532b57195715371b790b490b19075ba5296b08452737532b57195715371b790b49075ba529652737532b5719571b19075ba5296b584b0845273753295718571547153715431b790b49075ba5296b584b084527375329571857154715371b790b49075ba5296b584b0845273957185715471b790b490)) = box27679_14_gram158_run32 := by decide +kernel

private def box27679_14_gram158_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram158_run32.bind (run row27679Orientation.signs 32 0x75ba5296b58452737532957185715471537175ba5296b58452737532957185715471537175bab5a75296b584527375329571857154715371852175ba529652737532b57195715371b790b490b19075ba5296b08452737532b57195715371b790b49075ba529652737532b5719571b19075ba5296b584))).map Grid.toRows)
private def box27679_14_gram158_run64 : Option (Grid 12) := box27679_14_gram158_run64Rows.map Grid.ofRows
private theorem box27679_14_gram158_run64_eq : (box27679_14_gram158_run32.bind (run row27679Orientation.signs 32 0x75ba5296b58452737532957185715471537175ba5296b58452737532957185715471537175bab5a75296b584527375329571857154715371852175ba529652737532b57195715371b790b490b19075ba5296b08452737532b57195715371b790b49075ba529652737532b5719571b19075ba5296b584)) = box27679_14_gram158_run64 := by decide +kernel

private def box27679_14_gram158_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram158_run64.bind (run row27679Orientation.signs 27 0x75ba5296b58452737532957185715471537175ba5296b58452737532957185715471537175bab5a75296b58452737532957185715471))).map Grid.toRows)
private def box27679_14_gram158_run96 : Option (Grid 12) := box27679_14_gram158_run96Rows.map Grid.ofRows
private theorem box27679_14_gram158_run96_eq : (box27679_14_gram158_run64.bind (run row27679Orientation.signs 27 0x75ba5296b58452737532957185715471537175ba5296b58452737532957185715471537175bab5a75296b58452737532957185715471)) = box27679_14_gram158_run96 := by decide +kernel

private theorem box27679_14_gram158_run : box27679_14_gram157_left.bind (run row27679Orientation.signs 123 0x75ba5296b58452737532957185715471537175ba5296b58452737532957185715471537175bab5a75296b584527375329571857154715371852175ba529652737532b57195715371b790b490b19075ba5296b08452737532b57195715371b790b49075ba529652737532b5719571b19075ba5296b584b0845273753295718571547153715431b790b49075ba5296b584b084527375329571857154715371b790b49075ba5296b584b0845273957185715471b790b49075bab084b571b790b490b190927075bab08482732173b57182719731b790b490b19032709740b084b1938193847398439743914390438043704354314031b490) = box27679_14_gram158_run96 :=
  run_from_eq row27679Orientation.signs 32 91 0x75ba5296b58452737532957185715471537175ba5296b58452737532957185715471537175bab5a75296b584527375329571857154715371852175ba529652737532b57195715371b790b490b19075ba5296b08452737532b57195715371b790b49075ba529652737532b5719571b19075ba5296b584b0845273753295718571547153715431b790b49075ba5296b584b084527375329571857154715371b790b49075ba5296b584b0845273957185715471b790b49075bab084b571b790b490b190927075bab08482732173b57182719731b790b490b19032709740b084b1938193847398439743914390438043704354314031b490 box27679_14_gram158_run0_eq (run_from_eq row27679Orientation.signs 32 59 0x75ba5296b58452737532957185715471537175ba5296b58452737532957185715471537175bab5a75296b584527375329571857154715371852175ba529652737532b57195715371b790b490b19075ba5296b08452737532b57195715371b790b49075ba529652737532b5719571b19075ba5296b584b0845273753295718571547153715431b790b49075ba5296b584b084527375329571857154715371b790b49075ba5296b584b0845273957185715471b790b490 box27679_14_gram158_run32_eq (run_from_eq row27679Orientation.signs 32 27 0x75ba5296b58452737532957185715471537175ba5296b58452737532957185715471537175bab5a75296b584527375329571857154715371852175ba529652737532b57195715371b790b490b19075ba5296b08452737532b57195715371b790b49075ba529652737532b5719571b19075ba5296b584 box27679_14_gram158_run64_eq (box27679_14_gram158_run96_eq)))

private def box27679_14_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram158_run96 0 0 1 7 (-101890588484409) false).map Grid.toRows)
private def box27679_14_gram158_left : Option (Grid 12) := box27679_14_gram158_leftRows.map Grid.ofRows
private theorem box27679_14_gram158_left_eq : splitChild? row27679Orientation.signs box27679_14_gram158_run96 0 0 1 7 (-101890588484409) false = box27679_14_gram158_left := by decide +kernel

private def box27679_14_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram158_run96 0 0 1 7 (-101890588484409) true).map Grid.toRows)
private def box27679_14_gram158_right : Option (Grid 12) := box27679_14_gram158_rightRows.map Grid.ofRows
private theorem box27679_14_gram158_right_eq : splitChild? row27679Orientation.signs box27679_14_gram158_run96 0 0 1 7 (-101890588484409) true = box27679_14_gram158_right := by decide +kernel

private def box27679_14_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram158_left.bind (run row27679Orientation.signs 16 0x75325321327075bab5a75296b584b79384739273957185715471734197317031))).map Grid.toRows)
private def box27679_14_gram159_run0 : Option (Grid 12) := box27679_14_gram159_run0Rows.map Grid.ofRows
private theorem box27679_14_gram159_run0_eq : (box27679_14_gram158_left.bind (run row27679Orientation.signs 16 0x75325321327075bab5a75296b584b79384739273957185715471734197317031)) = box27679_14_gram159_run0 := by decide +kernel

private theorem box27679_14_gram159_run : box27679_14_gram158_left.bind (run row27679Orientation.signs 16 0x75325321327075bab5a75296b584b79384739273957185715471734197317031) = box27679_14_gram159_run0 :=
  box27679_14_gram159_run0_eq

def box27679_14_gram159 : Tree 12 := .close 16 0x75325321327075bab5a75296b584b79384739273957185715471734197317031
private theorem box27679_14_gram159_checked : box27679_14_gram159.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram158_left = true :=
  Tree.checkToFrom_close_eq box27679_14_gram159_run (by decide +kernel)

private def box27679_14_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram158_right.bind (run row27679Orientation.signs 19 0x73525371327075bab5a75296b584847392735273974375329571857154715371734197317031))).map Grid.toRows)
private def box27679_14_gram160_run0 : Option (Grid 12) := box27679_14_gram160_run0Rows.map Grid.ofRows
private theorem box27679_14_gram160_run0_eq : (box27679_14_gram158_right.bind (run row27679Orientation.signs 19 0x73525371327075bab5a75296b584847392735273974375329571857154715371734197317031)) = box27679_14_gram160_run0 := by decide +kernel

private theorem box27679_14_gram160_run : box27679_14_gram158_right.bind (run row27679Orientation.signs 19 0x73525371327075bab5a75296b584847392735273974375329571857154715371734197317031) = box27679_14_gram160_run0 :=
  box27679_14_gram160_run0_eq

def box27679_14_gram160 : Tree 12 := .close 19 0x73525371327075bab5a75296b584847392735273974375329571857154715371734197317031
private theorem box27679_14_gram160_checked : box27679_14_gram160.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram158_right = true :=
  Tree.checkToFrom_close_eq box27679_14_gram160_run (by decide +kernel)

def box27679_14_gram158 : Tree 12 := .split 123 0x75ba5296b58452737532957185715471537175ba5296b58452737532957185715471537175bab5a75296b584527375329571857154715371852175ba529652737532b57195715371b790b490b19075ba5296b08452737532b57195715371b790b49075ba529652737532b5719571b19075ba5296b584b0845273753295718571547153715431b790b49075ba5296b584b084527375329571857154715371b790b49075ba5296b584b0845273957185715471b790b49075bab084b571b790b490b190927075bab08482732173b57182719731b790b490b19032709740b084b1938193847398439743914390438043704354314031b490 1 7 (-101890588484409) box27679_14_gram159 box27679_14_gram160
private theorem box27679_14_gram158_checked : box27679_14_gram158.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram157_left = true :=
  Tree.checkToFrom_split_eq box27679_14_gram158_run box27679_14_gram158_left_eq box27679_14_gram158_right_eq box27679_14_gram159_checked box27679_14_gram160_checked

private def box27679_14_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram157_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_14_gram161_run0 : Option (Grid 12) := box27679_14_gram161_run0Rows.map Grid.ofRows
private theorem box27679_14_gram161_run0_eq : (box27679_14_gram157_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_14_gram161_run0 := by decide +kernel

private theorem box27679_14_gram161_run : box27679_14_gram157_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_14_gram161_run0 :=
  box27679_14_gram161_run0_eq

def box27679_14_gram161 : Tree 12 := .close 1 0x7043
private theorem box27679_14_gram161_checked : box27679_14_gram161.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram157_right = true :=
  Tree.checkToFrom_close_eq box27679_14_gram161_run (by decide +kernel)

def box27679_14_gram157 : Tree 12 := .split 12 0x75a3b0839043804370314031a397a387b783974343717341 3 4 (169802277744784) box27679_14_gram158 box27679_14_gram161
private theorem box27679_14_gram157_checked : box27679_14_gram157.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram155_right = true :=
  Tree.checkToFrom_split_eq box27679_14_gram157_run box27679_14_gram157_left_eq box27679_14_gram157_right_eq box27679_14_gram158_checked box27679_14_gram161_checked

def box27679_14_gram155 : Tree 12 := .split 0 0x0 1 7 (-107344212822840) box27679_14_gram156 box27679_14_gram157
private theorem box27679_14_gram155_checked : box27679_14_gram155.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram153_right = true :=
  Tree.checkToFrom_split_eq box27679_14_gram155_run box27679_14_gram155_left_eq box27679_14_gram155_right_eq box27679_14_gram156_checked box27679_14_gram157_checked

def box27679_14_gram153 : Tree 12 := .split 1 0xb384 1 7 (-118251461499702) box27679_14_gram154 box27679_14_gram155
theorem box27679_14_gram153_checked : box27679_14_gram153.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram47_right = true :=
  Tree.checkToFrom_split_eq box27679_14_gram153_run box27679_14_gram153_left_eq box27679_14_gram153_right_eq box27679_14_gram154_checked box27679_14_gram155_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
