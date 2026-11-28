module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_14_gram690_run : box27686_14_gram689_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram689_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram689_left

private def box27686_14_gram690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram689_left 0 0 1 7 (-44323107843747) false).map Grid.toRows)
private def box27686_14_gram690_left : Option (Grid 12) := box27686_14_gram690_leftRows.map Grid.ofRows
private theorem box27686_14_gram690_left_eq : splitChild? row27686Orientation.signs box27686_14_gram689_left 0 0 1 7 (-44323107843747) false = box27686_14_gram690_left := by decide +kernel

private def box27686_14_gram690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram689_left 0 0 1 7 (-44323107843747) true).map Grid.toRows)
private def box27686_14_gram690_right : Option (Grid 12) := box27686_14_gram690_rightRows.map Grid.ofRows
private theorem box27686_14_gram690_right_eq : splitChild? row27686Orientation.signs box27686_14_gram689_left 0 0 1 7 (-44323107843747) true = box27686_14_gram690_right := by decide +kernel

private def box27686_14_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram690_left.bind (run row27686Orientation.signs 20 0x8174817387a18490819391734081903184909180981091749783983084a78493807387a1a4717031))).map Grid.toRows)
private def box27686_14_gram691_run0 : Option (Grid 12) := box27686_14_gram691_run0Rows.map Grid.ofRows
private theorem box27686_14_gram691_run0_eq : (box27686_14_gram690_left.bind (run row27686Orientation.signs 20 0x8174817387a18490819391734081903184909180981091749783983084a78493807387a1a4717031)) = box27686_14_gram691_run0 := by decide +kernel

private theorem box27686_14_gram691_run : box27686_14_gram690_left.bind (run row27686Orientation.signs 20 0x8174817387a18490819391734081903184909180981091749783983084a78493807387a1a4717031) = box27686_14_gram691_run0 :=
  box27686_14_gram691_run0_eq

def box27686_14_gram691 : Tree 12 := .close 20 0x8174817387a18490819391734081903184909180981091749783983084a78493807387a1a4717031
private theorem box27686_14_gram691_checked : box27686_14_gram691.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram690_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram691_run (by decide +kernel)

private def box27686_14_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram690_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_14_gram692_run0 : Option (Grid 12) := box27686_14_gram692_run0Rows.map Grid.ofRows
private theorem box27686_14_gram692_run0_eq : (box27686_14_gram690_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_14_gram692_run0 := by decide +kernel

private theorem box27686_14_gram692_run : box27686_14_gram690_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_14_gram692_run0 :=
  box27686_14_gram692_run0_eq

private def box27686_14_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram692_run0 0 0 1 10 (44323107843746) false).map Grid.toRows)
private def box27686_14_gram692_left : Option (Grid 12) := box27686_14_gram692_leftRows.map Grid.ofRows
private theorem box27686_14_gram692_left_eq : splitChild? row27686Orientation.signs box27686_14_gram692_run0 0 0 1 10 (44323107843746) false = box27686_14_gram692_left := by decide +kernel

private def box27686_14_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram692_run0 0 0 1 10 (44323107843746) true).map Grid.toRows)
private def box27686_14_gram692_right : Option (Grid 12) := box27686_14_gram692_rightRows.map Grid.ofRows
private theorem box27686_14_gram692_right_eq : splitChild? row27686Orientation.signs box27686_14_gram692_run0 0 0 1 10 (44323107843746) true = box27686_14_gram692_right := by decide +kernel

private def box27686_14_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram692_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_14_gram693_run0 : Option (Grid 12) := box27686_14_gram693_run0Rows.map Grid.ofRows
private theorem box27686_14_gram693_run0_eq : (box27686_14_gram692_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_14_gram693_run0 := by decide +kernel

private theorem box27686_14_gram693_run : box27686_14_gram692_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_14_gram693_run0 :=
  box27686_14_gram693_run0_eq

private def box27686_14_gram693_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram693_run0 0 0 3 7 (74934844523091) false).map Grid.toRows)
private def box27686_14_gram693_left : Option (Grid 12) := box27686_14_gram693_leftRows.map Grid.ofRows
private theorem box27686_14_gram693_left_eq : splitChild? row27686Orientation.signs box27686_14_gram693_run0 0 0 3 7 (74934844523091) false = box27686_14_gram693_left := by decide +kernel

private def box27686_14_gram693_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram693_run0 0 0 3 7 (74934844523091) true).map Grid.toRows)
private def box27686_14_gram693_right : Option (Grid 12) := box27686_14_gram693_rightRows.map Grid.ofRows
private theorem box27686_14_gram693_right_eq : splitChild? row27686Orientation.signs box27686_14_gram693_run0 0 0 3 7 (74934844523091) true = box27686_14_gram693_right := by decide +kernel

private def box27686_14_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram693_left.bind (run row27686Orientation.signs 23 0x637284903210765363724081849098302130321084a78173217380737653637287a1213032108173217370313270))).map Grid.toRows)
private def box27686_14_gram694_run0 : Option (Grid 12) := box27686_14_gram694_run0Rows.map Grid.ofRows
private theorem box27686_14_gram694_run0_eq : (box27686_14_gram693_left.bind (run row27686Orientation.signs 23 0x637284903210765363724081849098302130321084a78173217380737653637287a1213032108173217370313270)) = box27686_14_gram694_run0 := by decide +kernel

private theorem box27686_14_gram694_run : box27686_14_gram693_left.bind (run row27686Orientation.signs 23 0x637284903210765363724081849098302130321084a78173217380737653637287a1213032108173217370313270) = box27686_14_gram694_run0 :=
  box27686_14_gram694_run0_eq

private def box27686_14_gram694_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram694_run0 0 0 1 7 (-32734854658264) false).map Grid.toRows)
private def box27686_14_gram694_left : Option (Grid 12) := box27686_14_gram694_leftRows.map Grid.ofRows
private theorem box27686_14_gram694_left_eq : splitChild? row27686Orientation.signs box27686_14_gram694_run0 0 0 1 7 (-32734854658264) false = box27686_14_gram694_left := by decide +kernel

private def box27686_14_gram694_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram694_run0 0 0 1 7 (-32734854658264) true).map Grid.toRows)
private def box27686_14_gram694_right : Option (Grid 12) := box27686_14_gram694_rightRows.map Grid.ofRows
private theorem box27686_14_gram694_right_eq : splitChild? row27686Orientation.signs box27686_14_gram694_run0 0 0 1 7 (-32734854658264) true = box27686_14_gram694_right := by decide +kernel

private def box27686_14_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram694_left.bind (run row27686Orientation.signs 9 0x9174978391839173817387a1981091749783))).map Grid.toRows)
private def box27686_14_gram695_run0 : Option (Grid 12) := box27686_14_gram695_run0Rows.map Grid.ofRows
private theorem box27686_14_gram695_run0_eq : (box27686_14_gram694_left.bind (run row27686Orientation.signs 9 0x9174978391839173817387a1981091749783)) = box27686_14_gram695_run0 := by decide +kernel

private theorem box27686_14_gram695_run : box27686_14_gram694_left.bind (run row27686Orientation.signs 9 0x9174978391839173817387a1981091749783) = box27686_14_gram695_run0 :=
  box27686_14_gram695_run0_eq

def box27686_14_gram695 : Tree 12 := .close 9 0x9174978391839173817387a1981091749783
private theorem box27686_14_gram695_checked : box27686_14_gram695.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram694_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram695_run (by decide +kernel)

private def box27686_14_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram694_right.bind (run row27686Orientation.signs 32 0x32103287218782b6b27686736372763287a1b781213032106387b1848173637276328490984086402130321063a864a5b1838073a653637287a14081864021303210b3a864a5b783817321738073a653607287a184a1a4715471a3715371407175417031))).map Grid.toRows)
private def box27686_14_gram696_run0 : Option (Grid 12) := box27686_14_gram696_run0Rows.map Grid.ofRows
private theorem box27686_14_gram696_run0_eq : (box27686_14_gram694_right.bind (run row27686Orientation.signs 32 0x32103287218782b6b27686736372763287a1b781213032106387b1848173637276328490984086402130321063a864a5b1838073a653637287a14081864021303210b3a864a5b783817321738073a653607287a184a1a4715471a3715371407175417031)) = box27686_14_gram696_run0 := by decide +kernel

private def box27686_14_gram696_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram696_run0.bind (run row27686Orientation.signs 18 0x32103287218782b6b27686736372763287a1b781213032106387b1848173637276328490))).map Grid.toRows)
private def box27686_14_gram696_run32 : Option (Grid 12) := box27686_14_gram696_run32Rows.map Grid.ofRows
private theorem box27686_14_gram696_run32_eq : (box27686_14_gram696_run0.bind (run row27686Orientation.signs 18 0x32103287218782b6b27686736372763287a1b781213032106387b1848173637276328490)) = box27686_14_gram696_run32 := by decide +kernel

private theorem box27686_14_gram696_run : box27686_14_gram694_right.bind (run row27686Orientation.signs 50 0x32103287218782b6b27686736372763287a1b781213032106387b1848173637276328490984086402130321063a864a5b1838073a653637287a14081864021303210b3a864a5b783817321738073a653607287a184a1a4715471a3715371407175417031) = box27686_14_gram696_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x32103287218782b6b27686736372763287a1b781213032106387b1848173637276328490984086402130321063a864a5b1838073a653637287a14081864021303210b3a864a5b783817321738073a653607287a184a1a4715471a3715371407175417031 box27686_14_gram696_run0_eq (box27686_14_gram696_run32_eq)

def box27686_14_gram696 : Tree 12 := .close 50 0x32103287218782b6b27686736372763287a1b781213032106387b1848173637276328490984086402130321063a864a5b1838073a653637287a14081864021303210b3a864a5b783817321738073a653607287a184a1a4715471a3715371407175417031
private theorem box27686_14_gram696_checked : box27686_14_gram696.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram694_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram696_run (by decide +kernel)

def box27686_14_gram694 : Tree 12 := .split 23 0x637284903210765363724081849098302130321084a78173217380737653637287a1213032108173217370313270 1 7 (-32734854658264) box27686_14_gram695 box27686_14_gram696
private theorem box27686_14_gram694_checked : box27686_14_gram694.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram693_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram694_run box27686_14_gram694_left_eq box27686_14_gram694_right_eq box27686_14_gram695_checked box27686_14_gram696_checked

private def box27686_14_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram693_right.bind (run row27686Orientation.signs 9 0x63729830817380737653637287a132707031))).map Grid.toRows)
private def box27686_14_gram697_run0 : Option (Grid 12) := box27686_14_gram697_run0Rows.map Grid.ofRows
private theorem box27686_14_gram697_run0_eq : (box27686_14_gram693_right.bind (run row27686Orientation.signs 9 0x63729830817380737653637287a132707031)) = box27686_14_gram697_run0 := by decide +kernel

private theorem box27686_14_gram697_run : box27686_14_gram693_right.bind (run row27686Orientation.signs 9 0x63729830817380737653637287a132707031) = box27686_14_gram697_run0 :=
  box27686_14_gram697_run0_eq

private def box27686_14_gram697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram697_run0 0 0 1 7 (-32734854658264) false).map Grid.toRows)
private def box27686_14_gram697_left : Option (Grid 12) := box27686_14_gram697_leftRows.map Grid.ofRows
private theorem box27686_14_gram697_left_eq : splitChild? row27686Orientation.signs box27686_14_gram697_run0 0 0 1 7 (-32734854658264) false = box27686_14_gram697_left := by decide +kernel

private def box27686_14_gram697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram697_run0 0 0 1 7 (-32734854658264) true).map Grid.toRows)
private def box27686_14_gram697_right : Option (Grid 12) := box27686_14_gram697_rightRows.map Grid.ofRows
private theorem box27686_14_gram697_right_eq : splitChild? row27686Orientation.signs box27686_14_gram697_run0 0 0 1 7 (-32734854658264) true = box27686_14_gram697_right := by decide +kernel

private def box27686_14_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram697_left.bind (run row27686Orientation.signs 12 0x917497839183817387a19180981091749783817380737031))).map Grid.toRows)
private def box27686_14_gram698_run0 : Option (Grid 12) := box27686_14_gram698_run0Rows.map Grid.ofRows
private theorem box27686_14_gram698_run0_eq : (box27686_14_gram697_left.bind (run row27686Orientation.signs 12 0x917497839183817387a19180981091749783817380737031)) = box27686_14_gram698_run0 := by decide +kernel

private theorem box27686_14_gram698_run : box27686_14_gram697_left.bind (run row27686Orientation.signs 12 0x917497839183817387a19180981091749783817380737031) = box27686_14_gram698_run0 :=
  box27686_14_gram698_run0_eq

def box27686_14_gram698 : Tree 12 := .close 12 0x917497839183817387a19180981091749783817380737031
private theorem box27686_14_gram698_checked : box27686_14_gram698.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram697_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram698_run (by decide +kernel)

private def box27686_14_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram697_right.bind (run row27686Orientation.signs 32 0x32103287218782b6b28582735263b2538541849032106387218782b6b5865286b253763263708640321063876087b586528664a5a65360727632637086402130321063a8608764a58573827352738073a6537653607287a184a140815371854175418490637086402130321064a5817321738073a65376536372607287a184a15471537184903270b3a884a78173765387a175a1a471a3715371407175417031))).map Grid.toRows)
private def box27686_14_gram699_run0 : Option (Grid 12) := box27686_14_gram699_run0Rows.map Grid.ofRows
private theorem box27686_14_gram699_run0_eq : (box27686_14_gram697_right.bind (run row27686Orientation.signs 32 0x32103287218782b6b28582735263b2538541849032106387218782b6b5865286b253763263708640321063876087b586528664a5a65360727632637086402130321063a8608764a58573827352738073a6537653607287a184a140815371854175418490637086402130321064a5817321738073a65376536372607287a184a15471537184903270b3a884a78173765387a175a1a471a3715371407175417031)) = box27686_14_gram699_run0 := by decide +kernel

private def box27686_14_gram699_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram699_run0.bind (run row27686Orientation.signs 32 0x32103287218782b6b28582735263b2538541849032106387218782b6b5865286b253763263708640321063876087b586528664a5a65360727632637086402130321063a8608764a58573827352738073a6537653607287a184a1408153718541))).map Grid.toRows)
private def box27686_14_gram699_run32 : Option (Grid 12) := box27686_14_gram699_run32Rows.map Grid.ofRows
private theorem box27686_14_gram699_run32_eq : (box27686_14_gram699_run0.bind (run row27686Orientation.signs 32 0x32103287218782b6b28582735263b2538541849032106387218782b6b5865286b253763263708640321063876087b586528664a5a65360727632637086402130321063a8608764a58573827352738073a6537653607287a184a1408153718541)) = box27686_14_gram699_run32 := by decide +kernel

private def box27686_14_gram699_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram699_run32.bind (run row27686Orientation.signs 16 0x32103287218782b6b28582735263b2538541849032106387218782b6b5865286))).map Grid.toRows)
private def box27686_14_gram699_run64 : Option (Grid 12) := box27686_14_gram699_run64Rows.map Grid.ofRows
private theorem box27686_14_gram699_run64_eq : (box27686_14_gram699_run32.bind (run row27686Orientation.signs 16 0x32103287218782b6b28582735263b2538541849032106387218782b6b5865286)) = box27686_14_gram699_run64 := by decide +kernel

private theorem box27686_14_gram699_run : box27686_14_gram697_right.bind (run row27686Orientation.signs 80 0x32103287218782b6b28582735263b2538541849032106387218782b6b5865286b253763263708640321063876087b586528664a5a65360727632637086402130321063a8608764a58573827352738073a6537653607287a184a140815371854175418490637086402130321064a5817321738073a65376536372607287a184a15471537184903270b3a884a78173765387a175a1a471a3715371407175417031) = box27686_14_gram699_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0x32103287218782b6b28582735263b2538541849032106387218782b6b5865286b253763263708640321063876087b586528664a5a65360727632637086402130321063a8608764a58573827352738073a6537653607287a184a140815371854175418490637086402130321064a5817321738073a65376536372607287a184a15471537184903270b3a884a78173765387a175a1a471a3715371407175417031 box27686_14_gram699_run0_eq (run_from_eq row27686Orientation.signs 32 16 0x32103287218782b6b28582735263b2538541849032106387218782b6b5865286b253763263708640321063876087b586528664a5a65360727632637086402130321063a8608764a58573827352738073a6537653607287a184a1408153718541 box27686_14_gram699_run32_eq (box27686_14_gram699_run64_eq))

def box27686_14_gram699 : Tree 12 := .close 80 0x32103287218782b6b28582735263b2538541849032106387218782b6b5865286b253763263708640321063876087b586528664a5a65360727632637086402130321063a8608764a58573827352738073a6537653607287a184a140815371854175418490637086402130321064a5817321738073a65376536372607287a184a15471537184903270b3a884a78173765387a175a1a471a3715371407175417031
private theorem box27686_14_gram699_checked : box27686_14_gram699.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram697_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram699_run (by decide +kernel)

def box27686_14_gram697 : Tree 12 := .split 9 0x63729830817380737653637287a132707031 1 7 (-32734854658264) box27686_14_gram698 box27686_14_gram699
private theorem box27686_14_gram697_checked : box27686_14_gram697.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram693_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram697_run box27686_14_gram697_left_eq box27686_14_gram697_right_eq box27686_14_gram698_checked box27686_14_gram699_checked

def box27686_14_gram693 : Tree 12 := .split 2 0x75a1a471 3 7 (74934844523091) box27686_14_gram694 box27686_14_gram697
private theorem box27686_14_gram693_checked : box27686_14_gram693.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram692_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram693_run box27686_14_gram693_left_eq box27686_14_gram693_right_eq box27686_14_gram694_checked box27686_14_gram697_checked

private theorem box27686_14_gram700_run : box27686_14_gram692_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram692_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram692_right

private def box27686_14_gram700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram692_right 0 0 3 7 (74934844523091) false).map Grid.toRows)
private def box27686_14_gram700_left : Option (Grid 12) := box27686_14_gram700_leftRows.map Grid.ofRows
private theorem box27686_14_gram700_left_eq : splitChild? row27686Orientation.signs box27686_14_gram692_right 0 0 3 7 (74934844523091) false = box27686_14_gram700_left := by decide +kernel

private def box27686_14_gram700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram692_right 0 0 3 7 (74934844523091) true).map Grid.toRows)
private def box27686_14_gram700_right : Option (Grid 12) := box27686_14_gram700_rightRows.map Grid.ofRows
private theorem box27686_14_gram700_right_eq : splitChild? row27686Orientation.signs box27686_14_gram692_right 0 0 3 7 (74934844523091) true = box27686_14_gram700_right := by decide +kernel

private def box27686_14_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram700_left.bind (run row27686Orientation.signs 9 0x321097839830807387a18173217370313270))).map Grid.toRows)
private def box27686_14_gram701_run0 : Option (Grid 12) := box27686_14_gram701_run0Rows.map Grid.ofRows
private theorem box27686_14_gram701_run0_eq : (box27686_14_gram700_left.bind (run row27686Orientation.signs 9 0x321097839830807387a18173217370313270)) = box27686_14_gram701_run0 := by decide +kernel

private theorem box27686_14_gram701_run : box27686_14_gram700_left.bind (run row27686Orientation.signs 9 0x321097839830807387a18173217370313270) = box27686_14_gram701_run0 :=
  box27686_14_gram701_run0_eq

private def box27686_14_gram701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram701_run0 0 0 1 7 (-32734854658264) false).map Grid.toRows)
private def box27686_14_gram701_left : Option (Grid 12) := box27686_14_gram701_leftRows.map Grid.ofRows
private theorem box27686_14_gram701_left_eq : splitChild? row27686Orientation.signs box27686_14_gram701_run0 0 0 1 7 (-32734854658264) false = box27686_14_gram701_left := by decide +kernel

private def box27686_14_gram701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram701_run0 0 0 1 7 (-32734854658264) true).map Grid.toRows)
private def box27686_14_gram701_right : Option (Grid 12) := box27686_14_gram701_rightRows.map Grid.ofRows
private theorem box27686_14_gram701_right_eq : splitChild? row27686Orientation.signs box27686_14_gram701_run0 0 0 1 7 (-32734854658264) true = box27686_14_gram701_right := by decide +kernel

private def box27686_14_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram701_left.bind (run row27686Orientation.signs 32 0x87418490984071948193978391838173807387a1809140819871847187419731903191748493819397838173807387a184a19871437184a743a791749173a471a3717031))).map Grid.toRows)
private def box27686_14_gram702_run0 : Option (Grid 12) := box27686_14_gram702_run0Rows.map Grid.ofRows
private theorem box27686_14_gram702_run0_eq : (box27686_14_gram701_left.bind (run row27686Orientation.signs 32 0x87418490984071948193978391838173807387a1809140819871847187419731903191748493819397838173807387a184a19871437184a743a791749173a471a3717031)) = box27686_14_gram702_run0 := by decide +kernel

private def box27686_14_gram702_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram702_run0.bind (run row27686Orientation.signs 2 0x87418490))).map Grid.toRows)
private def box27686_14_gram702_run32 : Option (Grid 12) := box27686_14_gram702_run32Rows.map Grid.ofRows
private theorem box27686_14_gram702_run32_eq : (box27686_14_gram702_run0.bind (run row27686Orientation.signs 2 0x87418490)) = box27686_14_gram702_run32 := by decide +kernel

private theorem box27686_14_gram702_run : box27686_14_gram701_left.bind (run row27686Orientation.signs 34 0x87418490984071948193978391838173807387a1809140819871847187419731903191748493819397838173807387a184a19871437184a743a791749173a471a3717031) = box27686_14_gram702_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x87418490984071948193978391838173807387a1809140819871847187419731903191748493819397838173807387a184a19871437184a743a791749173a471a3717031 box27686_14_gram702_run0_eq (box27686_14_gram702_run32_eq)

def box27686_14_gram702 : Tree 12 := .close 34 0x87418490984071948193978391838173807387a1809140819871847187419731903191748493819397838173807387a184a19871437184a743a791749173a471a3717031
private theorem box27686_14_gram702_checked : box27686_14_gram702.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram701_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram702_run (by decide +kernel)

private def box27686_14_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram701_right.bind (run row27686Orientation.signs 16 0x63728571321076536372213032107653537121306320321081732173607275a1))).map Grid.toRows)
private def box27686_14_gram703_run0 : Option (Grid 12) := box27686_14_gram703_run0Rows.map Grid.ofRows
private theorem box27686_14_gram703_run0_eq : (box27686_14_gram701_right.bind (run row27686Orientation.signs 16 0x63728571321076536372213032107653537121306320321081732173607275a1)) = box27686_14_gram703_run0 := by decide +kernel

private theorem box27686_14_gram703_run : box27686_14_gram701_right.bind (run row27686Orientation.signs 16 0x63728571321076536372213032107653537121306320321081732173607275a1) = box27686_14_gram703_run0 :=
  box27686_14_gram703_run0_eq

private def box27686_14_gram703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram703_run0 0 0 1 10 (55911361029229) false).map Grid.toRows)
private def box27686_14_gram703_left : Option (Grid 12) := box27686_14_gram703_leftRows.map Grid.ofRows
private theorem box27686_14_gram703_left_eq : splitChild? row27686Orientation.signs box27686_14_gram703_run0 0 0 1 10 (55911361029229) false = box27686_14_gram703_left := by decide +kernel

private def box27686_14_gram703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram703_run0 0 0 1 10 (55911361029229) true).map Grid.toRows)
private def box27686_14_gram703_right : Option (Grid 12) := box27686_14_gram703_rightRows.map Grid.ofRows
private theorem box27686_14_gram703_right_eq : splitChild? row27686Orientation.signs box27686_14_gram703_run0 0 0 1 10 (55911361029229) true = box27686_14_gram703_right := by decide +kernel

private def box27686_14_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram703_left.bind (run row27686Orientation.signs 23 0x8562865285a1528682658673827352736352763287a1537163a886a5a685857352738173a65387a185a175a1a371))).map Grid.toRows)
private def box27686_14_gram704_run0 : Option (Grid 12) := box27686_14_gram704_run0Rows.map Grid.ofRows
private theorem box27686_14_gram704_run0_eq : (box27686_14_gram703_left.bind (run row27686Orientation.signs 23 0x8562865285a1528682658673827352736352763287a1537163a886a5a685857352738173a65387a185a175a1a371)) = box27686_14_gram704_run0 := by decide +kernel

private theorem box27686_14_gram704_run : box27686_14_gram703_left.bind (run row27686Orientation.signs 23 0x8562865285a1528682658673827352736352763287a1537163a886a5a685857352738173a65387a185a175a1a371) = box27686_14_gram704_run0 :=
  box27686_14_gram704_run0_eq

def box27686_14_gram704 : Tree 12 := .close 23 0x8562865285a1528682658673827352736352763287a1537163a886a5a685857352738173a65387a185a175a1a371
private theorem box27686_14_gram704_checked : box27686_14_gram704.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram703_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram704_run (by decide +kernel)

private def box27686_14_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram703_right.bind (run row27686Orientation.signs 18 0x8562865252868265867382735273635276326371537161a5a6858573527387a185a175a1))).map Grid.toRows)
private def box27686_14_gram705_run0 : Option (Grid 12) := box27686_14_gram705_run0Rows.map Grid.ofRows
private theorem box27686_14_gram705_run0_eq : (box27686_14_gram703_right.bind (run row27686Orientation.signs 18 0x8562865252868265867382735273635276326371537161a5a6858573527387a185a175a1)) = box27686_14_gram705_run0 := by decide +kernel

private theorem box27686_14_gram705_run : box27686_14_gram703_right.bind (run row27686Orientation.signs 18 0x8562865252868265867382735273635276326371537161a5a6858573527387a185a175a1) = box27686_14_gram705_run0 :=
  box27686_14_gram705_run0_eq

def box27686_14_gram705 : Tree 12 := .close 18 0x8562865252868265867382735273635276326371537161a5a6858573527387a185a175a1
private theorem box27686_14_gram705_checked : box27686_14_gram705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram703_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram705_run (by decide +kernel)

def box27686_14_gram703 : Tree 12 := .split 16 0x63728571321076536372213032107653537121306320321081732173607275a1 1 10 (55911361029229) box27686_14_gram704 box27686_14_gram705
private theorem box27686_14_gram703_checked : box27686_14_gram703.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram701_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram703_run box27686_14_gram703_left_eq box27686_14_gram703_right_eq box27686_14_gram704_checked box27686_14_gram705_checked

def box27686_14_gram701 : Tree 12 := .split 9 0x321097839830807387a18173217370313270 1 7 (-32734854658264) box27686_14_gram702 box27686_14_gram703
private theorem box27686_14_gram701_checked : box27686_14_gram701.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram700_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram701_run box27686_14_gram701_left_eq box27686_14_gram701_right_eq box27686_14_gram702_checked box27686_14_gram703_checked

private def box27686_14_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram700_right.bind (run row27686Orientation.signs 4 0x9783983080737031))).map Grid.toRows)
private def box27686_14_gram706_run0 : Option (Grid 12) := box27686_14_gram706_run0Rows.map Grid.ofRows
private theorem box27686_14_gram706_run0_eq : (box27686_14_gram700_right.bind (run row27686Orientation.signs 4 0x9783983080737031)) = box27686_14_gram706_run0 := by decide +kernel

private theorem box27686_14_gram706_run : box27686_14_gram700_right.bind (run row27686Orientation.signs 4 0x9783983080737031) = box27686_14_gram706_run0 :=
  box27686_14_gram706_run0_eq

private def box27686_14_gram706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram706_run0 0 0 1 7 (-32734854658264) false).map Grid.toRows)
private def box27686_14_gram706_left : Option (Grid 12) := box27686_14_gram706_leftRows.map Grid.ofRows
private theorem box27686_14_gram706_left_eq : splitChild? row27686Orientation.signs box27686_14_gram706_run0 0 0 1 7 (-32734854658264) false = box27686_14_gram706_left := by decide +kernel

private def box27686_14_gram706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram706_run0 0 0 1 7 (-32734854658264) true).map Grid.toRows)
private def box27686_14_gram706_right : Option (Grid 12) := box27686_14_gram706_rightRows.map Grid.ofRows
private theorem box27686_14_gram706_right_eq : splitChild? row27686Orientation.signs box27686_14_gram706_run0 0 0 1 7 (-32734854658264) true = box27686_14_gram706_right := by decide +kernel

private def box27686_14_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram706_left.bind (run row27686Orientation.signs 15 0x917497839183817387a198718731819391839871973191749173817387a1))).map Grid.toRows)
private def box27686_14_gram707_run0 : Option (Grid 12) := box27686_14_gram707_run0Rows.map Grid.ofRows
private theorem box27686_14_gram707_run0_eq : (box27686_14_gram706_left.bind (run row27686Orientation.signs 15 0x917497839183817387a198718731819391839871973191749173817387a1)) = box27686_14_gram707_run0 := by decide +kernel

private theorem box27686_14_gram707_run : box27686_14_gram706_left.bind (run row27686Orientation.signs 15 0x917497839183817387a198718731819391839871973191749173817387a1) = box27686_14_gram707_run0 :=
  box27686_14_gram707_run0_eq

def box27686_14_gram707 : Tree 12 := .close 15 0x917497839183817387a198718731819391839871973191749173817387a1
private theorem box27686_14_gram707_checked : box27686_14_gram707.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram706_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram707_run (by decide +kernel)

private def box27686_14_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram706_right.bind (run row27686Orientation.signs 16 0x60723210213032102130817321737653637287a185713270817375a140717031))).map Grid.toRows)
private def box27686_14_gram708_run0 : Option (Grid 12) := box27686_14_gram708_run0Rows.map Grid.ofRows
private theorem box27686_14_gram708_run0_eq : (box27686_14_gram706_right.bind (run row27686Orientation.signs 16 0x60723210213032102130817321737653637287a185713270817375a140717031)) = box27686_14_gram708_run0 := by decide +kernel

private theorem box27686_14_gram708_run : box27686_14_gram706_right.bind (run row27686Orientation.signs 16 0x60723210213032102130817321737653637287a185713270817375a140717031) = box27686_14_gram708_run0 :=
  box27686_14_gram708_run0_eq

private def box27686_14_gram708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram708_run0 0 0 1 10 (55911361029229) false).map Grid.toRows)
private def box27686_14_gram708_left : Option (Grid 12) := box27686_14_gram708_leftRows.map Grid.ofRows
private theorem box27686_14_gram708_left_eq : splitChild? row27686Orientation.signs box27686_14_gram708_run0 0 0 1 10 (55911361029229) false = box27686_14_gram708_left := by decide +kernel

private def box27686_14_gram708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram708_run0 0 0 1 10 (55911361029229) true).map Grid.toRows)
private def box27686_14_gram708_right : Option (Grid 12) := box27686_14_gram708_rightRows.map Grid.ofRows
private theorem box27686_14_gram708_right_eq : splitChild? row27686Orientation.signs box27686_14_gram708_run0 0 0 1 10 (55911361029229) true = box27686_14_gram708_right := by decide +kernel

private def box27686_14_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram708_left.bind (run row27686Orientation.signs 32 0x219792879187218798b692b682b6b286b285826597838673827352639653b2536352763287a16371954196b86387b5865286617582659183867385738273917381736352763287a185a1984063a85286a68597838573827381738073a6536352615287a185a184a140819840864064a5527381738073a6536372607287a184a15371645184909830b3a861a5a68584758573847381738073765387a185a175a154a1a471a3716320))).map Grid.toRows)
private def box27686_14_gram709_run0 : Option (Grid 12) := box27686_14_gram709_run0Rows.map Grid.ofRows
private theorem box27686_14_gram709_run0_eq : (box27686_14_gram708_left.bind (run row27686Orientation.signs 32 0x219792879187218798b692b682b6b286b285826597838673827352639653b2536352763287a16371954196b86387b5865286617582659183867385738273917381736352763287a185a1984063a85286a68597838573827381738073a6536352615287a185a184a140819840864064a5527381738073a6536372607287a184a15371645184909830b3a861a5a68584758573847381738073765387a185a175a154a1a471a3716320)) = box27686_14_gram709_run0 := by decide +kernel

private def box27686_14_gram709_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram709_run0.bind (run row27686Orientation.signs 32 0x219792879187218798b692b682b6b286b285826597838673827352639653b2536352763287a16371954196b86387b5865286617582659183867385738273917381736352763287a185a1984063a85286a68597838573827381738073a6536352615287a185a184a1))).map Grid.toRows)
private def box27686_14_gram709_run32 : Option (Grid 12) := box27686_14_gram709_run32Rows.map Grid.ofRows
private theorem box27686_14_gram709_run32_eq : (box27686_14_gram709_run0.bind (run row27686Orientation.signs 32 0x219792879187218798b692b682b6b286b285826597838673827352639653b2536352763287a16371954196b86387b5865286617582659183867385738273917381736352763287a185a1984063a85286a68597838573827381738073a6536352615287a185a184a1)) = box27686_14_gram709_run32 := by decide +kernel

private def box27686_14_gram709_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram709_run32.bind (run row27686Orientation.signs 20 0x219792879187218798b692b682b6b286b285826597838673827352639653b2536352763287a16371))).map Grid.toRows)
private def box27686_14_gram709_run64 : Option (Grid 12) := box27686_14_gram709_run64Rows.map Grid.ofRows
private theorem box27686_14_gram709_run64_eq : (box27686_14_gram709_run32.bind (run row27686Orientation.signs 20 0x219792879187218798b692b682b6b286b285826597838673827352639653b2536352763287a16371)) = box27686_14_gram709_run64 := by decide +kernel

private theorem box27686_14_gram709_run : box27686_14_gram708_left.bind (run row27686Orientation.signs 84 0x219792879187218798b692b682b6b286b285826597838673827352639653b2536352763287a16371954196b86387b5865286617582659183867385738273917381736352763287a185a1984063a85286a68597838573827381738073a6536352615287a185a184a140819840864064a5527381738073a6536372607287a184a15371645184909830b3a861a5a68584758573847381738073765387a185a175a154a1a471a3716320) = box27686_14_gram709_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0x219792879187218798b692b682b6b286b285826597838673827352639653b2536352763287a16371954196b86387b5865286617582659183867385738273917381736352763287a185a1984063a85286a68597838573827381738073a6536352615287a185a184a140819840864064a5527381738073a6536372607287a184a15371645184909830b3a861a5a68584758573847381738073765387a185a175a154a1a471a3716320 box27686_14_gram709_run0_eq (run_from_eq row27686Orientation.signs 32 20 0x219792879187218798b692b682b6b286b285826597838673827352639653b2536352763287a16371954196b86387b5865286617582659183867385738273917381736352763287a185a1984063a85286a68597838573827381738073a6536352615287a185a184a1 box27686_14_gram709_run32_eq (box27686_14_gram709_run64_eq))

def box27686_14_gram709 : Tree 12 := .close 84 0x219792879187218798b692b682b6b286b285826597838673827352639653b2536352763287a16371954196b86387b5865286617582659183867385738273917381736352763287a185a1984063a85286a68597838573827381738073a6536352615287a185a184a140819840864064a5527381738073a6536372607287a184a15371645184909830b3a861a5a68584758573847381738073765387a185a175a154a1a471a3716320
private theorem box27686_14_gram709_checked : box27686_14_gram709.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram708_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram709_run (by decide +kernel)

private def box27686_14_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram708_right.bind (run row27686Orientation.signs 32 0x806480736072706276816081645184906490964096b86187608761758673645360726352763287a14081647164518490984063876187528661758265867382738173763287a184a1408163a886a561a5a685857381738073a6537653635287a185a184a15273817387a1547153718490632084a743a78173807387a175a1a471a371))).map Grid.toRows)
private def box27686_14_gram710_run0 : Option (Grid 12) := box27686_14_gram710_run0Rows.map Grid.ofRows
private theorem box27686_14_gram710_run0_eq : (box27686_14_gram708_right.bind (run row27686Orientation.signs 32 0x806480736072706276816081645184906490964096b86187608761758673645360726352763287a14081647164518490984063876187528661758265867382738173763287a184a1408163a886a561a5a685857381738073a6537653635287a185a184a15273817387a1547153718490632084a743a78173807387a175a1a471a371)) = box27686_14_gram710_run0 := by decide +kernel

private def box27686_14_gram710_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram710_run0.bind (run row27686Orientation.signs 32 0x806480736072706276816081645184906490964096b86187608761758673645360726352763287a14081647164518490984063876187528661758265867382738173))).map Grid.toRows)
private def box27686_14_gram710_run32 : Option (Grid 12) := box27686_14_gram710_run32Rows.map Grid.ofRows
private theorem box27686_14_gram710_run32_eq : (box27686_14_gram710_run0.bind (run row27686Orientation.signs 32 0x806480736072706276816081645184906490964096b86187608761758673645360726352763287a14081647164518490984063876187528661758265867382738173)) = box27686_14_gram710_run32 := by decide +kernel

private def box27686_14_gram710_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram710_run32.bind (run row27686Orientation.signs 1 0x8064))).map Grid.toRows)
private def box27686_14_gram710_run64 : Option (Grid 12) := box27686_14_gram710_run64Rows.map Grid.ofRows
private theorem box27686_14_gram710_run64_eq : (box27686_14_gram710_run32.bind (run row27686Orientation.signs 1 0x8064)) = box27686_14_gram710_run64 := by decide +kernel

private theorem box27686_14_gram710_run : box27686_14_gram708_right.bind (run row27686Orientation.signs 65 0x806480736072706276816081645184906490964096b86187608761758673645360726352763287a14081647164518490984063876187528661758265867382738173763287a184a1408163a886a561a5a685857381738073a6537653635287a185a184a15273817387a1547153718490632084a743a78173807387a175a1a471a371) = box27686_14_gram710_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x806480736072706276816081645184906490964096b86187608761758673645360726352763287a14081647164518490984063876187528661758265867382738173763287a184a1408163a886a561a5a685857381738073a6537653635287a185a184a15273817387a1547153718490632084a743a78173807387a175a1a471a371 box27686_14_gram710_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x806480736072706276816081645184906490964096b86187608761758673645360726352763287a14081647164518490984063876187528661758265867382738173 box27686_14_gram710_run32_eq (box27686_14_gram710_run64_eq))

def box27686_14_gram710 : Tree 12 := .close 65 0x806480736072706276816081645184906490964096b86187608761758673645360726352763287a14081647164518490984063876187528661758265867382738173763287a184a1408163a886a561a5a685857381738073a6537653635287a185a184a15273817387a1547153718490632084a743a78173807387a175a1a471a371
private theorem box27686_14_gram710_checked : box27686_14_gram710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram708_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram710_run (by decide +kernel)

def box27686_14_gram708 : Tree 12 := .split 16 0x60723210213032102130817321737653637287a185713270817375a140717031 1 10 (55911361029229) box27686_14_gram709 box27686_14_gram710
private theorem box27686_14_gram708_checked : box27686_14_gram708.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram706_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram708_run box27686_14_gram708_left_eq box27686_14_gram708_right_eq box27686_14_gram709_checked box27686_14_gram710_checked

def box27686_14_gram706 : Tree 12 := .split 4 0x9783983080737031 1 7 (-32734854658264) box27686_14_gram707 box27686_14_gram708
private theorem box27686_14_gram706_checked : box27686_14_gram706.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram700_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram706_run box27686_14_gram706_left_eq box27686_14_gram706_right_eq box27686_14_gram707_checked box27686_14_gram708_checked

def box27686_14_gram700 : Tree 12 := .split 0 0x0 3 7 (74934844523091) box27686_14_gram701 box27686_14_gram706
private theorem box27686_14_gram700_checked : box27686_14_gram700.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram692_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram700_run box27686_14_gram700_left_eq box27686_14_gram700_right_eq box27686_14_gram701_checked box27686_14_gram706_checked

def box27686_14_gram692 : Tree 12 := .split 1 0x7031 1 10 (44323107843746) box27686_14_gram693 box27686_14_gram700
private theorem box27686_14_gram692_checked : box27686_14_gram692.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram690_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram692_run box27686_14_gram692_left_eq box27686_14_gram692_right_eq box27686_14_gram693_checked box27686_14_gram700_checked

def box27686_14_gram690 : Tree 12 := .split 0 0x0 1 7 (-44323107843747) box27686_14_gram691 box27686_14_gram692
theorem box27686_14_gram690_checked : box27686_14_gram690.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram689_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram690_run box27686_14_gram690_left_eq box27686_14_gram690_right_eq box27686_14_gram691_checked box27686_14_gram692_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
