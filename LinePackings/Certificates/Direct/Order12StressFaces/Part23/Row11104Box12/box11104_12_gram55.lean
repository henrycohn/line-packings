module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box12.Bounds

/-! # Gram checks for row 11104 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11104_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram35_right.bind (run row11104Orientation.signs 2 0x87635163))).map Grid.toRows)
private def box11104_12_gram55_run0 : Option (Grid 12) := box11104_12_gram55_run0Rows.map Grid.ofRows
private theorem box11104_12_gram55_run0_eq : (box11104_12_gram35_right.bind (run row11104Orientation.signs 2 0x87635163)) = box11104_12_gram55_run0 := by decide +kernel

private theorem box11104_12_gram55_run : box11104_12_gram35_right.bind (run row11104Orientation.signs 2 0x87635163) = box11104_12_gram55_run0 :=
  box11104_12_gram55_run0_eq

private def box11104_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram55_run0 0 0 3 4 (46096731560641) false).map Grid.toRows)
private def box11104_12_gram55_left : Option (Grid 12) := box11104_12_gram55_leftRows.map Grid.ofRows
private theorem box11104_12_gram55_left_eq : splitChild? row11104Orientation.signs box11104_12_gram55_run0 0 0 3 4 (46096731560641) false = box11104_12_gram55_left := by decide +kernel

private def box11104_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram55_run0 0 0 3 4 (46096731560641) true).map Grid.toRows)
private def box11104_12_gram55_right : Option (Grid 12) := box11104_12_gram55_rightRows.map Grid.ofRows
private theorem box11104_12_gram55_right_eq : splitChild? row11104Orientation.signs box11104_12_gram55_run0 0 0 3 4 (46096731560641) true = box11104_12_gram55_right := by decide +kernel

private def box11104_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram55_left.bind (run row11104Orientation.signs 3 0x324065434031))).map Grid.toRows)
private def box11104_12_gram56_run0 : Option (Grid 12) := box11104_12_gram56_run0Rows.map Grid.ofRows
private theorem box11104_12_gram56_run0_eq : (box11104_12_gram55_left.bind (run row11104Orientation.signs 3 0x324065434031)) = box11104_12_gram56_run0 := by decide +kernel

private theorem box11104_12_gram56_run : box11104_12_gram55_left.bind (run row11104Orientation.signs 3 0x324065434031) = box11104_12_gram56_run0 :=
  box11104_12_gram56_run0_eq

private def box11104_12_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram56_run0 0 0 3 6 (101086130532191) false).map Grid.toRows)
private def box11104_12_gram56_left : Option (Grid 12) := box11104_12_gram56_leftRows.map Grid.ofRows
private theorem box11104_12_gram56_left_eq : splitChild? row11104Orientation.signs box11104_12_gram56_run0 0 0 3 6 (101086130532191) false = box11104_12_gram56_left := by decide +kernel

private def box11104_12_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram56_run0 0 0 3 6 (101086130532191) true).map Grid.toRows)
private def box11104_12_gram56_right : Option (Grid 12) := box11104_12_gram56_rightRows.map Grid.ofRows
private theorem box11104_12_gram56_right_eq : splitChild? row11104Orientation.signs box11104_12_gram56_run0 0 0 3 6 (101086130532191) true = box11104_12_gram56_right := by decide +kernel

private def box11104_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram56_left.bind (run row11104Orientation.signs 2 0x75627263))).map Grid.toRows)
private def box11104_12_gram57_run0 : Option (Grid 12) := box11104_12_gram57_run0Rows.map Grid.ofRows
private theorem box11104_12_gram57_run0_eq : (box11104_12_gram56_left.bind (run row11104Orientation.signs 2 0x75627263)) = box11104_12_gram57_run0 := by decide +kernel

private theorem box11104_12_gram57_run : box11104_12_gram56_left.bind (run row11104Orientation.signs 2 0x75627263) = box11104_12_gram57_run0 :=
  box11104_12_gram57_run0_eq

private def box11104_12_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram57_run0 0 0 3 4 (36342446522549) false).map Grid.toRows)
private def box11104_12_gram57_left : Option (Grid 12) := box11104_12_gram57_leftRows.map Grid.ofRows
private theorem box11104_12_gram57_left_eq : splitChild? row11104Orientation.signs box11104_12_gram57_run0 0 0 3 4 (36342446522549) false = box11104_12_gram57_left := by decide +kernel

private def box11104_12_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram57_run0 0 0 3 4 (36342446522549) true).map Grid.toRows)
private def box11104_12_gram57_right : Option (Grid 12) := box11104_12_gram57_rightRows.map Grid.ofRows
private theorem box11104_12_gram57_right_eq : splitChild? row11104Orientation.signs box11104_12_gram57_run0 0 0 3 4 (36342446522549) true = box11104_12_gram57_right := by decide +kernel

private def box11104_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram57_left.bind (run row11104Orientation.signs 19 0x75212170b18372637261903132402140b3989364716351637063654381436143604374314031))).map Grid.toRows)
private def box11104_12_gram58_run0 : Option (Grid 12) := box11104_12_gram58_run0Rows.map Grid.ofRows
private theorem box11104_12_gram58_run0_eq : (box11104_12_gram57_left.bind (run row11104Orientation.signs 19 0x75212170b18372637261903132402140b3989364716351637063654381436143604374314031)) = box11104_12_gram58_run0 := by decide +kernel

private theorem box11104_12_gram58_run : box11104_12_gram57_left.bind (run row11104Orientation.signs 19 0x75212170b18372637261903132402140b3989364716351637063654381436143604374314031) = box11104_12_gram58_run0 :=
  box11104_12_gram58_run0_eq

private def box11104_12_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram58_run0 0 0 3 6 (95764847028781) false).map Grid.toRows)
private def box11104_12_gram58_left : Option (Grid 12) := box11104_12_gram58_leftRows.map Grid.ofRows
private theorem box11104_12_gram58_left_eq : splitChild? row11104Orientation.signs box11104_12_gram58_run0 0 0 3 6 (95764847028781) false = box11104_12_gram58_left := by decide +kernel

private def box11104_12_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram58_run0 0 0 3 6 (95764847028781) true).map Grid.toRows)
private def box11104_12_gram58_right : Option (Grid 12) := box11104_12_gram58_rightRows.map Grid.ofRows
private theorem box11104_12_gram58_right_eq : splitChild? row11104Orientation.signs box11104_12_gram58_run0 0 0 3 6 (95764847028781) true = box11104_12_gram58_right := by decide +kernel

private def box11104_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram58_left.bind (run row11104Orientation.signs 32 0x7062705275b172b1b2717261603121706130b2858265b1a4a154657375637263516370638243504353626052653265717251517021703260b450534054bab597b09770634063954350435062605254bab5976573726395435043321054ba75b8b59775a487637163864395438790217054bab0a9b497b197a197a0976194b593b49384939583b483706395439143904372616031a7b9b397a764976493647563746372637163516361436043))).map Grid.toRows)
private def box11104_12_gram59_run0 : Option (Grid 12) := box11104_12_gram59_run0Rows.map Grid.ofRows
private theorem box11104_12_gram59_run0_eq : (box11104_12_gram58_left.bind (run row11104Orientation.signs 32 0x7062705275b172b1b2717261603121706130b2858265b1a4a154657375637263516370638243504353626052653265717251517021703260b450534054bab597b09770634063954350435062605254bab5976573726395435043321054ba75b8b59775a487637163864395438790217054bab0a9b497b197a197a0976194b593b49384939583b483706395439143904372616031a7b9b397a764976493647563746372637163516361436043)) = box11104_12_gram59_run0 := by decide +kernel

private def box11104_12_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram59_run0.bind (run row11104Orientation.signs 32 0x7062705275b172b1b2717261603121706130b2858265b1a4a154657375637263516370638243504353626052653265717251517021703260b450534054bab597b09770634063954350435062605254bab5976573726395435043321054ba75b8b59775a48763716386439543))).map Grid.toRows)
private def box11104_12_gram59_run32 : Option (Grid 12) := box11104_12_gram59_run32Rows.map Grid.ofRows
private theorem box11104_12_gram59_run32_eq : (box11104_12_gram59_run0.bind (run row11104Orientation.signs 32 0x7062705275b172b1b2717261603121706130b2858265b1a4a154657375637263516370638243504353626052653265717251517021703260b450534054bab597b09770634063954350435062605254bab5976573726395435043321054ba75b8b59775a48763716386439543)) = box11104_12_gram59_run32 := by decide +kernel

private def box11104_12_gram59_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram59_run32.bind (run row11104Orientation.signs 22 0x7062705275b172b1b2717261603121706130b2858265b1a4a154657375637263516370638243504353626052))).map Grid.toRows)
private def box11104_12_gram59_run64 : Option (Grid 12) := box11104_12_gram59_run64Rows.map Grid.ofRows
private theorem box11104_12_gram59_run64_eq : (box11104_12_gram59_run32.bind (run row11104Orientation.signs 22 0x7062705275b172b1b2717261603121706130b2858265b1a4a154657375637263516370638243504353626052)) = box11104_12_gram59_run64 := by decide +kernel

private theorem box11104_12_gram59_run : box11104_12_gram58_left.bind (run row11104Orientation.signs 86 0x7062705275b172b1b2717261603121706130b2858265b1a4a154657375637263516370638243504353626052653265717251517021703260b450534054bab597b09770634063954350435062605254bab5976573726395435043321054ba75b8b59775a487637163864395438790217054bab0a9b497b197a197a0976194b593b49384939583b483706395439143904372616031a7b9b397a764976493647563746372637163516361436043) = box11104_12_gram59_run64 :=
  run_from_eq row11104Orientation.signs 32 54 0x7062705275b172b1b2717261603121706130b2858265b1a4a154657375637263516370638243504353626052653265717251517021703260b450534054bab597b09770634063954350435062605254bab5976573726395435043321054ba75b8b59775a487637163864395438790217054bab0a9b497b197a197a0976194b593b49384939583b483706395439143904372616031a7b9b397a764976493647563746372637163516361436043 box11104_12_gram59_run0_eq (run_from_eq row11104Orientation.signs 32 22 0x7062705275b172b1b2717261603121706130b2858265b1a4a154657375637263516370638243504353626052653265717251517021703260b450534054bab597b09770634063954350435062605254bab5976573726395435043321054ba75b8b59775a48763716386439543 box11104_12_gram59_run32_eq (box11104_12_gram59_run64_eq))

def box11104_12_gram59 : Tree 12 := .close 86 0x7062705275b172b1b2717261603121706130b2858265b1a4a154657375637263516370638243504353626052653265717251517021703260b450534054bab597b09770634063954350435062605254bab5976573726395435043321054ba75b8b59775a487637163864395438790217054bab0a9b497b197a197a0976194b593b49384939583b483706395439143904372616031a7b9b397a764976493647563746372637163516361436043
private theorem box11104_12_gram59_checked : box11104_12_gram59.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram58_left = true :=
  Tree.checkToFrom_close_eq box11104_12_gram59_run (by decide +kernel)

private def box11104_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram58_right.bind (run row11104Orientation.signs 32 0x21b7b2858265b1a4a164a154b5736573756354637263715365438243536265715170217032607063506260526573504354ba75b8b1978793b5938763864395438790b49384939583b483b1839043b398b397a674976493647563746371635163706365436043))).map Grid.toRows)
private def box11104_12_gram60_run0 : Option (Grid 12) := box11104_12_gram60_run0Rows.map Grid.ofRows
private theorem box11104_12_gram60_run0_eq : (box11104_12_gram58_right.bind (run row11104Orientation.signs 32 0x21b7b2858265b1a4a164a154b5736573756354637263715365438243536265715170217032607063506260526573504354ba75b8b1978793b5938763864395438790b49384939583b483b1839043b398b397a674976493647563746371635163706365436043)) = box11104_12_gram60_run0 := by decide +kernel

private def box11104_12_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram60_run0.bind (run row11104Orientation.signs 19 0x21b7b2858265b1a4a164a154b573657375635463726371536543824353626571517021703260))).map Grid.toRows)
private def box11104_12_gram60_run32 : Option (Grid 12) := box11104_12_gram60_run32Rows.map Grid.ofRows
private theorem box11104_12_gram60_run32_eq : (box11104_12_gram60_run0.bind (run row11104Orientation.signs 19 0x21b7b2858265b1a4a164a154b573657375635463726371536543824353626571517021703260)) = box11104_12_gram60_run32 := by decide +kernel

private theorem box11104_12_gram60_run : box11104_12_gram58_right.bind (run row11104Orientation.signs 51 0x21b7b2858265b1a4a164a154b5736573756354637263715365438243536265715170217032607063506260526573504354ba75b8b1978793b5938763864395438790b49384939583b483b1839043b398b397a674976493647563746371635163706365436043) = box11104_12_gram60_run32 :=
  run_from_eq row11104Orientation.signs 32 19 0x21b7b2858265b1a4a164a154b5736573756354637263715365438243536265715170217032607063506260526573504354ba75b8b1978793b5938763864395438790b49384939583b483b1839043b398b397a674976493647563746371635163706365436043 box11104_12_gram60_run0_eq (box11104_12_gram60_run32_eq)

def box11104_12_gram60 : Tree 12 := .close 51 0x21b7b2858265b1a4a164a154b5736573756354637263715365438243536265715170217032607063506260526573504354ba75b8b1978793b5938763864395438790b49384939583b483b1839043b398b397a674976493647563746371635163706365436043
private theorem box11104_12_gram60_checked : box11104_12_gram60.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram58_right = true :=
  Tree.checkToFrom_close_eq box11104_12_gram60_run (by decide +kernel)

def box11104_12_gram58 : Tree 12 := .split 19 0x75212170b18372637261903132402140b3989364716351637063654381436143604374314031 3 6 (95764847028781) box11104_12_gram59 box11104_12_gram60
private theorem box11104_12_gram58_checked : box11104_12_gram58.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram57_left = true :=
  Tree.checkToFrom_split_eq box11104_12_gram58_run box11104_12_gram58_left_eq box11104_12_gram58_right_eq box11104_12_gram59_checked box11104_12_gram60_checked

private def box11104_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram57_right.bind (run row11104Orientation.signs 32 0x543254ba32b7b4765376b4a5b2a542a5b685a27575a454a3b573a2538643a243a341a7b9a3b9b397a197a37675a4a6749764b59384939583756374637263653254327521324021407430b39893649164716351637063614360434031))).map Grid.toRows)
private def box11104_12_gram61_run0 : Option (Grid 12) := box11104_12_gram61_run0Rows.map Grid.ofRows
private theorem box11104_12_gram61_run0_eq : (box11104_12_gram57_right.bind (run row11104Orientation.signs 32 0x543254ba32b7b4765376b4a5b2a542a5b685a27575a454a3b573a2538643a243a341a7b9a3b9b397a197a37675a4a6749764b59384939583756374637263653254327521324021407430b39893649164716351637063614360434031)) = box11104_12_gram61_run0 := by decide +kernel

private def box11104_12_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram61_run0.bind (run row11104Orientation.signs 14 0x543254ba32b7b4765376b4a5b2a542a5b685a27575a454a3b573a253))).map Grid.toRows)
private def box11104_12_gram61_run32 : Option (Grid 12) := box11104_12_gram61_run32Rows.map Grid.ofRows
private theorem box11104_12_gram61_run32_eq : (box11104_12_gram61_run0.bind (run row11104Orientation.signs 14 0x543254ba32b7b4765376b4a5b2a542a5b685a27575a454a3b573a253)) = box11104_12_gram61_run32 := by decide +kernel

private theorem box11104_12_gram61_run : box11104_12_gram57_right.bind (run row11104Orientation.signs 46 0x543254ba32b7b4765376b4a5b2a542a5b685a27575a454a3b573a2538643a243a341a7b9a3b9b397a197a37675a4a6749764b59384939583756374637263653254327521324021407430b39893649164716351637063614360434031) = box11104_12_gram61_run32 :=
  run_from_eq row11104Orientation.signs 32 14 0x543254ba32b7b4765376b4a5b2a542a5b685a27575a454a3b573a2538643a243a341a7b9a3b9b397a197a37675a4a6749764b59384939583756374637263653254327521324021407430b39893649164716351637063614360434031 box11104_12_gram61_run0_eq (box11104_12_gram61_run32_eq)

def box11104_12_gram61 : Tree 12 := .close 46 0x543254ba32b7b4765376b4a5b2a542a5b685a27575a454a3b573a2538643a243a341a7b9a3b9b397a197a37675a4a6749764b59384939583756374637263653254327521324021407430b39893649164716351637063614360434031
private theorem box11104_12_gram61_checked : box11104_12_gram61.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram57_right = true :=
  Tree.checkToFrom_close_eq box11104_12_gram61_run (by decide +kernel)

def box11104_12_gram57 : Tree 12 := .split 2 0x75627263 3 4 (36342446522549) box11104_12_gram58 box11104_12_gram61
private theorem box11104_12_gram57_checked : box11104_12_gram57.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram56_left = true :=
  Tree.checkToFrom_split_eq box11104_12_gram57_run box11104_12_gram57_left_eq box11104_12_gram57_right_eq box11104_12_gram58_checked box11104_12_gram61_checked

private def box11104_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram56_right.bind (run row11104Orientation.signs 6 0x756175628763726351636543))).map Grid.toRows)
private def box11104_12_gram62_run0 : Option (Grid 12) := box11104_12_gram62_run0Rows.map Grid.ofRows
private theorem box11104_12_gram62_run0_eq : (box11104_12_gram56_right.bind (run row11104Orientation.signs 6 0x756175628763726351636543)) = box11104_12_gram62_run0 := by decide +kernel

private theorem box11104_12_gram62_run : box11104_12_gram56_right.bind (run row11104Orientation.signs 6 0x756175628763726351636543) = box11104_12_gram62_run0 :=
  box11104_12_gram62_run0_eq

private def box11104_12_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram62_run0 0 0 3 4 (36342446522549) false).map Grid.toRows)
private def box11104_12_gram62_left : Option (Grid 12) := box11104_12_gram62_leftRows.map Grid.ofRows
private theorem box11104_12_gram62_left_eq : splitChild? row11104Orientation.signs box11104_12_gram62_run0 0 0 3 4 (36342446522549) false = box11104_12_gram62_left := by decide +kernel

private def box11104_12_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram62_run0 0 0 3 4 (36342446522549) true).map Grid.toRows)
private def box11104_12_gram62_right : Option (Grid 12) := box11104_12_gram62_rightRows.map Grid.ofRows
private theorem box11104_12_gram62_right_eq : splitChild? row11104Orientation.signs box11104_12_gram62_run0 0 0 3 4 (36342446522549) true = box11104_12_gram62_right := by decide +kernel

private def box11104_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram62_left.bind (run row11104Orientation.signs 32 0x75b8875353b8b573756375b853b8b5737563875375b853b8b5737563875375b853b8b5737563875353b8b57375b88753b593b493b48375639543756172613240a7b9b398b397a376a674976493647463716365436143a34174314031))).map Grid.toRows)
private def box11104_12_gram63_run0 : Option (Grid 12) := box11104_12_gram63_run0Rows.map Grid.ofRows
private theorem box11104_12_gram63_run0_eq : (box11104_12_gram62_left.bind (run row11104Orientation.signs 32 0x75b8875353b8b573756375b853b8b5737563875375b853b8b5737563875375b853b8b5737563875353b8b57375b88753b593b493b48375639543756172613240a7b9b398b397a376a674976493647463716365436143a34174314031)) = box11104_12_gram63_run0 := by decide +kernel

private def box11104_12_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram63_run0.bind (run row11104Orientation.signs 14 0x75b8875353b8b573756375b853b8b5737563875375b853b8b5737563))).map Grid.toRows)
private def box11104_12_gram63_run32 : Option (Grid 12) := box11104_12_gram63_run32Rows.map Grid.ofRows
private theorem box11104_12_gram63_run32_eq : (box11104_12_gram63_run0.bind (run row11104Orientation.signs 14 0x75b8875353b8b573756375b853b8b5737563875375b853b8b5737563)) = box11104_12_gram63_run32 := by decide +kernel

private theorem box11104_12_gram63_run : box11104_12_gram62_left.bind (run row11104Orientation.signs 46 0x75b8875353b8b573756375b853b8b5737563875375b853b8b5737563875375b853b8b5737563875353b8b57375b88753b593b493b48375639543756172613240a7b9b398b397a376a674976493647463716365436143a34174314031) = box11104_12_gram63_run32 :=
  run_from_eq row11104Orientation.signs 32 14 0x75b8875353b8b573756375b853b8b5737563875375b853b8b5737563875375b853b8b5737563875353b8b57375b88753b593b493b48375639543756172613240a7b9b398b397a376a674976493647463716365436143a34174314031 box11104_12_gram63_run0_eq (box11104_12_gram63_run32_eq)

private def box11104_12_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram63_run32 0 0 3 6 (106407414035601) false).map Grid.toRows)
private def box11104_12_gram63_left : Option (Grid 12) := box11104_12_gram63_leftRows.map Grid.ofRows
private theorem box11104_12_gram63_left_eq : splitChild? row11104Orientation.signs box11104_12_gram63_run32 0 0 3 6 (106407414035601) false = box11104_12_gram63_left := by decide +kernel

private def box11104_12_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram63_run32 0 0 3 6 (106407414035601) true).map Grid.toRows)
private def box11104_12_gram63_right : Option (Grid 12) := box11104_12_gram63_rightRows.map Grid.ofRows
private theorem box11104_12_gram63_right_eq : splitChild? row11104Orientation.signs box11104_12_gram63_run32 0 0 3 6 (106407414035601) true = box11104_12_gram63_right := by decide +kernel

private def box11104_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram63_left.bind (run row11104Orientation.signs 22 0x60526573504354ba75b853b88793b57375638753b45354ba75b853b8b39797649364b5738763756374636043))).map Grid.toRows)
private def box11104_12_gram64_run0 : Option (Grid 12) := box11104_12_gram64_run0Rows.map Grid.ofRows
private theorem box11104_12_gram64_run0_eq : (box11104_12_gram63_left.bind (run row11104Orientation.signs 22 0x60526573504354ba75b853b88793b57375638753b45354ba75b853b8b39797649364b5738763756374636043)) = box11104_12_gram64_run0 := by decide +kernel

private theorem box11104_12_gram64_run : box11104_12_gram63_left.bind (run row11104Orientation.signs 22 0x60526573504354ba75b853b88793b57375638753b45354ba75b853b8b39797649364b5738763756374636043) = box11104_12_gram64_run0 :=
  box11104_12_gram64_run0_eq

def box11104_12_gram64 : Tree 12 := .close 22 0x60526573504354ba75b853b88793b57375638753b45354ba75b853b8b39797649364b5738763756374636043
private theorem box11104_12_gram64_checked : box11104_12_gram64.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram63_left = true :=
  Tree.checkToFrom_close_eq box11104_12_gram64_run (by decide +kernel)

private def box11104_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram63_right.bind (run row11104Orientation.signs 32 0x72656573756372636532321075b853b853b732b6b2a5a25432548793b673b57375638753b653a243217054ba53b8b398b497b397a39797649364b5738763756374637263706365436043))).map Grid.toRows)
private def box11104_12_gram65_run0 : Option (Grid 12) := box11104_12_gram65_run0Rows.map Grid.ofRows
private theorem box11104_12_gram65_run0_eq : (box11104_12_gram63_right.bind (run row11104Orientation.signs 32 0x72656573756372636532321075b853b853b732b6b2a5a25432548793b673b57375638753b653a243217054ba53b8b398b497b397a39797649364b5738763756374637263706365436043)) = box11104_12_gram65_run0 := by decide +kernel

private def box11104_12_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram65_run0.bind (run row11104Orientation.signs 5 0x72656573756372636532))).map Grid.toRows)
private def box11104_12_gram65_run32 : Option (Grid 12) := box11104_12_gram65_run32Rows.map Grid.ofRows
private theorem box11104_12_gram65_run32_eq : (box11104_12_gram65_run0.bind (run row11104Orientation.signs 5 0x72656573756372636532)) = box11104_12_gram65_run32 := by decide +kernel

private theorem box11104_12_gram65_run : box11104_12_gram63_right.bind (run row11104Orientation.signs 37 0x72656573756372636532321075b853b853b732b6b2a5a25432548793b673b57375638753b653a243217054ba53b8b398b497b397a39797649364b5738763756374637263706365436043) = box11104_12_gram65_run32 :=
  run_from_eq row11104Orientation.signs 32 5 0x72656573756372636532321075b853b853b732b6b2a5a25432548793b673b57375638753b653a243217054ba53b8b398b497b397a39797649364b5738763756374637263706365436043 box11104_12_gram65_run0_eq (box11104_12_gram65_run32_eq)

def box11104_12_gram65 : Tree 12 := .close 37 0x72656573756372636532321075b853b853b732b6b2a5a25432548793b673b57375638753b653a243217054ba53b8b398b497b397a39797649364b5738763756374637263706365436043
private theorem box11104_12_gram65_checked : box11104_12_gram65.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram63_right = true :=
  Tree.checkToFrom_close_eq box11104_12_gram65_run (by decide +kernel)

def box11104_12_gram63 : Tree 12 := .split 46 0x75b8875353b8b573756375b853b8b5737563875375b853b8b5737563875375b853b8b5737563875353b8b57375b88753b593b493b48375639543756172613240a7b9b398b397a376a674976493647463716365436143a34174314031 3 6 (106407414035601) box11104_12_gram64 box11104_12_gram65
private theorem box11104_12_gram63_checked : box11104_12_gram63.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram62_left = true :=
  Tree.checkToFrom_split_eq box11104_12_gram63_run box11104_12_gram63_left_eq box11104_12_gram63_right_eq box11104_12_gram64_checked box11104_12_gram65_checked

private def box11104_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram62_right.bind (run row11104Orientation.signs 21 0x5372726153b7b397537675a497647563746372636532543232407430b398936432645463706360434031))).map Grid.toRows)
private def box11104_12_gram66_run0 : Option (Grid 12) := box11104_12_gram66_run0Rows.map Grid.ofRows
private theorem box11104_12_gram66_run0_eq : (box11104_12_gram62_right.bind (run row11104Orientation.signs 21 0x5372726153b7b397537675a497647563746372636532543232407430b398936432645463706360434031)) = box11104_12_gram66_run0 := by decide +kernel

private theorem box11104_12_gram66_run : box11104_12_gram62_right.bind (run row11104Orientation.signs 21 0x5372726153b7b397537675a497647563746372636532543232407430b398936432645463706360434031) = box11104_12_gram66_run0 :=
  box11104_12_gram66_run0_eq

def box11104_12_gram66 : Tree 12 := .close 21 0x5372726153b7b397537675a497647563746372636532543232407430b398936432645463706360434031
private theorem box11104_12_gram66_checked : box11104_12_gram66.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram62_right = true :=
  Tree.checkToFrom_close_eq box11104_12_gram66_run (by decide +kernel)

def box11104_12_gram62 : Tree 12 := .split 6 0x756175628763726351636543 3 4 (36342446522549) box11104_12_gram63 box11104_12_gram66
private theorem box11104_12_gram62_checked : box11104_12_gram62.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram56_right = true :=
  Tree.checkToFrom_split_eq box11104_12_gram62_run box11104_12_gram62_left_eq box11104_12_gram62_right_eq box11104_12_gram63_checked box11104_12_gram66_checked

def box11104_12_gram56 : Tree 12 := .split 3 0x324065434031 3 6 (101086130532191) box11104_12_gram57 box11104_12_gram62
private theorem box11104_12_gram56_checked : box11104_12_gram56.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram55_left = true :=
  Tree.checkToFrom_split_eq box11104_12_gram56_run box11104_12_gram56_left_eq box11104_12_gram56_right_eq box11104_12_gram57_checked box11104_12_gram62_checked

private def box11104_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram55_right.bind (run row11104Orientation.signs 32 0xb49075b887537432b540b097b593b07375637063a25350439062604254326032a3417521a34032405140b098a197a0979264a254b483b27372634263216395439243914390435043756265323240b39893648463546372637063654390414031))).map Grid.toRows)
private def box11104_12_gram67_run0 : Option (Grid 12) := box11104_12_gram67_run0Rows.map Grid.ofRows
private theorem box11104_12_gram67_run0_eq : (box11104_12_gram55_right.bind (run row11104Orientation.signs 32 0xb49075b887537432b540b097b593b07375637063a25350439062604254326032a3417521a34032405140b098a197a0979264a254b483b27372634263216395439243914390435043756265323240b39893648463546372637063654390414031)) = box11104_12_gram67_run0 := by decide +kernel

private def box11104_12_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram67_run0.bind (run row11104Orientation.signs 16 0xb49075b887537432b540b097b593b07375637063a25350439062604254326032))).map Grid.toRows)
private def box11104_12_gram67_run32 : Option (Grid 12) := box11104_12_gram67_run32Rows.map Grid.ofRows
private theorem box11104_12_gram67_run32_eq : (box11104_12_gram67_run0.bind (run row11104Orientation.signs 16 0xb49075b887537432b540b097b593b07375637063a25350439062604254326032)) = box11104_12_gram67_run32 := by decide +kernel

private theorem box11104_12_gram67_run : box11104_12_gram55_right.bind (run row11104Orientation.signs 48 0xb49075b887537432b540b097b593b07375637063a25350439062604254326032a3417521a34032405140b098a197a0979264a254b483b27372634263216395439243914390435043756265323240b39893648463546372637063654390414031) = box11104_12_gram67_run32 :=
  run_from_eq row11104Orientation.signs 32 16 0xb49075b887537432b540b097b593b07375637063a25350439062604254326032a3417521a34032405140b098a197a0979264a254b483b27372634263216395439243914390435043756265323240b39893648463546372637063654390414031 box11104_12_gram67_run0_eq (box11104_12_gram67_run32_eq)

private def box11104_12_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram67_run32 0 0 3 6 (101086130532191) false).map Grid.toRows)
private def box11104_12_gram67_left : Option (Grid 12) := box11104_12_gram67_leftRows.map Grid.ofRows
private theorem box11104_12_gram67_left_eq : splitChild? row11104Orientation.signs box11104_12_gram67_run32 0 0 3 6 (101086130532191) false = box11104_12_gram67_left := by decide +kernel

private def box11104_12_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_12_gram67_run32 0 0 3 6 (101086130532191) true).map Grid.toRows)
private def box11104_12_gram67_right : Option (Grid 12) := box11104_12_gram67_rightRows.map Grid.ofRows
private theorem box11104_12_gram67_right_eq : splitChild? row11104Orientation.signs box11104_12_gram67_run32 0 0 3 6 (101086130532191) true = box11104_12_gram67_right := by decide +kernel

private def box11104_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram67_left.bind (run row11104Orientation.signs 32 0x976497b274b2b972b472b42072b9b297b097b4a5b2a5926454a3b5737563a243a372a7326532a341a340a7b9a197a09775a4a27497647463726342637163706361436031))).map Grid.toRows)
private def box11104_12_gram68_run0 : Option (Grid 12) := box11104_12_gram68_run0Rows.map Grid.ofRows
private theorem box11104_12_gram68_run0_eq : (box11104_12_gram67_left.bind (run row11104Orientation.signs 32 0x976497b274b2b972b472b42072b9b297b097b4a5b2a5926454a3b5737563a243a372a7326532a341a340a7b9a197a09775a4a27497647463726342637163706361436031)) = box11104_12_gram68_run0 := by decide +kernel

private def box11104_12_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram68_run0.bind (run row11104Orientation.signs 2 0x976497b2))).map Grid.toRows)
private def box11104_12_gram68_run32 : Option (Grid 12) := box11104_12_gram68_run32Rows.map Grid.ofRows
private theorem box11104_12_gram68_run32_eq : (box11104_12_gram68_run0.bind (run row11104Orientation.signs 2 0x976497b2)) = box11104_12_gram68_run32 := by decide +kernel

private theorem box11104_12_gram68_run : box11104_12_gram67_left.bind (run row11104Orientation.signs 34 0x976497b274b2b972b472b42072b9b297b097b4a5b2a5926454a3b5737563a243a372a7326532a341a340a7b9a197a09775a4a27497647463726342637163706361436031) = box11104_12_gram68_run32 :=
  run_from_eq row11104Orientation.signs 32 2 0x976497b274b2b972b472b42072b9b297b097b4a5b2a5926454a3b5737563a243a372a7326532a341a340a7b9a197a09775a4a27497647463726342637163706361436031 box11104_12_gram68_run0_eq (box11104_12_gram68_run32_eq)

def box11104_12_gram68 : Tree 12 := .close 34 0x976497b274b2b972b472b42072b9b297b097b4a5b2a5926454a3b5737563a243a372a7326532a341a340a7b9a197a09775a4a27497647463726342637163706361436031
private theorem box11104_12_gram68_checked : box11104_12_gram68.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram67_left = true :=
  Tree.checkToFrom_close_eq box11104_12_gram68_run (by decide +kernel)

private def box11104_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram67_right.bind (run row11104Orientation.signs 32 0xb2a4a25454a3b472a372743254327261a3414321b490a340a1402130b297b097a097b2a5b574a27492643264a254b4837563846374635463726342637063906260326031))).map Grid.toRows)
private def box11104_12_gram69_run0 : Option (Grid 12) := box11104_12_gram69_run0Rows.map Grid.ofRows
private theorem box11104_12_gram69_run0_eq : (box11104_12_gram67_right.bind (run row11104Orientation.signs 32 0xb2a4a25454a3b472a372743254327261a3414321b490a340a1402130b297b097a097b2a5b574a27492643264a254b4837563846374635463726342637063906260326031)) = box11104_12_gram69_run0 := by decide +kernel

private def box11104_12_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_12_gram69_run0.bind (run row11104Orientation.signs 2 0xb2a4a254))).map Grid.toRows)
private def box11104_12_gram69_run32 : Option (Grid 12) := box11104_12_gram69_run32Rows.map Grid.ofRows
private theorem box11104_12_gram69_run32_eq : (box11104_12_gram69_run0.bind (run row11104Orientation.signs 2 0xb2a4a254)) = box11104_12_gram69_run32 := by decide +kernel

private theorem box11104_12_gram69_run : box11104_12_gram67_right.bind (run row11104Orientation.signs 34 0xb2a4a25454a3b472a372743254327261a3414321b490a340a1402130b297b097a097b2a5b574a27492643264a254b4837563846374635463726342637063906260326031) = box11104_12_gram69_run32 :=
  run_from_eq row11104Orientation.signs 32 2 0xb2a4a25454a3b472a372743254327261a3414321b490a340a1402130b297b097a097b2a5b574a27492643264a254b4837563846374635463726342637063906260326031 box11104_12_gram69_run0_eq (box11104_12_gram69_run32_eq)

def box11104_12_gram69 : Tree 12 := .close 34 0xb2a4a25454a3b472a372743254327261a3414321b490a340a1402130b297b097a097b2a5b574a27492643264a254b4837563846374635463726342637063906260326031
private theorem box11104_12_gram69_checked : box11104_12_gram69.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram67_right = true :=
  Tree.checkToFrom_close_eq box11104_12_gram69_run (by decide +kernel)

def box11104_12_gram67 : Tree 12 := .split 48 0xb49075b887537432b540b097b593b07375637063a25350439062604254326032a3417521a34032405140b098a197a0979264a254b483b27372634263216395439243914390435043756265323240b39893648463546372637063654390414031 3 6 (101086130532191) box11104_12_gram68 box11104_12_gram69
private theorem box11104_12_gram67_checked : box11104_12_gram67.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram55_right = true :=
  Tree.checkToFrom_split_eq box11104_12_gram67_run box11104_12_gram67_left_eq box11104_12_gram67_right_eq box11104_12_gram68_checked box11104_12_gram69_checked

def box11104_12_gram55 : Tree 12 := .split 2 0x87635163 3 4 (46096731560641) box11104_12_gram56 box11104_12_gram67
theorem box11104_12_gram55_checked : box11104_12_gram55.checkToFrom row11104Orientation.signs (fun _ => false) box11104_12_gram35_right = true :=
  Tree.checkToFrom_split_eq box11104_12_gram55_run box11104_12_gram55_left_eq box11104_12_gram55_right_eq box11104_12_gram56_checked box11104_12_gram67_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
