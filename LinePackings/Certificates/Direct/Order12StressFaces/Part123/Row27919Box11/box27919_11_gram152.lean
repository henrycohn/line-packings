module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box11.Bounds

/-! # Gram checks for row 27919 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_11_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram110_right.bind (run row27919Orientation.signs 20 0x32102130321050212130321021303210978398702130321097839870213097838073975332717031))).map Grid.toRows)
private def box27919_11_gram152_run0 : Option (Grid 12) := box27919_11_gram152_run0Rows.map Grid.ofRows
private theorem box27919_11_gram152_run0_eq : (box27919_11_gram110_right.bind (run row27919Orientation.signs 20 0x32102130321050212130321021303210978398702130321097839870213097838073975332717031)) = box27919_11_gram152_run0 := by decide +kernel

private theorem box27919_11_gram152_run : box27919_11_gram110_right.bind (run row27919Orientation.signs 20 0x32102130321050212130321021303210978398702130321097839870213097838073975332717031) = box27919_11_gram152_run0 :=
  box27919_11_gram152_run0_eq

private def box27919_11_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram152_run0 0 0 1 7 (-92663385251509) false).map Grid.toRows)
private def box27919_11_gram152_left : Option (Grid 12) := box27919_11_gram152_leftRows.map Grid.ofRows
private theorem box27919_11_gram152_left_eq : splitChild? row27919Orientation.signs box27919_11_gram152_run0 0 0 1 7 (-92663385251509) false = box27919_11_gram152_left := by decide +kernel

private def box27919_11_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram152_run0 0 0 1 7 (-92663385251509) true).map Grid.toRows)
private def box27919_11_gram152_right : Option (Grid 12) := box27919_11_gram152_rightRows.map Grid.ofRows
private theorem box27919_11_gram152_right_eq : splitChild? row27919Orientation.signs box27919_11_gram152_run0 0 0 1 7 (-92663385251509) true = box27919_11_gram152_right := by decide +kernel

private def box27919_11_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram152_left.bind (run row27919Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27919_11_gram153_run0 : Option (Grid 12) := box27919_11_gram153_run0Rows.map Grid.ofRows
private theorem box27919_11_gram153_run0_eq : (box27919_11_gram152_left.bind (run row27919Orientation.signs 1 0x3271)) = box27919_11_gram153_run0 := by decide +kernel

private theorem box27919_11_gram153_run : box27919_11_gram152_left.bind (run row27919Orientation.signs 1 0x3271) = box27919_11_gram153_run0 :=
  box27919_11_gram153_run0_eq

def box27919_11_gram153 : Tree 12 := .close 1 0x3271
private theorem box27919_11_gram153_checked : box27919_11_gram153.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram152_left = true :=
  Tree.checkToFrom_close_eq box27919_11_gram153_run (by decide +kernel)

private def box27919_11_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram152_right.bind (run row27919Orientation.signs 2 0x43509175))).map Grid.toRows)
private def box27919_11_gram154_run0 : Option (Grid 12) := box27919_11_gram154_run0Rows.map Grid.ofRows
private theorem box27919_11_gram154_run0_eq : (box27919_11_gram152_right.bind (run row27919Orientation.signs 2 0x43509175)) = box27919_11_gram154_run0 := by decide +kernel

private theorem box27919_11_gram154_run : box27919_11_gram152_right.bind (run row27919Orientation.signs 2 0x43509175) = box27919_11_gram154_run0 :=
  box27919_11_gram154_run0_eq

private def box27919_11_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram154_run0 0 0 3 7 (105308145877424) false).map Grid.toRows)
private def box27919_11_gram154_left : Option (Grid 12) := box27919_11_gram154_leftRows.map Grid.ofRows
private theorem box27919_11_gram154_left_eq : splitChild? row27919Orientation.signs box27919_11_gram154_run0 0 0 3 7 (105308145877424) false = box27919_11_gram154_left := by decide +kernel

private def box27919_11_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram154_run0 0 0 3 7 (105308145877424) true).map Grid.toRows)
private def box27919_11_gram154_right : Option (Grid 12) := box27919_11_gram154_rightRows.map Grid.ofRows
private theorem box27919_11_gram154_right_eq : splitChild? row27919Orientation.signs box27919_11_gram154_run0 0 0 3 7 (105308145877424) true = box27919_11_gram154_right := by decide +kernel

private def box27919_11_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram154_left.bind (run row27919Orientation.signs 4 0x9573978398738273))).map Grid.toRows)
private def box27919_11_gram155_run0 : Option (Grid 12) := box27919_11_gram155_run0Rows.map Grid.ofRows
private theorem box27919_11_gram155_run0_eq : (box27919_11_gram154_left.bind (run row27919Orientation.signs 4 0x9573978398738273)) = box27919_11_gram155_run0 := by decide +kernel

private theorem box27919_11_gram155_run : box27919_11_gram154_left.bind (run row27919Orientation.signs 4 0x9573978398738273) = box27919_11_gram155_run0 :=
  box27919_11_gram155_run0_eq

private def box27919_11_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram155_run0 0 0 1 7 (-81468816110441) false).map Grid.toRows)
private def box27919_11_gram155_left : Option (Grid 12) := box27919_11_gram155_leftRows.map Grid.ofRows
private theorem box27919_11_gram155_left_eq : splitChild? row27919Orientation.signs box27919_11_gram155_run0 0 0 1 7 (-81468816110441) false = box27919_11_gram155_left := by decide +kernel

private def box27919_11_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram155_run0 0 0 1 7 (-81468816110441) true).map Grid.toRows)
private def box27919_11_gram155_right : Option (Grid 12) := box27919_11_gram155_rightRows.map Grid.ofRows
private theorem box27919_11_gram155_right_eq : splitChild? row27919Orientation.signs box27919_11_gram155_run0 0 0 1 7 (-81468816110441) true = box27919_11_gram155_right := by decide +kernel

private def box27919_11_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram155_left.bind (run row27919Orientation.signs 32 0x21b6b281b17582736173b75361828132213063203210b3978273b75361526052b78121303210b397b1758193b753502121303210b397917591732173b753827152713271))).map Grid.toRows)
private def box27919_11_gram156_run0 : Option (Grid 12) := box27919_11_gram156_run0Rows.map Grid.ofRows
private theorem box27919_11_gram156_run0_eq : (box27919_11_gram155_left.bind (run row27919Orientation.signs 32 0x21b6b281b17582736173b75361828132213063203210b3978273b75361526052b78121303210b397b1758193b753502121303210b397917591732173b753827152713271)) = box27919_11_gram156_run0 := by decide +kernel

private def box27919_11_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram156_run0.bind (run row27919Orientation.signs 2 0x21b6b281))).map Grid.toRows)
private def box27919_11_gram156_run32 : Option (Grid 12) := box27919_11_gram156_run32Rows.map Grid.ofRows
private theorem box27919_11_gram156_run32_eq : (box27919_11_gram156_run0.bind (run row27919Orientation.signs 2 0x21b6b281)) = box27919_11_gram156_run32 := by decide +kernel

private theorem box27919_11_gram156_run : box27919_11_gram155_left.bind (run row27919Orientation.signs 34 0x21b6b281b17582736173b75361828132213063203210b3978273b75361526052b78121303210b397b1758193b753502121303210b397917591732173b753827152713271) = box27919_11_gram156_run32 :=
  run_from_eq row27919Orientation.signs 32 2 0x21b6b281b17582736173b75361828132213063203210b3978273b75361526052b78121303210b397b1758193b753502121303210b397917591732173b753827152713271 box27919_11_gram156_run0_eq (box27919_11_gram156_run32_eq)

def box27919_11_gram156 : Tree 12 := .close 34 0x21b6b281b17582736173b75361828132213063203210b3978273b75361526052b78121303210b397b1758193b753502121303210b397917591732173b753827152713271
private theorem box27919_11_gram156_checked : box27919_11_gram156.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram155_left = true :=
  Tree.checkToFrom_close_eq box27919_11_gram156_run (by decide +kernel)

private def box27919_11_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram155_right.bind (run row27919Orientation.signs 32 0xa253618261a8a574a174a890a790a893a043a062a852a352a395a574a893a253a543a352a791a395a574a543a143a352a791a395a574a543a143a791a395a543a143a352a395a095a543a352a031a395a295a253a543a395a574a791a394a194618460528571403194759175987392739173817390738073975392535043615254715371437152717031))).map Grid.toRows)
private def box27919_11_gram157_run0 : Option (Grid 12) := box27919_11_gram157_run0Rows.map Grid.ofRows
private theorem box27919_11_gram157_run0_eq : (box27919_11_gram155_right.bind (run row27919Orientation.signs 32 0xa253618261a8a574a174a890a790a893a043a062a852a352a395a574a893a253a543a352a791a395a574a543a143a352a791a395a574a543a143a791a395a543a143a352a395a095a543a352a031a395a295a253a543a395a574a791a394a194618460528571403194759175987392739173817390738073975392535043615254715371437152717031)) = box27919_11_gram157_run0 := by decide +kernel

private def box27919_11_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram157_run0.bind (run row27919Orientation.signs 32 0xa253618261a8a574a174a890a790a893a043a062a852a352a395a574a893a253a543a352a791a395a574a543a143a352a791a395a574a543a143a791a395a543a143a352a395a095a543))).map Grid.toRows)
private def box27919_11_gram157_run32 : Option (Grid 12) := box27919_11_gram157_run32Rows.map Grid.ofRows
private theorem box27919_11_gram157_run32_eq : (box27919_11_gram157_run0.bind (run row27919Orientation.signs 32 0xa253618261a8a574a174a890a790a893a043a062a852a352a395a574a893a253a543a352a791a395a574a543a143a352a791a395a574a543a143a791a395a543a143a352a395a095a543)) = box27919_11_gram157_run32 := by decide +kernel

private def box27919_11_gram157_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram157_run32.bind (run row27919Orientation.signs 5 0xa253618261a8a574a174))).map Grid.toRows)
private def box27919_11_gram157_run64 : Option (Grid 12) := box27919_11_gram157_run64Rows.map Grid.ofRows
private theorem box27919_11_gram157_run64_eq : (box27919_11_gram157_run32.bind (run row27919Orientation.signs 5 0xa253618261a8a574a174)) = box27919_11_gram157_run64 := by decide +kernel

private theorem box27919_11_gram157_run : box27919_11_gram155_right.bind (run row27919Orientation.signs 69 0xa253618261a8a574a174a890a790a893a043a062a852a352a395a574a893a253a543a352a791a395a574a543a143a352a791a395a574a543a143a791a395a543a143a352a395a095a543a352a031a395a295a253a543a395a574a791a394a194618460528571403194759175987392739173817390738073975392535043615254715371437152717031) = box27919_11_gram157_run64 :=
  run_from_eq row27919Orientation.signs 32 37 0xa253618261a8a574a174a890a790a893a043a062a852a352a395a574a893a253a543a352a791a395a574a543a143a352a791a395a574a543a143a791a395a543a143a352a395a095a543a352a031a395a295a253a543a395a574a791a394a194618460528571403194759175987392739173817390738073975392535043615254715371437152717031 box27919_11_gram157_run0_eq (run_from_eq row27919Orientation.signs 32 5 0xa253618261a8a574a174a890a790a893a043a062a852a352a395a574a893a253a543a352a791a395a574a543a143a352a791a395a574a543a143a791a395a543a143a352a395a095a543 box27919_11_gram157_run32_eq (box27919_11_gram157_run64_eq))

private def box27919_11_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram157_run64 0 0 3 7 (99607276200829) false).map Grid.toRows)
private def box27919_11_gram157_left : Option (Grid 12) := box27919_11_gram157_leftRows.map Grid.ofRows
private theorem box27919_11_gram157_left_eq : splitChild? row27919Orientation.signs box27919_11_gram157_run64 0 0 3 7 (99607276200829) false = box27919_11_gram157_left := by decide +kernel

private def box27919_11_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram157_run64 0 0 3 7 (99607276200829) true).map Grid.toRows)
private def box27919_11_gram157_right : Option (Grid 12) := box27919_11_gram157_rightRows.map Grid.ofRows
private theorem box27919_11_gram157_right_eq : splitChild? row27919Orientation.signs box27919_11_gram157_run64 0 0 3 7 (99607276200829) true = box27919_11_gram157_right := by decide +kernel

private def box27919_11_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram157_left.bind (run row27919Orientation.signs 32 0x219792a5a2957194a5749574917495739273917394a0a790a5902180a7405297509792a5a0959475978395738273907380739753a543a0626081537143717031))).map Grid.toRows)
private def box27919_11_gram158_run0 : Option (Grid 12) := box27919_11_gram158_run0Rows.map Grid.ofRows
private theorem box27919_11_gram158_run0_eq : (box27919_11_gram157_left.bind (run row27919Orientation.signs 32 0x219792a5a2957194a5749574917495739273917394a0a790a5902180a7405297509792a5a0959475978395738273907380739753a543a0626081537143717031)) = box27919_11_gram158_run0 := by decide +kernel

private theorem box27919_11_gram158_run : box27919_11_gram157_left.bind (run row27919Orientation.signs 32 0x219792a5a2957194a5749574917495739273917394a0a790a5902180a7405297509792a5a0959475978395738273907380739753a543a0626081537143717031) = box27919_11_gram158_run0 :=
  box27919_11_gram158_run0_eq

def box27919_11_gram158 : Tree 12 := .close 32 0x219792a5a2957194a5749574917495739273917394a0a790a5902180a7405297509792a5a0959475978395738273907380739753a543a0626081537143717031
private theorem box27919_11_gram158_checked : box27919_11_gram158.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram157_left = true :=
  Tree.checkToFrom_close_eq box27919_11_gram158_run (by decide +kernel)

private def box27919_11_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram157_right.bind (run row27919Orientation.signs 31 0xa893a862a352a28182618621a890a5906180a840213052a9529792a5a3959573927382738173907380739753a5436082a062a35260815371437132717031))).map Grid.toRows)
private def box27919_11_gram159_run0 : Option (Grid 12) := box27919_11_gram159_run0Rows.map Grid.ofRows
private theorem box27919_11_gram159_run0_eq : (box27919_11_gram157_right.bind (run row27919Orientation.signs 31 0xa893a862a352a28182618621a890a5906180a840213052a9529792a5a3959573927382738173907380739753a5436082a062a35260815371437132717031)) = box27919_11_gram159_run0 := by decide +kernel

private theorem box27919_11_gram159_run : box27919_11_gram157_right.bind (run row27919Orientation.signs 31 0xa893a862a352a28182618621a890a5906180a840213052a9529792a5a3959573927382738173907380739753a5436082a062a35260815371437132717031) = box27919_11_gram159_run0 :=
  box27919_11_gram159_run0_eq

def box27919_11_gram159 : Tree 12 := .close 31 0xa893a862a352a28182618621a890a5906180a840213052a9529792a5a3959573927382738173907380739753a5436082a062a35260815371437132717031
private theorem box27919_11_gram159_checked : box27919_11_gram159.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram157_right = true :=
  Tree.checkToFrom_close_eq box27919_11_gram159_run (by decide +kernel)

def box27919_11_gram157 : Tree 12 := .split 69 0xa253618261a8a574a174a890a790a893a043a062a852a352a395a574a893a253a543a352a791a395a574a543a143a352a791a395a574a543a143a791a395a543a143a352a395a095a543a352a031a395a295a253a543a395a574a791a394a194618460528571403194759175987392739173817390738073975392535043615254715371437152717031 3 7 (99607276200829) box27919_11_gram158 box27919_11_gram159
private theorem box27919_11_gram157_checked : box27919_11_gram157.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram155_right = true :=
  Tree.checkToFrom_split_eq box27919_11_gram157_run box27919_11_gram157_left_eq box27919_11_gram157_right_eq box27919_11_gram158_checked box27919_11_gram159_checked

def box27919_11_gram155 : Tree 12 := .split 4 0x9573978398738273 1 7 (-81468816110441) box27919_11_gram156 box27919_11_gram157
private theorem box27919_11_gram155_checked : box27919_11_gram155.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram154_left = true :=
  Tree.checkToFrom_split_eq box27919_11_gram155_run box27919_11_gram155_left_eq box27919_11_gram155_right_eq box27919_11_gram156_checked box27919_11_gram157_checked

private def box27919_11_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram154_right.bind (run row27919Orientation.signs 14 0x20866082806260216182615221308193987382739173807332717031))).map Grid.toRows)
private def box27919_11_gram160_run0 : Option (Grid 12) := box27919_11_gram160_run0Rows.map Grid.ofRows
private theorem box27919_11_gram160_run0_eq : (box27919_11_gram154_right.bind (run row27919Orientation.signs 14 0x20866082806260216182615221308193987382739173807332717031)) = box27919_11_gram160_run0 := by decide +kernel

private theorem box27919_11_gram160_run : box27919_11_gram154_right.bind (run row27919Orientation.signs 14 0x20866082806260216182615221308193987382739173807332717031) = box27919_11_gram160_run0 :=
  box27919_11_gram160_run0_eq

def box27919_11_gram160 : Tree 12 := .close 14 0x20866082806260216182615221308193987382739173807332717031
private theorem box27919_11_gram160_checked : box27919_11_gram160.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram154_right = true :=
  Tree.checkToFrom_close_eq box27919_11_gram160_run (by decide +kernel)

def box27919_11_gram154 : Tree 12 := .split 2 0x43509175 3 7 (105308145877424) box27919_11_gram155 box27919_11_gram160
private theorem box27919_11_gram154_checked : box27919_11_gram154.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram152_right = true :=
  Tree.checkToFrom_split_eq box27919_11_gram154_run box27919_11_gram154_left_eq box27919_11_gram154_right_eq box27919_11_gram155_checked box27919_11_gram160_checked

def box27919_11_gram152 : Tree 12 := .split 20 0x32102130321050212130321021303210978398702130321097839870213097838073975332717031 1 7 (-92663385251509) box27919_11_gram153 box27919_11_gram154
theorem box27919_11_gram152_checked : box27919_11_gram152.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram110_right = true :=
  Tree.checkToFrom_split_eq box27919_11_gram152_run box27919_11_gram152_left_eq box27919_11_gram152_right_eq box27919_11_gram153_checked box27919_11_gram154_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
