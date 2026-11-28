module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box12.Bounds

/-! # Gram checks for row 27919 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_12_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram110_right.bind (run row27919Orientation.signs 20 0x42813210213032102130321050219870213032109783827398702130321097838073975332717031))).map Grid.toRows)
private def box27919_12_gram150_run0 : Option (Grid 12) := box27919_12_gram150_run0Rows.map Grid.ofRows
private theorem box27919_12_gram150_run0_eq : (box27919_12_gram110_right.bind (run row27919Orientation.signs 20 0x42813210213032102130321050219870213032109783827398702130321097838073975332717031)) = box27919_12_gram150_run0 := by decide +kernel

private theorem box27919_12_gram150_run : box27919_12_gram110_right.bind (run row27919Orientation.signs 20 0x42813210213032102130321050219870213032109783827398702130321097838073975332717031) = box27919_12_gram150_run0 :=
  box27919_12_gram150_run0_eq

private def box27919_12_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram150_run0 0 0 1 7 (-91495751703727) false).map Grid.toRows)
private def box27919_12_gram150_left : Option (Grid 12) := box27919_12_gram150_leftRows.map Grid.ofRows
private theorem box27919_12_gram150_left_eq : splitChild? row27919Orientation.signs box27919_12_gram150_run0 0 0 1 7 (-91495751703727) false = box27919_12_gram150_left := by decide +kernel

private def box27919_12_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram150_run0 0 0 1 7 (-91495751703727) true).map Grid.toRows)
private def box27919_12_gram150_right : Option (Grid 12) := box27919_12_gram150_rightRows.map Grid.ofRows
private theorem box27919_12_gram150_right_eq : splitChild? row27919Orientation.signs box27919_12_gram150_run0 0 0 1 7 (-91495751703727) true = box27919_12_gram150_right := by decide +kernel

private def box27919_12_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram150_left.bind (run row27919Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27919_12_gram151_run0 : Option (Grid 12) := box27919_12_gram151_run0Rows.map Grid.ofRows
private theorem box27919_12_gram151_run0_eq : (box27919_12_gram150_left.bind (run row27919Orientation.signs 1 0x3271)) = box27919_12_gram151_run0 := by decide +kernel

private theorem box27919_12_gram151_run : box27919_12_gram150_left.bind (run row27919Orientation.signs 1 0x3271) = box27919_12_gram151_run0 :=
  box27919_12_gram151_run0_eq

def box27919_12_gram151 : Tree 12 := .close 1 0x3271
private theorem box27919_12_gram151_checked : box27919_12_gram151.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram150_left = true :=
  Tree.checkToFrom_close_eq box27919_12_gram151_run (by decide +kernel)

private def box27919_12_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram150_right.bind (run row27919Orientation.signs 1 0x4350))).map Grid.toRows)
private def box27919_12_gram152_run0 : Option (Grid 12) := box27919_12_gram152_run0Rows.map Grid.ofRows
private theorem box27919_12_gram152_run0_eq : (box27919_12_gram150_right.bind (run row27919Orientation.signs 1 0x4350)) = box27919_12_gram152_run0 := by decide +kernel

private theorem box27919_12_gram152_run : box27919_12_gram150_right.bind (run row27919Orientation.signs 1 0x4350) = box27919_12_gram152_run0 :=
  box27919_12_gram152_run0_eq

private def box27919_12_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram152_run0 0 0 3 7 (105707281496156) false).map Grid.toRows)
private def box27919_12_gram152_left : Option (Grid 12) := box27919_12_gram152_leftRows.map Grid.ofRows
private theorem box27919_12_gram152_left_eq : splitChild? row27919Orientation.signs box27919_12_gram152_run0 0 0 3 7 (105707281496156) false = box27919_12_gram152_left := by decide +kernel

private def box27919_12_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram152_run0 0 0 3 7 (105707281496156) true).map Grid.toRows)
private def box27919_12_gram152_right : Option (Grid 12) := box27919_12_gram152_rightRows.map Grid.ofRows
private theorem box27919_12_gram152_right_eq : splitChild? row27919Orientation.signs box27919_12_gram152_run0 0 0 3 7 (105707281496156) true = box27919_12_gram152_right := by decide +kernel

private def box27919_12_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram152_left.bind (run row27919Orientation.signs 13 0xb397b753b397b7939573b7539753b39853979175978398738273))).map Grid.toRows)
private def box27919_12_gram153_run0 : Option (Grid 12) := box27919_12_gram153_run0Rows.map Grid.ofRows
private theorem box27919_12_gram153_run0_eq : (box27919_12_gram152_left.bind (run row27919Orientation.signs 13 0xb397b753b397b7939573b7539753b39853979175978398738273)) = box27919_12_gram153_run0 := by decide +kernel

private theorem box27919_12_gram153_run : box27919_12_gram152_left.bind (run row27919Orientation.signs 13 0xb397b753b397b7939573b7539753b39853979175978398738273) = box27919_12_gram153_run0 :=
  box27919_12_gram153_run0_eq

private def box27919_12_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram153_run0 0 0 1 7 (-81178476011147) false).map Grid.toRows)
private def box27919_12_gram153_left : Option (Grid 12) := box27919_12_gram153_leftRows.map Grid.ofRows
private theorem box27919_12_gram153_left_eq : splitChild? row27919Orientation.signs box27919_12_gram153_run0 0 0 1 7 (-81178476011147) false = box27919_12_gram153_left := by decide +kernel

private def box27919_12_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram153_run0 0 0 1 7 (-81178476011147) true).map Grid.toRows)
private def box27919_12_gram153_right : Option (Grid 12) := box27919_12_gram153_rightRows.map Grid.ofRows
private theorem box27919_12_gram153_right_eq : splitChild? row27919Orientation.signs box27919_12_gram153_run0 0 0 1 7 (-81178476011147) true = box27919_12_gram153_right := by decide +kernel

private def box27919_12_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram153_left.bind (run row27919Orientation.signs 32 0x321021b6b1756173b75361828132b281213063203210b3976097b17582739073b7539753813270327621532121303210b39782736173b7536152b78121306320321076b9b397b175819391732173b753605250328271527132717031))).map Grid.toRows)
private def box27919_12_gram154_run0 : Option (Grid 12) := box27919_12_gram154_run0Rows.map Grid.ofRows
private theorem box27919_12_gram154_run0_eq : (box27919_12_gram153_left.bind (run row27919Orientation.signs 32 0x321021b6b1756173b75361828132b281213063203210b3976097b17582739073b7539753813270327621532121303210b39782736173b7536152b78121306320321076b9b397b175819391732173b753605250328271527132717031)) = box27919_12_gram154_run0 := by decide +kernel

private def box27919_12_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram154_run0.bind (run row27919Orientation.signs 14 0x321021b6b1756173b75361828132b281213063203210b3976097b175))).map Grid.toRows)
private def box27919_12_gram154_run32 : Option (Grid 12) := box27919_12_gram154_run32Rows.map Grid.ofRows
private theorem box27919_12_gram154_run32_eq : (box27919_12_gram154_run0.bind (run row27919Orientation.signs 14 0x321021b6b1756173b75361828132b281213063203210b3976097b175)) = box27919_12_gram154_run32 := by decide +kernel

private theorem box27919_12_gram154_run : box27919_12_gram153_left.bind (run row27919Orientation.signs 46 0x321021b6b1756173b75361828132b281213063203210b3976097b17582739073b7539753813270327621532121303210b39782736173b7536152b78121306320321076b9b397b175819391732173b753605250328271527132717031) = box27919_12_gram154_run32 :=
  run_from_eq row27919Orientation.signs 32 14 0x321021b6b1756173b75361828132b281213063203210b3976097b17582739073b7539753813270327621532121303210b39782736173b7536152b78121306320321076b9b397b175819391732173b753605250328271527132717031 box27919_12_gram154_run0_eq (box27919_12_gram154_run32_eq)

def box27919_12_gram154 : Tree 12 := .close 46 0x321021b6b1756173b75361828132b281213063203210b3976097b17582739073b7539753813270327621532121303210b39782736173b7536152b78121306320321076b9b397b175819391732173b753605250328271527132717031
private theorem box27919_12_gram154_checked : box27919_12_gram154.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram153_left = true :=
  Tree.checkToFrom_close_eq box27919_12_gram154_run (by decide +kernel)

private def box27919_12_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram153_right.bind (run row27919Orientation.signs 32 0x5421213042a94297329792a5a295a57494a0a790a590a740a0626081a295a543a043618261a892a5a395a852a295a574a174a893a543a352a791a395a295a574a174a253a543a352a791a031a395a574a174a791a394a194618440319475917585739273917381739073975392536152547153714371527142717031))).map Grid.toRows)
private def box27919_12_gram155_run0 : Option (Grid 12) := box27919_12_gram155_run0Rows.map Grid.ofRows
private theorem box27919_12_gram155_run0_eq : (box27919_12_gram153_right.bind (run row27919Orientation.signs 32 0x5421213042a94297329792a5a295a57494a0a790a590a740a0626081a295a543a043618261a892a5a395a852a295a574a174a893a543a352a791a395a295a574a174a253a543a352a791a031a395a574a174a791a394a194618440319475917585739273917381739073975392536152547153714371527142717031)) = box27919_12_gram155_run0 := by decide +kernel

private def box27919_12_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram155_run0.bind (run row27919Orientation.signs 30 0x5421213042a94297329792a5a295a57494a0a790a590a740a0626081a295a543a043618261a892a5a395a852a295a574a174a893a543a352a791a395))).map Grid.toRows)
private def box27919_12_gram155_run32 : Option (Grid 12) := box27919_12_gram155_run32Rows.map Grid.ofRows
private theorem box27919_12_gram155_run32_eq : (box27919_12_gram155_run0.bind (run row27919Orientation.signs 30 0x5421213042a94297329792a5a295a57494a0a790a590a740a0626081a295a543a043618261a892a5a395a852a295a574a174a893a543a352a791a395)) = box27919_12_gram155_run32 := by decide +kernel

private theorem box27919_12_gram155_run : box27919_12_gram153_right.bind (run row27919Orientation.signs 62 0x5421213042a94297329792a5a295a57494a0a790a590a740a0626081a295a543a043618261a892a5a395a852a295a574a174a893a543a352a791a395a295a574a174a253a543a352a791a031a395a574a174a791a394a194618440319475917585739273917381739073975392536152547153714371527142717031) = box27919_12_gram155_run32 :=
  run_from_eq row27919Orientation.signs 32 30 0x5421213042a94297329792a5a295a57494a0a790a590a740a0626081a295a543a043618261a892a5a395a852a295a574a174a893a543a352a791a395a295a574a174a253a543a352a791a031a395a574a174a791a394a194618440319475917585739273917381739073975392536152547153714371527142717031 box27919_12_gram155_run0_eq (box27919_12_gram155_run32_eq)

def box27919_12_gram155 : Tree 12 := .close 62 0x5421213042a94297329792a5a295a57494a0a790a590a740a0626081a295a543a043618261a892a5a395a852a295a574a174a893a543a352a791a395a295a574a174a253a543a352a791a031a395a574a174a791a394a194618440319475917585739273917381739073975392536152547153714371527142717031
private theorem box27919_12_gram155_checked : box27919_12_gram155.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram153_right = true :=
  Tree.checkToFrom_close_eq box27919_12_gram155_run (by decide +kernel)

def box27919_12_gram153 : Tree 12 := .split 13 0xb397b753b397b7939573b7539753b39853979175978398738273 1 7 (-81178476011147) box27919_12_gram154 box27919_12_gram155
private theorem box27919_12_gram153_checked : box27919_12_gram153.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram152_left = true :=
  Tree.checkToFrom_split_eq box27919_12_gram153_run box27919_12_gram153_left_eq box27919_12_gram153_right_eq box27919_12_gram154_checked box27919_12_gram155_checked

private def box27919_12_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram152_right.bind (run row27919Orientation.signs 16 0x321021b6b19595739173618261528132b2812130321097839873827321733271))).map Grid.toRows)
private def box27919_12_gram156_run0 : Option (Grid 12) := box27919_12_gram156_run0Rows.map Grid.ofRows
private theorem box27919_12_gram156_run0_eq : (box27919_12_gram152_right.bind (run row27919Orientation.signs 16 0x321021b6b19595739173618261528132b2812130321097839873827321733271)) = box27919_12_gram156_run0 := by decide +kernel

private theorem box27919_12_gram156_run : box27919_12_gram152_right.bind (run row27919Orientation.signs 16 0x321021b6b19595739173618261528132b2812130321097839873827321733271) = box27919_12_gram156_run0 :=
  box27919_12_gram156_run0_eq

def box27919_12_gram156 : Tree 12 := .close 16 0x321021b6b19595739173618261528132b2812130321097839873827321733271
private theorem box27919_12_gram156_checked : box27919_12_gram156.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram152_right = true :=
  Tree.checkToFrom_close_eq box27919_12_gram156_run (by decide +kernel)

def box27919_12_gram152 : Tree 12 := .split 1 0x4350 3 7 (105707281496156) box27919_12_gram153 box27919_12_gram156
private theorem box27919_12_gram152_checked : box27919_12_gram152.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram150_right = true :=
  Tree.checkToFrom_split_eq box27919_12_gram152_run box27919_12_gram152_left_eq box27919_12_gram152_right_eq box27919_12_gram153_checked box27919_12_gram156_checked

def box27919_12_gram150 : Tree 12 := .split 20 0x42813210213032102130321050219870213032109783827398702130321097838073975332717031 1 7 (-91495751703727) box27919_12_gram151 box27919_12_gram152
theorem box27919_12_gram150_checked : box27919_12_gram150.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram110_right = true :=
  Tree.checkToFrom_split_eq box27919_12_gram150_run box27919_12_gram150_left_eq box27919_12_gram150_right_eq box27919_12_gram151_checked box27919_12_gram152_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
