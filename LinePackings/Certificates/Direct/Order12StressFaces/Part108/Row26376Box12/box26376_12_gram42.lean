module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box12.Bounds

/-! # Gram checks for row 26376 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26376_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram24_right.bind (run row26376Orientation.signs 21 0x65b1b16565b1b16565b1b16565b1b16565b13210b16591b465b15041b16565b1b4615461604161b5ba81))).map Grid.toRows)
private def box26376_12_gram42_run0 : Option (Grid 12) := box26376_12_gram42_run0Rows.map Grid.ofRows
private theorem box26376_12_gram42_run0_eq : (box26376_12_gram24_right.bind (run row26376Orientation.signs 21 0x65b1b16565b1b16565b1b16565b1b16565b13210b16591b465b15041b16565b1b4615461604161b5ba81)) = box26376_12_gram42_run0 := by decide +kernel

private theorem box26376_12_gram42_run : box26376_12_gram24_right.bind (run row26376Orientation.signs 21 0x65b1b16565b1b16565b1b16565b1b16565b13210b16591b465b15041b16565b1b4615461604161b5ba81) = box26376_12_gram42_run0 :=
  box26376_12_gram42_run0_eq

private def box26376_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram42_run0 0 0 3 11 (-45983688587637) false).map Grid.toRows)
private def box26376_12_gram42_left : Option (Grid 12) := box26376_12_gram42_leftRows.map Grid.ofRows
private theorem box26376_12_gram42_left_eq : splitChild? row26376Orientation.signs box26376_12_gram42_run0 0 0 3 11 (-45983688587637) false = box26376_12_gram42_left := by decide +kernel

private def box26376_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram42_run0 0 0 3 11 (-45983688587637) true).map Grid.toRows)
private def box26376_12_gram42_right : Option (Grid 12) := box26376_12_gram42_rightRows.map Grid.ofRows
private theorem box26376_12_gram42_right_eq : splitChild? row26376Orientation.signs box26376_12_gram42_run0 0 0 3 11 (-45983688587637) true = box26376_12_gram42_right := by decide +kernel

private def box26376_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram42_left.bind (run row26376Orientation.signs 4 0xa395a9b3a3b853b1))).map Grid.toRows)
private def box26376_12_gram43_run0 : Option (Grid 12) := box26376_12_gram43_run0Rows.map Grid.ofRows
private theorem box26376_12_gram43_run0_eq : (box26376_12_gram42_left.bind (run row26376Orientation.signs 4 0xa395a9b3a3b853b1)) = box26376_12_gram43_run0 := by decide +kernel

private theorem box26376_12_gram43_run : box26376_12_gram42_left.bind (run row26376Orientation.signs 4 0xa395a9b3a3b853b1) = box26376_12_gram43_run0 :=
  box26376_12_gram43_run0_eq

private def box26376_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram43_run0 0 0 3 11 (-55681452139227) false).map Grid.toRows)
private def box26376_12_gram43_left : Option (Grid 12) := box26376_12_gram43_leftRows.map Grid.ofRows
private theorem box26376_12_gram43_left_eq : splitChild? row26376Orientation.signs box26376_12_gram43_run0 0 0 3 11 (-55681452139227) false = box26376_12_gram43_left := by decide +kernel

private def box26376_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram43_run0 0 0 3 11 (-55681452139227) true).map Grid.toRows)
private def box26376_12_gram43_right : Option (Grid 12) := box26376_12_gram43_rightRows.map Grid.ofRows
private theorem box26376_12_gram43_right_eq : splitChild? row26376Orientation.signs box26376_12_gram43_run0 0 0 3 11 (-55681452139227) true = box26376_12_gram43_right := by decide +kernel

private def box26376_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram43_left.bind (run row26376Orientation.signs 32 0xb9a3ba8393a2a392a972ba62b932b261a261a62121303210a3b892a7a29721a6a6b5a19593b491b3ba83ba5392539143a2615261a6213250213091baa9b8a3b892a7a297a6b5a1b5b9a5a39593b498b35293ba83ba539253a681526132502130a9b8a3b893b892a7a297b9a5a39593b498b35293ba839253ba813250a9b8a3b893b892a7a297a1b5b9a598a5a39593b4a9b398b385b35293ba83ba5386b185b18561526198412160325092a7a297b9a5a395a9b381b3ba83814350b1526160312160a3b8a3959864a9b384b391b3ba83b953b04363b153b1b431))).map Grid.toRows)
private def box26376_12_gram44_run0 : Option (Grid 12) := box26376_12_gram44_run0Rows.map Grid.ofRows
private theorem box26376_12_gram44_run0_eq : (box26376_12_gram43_left.bind (run row26376Orientation.signs 32 0xb9a3ba8393a2a392a972ba62b932b261a261a62121303210a3b892a7a29721a6a6b5a19593b491b3ba83ba5392539143a2615261a6213250213091baa9b8a3b892a7a297a6b5a1b5b9a5a39593b498b35293ba83ba539253a681526132502130a9b8a3b893b892a7a297b9a5a39593b498b35293ba839253ba813250a9b8a3b893b892a7a297a1b5b9a598a5a39593b4a9b398b385b35293ba83ba5386b185b18561526198412160325092a7a297b9a5a395a9b381b3ba83814350b1526160312160a3b8a3959864a9b384b391b3ba83b953b04363b153b1b431)) = box26376_12_gram44_run0 := by decide +kernel

private def box26376_12_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram44_run0.bind (run row26376Orientation.signs 32 0xb9a3ba8393a2a392a972ba62b932b261a261a62121303210a3b892a7a29721a6a6b5a19593b491b3ba83ba5392539143a2615261a6213250213091baa9b8a3b892a7a297a6b5a1b5b9a5a39593b498b35293ba83ba539253a681526132502130a9b8a3b893b892a7a297b9a5a39593b498b35293ba839253ba813250a9b8a3b893b892a7a297a1b5b9a598a5a39593b4a9b398b385b35293ba83))).map Grid.toRows)
private def box26376_12_gram44_run32 : Option (Grid 12) := box26376_12_gram44_run32Rows.map Grid.ofRows
private theorem box26376_12_gram44_run32_eq : (box26376_12_gram44_run0.bind (run row26376Orientation.signs 32 0xb9a3ba8393a2a392a972ba62b932b261a261a62121303210a3b892a7a29721a6a6b5a19593b491b3ba83ba5392539143a2615261a6213250213091baa9b8a3b892a7a297a6b5a1b5b9a5a39593b498b35293ba83ba539253a681526132502130a9b8a3b893b892a7a297b9a5a39593b498b35293ba839253ba813250a9b8a3b893b892a7a297a1b5b9a598a5a39593b4a9b398b385b35293ba83)) = box26376_12_gram44_run32 := by decide +kernel

private def box26376_12_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram44_run32.bind (run row26376Orientation.signs 32 0xb9a3ba8393a2a392a972ba62b932b261a261a62121303210a3b892a7a29721a6a6b5a19593b491b3ba83ba5392539143a2615261a6213250213091baa9b8a3b892a7a297a6b5a1b5b9a5a39593b498b35293ba83ba539253a681))).map Grid.toRows)
private def box26376_12_gram44_run64 : Option (Grid 12) := box26376_12_gram44_run64Rows.map Grid.ofRows
private theorem box26376_12_gram44_run64_eq : (box26376_12_gram44_run32.bind (run row26376Orientation.signs 32 0xb9a3ba8393a2a392a972ba62b932b261a261a62121303210a3b892a7a29721a6a6b5a19593b491b3ba83ba5392539143a2615261a6213250213091baa9b8a3b892a7a297a6b5a1b5b9a5a39593b498b35293ba83ba539253a681)) = box26376_12_gram44_run64 := by decide +kernel

private def box26376_12_gram44_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram44_run64.bind (run row26376Orientation.signs 13 0xb9a3ba8393a2a392a972ba62b932b261a261a62121303210a3b8))).map Grid.toRows)
private def box26376_12_gram44_run96 : Option (Grid 12) := box26376_12_gram44_run96Rows.map Grid.ofRows
private theorem box26376_12_gram44_run96_eq : (box26376_12_gram44_run64.bind (run row26376Orientation.signs 13 0xb9a3ba8393a2a392a972ba62b932b261a261a62121303210a3b8)) = box26376_12_gram44_run96 := by decide +kernel

private theorem box26376_12_gram44_run : box26376_12_gram43_left.bind (run row26376Orientation.signs 109 0xb9a3ba8393a2a392a972ba62b932b261a261a62121303210a3b892a7a29721a6a6b5a19593b491b3ba83ba5392539143a2615261a6213250213091baa9b8a3b892a7a297a6b5a1b5b9a5a39593b498b35293ba83ba539253a681526132502130a9b8a3b893b892a7a297b9a5a39593b498b35293ba839253ba813250a9b8a3b893b892a7a297a1b5b9a598a5a39593b4a9b398b385b35293ba83ba5386b185b18561526198412160325092a7a297b9a5a395a9b381b3ba83814350b1526160312160a3b8a3959864a9b384b391b3ba83b953b04363b153b1b431) = box26376_12_gram44_run96 :=
  run_from_eq row26376Orientation.signs 32 77 0xb9a3ba8393a2a392a972ba62b932b261a261a62121303210a3b892a7a29721a6a6b5a19593b491b3ba83ba5392539143a2615261a6213250213091baa9b8a3b892a7a297a6b5a1b5b9a5a39593b498b35293ba83ba539253a681526132502130a9b8a3b893b892a7a297b9a5a39593b498b35293ba839253ba813250a9b8a3b893b892a7a297a1b5b9a598a5a39593b4a9b398b385b35293ba83ba5386b185b18561526198412160325092a7a297b9a5a395a9b381b3ba83814350b1526160312160a3b8a3959864a9b384b391b3ba83b953b04363b153b1b431 box26376_12_gram44_run0_eq (run_from_eq row26376Orientation.signs 32 45 0xb9a3ba8393a2a392a972ba62b932b261a261a62121303210a3b892a7a29721a6a6b5a19593b491b3ba83ba5392539143a2615261a6213250213091baa9b8a3b892a7a297a6b5a1b5b9a5a39593b498b35293ba83ba539253a681526132502130a9b8a3b893b892a7a297b9a5a39593b498b35293ba839253ba813250a9b8a3b893b892a7a297a1b5b9a598a5a39593b4a9b398b385b35293ba83 box26376_12_gram44_run32_eq (run_from_eq row26376Orientation.signs 32 13 0xb9a3ba8393a2a392a972ba62b932b261a261a62121303210a3b892a7a29721a6a6b5a19593b491b3ba83ba5392539143a2615261a6213250213091baa9b8a3b892a7a297a6b5a1b5b9a5a39593b498b35293ba83ba539253a681 box26376_12_gram44_run64_eq (box26376_12_gram44_run96_eq)))

def box26376_12_gram44 : Tree 12 := .close 109 0xb9a3ba8393a2a392a972ba62b932b261a261a62121303210a3b892a7a29721a6a6b5a19593b491b3ba83ba5392539143a2615261a6213250213091baa9b8a3b892a7a297a6b5a1b5b9a5a39593b498b35293ba83ba539253a681526132502130a9b8a3b893b892a7a297b9a5a39593b498b35293ba839253ba813250a9b8a3b893b892a7a297a1b5b9a598a5a39593b4a9b398b385b35293ba83ba5386b185b18561526198412160325092a7a297b9a5a395a9b381b3ba83814350b1526160312160a3b8a3959864a9b384b391b3ba83b953b04363b153b1b431
private theorem box26376_12_gram44_checked : box26376_12_gram44.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram43_left = true :=
  Tree.checkToFrom_close_eq box26376_12_gram44_run (by decide +kernel)

private def box26376_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram43_right.bind (run row26376Orientation.signs 10 0x985385b185615261216081b3814384b391b3b953))).map Grid.toRows)
private def box26376_12_gram45_run0 : Option (Grid 12) := box26376_12_gram45_run0Rows.map Grid.ofRows
private theorem box26376_12_gram45_run0_eq : (box26376_12_gram43_right.bind (run row26376Orientation.signs 10 0x985385b185615261216081b3814384b391b3b953)) = box26376_12_gram45_run0 := by decide +kernel

private theorem box26376_12_gram45_run : box26376_12_gram43_right.bind (run row26376Orientation.signs 10 0x985385b185615261216081b3814384b391b3b953) = box26376_12_gram45_run0 :=
  box26376_12_gram45_run0_eq

private def box26376_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram45_run0 0 0 1 11 (119887458826289) false).map Grid.toRows)
private def box26376_12_gram45_left : Option (Grid 12) := box26376_12_gram45_leftRows.map Grid.ofRows
private theorem box26376_12_gram45_left_eq : splitChild? row26376Orientation.signs box26376_12_gram45_run0 0 0 1 11 (119887458826289) false = box26376_12_gram45_left := by decide +kernel

private def box26376_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram45_run0 0 0 1 11 (119887458826289) true).map Grid.toRows)
private def box26376_12_gram45_right : Option (Grid 12) := box26376_12_gram45_rightRows.map Grid.ofRows
private theorem box26376_12_gram45_right_eq : splitChild? row26376Orientation.signs box26376_12_gram45_run0 0 0 1 11 (119887458826289) true = box26376_12_gram45_right := by decide +kernel

private def box26376_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram45_left.bind (run row26376Orientation.signs 30 0x312032b921a892a7a2979253a281b2618261526121b03250a9b892a7a29782b698a5a985a9b398b385b381b3b95398b186b165b153b150b1ba81b031))).map Grid.toRows)
private def box26376_12_gram46_run0 : Option (Grid 12) := box26376_12_gram46_run0Rows.map Grid.ofRows
private theorem box26376_12_gram46_run0_eq : (box26376_12_gram45_left.bind (run row26376Orientation.signs 30 0x312032b921a892a7a2979253a281b2618261526121b03250a9b892a7a29782b698a5a985a9b398b385b381b3b95398b186b165b153b150b1ba81b031)) = box26376_12_gram46_run0 := by decide +kernel

private theorem box26376_12_gram46_run : box26376_12_gram45_left.bind (run row26376Orientation.signs 30 0x312032b921a892a7a2979253a281b2618261526121b03250a9b892a7a29782b698a5a985a9b398b385b381b3b95398b186b165b153b150b1ba81b031) = box26376_12_gram46_run0 :=
  box26376_12_gram46_run0_eq

def box26376_12_gram46 : Tree 12 := .close 30 0x312032b921a892a7a2979253a281b2618261526121b03250a9b892a7a29782b698a5a985a9b398b385b381b3b95398b186b165b153b150b1ba81b031
private theorem box26376_12_gram46_checked : box26376_12_gram46.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram45_left = true :=
  Tree.checkToFrom_close_eq box26376_12_gram46_run (by decide +kernel)

private def box26376_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram45_right.bind (run row26376Orientation.signs 31 0x312032a821a8a29782b6a1b5a395925386b1b261526121b03250a9b892a761b598a5b16598b493b4a9b385b384b381b3b95365b153b150b1ba81b431b031))).map Grid.toRows)
private def box26376_12_gram47_run0 : Option (Grid 12) := box26376_12_gram47_run0Rows.map Grid.ofRows
private theorem box26376_12_gram47_run0_eq : (box26376_12_gram45_right.bind (run row26376Orientation.signs 31 0x312032a821a8a29782b6a1b5a395925386b1b261526121b03250a9b892a761b598a5b16598b493b4a9b385b384b381b3b95365b153b150b1ba81b431b031)) = box26376_12_gram47_run0 := by decide +kernel

private theorem box26376_12_gram47_run : box26376_12_gram45_right.bind (run row26376Orientation.signs 31 0x312032a821a8a29782b6a1b5a395925386b1b261526121b03250a9b892a761b598a5b16598b493b4a9b385b384b381b3b95365b153b150b1ba81b431b031) = box26376_12_gram47_run0 :=
  box26376_12_gram47_run0_eq

def box26376_12_gram47 : Tree 12 := .close 31 0x312032a821a8a29782b6a1b5a395925386b1b261526121b03250a9b892a761b598a5b16598b493b4a9b385b384b381b3b95365b153b150b1ba81b431b031
private theorem box26376_12_gram47_checked : box26376_12_gram47.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram45_right = true :=
  Tree.checkToFrom_close_eq box26376_12_gram47_run (by decide +kernel)

def box26376_12_gram45 : Tree 12 := .split 10 0x985385b185615261216081b3814384b391b3b953 1 11 (119887458826289) box26376_12_gram46 box26376_12_gram47
private theorem box26376_12_gram45_checked : box26376_12_gram45.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram43_right = true :=
  Tree.checkToFrom_split_eq box26376_12_gram45_run box26376_12_gram45_left_eq box26376_12_gram45_right_eq box26376_12_gram46_checked box26376_12_gram47_checked

def box26376_12_gram43 : Tree 12 := .split 4 0xa395a9b3a3b853b1 3 11 (-55681452139227) box26376_12_gram44 box26376_12_gram45
private theorem box26376_12_gram43_checked : box26376_12_gram43.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram42_left = true :=
  Tree.checkToFrom_split_eq box26376_12_gram43_run box26376_12_gram43_left_eq box26376_12_gram43_right_eq box26376_12_gram44_checked box26376_12_gram45_checked

private theorem box26376_12_gram48_run : box26376_12_gram42_right.bind (run row26376Orientation.signs 0 0x0) = box26376_12_gram42_right :=
  run_from_zero row26376Orientation.signs 0 box26376_12_gram42_right

private def box26376_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram42_right 0 0 3 11 (-36285925036048) false).map Grid.toRows)
private def box26376_12_gram48_left : Option (Grid 12) := box26376_12_gram48_leftRows.map Grid.ofRows
private theorem box26376_12_gram48_left_eq : splitChild? row26376Orientation.signs box26376_12_gram42_right 0 0 3 11 (-36285925036048) false = box26376_12_gram48_left := by decide +kernel

private def box26376_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram42_right 0 0 3 11 (-36285925036048) true).map Grid.toRows)
private def box26376_12_gram48_right : Option (Grid 12) := box26376_12_gram48_rightRows.map Grid.ofRows
private theorem box26376_12_gram48_right_eq : splitChild? row26376Orientation.signs box26376_12_gram42_right 0 0 3 11 (-36285925036048) true = box26376_12_gram48_right := by decide +kernel

private def box26376_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram48_left.bind (run row26376Orientation.signs 7 0x81b38143526121b084b3b431b031))).map Grid.toRows)
private def box26376_12_gram49_run0 : Option (Grid 12) := box26376_12_gram49_run0Rows.map Grid.ofRows
private theorem box26376_12_gram49_run0_eq : (box26376_12_gram48_left.bind (run row26376Orientation.signs 7 0x81b38143526121b084b3b431b031)) = box26376_12_gram49_run0 := by decide +kernel

private theorem box26376_12_gram49_run : box26376_12_gram48_left.bind (run row26376Orientation.signs 7 0x81b38143526121b084b3b431b031) = box26376_12_gram49_run0 :=
  box26376_12_gram49_run0_eq

private def box26376_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram49_run0 0 0 1 11 (119887458826289) false).map Grid.toRows)
private def box26376_12_gram49_left : Option (Grid 12) := box26376_12_gram49_leftRows.map Grid.ofRows
private theorem box26376_12_gram49_left_eq : splitChild? row26376Orientation.signs box26376_12_gram49_run0 0 0 1 11 (119887458826289) false = box26376_12_gram49_left := by decide +kernel

private def box26376_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram49_run0 0 0 1 11 (119887458826289) true).map Grid.toRows)
private def box26376_12_gram49_right : Option (Grid 12) := box26376_12_gram49_rightRows.map Grid.ofRows
private theorem box26376_12_gram49_right_eq : splitChild? row26376Orientation.signs box26376_12_gram49_run0 0 0 1 11 (119887458826289) true = box26376_12_gram49_right := by decide +kernel

private def box26376_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram49_left.bind (run row26376Orientation.signs 26 0x321032b921a892a7a297a9b39253b261a2618261526121b03250a6b882b6a3b581b3b95386b165b153b150b1ba81b261b03121b0))).map Grid.toRows)
private def box26376_12_gram50_run0 : Option (Grid 12) := box26376_12_gram50_run0Rows.map Grid.ofRows
private theorem box26376_12_gram50_run0_eq : (box26376_12_gram49_left.bind (run row26376Orientation.signs 26 0x321032b921a892a7a297a9b39253b261a2618261526121b03250a6b882b6a3b581b3b95386b165b153b150b1ba81b261b03121b0)) = box26376_12_gram50_run0 := by decide +kernel

private theorem box26376_12_gram50_run : box26376_12_gram49_left.bind (run row26376Orientation.signs 26 0x321032b921a892a7a297a9b39253b261a2618261526121b03250a6b882b6a3b581b3b95386b165b153b150b1ba81b261b03121b0) = box26376_12_gram50_run0 :=
  box26376_12_gram50_run0_eq

def box26376_12_gram50 : Tree 12 := .close 26 0x321032b921a892a7a297a9b39253b261a2618261526121b03250a6b882b6a3b581b3b95386b165b153b150b1ba81b261b03121b0
private theorem box26376_12_gram50_checked : box26376_12_gram50.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram49_left = true :=
  Tree.checkToFrom_close_eq box26376_12_gram50_run (by decide +kernel)

private def box26376_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram49_right.bind (run row26376Orientation.signs 27 0x321032a821a8a29782b6a1b5a395a9b392b3b95386b1ba81b26121b03250a3b8a1b561b5b16593b481b3b95365b153b150b1b431b031))).map Grid.toRows)
private def box26376_12_gram51_run0 : Option (Grid 12) := box26376_12_gram51_run0Rows.map Grid.ofRows
private theorem box26376_12_gram51_run0_eq : (box26376_12_gram49_right.bind (run row26376Orientation.signs 27 0x321032a821a8a29782b6a1b5a395a9b392b3b95386b1ba81b26121b03250a3b8a1b561b5b16593b481b3b95365b153b150b1b431b031)) = box26376_12_gram51_run0 := by decide +kernel

private theorem box26376_12_gram51_run : box26376_12_gram49_right.bind (run row26376Orientation.signs 27 0x321032a821a8a29782b6a1b5a395a9b392b3b95386b1ba81b26121b03250a3b8a1b561b5b16593b481b3b95365b153b150b1b431b031) = box26376_12_gram51_run0 :=
  box26376_12_gram51_run0_eq

def box26376_12_gram51 : Tree 12 := .close 27 0x321032a821a8a29782b6a1b5a395a9b392b3b95386b1ba81b26121b03250a3b8a1b561b5b16593b481b3b95365b153b150b1b431b031
private theorem box26376_12_gram51_checked : box26376_12_gram51.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram49_right = true :=
  Tree.checkToFrom_close_eq box26376_12_gram51_run (by decide +kernel)

def box26376_12_gram49 : Tree 12 := .split 7 0x81b38143526121b084b3b431b031 1 11 (119887458826289) box26376_12_gram50 box26376_12_gram51
private theorem box26376_12_gram49_checked : box26376_12_gram49.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram48_left = true :=
  Tree.checkToFrom_split_eq box26376_12_gram49_run box26376_12_gram49_left_eq box26376_12_gram49_right_eq box26376_12_gram50_checked box26376_12_gram51_checked

private def box26376_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram48_right.bind (run row26376Orientation.signs 32 0xa681b261b03121b0a1b5b16565b391b3b953814386b163b153b1ba81b26121b0b16565b384b3814363b153b1b261b431b03121b0a6b8b16565b384b386b163b153b1b261b431b03121b0b16565b363b1b26121b063b453b1b431b031))).map Grid.toRows)
private def box26376_12_gram52_run0 : Option (Grid 12) := box26376_12_gram52_run0Rows.map Grid.ofRows
private theorem box26376_12_gram52_run0_eq : (box26376_12_gram48_right.bind (run row26376Orientation.signs 32 0xa681b261b03121b0a1b5b16565b391b3b953814386b163b153b1ba81b26121b0b16565b384b3814363b153b1b261b431b03121b0a6b8b16565b384b386b163b153b1b261b431b03121b0b16565b363b1b26121b063b453b1b431b031)) = box26376_12_gram52_run0 := by decide +kernel

private def box26376_12_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram52_run0.bind (run row26376Orientation.signs 14 0xa681b261b03121b0a1b5b16565b391b3b953814386b163b153b1ba81))).map Grid.toRows)
private def box26376_12_gram52_run32 : Option (Grid 12) := box26376_12_gram52_run32Rows.map Grid.ofRows
private theorem box26376_12_gram52_run32_eq : (box26376_12_gram52_run0.bind (run row26376Orientation.signs 14 0xa681b261b03121b0a1b5b16565b391b3b953814386b163b153b1ba81)) = box26376_12_gram52_run32 := by decide +kernel

private theorem box26376_12_gram52_run : box26376_12_gram48_right.bind (run row26376Orientation.signs 46 0xa681b261b03121b0a1b5b16565b391b3b953814386b163b153b1ba81b26121b0b16565b384b3814363b153b1b261b431b03121b0a6b8b16565b384b386b163b153b1b261b431b03121b0b16565b363b1b26121b063b453b1b431b031) = box26376_12_gram52_run32 :=
  run_from_eq row26376Orientation.signs 32 14 0xa681b261b03121b0a1b5b16565b391b3b953814386b163b153b1ba81b26121b0b16565b384b3814363b153b1b261b431b03121b0a6b8b16565b384b386b163b153b1b261b431b03121b0b16565b363b1b26121b063b453b1b431b031 box26376_12_gram52_run0_eq (box26376_12_gram52_run32_eq)

private def box26376_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram52_run32 0 0 1 11 (119713707203142) false).map Grid.toRows)
private def box26376_12_gram52_left : Option (Grid 12) := box26376_12_gram52_leftRows.map Grid.ofRows
private theorem box26376_12_gram52_left_eq : splitChild? row26376Orientation.signs box26376_12_gram52_run32 0 0 1 11 (119713707203142) false = box26376_12_gram52_left := by decide +kernel

private def box26376_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_12_gram52_run32 0 0 1 11 (119713707203142) true).map Grid.toRows)
private def box26376_12_gram52_right : Option (Grid 12) := box26376_12_gram52_rightRows.map Grid.ofRows
private theorem box26376_12_gram52_right_eq : splitChild? row26376Orientation.signs box26376_12_gram52_run32 0 0 1 11 (119713707203142) true = box26376_12_gram52_right := by decide +kernel

private def box26376_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram52_left.bind (run row26376Orientation.signs 31 0x321032b921a892a7a29782b6a16592b3b9538143b261a261a62121b0321092a7a29793b465b384b392b3b953a9b163b153b1b261a261b431b03121b03210))).map Grid.toRows)
private def box26376_12_gram53_run0 : Option (Grid 12) := box26376_12_gram53_run0Rows.map Grid.ofRows
private theorem box26376_12_gram53_run0_eq : (box26376_12_gram52_left.bind (run row26376Orientation.signs 31 0x321032b921a892a7a29782b6a16592b3b9538143b261a261a62121b0321092a7a29793b465b384b392b3b953a9b163b153b1b261a261b431b03121b03210)) = box26376_12_gram53_run0 := by decide +kernel

private theorem box26376_12_gram53_run : box26376_12_gram52_left.bind (run row26376Orientation.signs 31 0x321032b921a892a7a29782b6a16592b3b9538143b261a261a62121b0321092a7a29793b465b384b392b3b953a9b163b153b1b261a261b431b03121b03210) = box26376_12_gram53_run0 :=
  box26376_12_gram53_run0_eq

def box26376_12_gram53 : Tree 12 := .close 31 0x321032b921a892a7a29782b6a16592b3b9538143b261a261a62121b0321092a7a29793b465b384b392b3b953a9b163b153b1b261a261b431b03121b03210
private theorem box26376_12_gram53_checked : box26376_12_gram53.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram52_left = true :=
  Tree.checkToFrom_close_eq box26376_12_gram53_run (by decide +kernel)

private def box26376_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram52_right.bind (run row26376Orientation.signs 32 0x312032b921a892a7a29782b6a16593b492b3b9538143a9b165b153b1a681b461b261a261b431a62121b03210a297a1b561b5b16593b484b392b391b3b953a9b165b153b1ba81b261b431b03121b03210))).map Grid.toRows)
private def box26376_12_gram54_run0 : Option (Grid 12) := box26376_12_gram54_run0Rows.map Grid.ofRows
private theorem box26376_12_gram54_run0_eq : (box26376_12_gram52_right.bind (run row26376Orientation.signs 32 0x312032b921a892a7a29782b6a16593b492b3b9538143a9b165b153b1a681b461b261a261b431a62121b03210a297a1b561b5b16593b484b392b391b3b953a9b165b153b1ba81b261b431b03121b03210)) = box26376_12_gram54_run0 := by decide +kernel

private def box26376_12_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_12_gram54_run0.bind (run row26376Orientation.signs 8 0x312032b921a892a7a29782b6a16593b4))).map Grid.toRows)
private def box26376_12_gram54_run32 : Option (Grid 12) := box26376_12_gram54_run32Rows.map Grid.ofRows
private theorem box26376_12_gram54_run32_eq : (box26376_12_gram54_run0.bind (run row26376Orientation.signs 8 0x312032b921a892a7a29782b6a16593b4)) = box26376_12_gram54_run32 := by decide +kernel

private theorem box26376_12_gram54_run : box26376_12_gram52_right.bind (run row26376Orientation.signs 40 0x312032b921a892a7a29782b6a16593b492b3b9538143a9b165b153b1a681b461b261a261b431a62121b03210a297a1b561b5b16593b484b392b391b3b953a9b165b153b1ba81b261b431b03121b03210) = box26376_12_gram54_run32 :=
  run_from_eq row26376Orientation.signs 32 8 0x312032b921a892a7a29782b6a16593b492b3b9538143a9b165b153b1a681b461b261a261b431a62121b03210a297a1b561b5b16593b484b392b391b3b953a9b165b153b1ba81b261b431b03121b03210 box26376_12_gram54_run0_eq (box26376_12_gram54_run32_eq)

def box26376_12_gram54 : Tree 12 := .close 40 0x312032b921a892a7a29782b6a16593b492b3b9538143a9b165b153b1a681b461b261a261b431a62121b03210a297a1b561b5b16593b484b392b391b3b953a9b165b153b1ba81b261b431b03121b03210
private theorem box26376_12_gram54_checked : box26376_12_gram54.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram52_right = true :=
  Tree.checkToFrom_close_eq box26376_12_gram54_run (by decide +kernel)

def box26376_12_gram52 : Tree 12 := .split 46 0xa681b261b03121b0a1b5b16565b391b3b953814386b163b153b1ba81b26121b0b16565b384b3814363b153b1b261b431b03121b0a6b8b16565b384b386b163b153b1b261b431b03121b0b16565b363b1b26121b063b453b1b431b031 1 11 (119713707203142) box26376_12_gram53 box26376_12_gram54
private theorem box26376_12_gram52_checked : box26376_12_gram52.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram48_right = true :=
  Tree.checkToFrom_split_eq box26376_12_gram52_run box26376_12_gram52_left_eq box26376_12_gram52_right_eq box26376_12_gram53_checked box26376_12_gram54_checked

def box26376_12_gram48 : Tree 12 := .split 0 0x0 3 11 (-36285925036048) box26376_12_gram49 box26376_12_gram52
private theorem box26376_12_gram48_checked : box26376_12_gram48.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram42_right = true :=
  Tree.checkToFrom_split_eq box26376_12_gram48_run box26376_12_gram48_left_eq box26376_12_gram48_right_eq box26376_12_gram49_checked box26376_12_gram52_checked

def box26376_12_gram42 : Tree 12 := .split 21 0x65b1b16565b1b16565b1b16565b1b16565b13210b16591b465b15041b16565b1b4615461604161b5ba81 3 11 (-45983688587637) box26376_12_gram43 box26376_12_gram48
theorem box26376_12_gram42_checked : box26376_12_gram42.checkToFrom row26376Orientation.signs (fun _ => false) box26376_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box26376_12_gram42_run box26376_12_gram42_left_eq box26376_12_gram42_right_eq box26376_12_gram43_checked box26376_12_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
