module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box13.Bounds

/-! # Gram checks for row 27919 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_13_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram120_right.bind (run row27919Orientation.signs 23 0x32102130321021303210213032104281852150212130321097838273987021303210978321738073975332717031))).map Grid.toRows)
private def box27919_13_gram160_run0 : Option (Grid 12) := box27919_13_gram160_run0Rows.map Grid.ofRows
private theorem box27919_13_gram160_run0_eq : (box27919_13_gram120_right.bind (run row27919Orientation.signs 23 0x32102130321021303210213032104281852150212130321097838273987021303210978321738073975332717031)) = box27919_13_gram160_run0 := by decide +kernel

private theorem box27919_13_gram160_run : box27919_13_gram120_right.bind (run row27919Orientation.signs 23 0x32102130321021303210213032104281852150212130321097838273987021303210978321738073975332717031) = box27919_13_gram160_run0 :=
  box27919_13_gram160_run0_eq

private def box27919_13_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram160_run0 0 0 1 7 (-89990064829780) false).map Grid.toRows)
private def box27919_13_gram160_left : Option (Grid 12) := box27919_13_gram160_leftRows.map Grid.ofRows
private theorem box27919_13_gram160_left_eq : splitChild? row27919Orientation.signs box27919_13_gram160_run0 0 0 1 7 (-89990064829780) false = box27919_13_gram160_left := by decide +kernel

private def box27919_13_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram160_run0 0 0 1 7 (-89990064829780) true).map Grid.toRows)
private def box27919_13_gram160_right : Option (Grid 12) := box27919_13_gram160_rightRows.map Grid.ofRows
private theorem box27919_13_gram160_right_eq : splitChild? row27919Orientation.signs box27919_13_gram160_run0 0 0 1 7 (-89990064829780) true = box27919_13_gram160_right := by decide +kernel

private def box27919_13_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram160_left.bind (run row27919Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27919_13_gram161_run0 : Option (Grid 12) := box27919_13_gram161_run0Rows.map Grid.ofRows
private theorem box27919_13_gram161_run0_eq : (box27919_13_gram160_left.bind (run row27919Orientation.signs 1 0x3271)) = box27919_13_gram161_run0 := by decide +kernel

private theorem box27919_13_gram161_run : box27919_13_gram160_left.bind (run row27919Orientation.signs 1 0x3271) = box27919_13_gram161_run0 :=
  box27919_13_gram161_run0_eq

def box27919_13_gram161 : Tree 12 := .close 1 0x3271
private theorem box27919_13_gram161_checked : box27919_13_gram161.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram160_left = true :=
  Tree.checkToFrom_close_eq box27919_13_gram161_run (by decide +kernel)

private def box27919_13_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram160_right.bind (run row27919Orientation.signs 2 0x43505471))).map Grid.toRows)
private def box27919_13_gram162_run0 : Option (Grid 12) := box27919_13_gram162_run0Rows.map Grid.ofRows
private theorem box27919_13_gram162_run0_eq : (box27919_13_gram160_right.bind (run row27919Orientation.signs 2 0x43505471)) = box27919_13_gram162_run0 := by decide +kernel

private theorem box27919_13_gram162_run : box27919_13_gram160_right.bind (run row27919Orientation.signs 2 0x43505471) = box27919_13_gram162_run0 :=
  box27919_13_gram162_run0_eq

private def box27919_13_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram162_run0 0 0 3 7 (106101193585264) false).map Grid.toRows)
private def box27919_13_gram162_left : Option (Grid 12) := box27919_13_gram162_leftRows.map Grid.ofRows
private theorem box27919_13_gram162_left_eq : splitChild? row27919Orientation.signs box27919_13_gram162_run0 0 0 3 7 (106101193585264) false = box27919_13_gram162_left := by decide +kernel

private def box27919_13_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram162_run0 0 0 3 7 (106101193585264) true).map Grid.toRows)
private def box27919_13_gram162_right : Option (Grid 12) := box27919_13_gram162_rightRows.map Grid.ofRows
private theorem box27919_13_gram162_right_eq : splitChild? row27919Orientation.signs box27919_13_gram162_run0 0 0 3 7 (106101193585264) true = box27919_13_gram162_right := by decide +kernel

private def box27919_13_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram162_left.bind (run row27919Orientation.signs 8 0xa1949475957391759783987382739173))).map Grid.toRows)
private def box27919_13_gram163_run0 : Option (Grid 12) := box27919_13_gram163_run0Rows.map Grid.ofRows
private theorem box27919_13_gram163_run0_eq : (box27919_13_gram162_left.bind (run row27919Orientation.signs 8 0xa1949475957391759783987382739173)) = box27919_13_gram163_run0 := by decide +kernel

private theorem box27919_13_gram163_run : box27919_13_gram162_left.bind (run row27919Orientation.signs 8 0xa1949475957391759783987382739173) = box27919_13_gram163_run0 :=
  box27919_13_gram163_run0_eq

private def box27919_13_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram163_run0 0 0 1 7 (-80718151354810) false).map Grid.toRows)
private def box27919_13_gram163_left : Option (Grid 12) := box27919_13_gram163_leftRows.map Grid.ofRows
private theorem box27919_13_gram163_left_eq : splitChild? row27919Orientation.signs box27919_13_gram163_run0 0 0 1 7 (-80718151354810) false = box27919_13_gram163_left := by decide +kernel

private def box27919_13_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram163_run0 0 0 1 7 (-80718151354810) true).map Grid.toRows)
private def box27919_13_gram163_right : Option (Grid 12) := box27919_13_gram163_rightRows.map Grid.ofRows
private theorem box27919_13_gram163_right_eq : splitChild? row27919Orientation.signs box27919_13_gram163_run0 0 0 1 7 (-80718151354810) true = box27919_13_gram163_right := by decide +kernel

private def box27919_13_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram163_left.bind (run row27919Orientation.signs 32 0x92a5a295a574a79392838273a592a362a742637152714271a590213063203210a395a29592838273907397539253a5436182a062a352615260528132703252715321502121303210a395a394a5746582a742a791a29185715271427153212130321091758193928382739173217354714371827152713271))).map Grid.toRows)
private def box27919_13_gram164_run0 : Option (Grid 12) := box27919_13_gram164_run0Rows.map Grid.ofRows
private theorem box27919_13_gram164_run0_eq : (box27919_13_gram163_left.bind (run row27919Orientation.signs 32 0x92a5a295a574a79392838273a592a362a742637152714271a590213063203210a395a29592838273907397539253a5436182a062a352615260528132703252715321502121303210a395a394a5746582a742a791a29185715271427153212130321091758193928382739173217354714371827152713271)) = box27919_13_gram164_run0 := by decide +kernel

private def box27919_13_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram164_run0.bind (run row27919Orientation.signs 28 0x92a5a295a574a79392838273a592a362a742637152714271a590213063203210a395a29592838273907397539253a5436182a062a3526152))).map Grid.toRows)
private def box27919_13_gram164_run32 : Option (Grid 12) := box27919_13_gram164_run32Rows.map Grid.ofRows
private theorem box27919_13_gram164_run32_eq : (box27919_13_gram164_run0.bind (run row27919Orientation.signs 28 0x92a5a295a574a79392838273a592a362a742637152714271a590213063203210a395a29592838273907397539253a5436182a062a3526152)) = box27919_13_gram164_run32 := by decide +kernel

private theorem box27919_13_gram164_run : box27919_13_gram163_left.bind (run row27919Orientation.signs 60 0x92a5a295a574a79392838273a592a362a742637152714271a590213063203210a395a29592838273907397539253a5436182a062a352615260528132703252715321502121303210a395a394a5746582a742a791a29185715271427153212130321091758193928382739173217354714371827152713271) = box27919_13_gram164_run32 :=
  run_from_eq row27919Orientation.signs 32 28 0x92a5a295a574a79392838273a592a362a742637152714271a590213063203210a395a29592838273907397539253a5436182a062a352615260528132703252715321502121303210a395a394a5746582a742a791a29185715271427153212130321091758193928382739173217354714371827152713271 box27919_13_gram164_run0_eq (box27919_13_gram164_run32_eq)

def box27919_13_gram164 : Tree 12 := .close 60 0x92a5a295a574a79392838273a592a362a742637152714271a590213063203210a395a29592838273907397539253a5436182a062a352615260528132703252715321502121303210a395a394a5746582a742a791a29185715271427153212130321091758193928382739173217354714371827152713271
private theorem box27919_13_gram164_checked : box27919_13_gram164.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram163_left = true :=
  Tree.checkToFrom_close_eq box27919_13_gram164_run (by decide +kernel)

private def box27919_13_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram163_right.bind (run row27919Orientation.signs 32 0x942042a992a5a295a574a59294a0a790a590a740529792a5a295a574a793a543a043a062a352608192a5a395a295a574a793a5436182a35261a892a5a395a295a543a352a842a891a840a395a295a094a574a253a543a791a031a395a394a1946184a574a791403194759175a194927391738173907397536152547153714371527142717031))).map Grid.toRows)
private def box27919_13_gram165_run0 : Option (Grid 12) := box27919_13_gram165_run0Rows.map Grid.ofRows
private theorem box27919_13_gram165_run0_eq : (box27919_13_gram163_right.bind (run row27919Orientation.signs 32 0x942042a992a5a295a574a59294a0a790a590a740529792a5a295a574a793a543a043a062a352608192a5a395a295a574a793a5436182a35261a892a5a395a295a543a352a842a891a840a395a295a094a574a253a543a791a031a395a394a1946184a574a791403194759175a194927391738173907397536152547153714371527142717031)) = box27919_13_gram165_run0 := by decide +kernel

private def box27919_13_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram165_run0.bind (run row27919Orientation.signs 32 0x942042a992a5a295a574a59294a0a790a590a740529792a5a295a574a793a543a043a062a352608192a5a395a295a574a793a5436182a35261a892a5a395a295a543a352a842))).map Grid.toRows)
private def box27919_13_gram165_run32 : Option (Grid 12) := box27919_13_gram165_run32Rows.map Grid.ofRows
private theorem box27919_13_gram165_run32_eq : (box27919_13_gram165_run0.bind (run row27919Orientation.signs 32 0x942042a992a5a295a574a59294a0a790a590a740529792a5a295a574a793a543a043a062a352608192a5a395a295a574a793a5436182a35261a892a5a395a295a543a352a842)) = box27919_13_gram165_run32 := by decide +kernel

private def box27919_13_gram165_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram165_run32.bind (run row27919Orientation.signs 3 0x942042a992a5))).map Grid.toRows)
private def box27919_13_gram165_run64 : Option (Grid 12) := box27919_13_gram165_run64Rows.map Grid.ofRows
private theorem box27919_13_gram165_run64_eq : (box27919_13_gram165_run32.bind (run row27919Orientation.signs 3 0x942042a992a5)) = box27919_13_gram165_run64 := by decide +kernel

private theorem box27919_13_gram165_run : box27919_13_gram163_right.bind (run row27919Orientation.signs 67 0x942042a992a5a295a574a59294a0a790a590a740529792a5a295a574a793a543a043a062a352608192a5a395a295a574a793a5436182a35261a892a5a395a295a543a352a842a891a840a395a295a094a574a253a543a791a031a395a394a1946184a574a791403194759175a194927391738173907397536152547153714371527142717031) = box27919_13_gram165_run64 :=
  run_from_eq row27919Orientation.signs 32 35 0x942042a992a5a295a574a59294a0a790a590a740529792a5a295a574a793a543a043a062a352608192a5a395a295a574a793a5436182a35261a892a5a395a295a543a352a842a891a840a395a295a094a574a253a543a791a031a395a394a1946184a574a791403194759175a194927391738173907397536152547153714371527142717031 box27919_13_gram165_run0_eq (run_from_eq row27919Orientation.signs 32 3 0x942042a992a5a295a574a59294a0a790a590a740529792a5a295a574a793a543a043a062a352608192a5a395a295a574a793a5436182a35261a892a5a395a295a543a352a842 box27919_13_gram165_run32_eq (box27919_13_gram165_run64_eq))

def box27919_13_gram165 : Tree 12 := .close 67 0x942042a992a5a295a574a59294a0a790a590a740529792a5a295a574a793a543a043a062a352608192a5a395a295a574a793a5436182a35261a892a5a395a295a543a352a842a891a840a395a295a094a574a253a543a791a031a395a394a1946184a574a791403194759175a194927391738173907397536152547153714371527142717031
private theorem box27919_13_gram165_checked : box27919_13_gram165.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram163_right = true :=
  Tree.checkToFrom_close_eq box27919_13_gram165_run (by decide +kernel)

def box27919_13_gram163 : Tree 12 := .split 8 0xa1949475957391759783987382739173 1 7 (-80718151354810) box27919_13_gram164 box27919_13_gram165
private theorem box27919_13_gram163_checked : box27919_13_gram163.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram162_left = true :=
  Tree.checkToFrom_split_eq box27919_13_gram163_run box27919_13_gram163_left_eq box27919_13_gram163_right_eq box27919_13_gram164_checked box27919_13_gram165_checked

private def box27919_13_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram162_right.bind (run row27919Orientation.signs 14 0x21b6b295b19595739173925361826152813221309783987382733271))).map Grid.toRows)
private def box27919_13_gram166_run0 : Option (Grid 12) := box27919_13_gram166_run0Rows.map Grid.ofRows
private theorem box27919_13_gram166_run0_eq : (box27919_13_gram162_right.bind (run row27919Orientation.signs 14 0x21b6b295b19595739173925361826152813221309783987382733271)) = box27919_13_gram166_run0 := by decide +kernel

private theorem box27919_13_gram166_run : box27919_13_gram162_right.bind (run row27919Orientation.signs 14 0x21b6b295b19595739173925361826152813221309783987382733271) = box27919_13_gram166_run0 :=
  box27919_13_gram166_run0_eq

def box27919_13_gram166 : Tree 12 := .close 14 0x21b6b295b19595739173925361826152813221309783987382733271
private theorem box27919_13_gram166_checked : box27919_13_gram166.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram162_right = true :=
  Tree.checkToFrom_close_eq box27919_13_gram166_run (by decide +kernel)

def box27919_13_gram162 : Tree 12 := .split 2 0x43505471 3 7 (106101193585264) box27919_13_gram163 box27919_13_gram166
private theorem box27919_13_gram162_checked : box27919_13_gram162.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram160_right = true :=
  Tree.checkToFrom_split_eq box27919_13_gram162_run box27919_13_gram162_left_eq box27919_13_gram162_right_eq box27919_13_gram163_checked box27919_13_gram166_checked

def box27919_13_gram160 : Tree 12 := .split 23 0x32102130321021303210213032104281852150212130321097838273987021303210978321738073975332717031 1 7 (-89990064829780) box27919_13_gram161 box27919_13_gram162
theorem box27919_13_gram160_checked : box27919_13_gram160.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram120_right = true :=
  Tree.checkToFrom_split_eq box27919_13_gram160_run box27919_13_gram160_left_eq box27919_13_gram160_right_eq box27919_13_gram161_checked box27919_13_gram162_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
