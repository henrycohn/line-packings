module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box09.Bounds

/-! # Gram checks for row 27641 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27641_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram8_right.bind (run row27641Orientation.signs 4 0x43812160609496b1))).map Grid.toRows)
private def box27641_9_gram40_run0 : Option (Grid 12) := box27641_9_gram40_run0Rows.map Grid.ofRows
private theorem box27641_9_gram40_run0_eq : (box27641_9_gram8_right.bind (run row27641Orientation.signs 4 0x43812160609496b1)) = box27641_9_gram40_run0 := by decide +kernel

private theorem box27641_9_gram40_run : box27641_9_gram8_right.bind (run row27641Orientation.signs 4 0x43812160609496b1) = box27641_9_gram40_run0 :=
  box27641_9_gram40_run0_eq

private def box27641_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram40_run0 0 0 5 9 (-63878512931875) false).map Grid.toRows)
private def box27641_9_gram40_left : Option (Grid 12) := box27641_9_gram40_leftRows.map Grid.ofRows
private theorem box27641_9_gram40_left_eq : splitChild? row27641Orientation.signs box27641_9_gram40_run0 0 0 5 9 (-63878512931875) false = box27641_9_gram40_left := by decide +kernel

private def box27641_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram40_run0 0 0 5 9 (-63878512931875) true).map Grid.toRows)
private def box27641_9_gram40_right : Option (Grid 12) := box27641_9_gram40_rightRows.map Grid.ofRows
private theorem box27641_9_gram40_right_eq : splitChild? row27641Orientation.signs box27641_9_gram40_run0 0 0 5 9 (-63878512931875) true = box27641_9_gram40_right := by decide +kernel

private def box27641_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram40_left.bind (run row27641Orientation.signs 5 0x7398a89797a8a841a195))).map Grid.toRows)
private def box27641_9_gram41_run0 : Option (Grid 12) := box27641_9_gram41_run0Rows.map Grid.ofRows
private theorem box27641_9_gram41_run0_eq : (box27641_9_gram40_left.bind (run row27641Orientation.signs 5 0x7398a89797a8a841a195)) = box27641_9_gram41_run0 := by decide +kernel

private theorem box27641_9_gram41_run : box27641_9_gram40_left.bind (run row27641Orientation.signs 5 0x7398a89797a8a841a195) = box27641_9_gram41_run0 :=
  box27641_9_gram41_run0_eq

private def box27641_9_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram41_run0 0 0 1 9 (153160584569306) false).map Grid.toRows)
private def box27641_9_gram41_left : Option (Grid 12) := box27641_9_gram41_leftRows.map Grid.ofRows
private theorem box27641_9_gram41_left_eq : splitChild? row27641Orientation.signs box27641_9_gram41_run0 0 0 1 9 (153160584569306) false = box27641_9_gram41_left := by decide +kernel

private def box27641_9_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram41_run0 0 0 1 9 (153160584569306) true).map Grid.toRows)
private def box27641_9_gram41_right : Option (Grid 12) := box27641_9_gram41_rightRows.map Grid.ofRows
private theorem box27641_9_gram41_right_eq : splitChild? row27641Orientation.signs box27641_9_gram41_run0 0 0 1 9 (153160584569306) true = box27641_9_gram41_right := by decide +kernel

private def box27641_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram41_left.bind (run row27641Orientation.signs 32 0x70627681867186b9b8a971a970a997a8a897a987ba95b8a37193a051a8418641a3417130612073a997a8a398a987ba956094a1848493b8914381a841a341403184938193439150919031))).map Grid.toRows)
private def box27641_9_gram42_run0 : Option (Grid 12) := box27641_9_gram42_run0Rows.map Grid.ofRows
private theorem box27641_9_gram42_run0_eq : (box27641_9_gram41_left.bind (run row27641Orientation.signs 32 0x70627681867186b9b8a971a970a997a8a897a987ba95b8a37193a051a8418641a3417130612073a997a8a398a987ba956094a1848493b8914381a841a341403184938193439150919031)) = box27641_9_gram42_run0 := by decide +kernel

private def box27641_9_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram42_run0.bind (run row27641Orientation.signs 5 0x70627681867186b9b8a9))).map Grid.toRows)
private def box27641_9_gram42_run32 : Option (Grid 12) := box27641_9_gram42_run32Rows.map Grid.ofRows
private theorem box27641_9_gram42_run32_eq : (box27641_9_gram42_run0.bind (run row27641Orientation.signs 5 0x70627681867186b9b8a9)) = box27641_9_gram42_run32 := by decide +kernel

private theorem box27641_9_gram42_run : box27641_9_gram41_left.bind (run row27641Orientation.signs 37 0x70627681867186b9b8a971a970a997a8a897a987ba95b8a37193a051a8418641a3417130612073a997a8a398a987ba956094a1848493b8914381a841a341403184938193439150919031) = box27641_9_gram42_run32 :=
  run_from_eq row27641Orientation.signs 32 5 0x70627681867186b9b8a971a970a997a8a897a987ba95b8a37193a051a8418641a3417130612073a997a8a398a987ba956094a1848493b8914381a841a341403184938193439150919031 box27641_9_gram42_run0_eq (box27641_9_gram42_run32_eq)

def box27641_9_gram42 : Tree 12 := .close 37 0x70627681867186b9b8a971a970a997a8a897a987ba95b8a37193a051a8418641a3417130612073a997a8a398a987ba956094a1848493b8914381a841a341403184938193439150919031
private theorem box27641_9_gram42_checked : box27641_9_gram42.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram41_left = true :=
  Tree.checkToFrom_close_eq box27641_9_gram42_run (by decide +kernel)

private def box27641_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram41_right.bind (run row27641Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27641_9_gram43_run0 : Option (Grid 12) := box27641_9_gram43_run0Rows.map Grid.ofRows
private theorem box27641_9_gram43_run0_eq : (box27641_9_gram41_right.bind (run row27641Orientation.signs 1 0x9051)) = box27641_9_gram43_run0 := by decide +kernel

private theorem box27641_9_gram43_run : box27641_9_gram41_right.bind (run row27641Orientation.signs 1 0x9051) = box27641_9_gram43_run0 :=
  box27641_9_gram43_run0_eq

def box27641_9_gram43 : Tree 12 := .close 1 0x9051
private theorem box27641_9_gram43_checked : box27641_9_gram43.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram41_right = true :=
  Tree.checkToFrom_close_eq box27641_9_gram43_run (by decide +kernel)

def box27641_9_gram41 : Tree 12 := .split 5 0x7398a89797a8a841a195 1 9 (153160584569306) box27641_9_gram42 box27641_9_gram43
private theorem box27641_9_gram41_checked : box27641_9_gram41.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram40_left = true :=
  Tree.checkToFrom_split_eq box27641_9_gram41_run box27641_9_gram41_left_eq box27641_9_gram41_right_eq box27641_9_gram42_checked box27641_9_gram43_checked

private def box27641_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram40_right.bind (run row27641Orientation.signs 4 0x739897a8a1953210))).map Grid.toRows)
private def box27641_9_gram44_run0 : Option (Grid 12) := box27641_9_gram44_run0Rows.map Grid.ofRows
private theorem box27641_9_gram44_run0_eq : (box27641_9_gram40_right.bind (run row27641Orientation.signs 4 0x739897a8a1953210)) = box27641_9_gram44_run0 := by decide +kernel

private theorem box27641_9_gram44_run : box27641_9_gram40_right.bind (run row27641Orientation.signs 4 0x739897a8a1953210) = box27641_9_gram44_run0 :=
  box27641_9_gram44_run0_eq

private def box27641_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram44_run0 0 0 1 9 (167951523250564) false).map Grid.toRows)
private def box27641_9_gram44_left : Option (Grid 12) := box27641_9_gram44_leftRows.map Grid.ofRows
private theorem box27641_9_gram44_left_eq : splitChild? row27641Orientation.signs box27641_9_gram44_run0 0 0 1 9 (167951523250564) false = box27641_9_gram44_left := by decide +kernel

private def box27641_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram44_run0 0 0 1 9 (167951523250564) true).map Grid.toRows)
private def box27641_9_gram44_right : Option (Grid 12) := box27641_9_gram44_rightRows.map Grid.ofRows
private theorem box27641_9_gram44_right_eq : splitChild? row27641Orientation.signs box27641_9_gram44_run0 0 0 1 9 (167951523250564) true = box27641_9_gram44_right := by decide +kernel

private def box27641_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram44_left.bind (run row27641Orientation.signs 15 0x97a87398a8974031602197a871834381a841a34161946094819343919031))).map Grid.toRows)
private def box27641_9_gram45_run0 : Option (Grid 12) := box27641_9_gram45_run0Rows.map Grid.ofRows
private theorem box27641_9_gram45_run0_eq : (box27641_9_gram44_left.bind (run row27641Orientation.signs 15 0x97a87398a8974031602197a871834381a841a34161946094819343919031)) = box27641_9_gram45_run0 := by decide +kernel

private theorem box27641_9_gram45_run : box27641_9_gram44_left.bind (run row27641Orientation.signs 15 0x97a87398a8974031602197a871834381a841a34161946094819343919031) = box27641_9_gram45_run0 :=
  box27641_9_gram45_run0_eq

private def box27641_9_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram45_run0 0 0 5 9 (-43597959896895) false).map Grid.toRows)
private def box27641_9_gram45_left : Option (Grid 12) := box27641_9_gram45_leftRows.map Grid.ofRows
private theorem box27641_9_gram45_left_eq : splitChild? row27641Orientation.signs box27641_9_gram45_run0 0 0 5 9 (-43597959896895) false = box27641_9_gram45_left := by decide +kernel

private def box27641_9_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram45_run0 0 0 5 9 (-43597959896895) true).map Grid.toRows)
private def box27641_9_gram45_right : Option (Grid 12) := box27641_9_gram45_rightRows.map Grid.ofRows
private theorem box27641_9_gram45_right_eq : splitChild? row27641Orientation.signs box27641_9_gram45_run0 0 0 5 9 (-43597959896895) true = box27641_9_gram45_right := by decide +kernel

private def box27641_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram45_left.bind (run row27641Orientation.signs 17 0x71937398a89771a57395321075a997a8a84121607598ba95b895a195859360212160))).map Grid.toRows)
private def box27641_9_gram46_run0 : Option (Grid 12) := box27641_9_gram46_run0Rows.map Grid.ofRows
private theorem box27641_9_gram46_run0_eq : (box27641_9_gram45_left.bind (run row27641Orientation.signs 17 0x71937398a89771a57395321075a997a8a84121607598ba95b895a195859360212160)) = box27641_9_gram46_run0 := by decide +kernel

private theorem box27641_9_gram46_run : box27641_9_gram45_left.bind (run row27641Orientation.signs 17 0x71937398a89771a57395321075a997a8a84121607598ba95b895a195859360212160) = box27641_9_gram46_run0 :=
  box27641_9_gram46_run0_eq

private def box27641_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram46_run0 0 0 1 9 (148713630934849) false).map Grid.toRows)
private def box27641_9_gram46_left : Option (Grid 12) := box27641_9_gram46_leftRows.map Grid.ofRows
private theorem box27641_9_gram46_left_eq : splitChild? row27641Orientation.signs box27641_9_gram46_run0 0 0 1 9 (148713630934849) false = box27641_9_gram46_left := by decide +kernel

private def box27641_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_9_gram46_run0 0 0 1 9 (148713630934849) true).map Grid.toRows)
private def box27641_9_gram46_right : Option (Grid 12) := box27641_9_gram46_rightRows.map Grid.ofRows
private theorem box27641_9_gram46_right_eq : splitChild? row27641Orientation.signs box27641_9_gram46_run0 0 0 1 9 (148713630934849) true = box27641_9_gram46_right := by decide +kernel

private def box27641_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram46_left.bind (run row27641Orientation.signs 32 0x70a3706276818671a051612086b9b8a973a970a997a871a8a3987398a897a097a98771a56094a1847193706284919781a051a841a3414031762175a97398a897a18760948493819371934391509197819031))).map Grid.toRows)
private def box27641_9_gram47_run0 : Option (Grid 12) := box27641_9_gram47_run0Rows.map Grid.ofRows
private theorem box27641_9_gram47_run0_eq : (box27641_9_gram46_left.bind (run row27641Orientation.signs 32 0x70a3706276818671a051612086b9b8a973a970a997a871a8a3987398a897a097a98771a56094a1847193706284919781a051a841a3414031762175a97398a897a18760948493819371934391509197819031)) = box27641_9_gram47_run0 := by decide +kernel

private def box27641_9_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram47_run0.bind (run row27641Orientation.signs 9 0x70a3706276818671a051612086b9b8a973a9))).map Grid.toRows)
private def box27641_9_gram47_run32 : Option (Grid 12) := box27641_9_gram47_run32Rows.map Grid.ofRows
private theorem box27641_9_gram47_run32_eq : (box27641_9_gram47_run0.bind (run row27641Orientation.signs 9 0x70a3706276818671a051612086b9b8a973a9)) = box27641_9_gram47_run32 := by decide +kernel

private theorem box27641_9_gram47_run : box27641_9_gram46_left.bind (run row27641Orientation.signs 41 0x70a3706276818671a051612086b9b8a973a970a997a871a8a3987398a897a097a98771a56094a1847193706284919781a051a841a3414031762175a97398a897a18760948493819371934391509197819031) = box27641_9_gram47_run32 :=
  run_from_eq row27641Orientation.signs 32 9 0x70a3706276818671a051612086b9b8a973a970a997a871a8a3987398a897a097a98771a56094a1847193706284919781a051a841a3414031762175a97398a897a18760948493819371934391509197819031 box27641_9_gram47_run0_eq (box27641_9_gram47_run32_eq)

def box27641_9_gram47 : Tree 12 := .close 41 0x70a3706276818671a051612086b9b8a973a970a997a871a8a3987398a897a097a98771a56094a1847193706284919781a051a841a3414031762175a97398a897a18760948493819371934391509197819031
private theorem box27641_9_gram47_checked : box27641_9_gram47.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram46_left = true :=
  Tree.checkToFrom_close_eq box27641_9_gram47_run (by decide +kernel)

private def box27641_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram46_right.bind (run row27641Orientation.signs 27 0xa29892a782a7a897a987a28792b6a2b39781b2618261a841a341b23184902180823086b9b1956194a18484938193804396b143919031))).map Grid.toRows)
private def box27641_9_gram48_run0 : Option (Grid 12) := box27641_9_gram48_run0Rows.map Grid.ofRows
private theorem box27641_9_gram48_run0_eq : (box27641_9_gram46_right.bind (run row27641Orientation.signs 27 0xa29892a782a7a897a987a28792b6a2b39781b2618261a841a341b23184902180823086b9b1956194a18484938193804396b143919031)) = box27641_9_gram48_run0 := by decide +kernel

private theorem box27641_9_gram48_run : box27641_9_gram46_right.bind (run row27641Orientation.signs 27 0xa29892a782a7a897a987a28792b6a2b39781b2618261a841a341b23184902180823086b9b1956194a18484938193804396b143919031) = box27641_9_gram48_run0 :=
  box27641_9_gram48_run0_eq

def box27641_9_gram48 : Tree 12 := .close 27 0xa29892a782a7a897a987a28792b6a2b39781b2618261a841a341b23184902180823086b9b1956194a18484938193804396b143919031
private theorem box27641_9_gram48_checked : box27641_9_gram48.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram46_right = true :=
  Tree.checkToFrom_close_eq box27641_9_gram48_run (by decide +kernel)

def box27641_9_gram46 : Tree 12 := .split 17 0x71937398a89771a57395321075a997a8a84121607598ba95b895a195859360212160 1 9 (148713630934849) box27641_9_gram47 box27641_9_gram48
private theorem box27641_9_gram46_checked : box27641_9_gram46.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram45_left = true :=
  Tree.checkToFrom_split_eq box27641_9_gram46_run box27641_9_gram46_left_eq box27641_9_gram46_right_eq box27641_9_gram47_checked box27641_9_gram48_checked

private def box27641_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram45_right.bind (run row27641Orientation.signs 20 0x97a575a375939753978175a997a87398a897a38797a571a573957193a84175a97598a395a1958593))).map Grid.toRows)
private def box27641_9_gram49_run0 : Option (Grid 12) := box27641_9_gram49_run0Rows.map Grid.ofRows
private theorem box27641_9_gram49_run0_eq : (box27641_9_gram45_right.bind (run row27641Orientation.signs 20 0x97a575a375939753978175a997a87398a897a38797a571a573957193a84175a97598a395a1958593)) = box27641_9_gram49_run0 := by decide +kernel

private theorem box27641_9_gram49_run : box27641_9_gram45_right.bind (run row27641Orientation.signs 20 0x97a575a375939753978175a997a87398a897a38797a571a573957193a84175a97598a395a1958593) = box27641_9_gram49_run0 :=
  box27641_9_gram49_run0_eq

def box27641_9_gram49 : Tree 12 := .close 20 0x97a575a375939753978175a997a87398a897a38797a571a573957193a84175a97598a395a1958593
private theorem box27641_9_gram49_checked : box27641_9_gram49.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram45_right = true :=
  Tree.checkToFrom_close_eq box27641_9_gram49_run (by decide +kernel)

def box27641_9_gram45 : Tree 12 := .split 15 0x97a87398a8974031602197a871834381a841a34161946094819343919031 5 9 (-43597959896895) box27641_9_gram46 box27641_9_gram49
private theorem box27641_9_gram45_checked : box27641_9_gram45.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram44_left = true :=
  Tree.checkToFrom_split_eq box27641_9_gram45_run box27641_9_gram45_left_eq box27641_9_gram45_right_eq box27641_9_gram46_checked box27641_9_gram49_checked

private def box27641_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_9_gram44_right.bind (run row27641Orientation.signs 31 0x21b6216363b263b132b1b2612180823063206120b2103210609432b14081b261b0318031849021808230b195639481938093804396b14391b09195319031))).map Grid.toRows)
private def box27641_9_gram50_run0 : Option (Grid 12) := box27641_9_gram50_run0Rows.map Grid.ofRows
private theorem box27641_9_gram50_run0_eq : (box27641_9_gram44_right.bind (run row27641Orientation.signs 31 0x21b6216363b263b132b1b2612180823063206120b2103210609432b14081b261b0318031849021808230b195639481938093804396b14391b09195319031)) = box27641_9_gram50_run0 := by decide +kernel

private theorem box27641_9_gram50_run : box27641_9_gram44_right.bind (run row27641Orientation.signs 31 0x21b6216363b263b132b1b2612180823063206120b2103210609432b14081b261b0318031849021808230b195639481938093804396b14391b09195319031) = box27641_9_gram50_run0 :=
  box27641_9_gram50_run0_eq

def box27641_9_gram50 : Tree 12 := .close 31 0x21b6216363b263b132b1b2612180823063206120b2103210609432b14081b261b0318031849021808230b195639481938093804396b14391b09195319031
private theorem box27641_9_gram50_checked : box27641_9_gram50.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram44_right = true :=
  Tree.checkToFrom_close_eq box27641_9_gram50_run (by decide +kernel)

def box27641_9_gram44 : Tree 12 := .split 4 0x739897a8a1953210 1 9 (167951523250564) box27641_9_gram45 box27641_9_gram50
private theorem box27641_9_gram44_checked : box27641_9_gram44.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram40_right = true :=
  Tree.checkToFrom_split_eq box27641_9_gram44_run box27641_9_gram44_left_eq box27641_9_gram44_right_eq box27641_9_gram45_checked box27641_9_gram50_checked

def box27641_9_gram40 : Tree 12 := .split 4 0x43812160609496b1 5 9 (-63878512931875) box27641_9_gram41 box27641_9_gram44
theorem box27641_9_gram40_checked : box27641_9_gram40.checkToFrom row27641Orientation.signs (fun _ => false) box27641_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box27641_9_gram40_run box27641_9_gram40_left_eq box27641_9_gram40_right_eq box27641_9_gram41_checked box27641_9_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
