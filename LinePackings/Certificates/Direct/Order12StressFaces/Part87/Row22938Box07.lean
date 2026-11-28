module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22938 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22938_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22938Pattern row22938Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box22938_7_start : Option (Grid 12) := box22938_7_startRows.map Grid.ofRows
private theorem box22938_7_start_eq : (some (angleStart row22938Pattern row22938Cuts (206373934487043, 206743370393976))) = box22938_7_start := by decide +kernel

private def box22938_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_7_start.bind (run row22938Orientation.signs 11 0xa287213032102130321076b521656152648121602130))).map Grid.toRows)
private def box22938_7_gram0_run0 : Option (Grid 12) := box22938_7_gram0_run0Rows.map Grid.ofRows
private theorem box22938_7_gram0_run0_eq : (box22938_7_start.bind (run row22938Orientation.signs 11 0xa287213032102130321076b521656152648121602130)) = box22938_7_gram0_run0 := by decide +kernel

private theorem box22938_7_gram0_run : box22938_7_start.bind (run row22938Orientation.signs 11 0xa287213032102130321076b521656152648121602130) = box22938_7_gram0_run0 :=
  box22938_7_gram0_run0_eq

private def box22938_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_7_gram0_run0 0 0 4 5 (123656546568156) false).map Grid.toRows)
private def box22938_7_gram0_left : Option (Grid 12) := box22938_7_gram0_leftRows.map Grid.ofRows
private theorem box22938_7_gram0_left_eq : splitChild? row22938Orientation.signs box22938_7_gram0_run0 0 0 4 5 (123656546568156) false = box22938_7_gram0_left := by decide +kernel

private def box22938_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_7_gram0_run0 0 0 4 5 (123656546568156) true).map Grid.toRows)
private def box22938_7_gram0_right : Option (Grid 12) := box22938_7_gram0_rightRows.map Grid.ofRows
private theorem box22938_7_gram0_right_eq : splitChild? row22938Orientation.signs box22938_7_gram0_run0 0 0 4 5 (123656546568156) true = box22938_7_gram0_right := by decide +kernel

private def box22938_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_7_gram0_left.bind (run row22938Orientation.signs 17 0x95415481635285323210916021602130321061526052435150216490923021303210))).map Grid.toRows)
private def box22938_7_gram1_run0 : Option (Grid 12) := box22938_7_gram1_run0Rows.map Grid.ofRows
private theorem box22938_7_gram1_run0_eq : (box22938_7_gram0_left.bind (run row22938Orientation.signs 17 0x95415481635285323210916021602130321061526052435150216490923021303210)) = box22938_7_gram1_run0 := by decide +kernel

private theorem box22938_7_gram1_run : box22938_7_gram0_left.bind (run row22938Orientation.signs 17 0x95415481635285323210916021602130321061526052435150216490923021303210) = box22938_7_gram1_run0 :=
  box22938_7_gram1_run0_eq

private def box22938_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_7_gram1_run0 0 0 4 5 (82113176715469) false).map Grid.toRows)
private def box22938_7_gram1_left : Option (Grid 12) := box22938_7_gram1_leftRows.map Grid.ofRows
private theorem box22938_7_gram1_left_eq : splitChild? row22938Orientation.signs box22938_7_gram1_run0 0 0 4 5 (82113176715469) false = box22938_7_gram1_left := by decide +kernel

private def box22938_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_7_gram1_run0 0 0 4 5 (82113176715469) true).map Grid.toRows)
private def box22938_7_gram1_right : Option (Grid 12) := box22938_7_gram1_rightRows.map Grid.ofRows
private theorem box22938_7_gram1_right_eq : splitChild? row22938Orientation.signs box22938_7_gram1_run0 0 0 4 5 (82113176715469) true = box22938_7_gram1_right := by decide +kernel

private def box22938_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_7_gram1_left.bind (run row22938Orientation.signs 32 0x215442932193924391439182985295429832543192319540914043b942a7a28792b6b38687b5b485b2854285b875b854875484325041403196406420b48574854285b8758765b854875443828451435142518541))).map Grid.toRows)
private def box22938_7_gram2_run0 : Option (Grid 12) := box22938_7_gram2_run0Rows.map Grid.ofRows
private theorem box22938_7_gram2_run0_eq : (box22938_7_gram1_left.bind (run row22938Orientation.signs 32 0x215442932193924391439182985295429832543192319540914043b942a7a28792b6b38687b5b485b2854285b875b854875484325041403196406420b48574854285b8758765b854875443828451435142518541)) = box22938_7_gram2_run0 := by decide +kernel

private def box22938_7_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_7_gram2_run0.bind (run row22938Orientation.signs 10 0x2154429321939243914391829852954298325431))).map Grid.toRows)
private def box22938_7_gram2_run32 : Option (Grid 12) := box22938_7_gram2_run32Rows.map Grid.ofRows
private theorem box22938_7_gram2_run32_eq : (box22938_7_gram2_run0.bind (run row22938Orientation.signs 10 0x2154429321939243914391829852954298325431)) = box22938_7_gram2_run32 := by decide +kernel

private theorem box22938_7_gram2_run : box22938_7_gram1_left.bind (run row22938Orientation.signs 42 0x215442932193924391439182985295429832543192319540914043b942a7a28792b6b38687b5b485b2854285b875b854875484325041403196406420b48574854285b8758765b854875443828451435142518541) = box22938_7_gram2_run32 :=
  run_from_eq row22938Orientation.signs 32 10 0x215442932193924391439182985295429832543192319540914043b942a7a28792b6b38687b5b485b2854285b875b854875484325041403196406420b48574854285b8758765b854875443828451435142518541 box22938_7_gram2_run0_eq (box22938_7_gram2_run32_eq)

def box22938_7_gram2 : Tree 12 := .close 42 0x215442932193924391439182985295429832543192319540914043b942a7a28792b6b38687b5b485b2854285b875b854875484325041403196406420b48574854285b8758765b854875443828451435142518541
private theorem box22938_7_gram2_checked : box22938_7_gram2.checkToFrom row22938Orientation.signs (fun _ => false) box22938_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box22938_7_gram2_run (by decide +kernel)

private def box22938_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_7_gram1_right.bind (run row22938Orientation.signs 2 0x64324251))).map Grid.toRows)
private def box22938_7_gram3_run0 : Option (Grid 12) := box22938_7_gram3_run0Rows.map Grid.ofRows
private theorem box22938_7_gram3_run0_eq : (box22938_7_gram1_right.bind (run row22938Orientation.signs 2 0x64324251)) = box22938_7_gram3_run0 := by decide +kernel

private theorem box22938_7_gram3_run : box22938_7_gram1_right.bind (run row22938Orientation.signs 2 0x64324251) = box22938_7_gram3_run0 :=
  box22938_7_gram3_run0_eq

private def box22938_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_7_gram3_run0 0 0 0 5 (166750073640422) false).map Grid.toRows)
private def box22938_7_gram3_left : Option (Grid 12) := box22938_7_gram3_leftRows.map Grid.ofRows
private theorem box22938_7_gram3_left_eq : splitChild? row22938Orientation.signs box22938_7_gram3_run0 0 0 0 5 (166750073640422) false = box22938_7_gram3_left := by decide +kernel

private def box22938_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_7_gram3_run0 0 0 0 5 (166750073640422) true).map Grid.toRows)
private def box22938_7_gram3_right : Option (Grid 12) := box22938_7_gram3_rightRows.map Grid.ofRows
private theorem box22938_7_gram3_right_eq : splitChild? row22938Orientation.signs box22938_7_gram3_run0 0 0 0 5 (166750073640422) true = box22938_7_gram3_right := by decide +kernel

private def box22938_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_7_gram3_left.bind (run row22938Orientation.signs 18 0x952092b6b253923150219160216096409540213061205310321060524051502164502150))).map Grid.toRows)
private def box22938_7_gram4_run0 : Option (Grid 12) := box22938_7_gram4_run0Rows.map Grid.ofRows
private theorem box22938_7_gram4_run0_eq : (box22938_7_gram3_left.bind (run row22938Orientation.signs 18 0x952092b6b253923150219160216096409540213061205310321060524051502164502150)) = box22938_7_gram4_run0 := by decide +kernel

private theorem box22938_7_gram4_run : box22938_7_gram3_left.bind (run row22938Orientation.signs 18 0x952092b6b253923150219160216096409540213061205310321060524051502164502150) = box22938_7_gram4_run0 :=
  box22938_7_gram4_run0_eq

def box22938_7_gram4 : Tree 12 := .close 18 0x952092b6b253923150219160216096409540213061205310321060524051502164502150
private theorem box22938_7_gram4_checked : box22938_7_gram4.checkToFrom row22938Orientation.signs (fun _ => false) box22938_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box22938_7_gram4_run (by decide +kernel)

private def box22938_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_7_gram3_right.bind (run row22938Orientation.signs 16 0x952092a797b5958298328561923121303210918292a797b52160954060524051))).map Grid.toRows)
private def box22938_7_gram5_run0 : Option (Grid 12) := box22938_7_gram5_run0Rows.map Grid.ofRows
private theorem box22938_7_gram5_run0_eq : (box22938_7_gram3_right.bind (run row22938Orientation.signs 16 0x952092a797b5958298328561923121303210918292a797b52160954060524051)) = box22938_7_gram5_run0 := by decide +kernel

private theorem box22938_7_gram5_run : box22938_7_gram3_right.bind (run row22938Orientation.signs 16 0x952092a797b5958298328561923121303210918292a797b52160954060524051) = box22938_7_gram5_run0 :=
  box22938_7_gram5_run0_eq

def box22938_7_gram5 : Tree 12 := .close 16 0x952092a797b5958298328561923121303210918292a797b52160954060524051
private theorem box22938_7_gram5_checked : box22938_7_gram5.checkToFrom row22938Orientation.signs (fun _ => false) box22938_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box22938_7_gram5_run (by decide +kernel)

def box22938_7_gram3 : Tree 12 := .split 2 0x64324251 0 5 (166750073640422) box22938_7_gram4 box22938_7_gram5
private theorem box22938_7_gram3_checked : box22938_7_gram3.checkToFrom row22938Orientation.signs (fun _ => false) box22938_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box22938_7_gram3_run box22938_7_gram3_left_eq box22938_7_gram3_right_eq box22938_7_gram4_checked box22938_7_gram5_checked

def box22938_7_gram1 : Tree 12 := .split 17 0x95415481635285323210916021602130321061526052435150216490923021303210 4 5 (82113176715469) box22938_7_gram2 box22938_7_gram3
private theorem box22938_7_gram1_checked : box22938_7_gram1.checkToFrom row22938Orientation.signs (fun _ => false) box22938_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box22938_7_gram1_run box22938_7_gram1_left_eq box22938_7_gram1_right_eq box22938_7_gram2_checked box22938_7_gram3_checked

private def box22938_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_7_gram0_right.bind (run row22938Orientation.signs 5 0x64515021923021303210))).map Grid.toRows)
private def box22938_7_gram6_run0 : Option (Grid 12) := box22938_7_gram6_run0Rows.map Grid.ofRows
private theorem box22938_7_gram6_run0_eq : (box22938_7_gram0_right.bind (run row22938Orientation.signs 5 0x64515021923021303210)) = box22938_7_gram6_run0 := by decide +kernel

private theorem box22938_7_gram6_run : box22938_7_gram0_right.bind (run row22938Orientation.signs 5 0x64515021923021303210) = box22938_7_gram6_run0 :=
  box22938_7_gram6_run0_eq

private def box22938_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_7_gram6_run0 0 0 4 5 (165199958481066) false).map Grid.toRows)
private def box22938_7_gram6_left : Option (Grid 12) := box22938_7_gram6_leftRows.map Grid.ofRows
private theorem box22938_7_gram6_left_eq : splitChild? row22938Orientation.signs box22938_7_gram6_run0 0 0 4 5 (165199958481066) false = box22938_7_gram6_left := by decide +kernel

private def box22938_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_7_gram6_run0 0 0 4 5 (165199958481066) true).map Grid.toRows)
private def box22938_7_gram6_right : Option (Grid 12) := box22938_7_gram6_rightRows.map Grid.ofRows
private theorem box22938_7_gram6_right_eq : splitChild? row22938Orientation.signs box22938_7_gram6_run0 0 0 4 5 (165199958481066) true = box22938_7_gram6_right := by decide +kernel

private def box22938_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_7_gram6_left.bind (run row22938Orientation.signs 3 0x954191404051))).map Grid.toRows)
private def box22938_7_gram7_run0 : Option (Grid 12) := box22938_7_gram7_run0Rows.map Grid.ofRows
private theorem box22938_7_gram7_run0_eq : (box22938_7_gram6_left.bind (run row22938Orientation.signs 3 0x954191404051)) = box22938_7_gram7_run0 := by decide +kernel

private theorem box22938_7_gram7_run : box22938_7_gram6_left.bind (run row22938Orientation.signs 3 0x954191404051) = box22938_7_gram7_run0 :=
  box22938_7_gram7_run0_eq

private def box22938_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_7_gram7_run0 0 0 0 5 (166750073640422) false).map Grid.toRows)
private def box22938_7_gram7_left : Option (Grid 12) := box22938_7_gram7_leftRows.map Grid.ofRows
private theorem box22938_7_gram7_left_eq : splitChild? row22938Orientation.signs box22938_7_gram7_run0 0 0 0 5 (166750073640422) false = box22938_7_gram7_left := by decide +kernel

private def box22938_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_7_gram7_run0 0 0 0 5 (166750073640422) true).map Grid.toRows)
private def box22938_7_gram7_right : Option (Grid 12) := box22938_7_gram7_rightRows.map Grid.ofRows
private theorem box22938_7_gram7_right_eq : splitChild? row22938Orientation.signs box22938_7_gram7_run0 0 0 0 5 (166750073640422) true = box22938_7_gram7_right := by decide +kernel

private def box22938_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_7_gram7_left.bind (run row22938Orientation.signs 32 0x907697b576b5709576929672605296429532425192316421542150217590429042602160975095409240914021309520321092a797b560524251405192315021215095405310))).map Grid.toRows)
private def box22938_7_gram8_run0 : Option (Grid 12) := box22938_7_gram8_run0Rows.map Grid.ofRows
private theorem box22938_7_gram8_run0_eq : (box22938_7_gram7_left.bind (run row22938Orientation.signs 32 0x907697b576b5709576929672605296429532425192316421542150217590429042602160975095409240914021309520321092a797b560524251405192315021215095405310)) = box22938_7_gram8_run0 := by decide +kernel

private def box22938_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_7_gram8_run0.bind (run row22938Orientation.signs 3 0x907697b576b5))).map Grid.toRows)
private def box22938_7_gram8_run32 : Option (Grid 12) := box22938_7_gram8_run32Rows.map Grid.ofRows
private theorem box22938_7_gram8_run32_eq : (box22938_7_gram8_run0.bind (run row22938Orientation.signs 3 0x907697b576b5)) = box22938_7_gram8_run32 := by decide +kernel

private theorem box22938_7_gram8_run : box22938_7_gram7_left.bind (run row22938Orientation.signs 35 0x907697b576b5709576929672605296429532425192316421542150217590429042602160975095409240914021309520321092a797b560524251405192315021215095405310) = box22938_7_gram8_run32 :=
  run_from_eq row22938Orientation.signs 32 3 0x907697b576b5709576929672605296429532425192316421542150217590429042602160975095409240914021309520321092a797b560524251405192315021215095405310 box22938_7_gram8_run0_eq (box22938_7_gram8_run32_eq)

def box22938_7_gram8 : Tree 12 := .close 35 0x907697b576b5709576929672605296429532425192316421542150217590429042602160975095409240914021309520321092a797b560524251405192315021215095405310
private theorem box22938_7_gram8_checked : box22938_7_gram8.checkToFrom row22938Orientation.signs (fun _ => false) box22938_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box22938_7_gram8_run (by decide +kernel)

private def box22938_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_7_gram7_right.bind (run row22938Orientation.signs 14 0x50929541952092a797b591329541923191829832923192a797b59540))).map Grid.toRows)
private def box22938_7_gram9_run0 : Option (Grid 12) := box22938_7_gram9_run0Rows.map Grid.ofRows
private theorem box22938_7_gram9_run0_eq : (box22938_7_gram7_right.bind (run row22938Orientation.signs 14 0x50929541952092a797b591329541923191829832923192a797b59540)) = box22938_7_gram9_run0 := by decide +kernel

private theorem box22938_7_gram9_run : box22938_7_gram7_right.bind (run row22938Orientation.signs 14 0x50929541952092a797b591329541923191829832923192a797b59540) = box22938_7_gram9_run0 :=
  box22938_7_gram9_run0_eq

def box22938_7_gram9 : Tree 12 := .close 14 0x50929541952092a797b591329541923191829832923192a797b59540
private theorem box22938_7_gram9_checked : box22938_7_gram9.checkToFrom row22938Orientation.signs (fun _ => false) box22938_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box22938_7_gram9_run (by decide +kernel)

def box22938_7_gram7 : Tree 12 := .split 3 0x954191404051 0 5 (166750073640422) box22938_7_gram8 box22938_7_gram9
private theorem box22938_7_gram7_checked : box22938_7_gram7.checkToFrom row22938Orientation.signs (fun _ => false) box22938_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box22938_7_gram7_run box22938_7_gram7_left_eq box22938_7_gram7_right_eq box22938_7_gram8_checked box22938_7_gram9_checked

private theorem box22938_7_gram10_run : box22938_7_gram6_right.bind (run row22938Orientation.signs 0 0x0) = box22938_7_gram6_right :=
  run_from_zero row22938Orientation.signs 0 box22938_7_gram6_right

private def box22938_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_7_gram6_right 0 0 0 5 (166750073640422) false).map Grid.toRows)
private def box22938_7_gram10_left : Option (Grid 12) := box22938_7_gram10_leftRows.map Grid.ofRows
private theorem box22938_7_gram10_left_eq : splitChild? row22938Orientation.signs box22938_7_gram6_right 0 0 0 5 (166750073640422) false = box22938_7_gram10_left := by decide +kernel

private def box22938_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_7_gram6_right 0 0 0 5 (166750073640422) true).map Grid.toRows)
private def box22938_7_gram10_right : Option (Grid 12) := box22938_7_gram10_rightRows.map Grid.ofRows
private theorem box22938_7_gram10_right_eq : splitChild? row22938Orientation.signs box22938_7_gram6_right 0 0 0 5 (166750073640422) true = box22938_7_gram10_right := by decide +kernel

private def box22938_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_7_gram10_left.bind (run row22938Orientation.signs 29 0xb5939532b36192315321216021305320631032102165b162615260525021916021609540213061203210b165b253615260524051502121505310))).map Grid.toRows)
private def box22938_7_gram11_run0 : Option (Grid 12) := box22938_7_gram11_run0Rows.map Grid.ofRows
private theorem box22938_7_gram11_run0_eq : (box22938_7_gram10_left.bind (run row22938Orientation.signs 29 0xb5939532b36192315321216021305320631032102165b162615260525021916021609540213061203210b165b253615260524051502121505310)) = box22938_7_gram11_run0 := by decide +kernel

private theorem box22938_7_gram11_run : box22938_7_gram10_left.bind (run row22938Orientation.signs 29 0xb5939532b36192315321216021305320631032102165b162615260525021916021609540213061203210b165b253615260524051502121505310) = box22938_7_gram11_run0 :=
  box22938_7_gram11_run0_eq

def box22938_7_gram11 : Tree 12 := .close 29 0xb5939532b36192315321216021305320631032102165b162615260525021916021609540213061203210b165b253615260524051502121505310
private theorem box22938_7_gram11_checked : box22938_7_gram11.checkToFrom row22938Orientation.signs (fun _ => false) box22938_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box22938_7_gram11_run (by decide +kernel)

private def box22938_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_7_gram10_right.bind (run row22938Orientation.signs 10 0x7082615280616451213032106152216060525310))).map Grid.toRows)
private def box22938_7_gram12_run0 : Option (Grid 12) := box22938_7_gram12_run0Rows.map Grid.ofRows
private theorem box22938_7_gram12_run0_eq : (box22938_7_gram10_right.bind (run row22938Orientation.signs 10 0x7082615280616451213032106152216060525310)) = box22938_7_gram12_run0 := by decide +kernel

private theorem box22938_7_gram12_run : box22938_7_gram10_right.bind (run row22938Orientation.signs 10 0x7082615280616451213032106152216060525310) = box22938_7_gram12_run0 :=
  box22938_7_gram12_run0_eq

private def box22938_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_7_gram12_run0 0 0 4 5 (185971664437521) false).map Grid.toRows)
private def box22938_7_gram12_left : Option (Grid 12) := box22938_7_gram12_leftRows.map Grid.ofRows
private theorem box22938_7_gram12_left_eq : splitChild? row22938Orientation.signs box22938_7_gram12_run0 0 0 4 5 (185971664437521) false = box22938_7_gram12_left := by decide +kernel

private def box22938_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_7_gram12_run0 0 0 4 5 (185971664437521) true).map Grid.toRows)
private def box22938_7_gram12_right : Option (Grid 12) := box22938_7_gram12_rightRows.map Grid.ofRows
private theorem box22938_7_gram12_right_eq : splitChild? row22938Orientation.signs box22938_7_gram12_run0 0 0 4 5 (185971664437521) true = box22938_7_gram12_right := by decide +kernel

private def box22938_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_7_gram12_left.bind (run row22938Orientation.signs 15 0x972092a797b57095952092a797b595419231914343514321435042654051))).map Grid.toRows)
private def box22938_7_gram13_run0 : Option (Grid 12) := box22938_7_gram13_run0Rows.map Grid.ofRows
private theorem box22938_7_gram13_run0_eq : (box22938_7_gram12_left.bind (run row22938Orientation.signs 15 0x972092a797b57095952092a797b595419231914343514321435042654051)) = box22938_7_gram13_run0 := by decide +kernel

private theorem box22938_7_gram13_run : box22938_7_gram12_left.bind (run row22938Orientation.signs 15 0x972092a797b57095952092a797b595419231914343514321435042654051) = box22938_7_gram13_run0 :=
  box22938_7_gram13_run0_eq

def box22938_7_gram13 : Tree 12 := .close 15 0x972092a797b57095952092a797b595419231914343514321435042654051
private theorem box22938_7_gram13_checked : box22938_7_gram13.checkToFrom row22938Orientation.signs (fun _ => false) box22938_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box22938_7_gram13_run (by decide +kernel)

private def box22938_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_7_gram12_right.bind (run row22938Orientation.signs 27 0xb4324231b4904390b460b395b075b0659543904360529541534150414031439043109143904343515341403143214390426564514051))).map Grid.toRows)
private def box22938_7_gram14_run0 : Option (Grid 12) := box22938_7_gram14_run0Rows.map Grid.ofRows
private theorem box22938_7_gram14_run0_eq : (box22938_7_gram12_right.bind (run row22938Orientation.signs 27 0xb4324231b4904390b460b395b075b0659543904360529541534150414031439043109143904343515341403143214390426564514051)) = box22938_7_gram14_run0 := by decide +kernel

private theorem box22938_7_gram14_run : box22938_7_gram12_right.bind (run row22938Orientation.signs 27 0xb4324231b4904390b460b395b075b0659543904360529541534150414031439043109143904343515341403143214390426564514051) = box22938_7_gram14_run0 :=
  box22938_7_gram14_run0_eq

def box22938_7_gram14 : Tree 12 := .close 27 0xb4324231b4904390b460b395b075b0659543904360529541534150414031439043109143904343515341403143214390426564514051
private theorem box22938_7_gram14_checked : box22938_7_gram14.checkToFrom row22938Orientation.signs (fun _ => false) box22938_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box22938_7_gram14_run (by decide +kernel)

def box22938_7_gram12 : Tree 12 := .split 10 0x7082615280616451213032106152216060525310 4 5 (185971664437521) box22938_7_gram13 box22938_7_gram14
private theorem box22938_7_gram12_checked : box22938_7_gram12.checkToFrom row22938Orientation.signs (fun _ => false) box22938_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box22938_7_gram12_run box22938_7_gram12_left_eq box22938_7_gram12_right_eq box22938_7_gram13_checked box22938_7_gram14_checked

def box22938_7_gram10 : Tree 12 := .split 0 0x0 0 5 (166750073640422) box22938_7_gram11 box22938_7_gram12
private theorem box22938_7_gram10_checked : box22938_7_gram10.checkToFrom row22938Orientation.signs (fun _ => false) box22938_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box22938_7_gram10_run box22938_7_gram10_left_eq box22938_7_gram10_right_eq box22938_7_gram11_checked box22938_7_gram12_checked

def box22938_7_gram6 : Tree 12 := .split 5 0x64515021923021303210 4 5 (165199958481066) box22938_7_gram7 box22938_7_gram10
private theorem box22938_7_gram6_checked : box22938_7_gram6.checkToFrom row22938Orientation.signs (fun _ => false) box22938_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box22938_7_gram6_run box22938_7_gram6_left_eq box22938_7_gram6_right_eq box22938_7_gram7_checked box22938_7_gram10_checked

def box22938_7_gram0 : Tree 12 := .split 11 0xa287213032102130321076b521656152648121602130 4 5 (123656546568156) box22938_7_gram1 box22938_7_gram6
private theorem box22938_7_gram0_checked : box22938_7_gram0.checkToFrom row22938Orientation.signs (fun _ => false) box22938_7_start = true :=
  Tree.checkToFrom_split_eq box22938_7_gram0_run box22938_7_gram0_left_eq box22938_7_gram0_right_eq box22938_7_gram1_checked box22938_7_gram6_checked

def box22938_7 : CoherenceTree 12 := .box box22938_7_gram0

theorem box22938_7_checked : box22938_7.withAngles row22938Pattern row22938Orientation.signs row22938Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22938Pattern) (s := row22938Orientation.signs) (cuts := row22938Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box22938_7_gram0)
    box22938_7_start_eq box22938_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
