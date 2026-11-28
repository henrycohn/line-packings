module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

/-! # Gram checks for row 36647 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_14_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram188_left.bind (run row36647Orientation.signs 8 0xa26565a2a26565a2a26565a2a26565a2a26565a2a26565a261a5a2659564))).map Grid.toRows)
private def box36647_14_gram189_run0 : Option (Grid 11) := box36647_14_gram189_run0Rows.map Grid.ofRows
private theorem box36647_14_gram189_run0_eq : (box36647_14_gram188_left.bind (run row36647Orientation.signs 8 0xa26565a2a26565a2a26565a2a26565a2a26565a2a26565a261a5a2659564)) = box36647_14_gram189_run0 := by decide +kernel

private def box36647_14_gram189_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram189_run0.bind (run row36647Orientation.signs 7 0xa26565a2a26565a2a26565a2a265))).map Grid.toRows)
private def box36647_14_gram189_run8 : Option (Grid 11) := box36647_14_gram189_run8Rows.map Grid.ofRows
private theorem box36647_14_gram189_run8_eq : (box36647_14_gram189_run0.bind (run row36647Orientation.signs 7 0xa26565a2a26565a2a26565a2a265)) = box36647_14_gram189_run8 := by decide +kernel

private theorem box36647_14_gram189_run : box36647_14_gram188_left.bind (run row36647Orientation.signs 15 0xa26565a2a26565a2a26565a2a26565a2a26565a2a26565a261a5a2659564) = box36647_14_gram189_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0xa26565a2a26565a2a26565a2a26565a2a26565a2a26565a261a5a2659564 box36647_14_gram189_run0_eq (box36647_14_gram189_run8_eq)

private def box36647_14_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram189_run8 0 0 4 5 (77382656350752) false).map Grid.toRows)
private def box36647_14_gram189_left : Option (Grid 11) := box36647_14_gram189_leftRows.map Grid.ofRows
private theorem box36647_14_gram189_left_eq : splitChild? row36647Orientation.signs box36647_14_gram189_run8 0 0 4 5 (77382656350752) false = box36647_14_gram189_left := by decide +kernel

private def box36647_14_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram189_run8 0 0 4 5 (77382656350752) true).map Grid.toRows)
private def box36647_14_gram189_right : Option (Grid 11) := box36647_14_gram189_rightRows.map Grid.ofRows
private theorem box36647_14_gram189_right_eq : splitChild? row36647Orientation.signs box36647_14_gram189_run8 0 0 4 5 (77382656350752) true = box36647_14_gram189_right := by decide +kernel

private def box36647_14_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram189_left.bind (run row36647Orientation.signs 7 0xa4524251216521a6615461949154))).map Grid.toRows)
private def box36647_14_gram190_run0 : Option (Grid 11) := box36647_14_gram190_run0Rows.map Grid.ofRows
private theorem box36647_14_gram190_run0_eq : (box36647_14_gram189_left.bind (run row36647Orientation.signs 7 0xa4524251216521a6615461949154)) = box36647_14_gram190_run0 := by decide +kernel

private theorem box36647_14_gram190_run : box36647_14_gram189_left.bind (run row36647Orientation.signs 7 0xa4524251216521a6615461949154) = box36647_14_gram190_run0 :=
  box36647_14_gram190_run0_eq

private def box36647_14_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram190_run0 0 0 4 6 (-176009099206376) false).map Grid.toRows)
private def box36647_14_gram190_left : Option (Grid 11) := box36647_14_gram190_leftRows.map Grid.ofRows
private theorem box36647_14_gram190_left_eq : splitChild? row36647Orientation.signs box36647_14_gram190_run0 0 0 4 6 (-176009099206376) false = box36647_14_gram190_left := by decide +kernel

private def box36647_14_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram190_run0 0 0 4 6 (-176009099206376) true).map Grid.toRows)
private def box36647_14_gram190_right : Option (Grid 11) := box36647_14_gram190_rightRows.map Grid.ofRows
private theorem box36647_14_gram190_right_eq : splitChild? row36647Orientation.signs box36647_14_gram190_run0 0 0 4 6 (-176009099206376) true = box36647_14_gram190_right := by decide +kernel

private def box36647_14_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram190_left.bind (run row36647Orientation.signs 3 0x502186949564))).map Grid.toRows)
private def box36647_14_gram191_run0 : Option (Grid 11) := box36647_14_gram191_run0Rows.map Grid.ofRows
private theorem box36647_14_gram191_run0_eq : (box36647_14_gram190_left.bind (run row36647Orientation.signs 3 0x502186949564)) = box36647_14_gram191_run0 := by decide +kernel

private theorem box36647_14_gram191_run : box36647_14_gram190_left.bind (run row36647Orientation.signs 3 0x502186949564) = box36647_14_gram191_run0 :=
  box36647_14_gram191_run0_eq

private def box36647_14_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram191_run0 0 0 4 5 (65054350993799) false).map Grid.toRows)
private def box36647_14_gram191_left : Option (Grid 11) := box36647_14_gram191_leftRows.map Grid.ofRows
private theorem box36647_14_gram191_left_eq : splitChild? row36647Orientation.signs box36647_14_gram191_run0 0 0 4 5 (65054350993799) false = box36647_14_gram191_left := by decide +kernel

private def box36647_14_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram191_run0 0 0 4 5 (65054350993799) true).map Grid.toRows)
private def box36647_14_gram191_right : Option (Grid 11) := box36647_14_gram191_rightRows.map Grid.ofRows
private theorem box36647_14_gram191_right_eq : splitChild? row36647Orientation.signs box36647_14_gram191_run0 0 0 4 5 (65054350993799) true = box36647_14_gram191_right := by decide +kernel

private def box36647_14_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram191_left.bind (run row36647Orientation.signs 4 0x9041a46591544051))).map Grid.toRows)
private def box36647_14_gram192_run0 : Option (Grid 11) := box36647_14_gram192_run0Rows.map Grid.ofRows
private theorem box36647_14_gram192_run0_eq : (box36647_14_gram191_left.bind (run row36647Orientation.signs 4 0x9041a46591544051)) = box36647_14_gram192_run0 := by decide +kernel

private theorem box36647_14_gram192_run : box36647_14_gram191_left.bind (run row36647Orientation.signs 4 0x9041a46591544051) = box36647_14_gram192_run0 :=
  box36647_14_gram192_run0_eq

private def box36647_14_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram192_run0 0 0 4 6 (-188337404563329) false).map Grid.toRows)
private def box36647_14_gram192_left : Option (Grid 11) := box36647_14_gram192_leftRows.map Grid.ofRows
private theorem box36647_14_gram192_left_eq : splitChild? row36647Orientation.signs box36647_14_gram192_run0 0 0 4 6 (-188337404563329) false = box36647_14_gram192_left := by decide +kernel

private def box36647_14_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram192_run0 0 0 4 6 (-188337404563329) true).map Grid.toRows)
private def box36647_14_gram192_right : Option (Grid 11) := box36647_14_gram192_rightRows.map Grid.ofRows
private theorem box36647_14_gram192_right_eq : splitChild? row36647Orientation.signs box36647_14_gram192_run0 0 0 4 6 (-188337404563329) true = box36647_14_gram192_right := by decide +kernel

private def box36647_14_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram192_left.bind (run row36647Orientation.signs 8 0x60757065769450747654708380737492807260724072874274517021712082a97654725471547083749280929842874290a182a9a96498649254725491547492a06260524052605150217495a46592654265a165216586a4869495646154))).map Grid.toRows)
private def box36647_14_gram193_run0 : Option (Grid 11) := box36647_14_gram193_run0Rows.map Grid.ofRows
private theorem box36647_14_gram193_run0_eq : (box36647_14_gram192_left.bind (run row36647Orientation.signs 8 0x60757065769450747654708380737492807260724072874274517021712082a97654725471547083749280929842874290a182a9a96498649254725491547492a06260524052605150217495a46592654265a165216586a4869495646154)) = box36647_14_gram193_run0 := by decide +kernel

private def box36647_14_gram193_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram193_run0.bind (run row36647Orientation.signs 8 0x60757065769450747654708380737492807260724072874274517021712082a97654725471547083749280929842874290a182a9a96498649254725491547492a06260524052605150217495a465))).map Grid.toRows)
private def box36647_14_gram193_run8 : Option (Grid 11) := box36647_14_gram193_run8Rows.map Grid.ofRows
private theorem box36647_14_gram193_run8_eq : (box36647_14_gram193_run0.bind (run row36647Orientation.signs 8 0x60757065769450747654708380737492807260724072874274517021712082a97654725471547083749280929842874290a182a9a96498649254725491547492a06260524052605150217495a465)) = box36647_14_gram193_run8 := by decide +kernel

private def box36647_14_gram193_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram193_run8.bind (run row36647Orientation.signs 8 0x60757065769450747654708380737492807260724072874274517021712082a97654725471547083749280929842874290a182a9a9649864925472549154))).map Grid.toRows)
private def box36647_14_gram193_run16 : Option (Grid 11) := box36647_14_gram193_run16Rows.map Grid.ofRows
private theorem box36647_14_gram193_run16_eq : (box36647_14_gram193_run8.bind (run row36647Orientation.signs 8 0x60757065769450747654708380737492807260724072874274517021712082a97654725471547083749280929842874290a182a9a9649864925472549154)) = box36647_14_gram193_run16 := by decide +kernel

private def box36647_14_gram193_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram193_run16.bind (run row36647Orientation.signs 8 0x60757065769450747654708380737492807260724072874274517021712082a97654725471547083749280929842))).map Grid.toRows)
private def box36647_14_gram193_run24 : Option (Grid 11) := box36647_14_gram193_run24Rows.map Grid.ofRows
private theorem box36647_14_gram193_run24_eq : (box36647_14_gram193_run16.bind (run row36647Orientation.signs 8 0x60757065769450747654708380737492807260724072874274517021712082a97654725471547083749280929842)) = box36647_14_gram193_run24 := by decide +kernel

private def box36647_14_gram193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram193_run24.bind (run row36647Orientation.signs 8 0x607570657694507476547083807374928072607240728742745170217120))).map Grid.toRows)
private def box36647_14_gram193_run32 : Option (Grid 11) := box36647_14_gram193_run32Rows.map Grid.ofRows
private theorem box36647_14_gram193_run32_eq : (box36647_14_gram193_run24.bind (run row36647Orientation.signs 8 0x607570657694507476547083807374928072607240728742745170217120)) = box36647_14_gram193_run32 := by decide +kernel

private def box36647_14_gram193_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram193_run32.bind (run row36647Orientation.signs 7 0x6075706576945074765470838073))).map Grid.toRows)
private def box36647_14_gram193_run40 : Option (Grid 11) := box36647_14_gram193_run40Rows.map Grid.ofRows
private theorem box36647_14_gram193_run40_eq : (box36647_14_gram193_run32.bind (run row36647Orientation.signs 7 0x6075706576945074765470838073)) = box36647_14_gram193_run40 := by decide +kernel

private theorem box36647_14_gram193_run : box36647_14_gram192_left.bind (run row36647Orientation.signs 47 0x60757065769450747654708380737492807260724072874274517021712082a97654725471547083749280929842874290a182a9a96498649254725491547492a06260524052605150217495a46592654265a165216586a4869495646154) = box36647_14_gram193_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x60757065769450747654708380737492807260724072874274517021712082a97654725471547083749280929842874290a182a9a96498649254725491547492a06260524052605150217495a46592654265a165216586a4869495646154 box36647_14_gram193_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x60757065769450747654708380737492807260724072874274517021712082a97654725471547083749280929842874290a182a9a96498649254725491547492a06260524052605150217495a465 box36647_14_gram193_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x60757065769450747654708380737492807260724072874274517021712082a97654725471547083749280929842874290a182a9a9649864925472549154 box36647_14_gram193_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x60757065769450747654708380737492807260724072874274517021712082a97654725471547083749280929842 box36647_14_gram193_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x607570657694507476547083807374928072607240728742745170217120 box36647_14_gram193_run32_eq (box36647_14_gram193_run40_eq)))))

def box36647_14_gram193 : Tree 11 := .close 47 0x60757065769450747654708380737492807260724072874274517021712082a97654725471547083749280929842874290a182a9a96498649254725491547492a06260524052605150217495a46592654265a165216586a4869495646154
private theorem box36647_14_gram193_checked : box36647_14_gram193.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram192_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram193_run (by decide +kernel)

private def box36647_14_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram192_right.bind (run row36647Orientation.signs 8 0x721071547083879274928092984290a182a9a96498649254725491547492a06260525021a46592654265a165216586a495646154))).map Grid.toRows)
private def box36647_14_gram194_run0 : Option (Grid 11) := box36647_14_gram194_run0Rows.map Grid.ofRows
private theorem box36647_14_gram194_run0_eq : (box36647_14_gram192_right.bind (run row36647Orientation.signs 8 0x721071547083879274928092984290a182a9a96498649254725491547492a06260525021a46592654265a165216586a495646154)) = box36647_14_gram194_run0 := by decide +kernel

private def box36647_14_gram194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram194_run0.bind (run row36647Orientation.signs 8 0x721071547083879274928092984290a182a9a96498649254725491547492a06260525021))).map Grid.toRows)
private def box36647_14_gram194_run8 : Option (Grid 11) := box36647_14_gram194_run8Rows.map Grid.ofRows
private theorem box36647_14_gram194_run8_eq : (box36647_14_gram194_run0.bind (run row36647Orientation.signs 8 0x721071547083879274928092984290a182a9a96498649254725491547492a06260525021)) = box36647_14_gram194_run8 := by decide +kernel

private def box36647_14_gram194_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram194_run8.bind (run row36647Orientation.signs 8 0x721071547083879274928092984290a182a9a964))).map Grid.toRows)
private def box36647_14_gram194_run16 : Option (Grid 11) := box36647_14_gram194_run16Rows.map Grid.ofRows
private theorem box36647_14_gram194_run16_eq : (box36647_14_gram194_run8.bind (run row36647Orientation.signs 8 0x721071547083879274928092984290a182a9a964)) = box36647_14_gram194_run16 := by decide +kernel

private def box36647_14_gram194_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram194_run16.bind (run row36647Orientation.signs 2 0x72107154))).map Grid.toRows)
private def box36647_14_gram194_run24 : Option (Grid 11) := box36647_14_gram194_run24Rows.map Grid.ofRows
private theorem box36647_14_gram194_run24_eq : (box36647_14_gram194_run16.bind (run row36647Orientation.signs 2 0x72107154)) = box36647_14_gram194_run24 := by decide +kernel

private theorem box36647_14_gram194_run : box36647_14_gram192_right.bind (run row36647Orientation.signs 26 0x721071547083879274928092984290a182a9a96498649254725491547492a06260525021a46592654265a165216586a495646154) = box36647_14_gram194_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x721071547083879274928092984290a182a9a96498649254725491547492a06260525021a46592654265a165216586a495646154 box36647_14_gram194_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x721071547083879274928092984290a182a9a96498649254725491547492a06260525021 box36647_14_gram194_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x721071547083879274928092984290a182a9a964 box36647_14_gram194_run16_eq (box36647_14_gram194_run24_eq)))

def box36647_14_gram194 : Tree 11 := .close 26 0x721071547083879274928092984290a182a9a96498649254725491547492a06260525021a46592654265a165216586a495646154
private theorem box36647_14_gram194_checked : box36647_14_gram194.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram192_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram194_run (by decide +kernel)

def box36647_14_gram192 : Tree 11 := .split 4 0x9041a46591544051 4 6 (-188337404563329) box36647_14_gram193 box36647_14_gram194
private theorem box36647_14_gram192_checked : box36647_14_gram192.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram191_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram192_run box36647_14_gram192_left_eq box36647_14_gram192_right_eq box36647_14_gram193_checked box36647_14_gram194_checked

private def box36647_14_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram191_right.bind (run row36647Orientation.signs 8 0x9154a06260529041a4659564915442514051))).map Grid.toRows)
private def box36647_14_gram195_run0 : Option (Grid 11) := box36647_14_gram195_run0Rows.map Grid.ofRows
private theorem box36647_14_gram195_run0_eq : (box36647_14_gram191_right.bind (run row36647Orientation.signs 8 0x9154a06260529041a4659564915442514051)) = box36647_14_gram195_run0 := by decide +kernel

private def box36647_14_gram195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram195_run0.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36647_14_gram195_run8 : Option (Grid 11) := box36647_14_gram195_run8Rows.map Grid.ofRows
private theorem box36647_14_gram195_run8_eq : (box36647_14_gram195_run0.bind (run row36647Orientation.signs 1 0x9154)) = box36647_14_gram195_run8 := by decide +kernel

private theorem box36647_14_gram195_run : box36647_14_gram191_right.bind (run row36647Orientation.signs 9 0x9154a06260529041a4659564915442514051) = box36647_14_gram195_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x9154a06260529041a4659564915442514051 box36647_14_gram195_run0_eq (box36647_14_gram195_run8_eq)

private def box36647_14_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram195_run8 0 0 4 6 (-188337404563329) false).map Grid.toRows)
private def box36647_14_gram195_left : Option (Grid 11) := box36647_14_gram195_leftRows.map Grid.ofRows
private theorem box36647_14_gram195_left_eq : splitChild? row36647Orientation.signs box36647_14_gram195_run8 0 0 4 6 (-188337404563329) false = box36647_14_gram195_left := by decide +kernel

private def box36647_14_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram195_run8 0 0 4 6 (-188337404563329) true).map Grid.toRows)
private def box36647_14_gram195_right : Option (Grid 11) := box36647_14_gram195_rightRows.map Grid.ofRows
private theorem box36647_14_gram195_right_eq : splitChild? row36647Orientation.signs box36647_14_gram195_run8 0 0 4 6 (-188337404563329) true = box36647_14_gram195_right := by decide +kernel

private def box36647_14_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram195_left.bind (run row36647Orientation.signs 8 0x217071207210715470837492874282a980a971659864765472547492a062605290a186a4a9649254725491547492502142a67495a46592654265a1652165869495646154))).map Grid.toRows)
private def box36647_14_gram196_run0 : Option (Grid 11) := box36647_14_gram196_run0Rows.map Grid.ofRows
private theorem box36647_14_gram196_run0_eq : (box36647_14_gram195_left.bind (run row36647Orientation.signs 8 0x217071207210715470837492874282a980a971659864765472547492a062605290a186a4a9649254725491547492502142a67495a46592654265a1652165869495646154)) = box36647_14_gram196_run0 := by decide +kernel

private def box36647_14_gram196_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram196_run0.bind (run row36647Orientation.signs 8 0x217071207210715470837492874282a980a971659864765472547492a062605290a186a4a9649254725491547492502142a67495))).map Grid.toRows)
private def box36647_14_gram196_run8 : Option (Grid 11) := box36647_14_gram196_run8Rows.map Grid.ofRows
private theorem box36647_14_gram196_run8_eq : (box36647_14_gram196_run0.bind (run row36647Orientation.signs 8 0x217071207210715470837492874282a980a971659864765472547492a062605290a186a4a9649254725491547492502142a67495)) = box36647_14_gram196_run8 := by decide +kernel

private def box36647_14_gram196_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram196_run8.bind (run row36647Orientation.signs 8 0x217071207210715470837492874282a980a971659864765472547492a062605290a186a4))).map Grid.toRows)
private def box36647_14_gram196_run16 : Option (Grid 11) := box36647_14_gram196_run16Rows.map Grid.ofRows
private theorem box36647_14_gram196_run16_eq : (box36647_14_gram196_run8.bind (run row36647Orientation.signs 8 0x217071207210715470837492874282a980a971659864765472547492a062605290a186a4)) = box36647_14_gram196_run16 := by decide +kernel

private def box36647_14_gram196_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram196_run16.bind (run row36647Orientation.signs 8 0x217071207210715470837492874282a980a97165))).map Grid.toRows)
private def box36647_14_gram196_run24 : Option (Grid 11) := box36647_14_gram196_run24Rows.map Grid.ofRows
private theorem box36647_14_gram196_run24_eq : (box36647_14_gram196_run16.bind (run row36647Orientation.signs 8 0x217071207210715470837492874282a980a97165)) = box36647_14_gram196_run24 := by decide +kernel

private def box36647_14_gram196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram196_run24.bind (run row36647Orientation.signs 2 0x21707120))).map Grid.toRows)
private def box36647_14_gram196_run32 : Option (Grid 11) := box36647_14_gram196_run32Rows.map Grid.ofRows
private theorem box36647_14_gram196_run32_eq : (box36647_14_gram196_run24.bind (run row36647Orientation.signs 2 0x21707120)) = box36647_14_gram196_run32 := by decide +kernel

private theorem box36647_14_gram196_run : box36647_14_gram195_left.bind (run row36647Orientation.signs 34 0x217071207210715470837492874282a980a971659864765472547492a062605290a186a4a9649254725491547492502142a67495a46592654265a1652165869495646154) = box36647_14_gram196_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x217071207210715470837492874282a980a971659864765472547492a062605290a186a4a9649254725491547492502142a67495a46592654265a1652165869495646154 box36647_14_gram196_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x217071207210715470837492874282a980a971659864765472547492a062605290a186a4a9649254725491547492502142a67495 box36647_14_gram196_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x217071207210715470837492874282a980a971659864765472547492a062605290a186a4 box36647_14_gram196_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x217071207210715470837492874282a980a97165 box36647_14_gram196_run24_eq (box36647_14_gram196_run32_eq))))

def box36647_14_gram196 : Tree 11 := .close 34 0x217071207210715470837492874282a980a971659864765472547492a062605290a186a4a9649254725491547492502142a67495a46592654265a1652165869495646154
private theorem box36647_14_gram196_checked : box36647_14_gram196.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram195_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram196_run (by decide +kernel)

private def box36647_14_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram195_right.bind (run row36647Orientation.signs 8 0x72107165765472547154705470837492874282a980a9a9649864925472547492a062605290a160514051a0215021a46592654265a165216586a4a96495646154))).map Grid.toRows)
private def box36647_14_gram197_run0 : Option (Grid 11) := box36647_14_gram197_run0Rows.map Grid.ofRows
private theorem box36647_14_gram197_run0_eq : (box36647_14_gram195_right.bind (run row36647Orientation.signs 8 0x72107165765472547154705470837492874282a980a9a9649864925472547492a062605290a160514051a0215021a46592654265a165216586a4a96495646154)) = box36647_14_gram197_run0 := by decide +kernel

private def box36647_14_gram197_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram197_run0.bind (run row36647Orientation.signs 8 0x72107165765472547154705470837492874282a980a9a9649864925472547492a062605290a160514051a0215021a465))).map Grid.toRows)
private def box36647_14_gram197_run8 : Option (Grid 11) := box36647_14_gram197_run8Rows.map Grid.ofRows
private theorem box36647_14_gram197_run8_eq : (box36647_14_gram197_run0.bind (run row36647Orientation.signs 8 0x72107165765472547154705470837492874282a980a9a9649864925472547492a062605290a160514051a0215021a465)) = box36647_14_gram197_run8 := by decide +kernel

private def box36647_14_gram197_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram197_run8.bind (run row36647Orientation.signs 8 0x72107165765472547154705470837492874282a980a9a9649864925472547492))).map Grid.toRows)
private def box36647_14_gram197_run16 : Option (Grid 11) := box36647_14_gram197_run16Rows.map Grid.ofRows
private theorem box36647_14_gram197_run16_eq : (box36647_14_gram197_run8.bind (run row36647Orientation.signs 8 0x72107165765472547154705470837492874282a980a9a9649864925472547492)) = box36647_14_gram197_run16 := by decide +kernel

private def box36647_14_gram197_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram197_run16.bind (run row36647Orientation.signs 8 0x72107165765472547154705470837492))).map Grid.toRows)
private def box36647_14_gram197_run24 : Option (Grid 11) := box36647_14_gram197_run24Rows.map Grid.ofRows
private theorem box36647_14_gram197_run24_eq : (box36647_14_gram197_run16.bind (run row36647Orientation.signs 8 0x72107165765472547154705470837492)) = box36647_14_gram197_run24 := by decide +kernel

private theorem box36647_14_gram197_run : box36647_14_gram195_right.bind (run row36647Orientation.signs 32 0x72107165765472547154705470837492874282a980a9a9649864925472547492a062605290a160514051a0215021a46592654265a165216586a4a96495646154) = box36647_14_gram197_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x72107165765472547154705470837492874282a980a9a9649864925472547492a062605290a160514051a0215021a46592654265a165216586a4a96495646154 box36647_14_gram197_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x72107165765472547154705470837492874282a980a9a9649864925472547492a062605290a160514051a0215021a465 box36647_14_gram197_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x72107165765472547154705470837492874282a980a9a9649864925472547492 box36647_14_gram197_run16_eq (box36647_14_gram197_run24_eq)))

def box36647_14_gram197 : Tree 11 := .close 32 0x72107165765472547154705470837492874282a980a9a9649864925472547492a062605290a160514051a0215021a46592654265a165216586a4a96495646154
private theorem box36647_14_gram197_checked : box36647_14_gram197.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram195_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram197_run (by decide +kernel)

def box36647_14_gram195 : Tree 11 := .split 9 0x9154a06260529041a4659564915442514051 4 6 (-188337404563329) box36647_14_gram196 box36647_14_gram197
private theorem box36647_14_gram195_checked : box36647_14_gram195.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram191_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram195_run box36647_14_gram195_left_eq box36647_14_gram195_right_eq box36647_14_gram196_checked box36647_14_gram197_checked

def box36647_14_gram191 : Tree 11 := .split 3 0x502186949564 4 5 (65054350993799) box36647_14_gram192 box36647_14_gram195
private theorem box36647_14_gram191_checked : box36647_14_gram191.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram190_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram191_run box36647_14_gram191_left_eq box36647_14_gram191_right_eq box36647_14_gram192_checked box36647_14_gram195_checked

private def box36647_14_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram190_right.bind (run row36647Orientation.signs 8 0x82a6916492549154605250217495a465426595646154))).map Grid.toRows)
private def box36647_14_gram198_run0 : Option (Grid 11) := box36647_14_gram198_run0Rows.map Grid.ofRows
private theorem box36647_14_gram198_run0_eq : (box36647_14_gram190_right.bind (run row36647Orientation.signs 8 0x82a6916492549154605250217495a465426595646154)) = box36647_14_gram198_run0 := by decide +kernel

private def box36647_14_gram198_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram198_run0.bind (run row36647Orientation.signs 3 0x82a691649254))).map Grid.toRows)
private def box36647_14_gram198_run8 : Option (Grid 11) := box36647_14_gram198_run8Rows.map Grid.ofRows
private theorem box36647_14_gram198_run8_eq : (box36647_14_gram198_run0.bind (run row36647Orientation.signs 3 0x82a691649254)) = box36647_14_gram198_run8 := by decide +kernel

private theorem box36647_14_gram198_run : box36647_14_gram190_right.bind (run row36647Orientation.signs 11 0x82a6916492549154605250217495a465426595646154) = box36647_14_gram198_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x82a6916492549154605250217495a465426595646154 box36647_14_gram198_run0_eq (box36647_14_gram198_run8_eq)

private def box36647_14_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram198_run8 0 0 4 5 (65054350993799) false).map Grid.toRows)
private def box36647_14_gram198_left : Option (Grid 11) := box36647_14_gram198_leftRows.map Grid.ofRows
private theorem box36647_14_gram198_left_eq : splitChild? row36647Orientation.signs box36647_14_gram198_run8 0 0 4 5 (65054350993799) false = box36647_14_gram198_left := by decide +kernel

private def box36647_14_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram198_run8 0 0 4 5 (65054350993799) true).map Grid.toRows)
private def box36647_14_gram198_right : Option (Grid 11) := box36647_14_gram198_rightRows.map Grid.ofRows
private theorem box36647_14_gram198_right_eq : splitChild? row36647Orientation.signs box36647_14_gram198_run8 0 0 4 5 (65054350993799) true = box36647_14_gram198_right := by decide +kernel

private def box36647_14_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram198_left.bind (run row36647Orientation.signs 8 0x72107254715470547083749280929842874290a14051904182a9a964986492649254725491547492a062a452605295425021a4654265a165216586a495649254725461547492a45242514051))).map Grid.toRows)
private def box36647_14_gram199_run0 : Option (Grid 11) := box36647_14_gram199_run0Rows.map Grid.ofRows
private theorem box36647_14_gram199_run0_eq : (box36647_14_gram198_left.bind (run row36647Orientation.signs 8 0x72107254715470547083749280929842874290a14051904182a9a964986492649254725491547492a062a452605295425021a4654265a165216586a495649254725461547492a45242514051)) = box36647_14_gram199_run0 := by decide +kernel

private def box36647_14_gram199_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram199_run0.bind (run row36647Orientation.signs 8 0x72107254715470547083749280929842874290a14051904182a9a964986492649254725491547492a062a452605295425021a4654265a165216586a4))).map Grid.toRows)
private def box36647_14_gram199_run8 : Option (Grid 11) := box36647_14_gram199_run8Rows.map Grid.ofRows
private theorem box36647_14_gram199_run8_eq : (box36647_14_gram199_run0.bind (run row36647Orientation.signs 8 0x72107254715470547083749280929842874290a14051904182a9a964986492649254725491547492a062a452605295425021a4654265a165216586a4)) = box36647_14_gram199_run8 := by decide +kernel

private def box36647_14_gram199_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram199_run8.bind (run row36647Orientation.signs 8 0x72107254715470547083749280929842874290a14051904182a9a964986492649254725491547492a062a452))).map Grid.toRows)
private def box36647_14_gram199_run16 : Option (Grid 11) := box36647_14_gram199_run16Rows.map Grid.ofRows
private theorem box36647_14_gram199_run16_eq : (box36647_14_gram199_run8.bind (run row36647Orientation.signs 8 0x72107254715470547083749280929842874290a14051904182a9a964986492649254725491547492a062a452)) = box36647_14_gram199_run16 := by decide +kernel

private def box36647_14_gram199_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram199_run16.bind (run row36647Orientation.signs 8 0x72107254715470547083749280929842874290a14051904182a9a964))).map Grid.toRows)
private def box36647_14_gram199_run24 : Option (Grid 11) := box36647_14_gram199_run24Rows.map Grid.ofRows
private theorem box36647_14_gram199_run24_eq : (box36647_14_gram199_run16.bind (run row36647Orientation.signs 8 0x72107254715470547083749280929842874290a14051904182a9a964)) = box36647_14_gram199_run24 := by decide +kernel

private def box36647_14_gram199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram199_run24.bind (run row36647Orientation.signs 6 0x721072547154705470837492))).map Grid.toRows)
private def box36647_14_gram199_run32 : Option (Grid 11) := box36647_14_gram199_run32Rows.map Grid.ofRows
private theorem box36647_14_gram199_run32_eq : (box36647_14_gram199_run24.bind (run row36647Orientation.signs 6 0x721072547154705470837492)) = box36647_14_gram199_run32 := by decide +kernel

private theorem box36647_14_gram199_run : box36647_14_gram198_left.bind (run row36647Orientation.signs 38 0x72107254715470547083749280929842874290a14051904182a9a964986492649254725491547492a062a452605295425021a4654265a165216586a495649254725461547492a45242514051) = box36647_14_gram199_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x72107254715470547083749280929842874290a14051904182a9a964986492649254725491547492a062a452605295425021a4654265a165216586a495649254725461547492a45242514051 box36647_14_gram199_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x72107254715470547083749280929842874290a14051904182a9a964986492649254725491547492a062a452605295425021a4654265a165216586a4 box36647_14_gram199_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x72107254715470547083749280929842874290a14051904182a9a964986492649254725491547492a062a452 box36647_14_gram199_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x72107254715470547083749280929842874290a14051904182a9a964 box36647_14_gram199_run24_eq (box36647_14_gram199_run32_eq))))

def box36647_14_gram199 : Tree 11 := .close 38 0x72107254715470547083749280929842874290a14051904182a9a964986492649254725491547492a062a452605295425021a4654265a165216586a495649254725461547492a45242514051
private theorem box36647_14_gram199_checked : box36647_14_gram199.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram198_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram199_run (by decide +kernel)

private def box36647_14_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram198_right.bind (run row36647Orientation.signs 8 0x70547083879274928092984290a140519041a021502182a9a165216598a4a96492649164925491546154a062a452645142519541))).map Grid.toRows)
private def box36647_14_gram200_run0 : Option (Grid 11) := box36647_14_gram200_run0Rows.map Grid.ofRows
private theorem box36647_14_gram200_run0_eq : (box36647_14_gram198_right.bind (run row36647Orientation.signs 8 0x70547083879274928092984290a140519041a021502182a9a165216598a4a96492649164925491546154a062a452645142519541)) = box36647_14_gram200_run0 := by decide +kernel

private def box36647_14_gram200_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram200_run0.bind (run row36647Orientation.signs 8 0x70547083879274928092984290a140519041a021502182a9a165216598a4a96492649164))).map Grid.toRows)
private def box36647_14_gram200_run8 : Option (Grid 11) := box36647_14_gram200_run8Rows.map Grid.ofRows
private theorem box36647_14_gram200_run8_eq : (box36647_14_gram200_run0.bind (run row36647Orientation.signs 8 0x70547083879274928092984290a140519041a021502182a9a165216598a4a96492649164)) = box36647_14_gram200_run8 := by decide +kernel

private def box36647_14_gram200_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram200_run8.bind (run row36647Orientation.signs 8 0x70547083879274928092984290a140519041a021))).map Grid.toRows)
private def box36647_14_gram200_run16 : Option (Grid 11) := box36647_14_gram200_run16Rows.map Grid.ofRows
private theorem box36647_14_gram200_run16_eq : (box36647_14_gram200_run8.bind (run row36647Orientation.signs 8 0x70547083879274928092984290a140519041a021)) = box36647_14_gram200_run16 := by decide +kernel

private def box36647_14_gram200_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram200_run16.bind (run row36647Orientation.signs 2 0x70547083))).map Grid.toRows)
private def box36647_14_gram200_run24 : Option (Grid 11) := box36647_14_gram200_run24Rows.map Grid.ofRows
private theorem box36647_14_gram200_run24_eq : (box36647_14_gram200_run16.bind (run row36647Orientation.signs 2 0x70547083)) = box36647_14_gram200_run24 := by decide +kernel

private theorem box36647_14_gram200_run : box36647_14_gram198_right.bind (run row36647Orientation.signs 26 0x70547083879274928092984290a140519041a021502182a9a165216598a4a96492649164925491546154a062a452645142519541) = box36647_14_gram200_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x70547083879274928092984290a140519041a021502182a9a165216598a4a96492649164925491546154a062a452645142519541 box36647_14_gram200_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x70547083879274928092984290a140519041a021502182a9a165216598a4a96492649164 box36647_14_gram200_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x70547083879274928092984290a140519041a021 box36647_14_gram200_run16_eq (box36647_14_gram200_run24_eq)))

def box36647_14_gram200 : Tree 11 := .close 26 0x70547083879274928092984290a140519041a021502182a9a165216598a4a96492649164925491546154a062a452645142519541
private theorem box36647_14_gram200_checked : box36647_14_gram200.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram198_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram200_run (by decide +kernel)

def box36647_14_gram198 : Tree 11 := .split 11 0x82a6916492549154605250217495a465426595646154 4 5 (65054350993799) box36647_14_gram199 box36647_14_gram200
private theorem box36647_14_gram198_checked : box36647_14_gram198.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram190_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram198_run box36647_14_gram198_left_eq box36647_14_gram198_right_eq box36647_14_gram199_checked box36647_14_gram200_checked

def box36647_14_gram190 : Tree 11 := .split 7 0xa4524251216521a6615461949154 4 6 (-176009099206376) box36647_14_gram191 box36647_14_gram198
private theorem box36647_14_gram190_checked : box36647_14_gram190.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram189_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram190_run box36647_14_gram190_left_eq box36647_14_gram190_right_eq box36647_14_gram191_checked box36647_14_gram198_checked

private def box36647_14_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram189_right.bind (run row36647Orientation.signs 8 0x65a2a2656194915465a2a265956465a2))).map Grid.toRows)
private def box36647_14_gram201_run0 : Option (Grid 11) := box36647_14_gram201_run0Rows.map Grid.ofRows
private theorem box36647_14_gram201_run0_eq : (box36647_14_gram189_right.bind (run row36647Orientation.signs 8 0x65a2a2656194915465a2a265956465a2)) = box36647_14_gram201_run0 := by decide +kernel

private theorem box36647_14_gram201_run : box36647_14_gram189_right.bind (run row36647Orientation.signs 8 0x65a2a2656194915465a2a265956465a2) = box36647_14_gram201_run0 :=
  box36647_14_gram201_run0_eq

private def box36647_14_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram201_run0 0 0 4 6 (-176009099206376) false).map Grid.toRows)
private def box36647_14_gram201_left : Option (Grid 11) := box36647_14_gram201_leftRows.map Grid.ofRows
private theorem box36647_14_gram201_left_eq : splitChild? row36647Orientation.signs box36647_14_gram201_run0 0 0 4 6 (-176009099206376) false = box36647_14_gram201_left := by decide +kernel

private def box36647_14_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram201_run0 0 0 4 6 (-176009099206376) true).map Grid.toRows)
private def box36647_14_gram201_right : Option (Grid 11) := box36647_14_gram201_rightRows.map Grid.ofRows
private theorem box36647_14_gram201_right_eq : splitChild? row36647Orientation.signs box36647_14_gram201_run0 0 0 4 6 (-176009099206376) true = box36647_14_gram201_right := by decide +kernel

private def box36647_14_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram201_left.bind (run row36647Orientation.signs 6 0x5021216521a6a49686946154))).map Grid.toRows)
private def box36647_14_gram202_run0 : Option (Grid 11) := box36647_14_gram202_run0Rows.map Grid.ofRows
private theorem box36647_14_gram202_run0_eq : (box36647_14_gram201_left.bind (run row36647Orientation.signs 6 0x5021216521a6a49686946154)) = box36647_14_gram202_run0 := by decide +kernel

private theorem box36647_14_gram202_run : box36647_14_gram201_left.bind (run row36647Orientation.signs 6 0x5021216521a6a49686946154) = box36647_14_gram202_run0 :=
  box36647_14_gram202_run0_eq

private def box36647_14_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram202_run0 0 0 4 5 (89710961707705) false).map Grid.toRows)
private def box36647_14_gram202_left : Option (Grid 11) := box36647_14_gram202_leftRows.map Grid.ofRows
private theorem box36647_14_gram202_left_eq : splitChild? row36647Orientation.signs box36647_14_gram202_run0 0 0 4 5 (89710961707705) false = box36647_14_gram202_left := by decide +kernel

private def box36647_14_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram202_run0 0 0 4 5 (89710961707705) true).map Grid.toRows)
private def box36647_14_gram202_right : Option (Grid 11) := box36647_14_gram202_rightRows.map Grid.ofRows
private theorem box36647_14_gram202_right_eq : splitChild? row36647Orientation.signs box36647_14_gram202_run0 0 0 4 5 (89710961707705) true = box36647_14_gram202_right := by decide +kernel

private def box36647_14_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram202_left.bind (run row36647Orientation.signs 8 0x9154605290417495a46542659564915442514051))).map Grid.toRows)
private def box36647_14_gram203_run0 : Option (Grid 11) := box36647_14_gram203_run0Rows.map Grid.ofRows
private theorem box36647_14_gram203_run0_eq : (box36647_14_gram202_left.bind (run row36647Orientation.signs 8 0x9154605290417495a46542659564915442514051)) = box36647_14_gram203_run0 := by decide +kernel

private def box36647_14_gram203_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram203_run0.bind (run row36647Orientation.signs 2 0x91546052))).map Grid.toRows)
private def box36647_14_gram203_run8 : Option (Grid 11) := box36647_14_gram203_run8Rows.map Grid.ofRows
private theorem box36647_14_gram203_run8_eq : (box36647_14_gram203_run0.bind (run row36647Orientation.signs 2 0x91546052)) = box36647_14_gram203_run8 := by decide +kernel

private theorem box36647_14_gram203_run : box36647_14_gram202_left.bind (run row36647Orientation.signs 10 0x9154605290417495a46542659564915442514051) = box36647_14_gram203_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x9154605290417495a46542659564915442514051 box36647_14_gram203_run0_eq (box36647_14_gram203_run8_eq)

private def box36647_14_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram203_run8 0 0 4 6 (-188337404563329) false).map Grid.toRows)
private def box36647_14_gram203_left : Option (Grid 11) := box36647_14_gram203_leftRows.map Grid.ofRows
private theorem box36647_14_gram203_left_eq : splitChild? row36647Orientation.signs box36647_14_gram203_run8 0 0 4 6 (-188337404563329) false = box36647_14_gram203_left := by decide +kernel

private def box36647_14_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram203_run8 0 0 4 6 (-188337404563329) true).map Grid.toRows)
private def box36647_14_gram203_right : Option (Grid 11) := box36647_14_gram203_rightRows.map Grid.ofRows
private theorem box36647_14_gram203_right_eq : splitChild? row36647Orientation.signs box36647_14_gram203_run8 0 0 4 6 (-188337404563329) true = box36647_14_gram203_right := by decide +kernel

private def box36647_14_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram203_left.bind (run row36647Orientation.signs 8 0x65949574745171207083874282a980a998647492a06290a160a186a4a96492549154a062605260a15021a465a1652165869495646154a062))).map Grid.toRows)
private def box36647_14_gram204_run0 : Option (Grid 11) := box36647_14_gram204_run0Rows.map Grid.ofRows
private theorem box36647_14_gram204_run0_eq : (box36647_14_gram203_left.bind (run row36647Orientation.signs 8 0x65949574745171207083874282a980a998647492a06290a160a186a4a96492549154a062605260a15021a465a1652165869495646154a062)) = box36647_14_gram204_run0 := by decide +kernel

private def box36647_14_gram204_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram204_run0.bind (run row36647Orientation.signs 8 0x65949574745171207083874282a980a998647492a06290a160a186a4a96492549154a062605260a1))).map Grid.toRows)
private def box36647_14_gram204_run8 : Option (Grid 11) := box36647_14_gram204_run8Rows.map Grid.ofRows
private theorem box36647_14_gram204_run8_eq : (box36647_14_gram204_run0.bind (run row36647Orientation.signs 8 0x65949574745171207083874282a980a998647492a06290a160a186a4a96492549154a062605260a1)) = box36647_14_gram204_run8 := by decide +kernel

private def box36647_14_gram204_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram204_run8.bind (run row36647Orientation.signs 8 0x65949574745171207083874282a980a998647492a06290a1))).map Grid.toRows)
private def box36647_14_gram204_run16 : Option (Grid 11) := box36647_14_gram204_run16Rows.map Grid.ofRows
private theorem box36647_14_gram204_run16_eq : (box36647_14_gram204_run8.bind (run row36647Orientation.signs 8 0x65949574745171207083874282a980a998647492a06290a1)) = box36647_14_gram204_run16 := by decide +kernel

private def box36647_14_gram204_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram204_run16.bind (run row36647Orientation.signs 4 0x6594957474517120))).map Grid.toRows)
private def box36647_14_gram204_run24 : Option (Grid 11) := box36647_14_gram204_run24Rows.map Grid.ofRows
private theorem box36647_14_gram204_run24_eq : (box36647_14_gram204_run16.bind (run row36647Orientation.signs 4 0x6594957474517120)) = box36647_14_gram204_run24 := by decide +kernel

private theorem box36647_14_gram204_run : box36647_14_gram203_left.bind (run row36647Orientation.signs 28 0x65949574745171207083874282a980a998647492a06290a160a186a4a96492549154a062605260a15021a465a1652165869495646154a062) = box36647_14_gram204_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x65949574745171207083874282a980a998647492a06290a160a186a4a96492549154a062605260a15021a465a1652165869495646154a062 box36647_14_gram204_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x65949574745171207083874282a980a998647492a06290a160a186a4a96492549154a062605260a1 box36647_14_gram204_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x65949574745171207083874282a980a998647492a06290a1 box36647_14_gram204_run16_eq (box36647_14_gram204_run24_eq)))

def box36647_14_gram204 : Tree 11 := .close 28 0x65949574745171207083874282a980a998647492a06290a160a186a4a96492549154a062605260a15021a465a1652165869495646154a062
private theorem box36647_14_gram204_checked : box36647_14_gram204.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram203_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram204_run (by decide +kernel)

private def box36647_14_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram203_right.bind (run row36647Orientation.signs 8 0x40a88073a062874270a160a1a751405182a980a9a765a9647654925471547492a06260529842504290a160a14051a021502182a9a46592654265a1652165a964986495646154a062))).map Grid.toRows)
private def box36647_14_gram205_run0 : Option (Grid 11) := box36647_14_gram205_run0Rows.map Grid.ofRows
private theorem box36647_14_gram205_run0_eq : (box36647_14_gram203_right.bind (run row36647Orientation.signs 8 0x40a88073a062874270a160a1a751405182a980a9a765a9647654925471547492a06260529842504290a160a14051a021502182a9a46592654265a1652165a964986495646154a062)) = box36647_14_gram205_run0 := by decide +kernel

private def box36647_14_gram205_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram205_run0.bind (run row36647Orientation.signs 8 0x40a88073a062874270a160a1a751405182a980a9a765a9647654925471547492a06260529842504290a160a14051a021502182a9a4659265))).map Grid.toRows)
private def box36647_14_gram205_run8 : Option (Grid 11) := box36647_14_gram205_run8Rows.map Grid.ofRows
private theorem box36647_14_gram205_run8_eq : (box36647_14_gram205_run0.bind (run row36647Orientation.signs 8 0x40a88073a062874270a160a1a751405182a980a9a765a9647654925471547492a06260529842504290a160a14051a021502182a9a4659265)) = box36647_14_gram205_run8 := by decide +kernel

private def box36647_14_gram205_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram205_run8.bind (run row36647Orientation.signs 8 0x40a88073a062874270a160a1a751405182a980a9a765a9647654925471547492a062605298425042))).map Grid.toRows)
private def box36647_14_gram205_run16 : Option (Grid 11) := box36647_14_gram205_run16Rows.map Grid.ofRows
private theorem box36647_14_gram205_run16_eq : (box36647_14_gram205_run8.bind (run row36647Orientation.signs 8 0x40a88073a062874270a160a1a751405182a980a9a765a9647654925471547492a062605298425042)) = box36647_14_gram205_run16 := by decide +kernel

private def box36647_14_gram205_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram205_run16.bind (run row36647Orientation.signs 8 0x40a88073a062874270a160a1a751405182a980a9a765a964))).map Grid.toRows)
private def box36647_14_gram205_run24 : Option (Grid 11) := box36647_14_gram205_run24Rows.map Grid.ofRows
private theorem box36647_14_gram205_run24_eq : (box36647_14_gram205_run16.bind (run row36647Orientation.signs 8 0x40a88073a062874270a160a1a751405182a980a9a765a964)) = box36647_14_gram205_run24 := by decide +kernel

private def box36647_14_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram205_run24.bind (run row36647Orientation.signs 4 0x40a88073a0628742))).map Grid.toRows)
private def box36647_14_gram205_run32 : Option (Grid 11) := box36647_14_gram205_run32Rows.map Grid.ofRows
private theorem box36647_14_gram205_run32_eq : (box36647_14_gram205_run24.bind (run row36647Orientation.signs 4 0x40a88073a0628742)) = box36647_14_gram205_run32 := by decide +kernel

private theorem box36647_14_gram205_run : box36647_14_gram203_right.bind (run row36647Orientation.signs 36 0x40a88073a062874270a160a1a751405182a980a9a765a9647654925471547492a06260529842504290a160a14051a021502182a9a46592654265a1652165a964986495646154a062) = box36647_14_gram205_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x40a88073a062874270a160a1a751405182a980a9a765a9647654925471547492a06260529842504290a160a14051a021502182a9a46592654265a1652165a964986495646154a062 box36647_14_gram205_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x40a88073a062874270a160a1a751405182a980a9a765a9647654925471547492a06260529842504290a160a14051a021502182a9a4659265 box36647_14_gram205_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x40a88073a062874270a160a1a751405182a980a9a765a9647654925471547492a062605298425042 box36647_14_gram205_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x40a88073a062874270a160a1a751405182a980a9a765a964 box36647_14_gram205_run24_eq (box36647_14_gram205_run32_eq))))

def box36647_14_gram205 : Tree 11 := .close 36 0x40a88073a062874270a160a1a751405182a980a9a765a9647654925471547492a06260529842504290a160a14051a021502182a9a46592654265a1652165a964986495646154a062
private theorem box36647_14_gram205_checked : box36647_14_gram205.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram203_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram205_run (by decide +kernel)

def box36647_14_gram203 : Tree 11 := .split 10 0x9154605290417495a46542659564915442514051 4 6 (-188337404563329) box36647_14_gram204 box36647_14_gram205
private theorem box36647_14_gram203_checked : box36647_14_gram203.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram202_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram203_run box36647_14_gram203_left_eq box36647_14_gram203_right_eq box36647_14_gram204_checked box36647_14_gram205_checked

private def box36647_14_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram202_right.bind (run row36647Orientation.signs 8 0xa06260a1a06260a1a06260a1a06260a1a06260a1a06260a1a062605260519041502174954265a165216595646154504242514051))).map Grid.toRows)
private def box36647_14_gram206_run0 : Option (Grid 11) := box36647_14_gram206_run0Rows.map Grid.ofRows
private theorem box36647_14_gram206_run0_eq : (box36647_14_gram202_right.bind (run row36647Orientation.signs 8 0xa06260a1a06260a1a06260a1a06260a1a06260a1a06260a1a062605260519041502174954265a165216595646154504242514051)) = box36647_14_gram206_run0 := by decide +kernel

private def box36647_14_gram206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram206_run0.bind (run row36647Orientation.signs 8 0xa06260a1a06260a1a06260a1a06260a1a06260a1a06260a1a06260526051904150217495))).map Grid.toRows)
private def box36647_14_gram206_run8 : Option (Grid 11) := box36647_14_gram206_run8Rows.map Grid.ofRows
private theorem box36647_14_gram206_run8_eq : (box36647_14_gram206_run0.bind (run row36647Orientation.signs 8 0xa06260a1a06260a1a06260a1a06260a1a06260a1a06260a1a06260526051904150217495)) = box36647_14_gram206_run8 := by decide +kernel

private def box36647_14_gram206_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram206_run8.bind (run row36647Orientation.signs 8 0xa06260a1a06260a1a06260a1a06260a1a06260a1))).map Grid.toRows)
private def box36647_14_gram206_run16 : Option (Grid 11) := box36647_14_gram206_run16Rows.map Grid.ofRows
private theorem box36647_14_gram206_run16_eq : (box36647_14_gram206_run8.bind (run row36647Orientation.signs 8 0xa06260a1a06260a1a06260a1a06260a1a06260a1)) = box36647_14_gram206_run16 := by decide +kernel

private def box36647_14_gram206_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram206_run16.bind (run row36647Orientation.signs 2 0xa06260a1))).map Grid.toRows)
private def box36647_14_gram206_run24 : Option (Grid 11) := box36647_14_gram206_run24Rows.map Grid.ofRows
private theorem box36647_14_gram206_run24_eq : (box36647_14_gram206_run16.bind (run row36647Orientation.signs 2 0xa06260a1)) = box36647_14_gram206_run24 := by decide +kernel

private theorem box36647_14_gram206_run : box36647_14_gram202_right.bind (run row36647Orientation.signs 26 0xa06260a1a06260a1a06260a1a06260a1a06260a1a06260a1a062605260519041502174954265a165216595646154504242514051) = box36647_14_gram206_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0xa06260a1a06260a1a06260a1a06260a1a06260a1a06260a1a062605260519041502174954265a165216595646154504242514051 box36647_14_gram206_run0_eq (run_from_eq row36647Orientation.signs 8 10 0xa06260a1a06260a1a06260a1a06260a1a06260a1a06260a1a06260526051904150217495 box36647_14_gram206_run8_eq (run_from_eq row36647Orientation.signs 8 2 0xa06260a1a06260a1a06260a1a06260a1a06260a1 box36647_14_gram206_run16_eq (box36647_14_gram206_run24_eq)))

private def box36647_14_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram206_run24 0 0 4 6 (-188337404563329) false).map Grid.toRows)
private def box36647_14_gram206_left : Option (Grid 11) := box36647_14_gram206_leftRows.map Grid.ofRows
private theorem box36647_14_gram206_left_eq : splitChild? row36647Orientation.signs box36647_14_gram206_run24 0 0 4 6 (-188337404563329) false = box36647_14_gram206_left := by decide +kernel

private def box36647_14_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram206_run24 0 0 4 6 (-188337404563329) true).map Grid.toRows)
private def box36647_14_gram206_right : Option (Grid 11) := box36647_14_gram206_rightRows.map Grid.ofRows
private theorem box36647_14_gram206_right_eq : splitChild? row36647Orientation.signs box36647_14_gram206_run24 0 0 4 6 (-188337404563329) true = box36647_14_gram206_right := by decide +kernel

private def box36647_14_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram206_left.bind (run row36647Orientation.signs 8 0x7496769476547451712070838742704282a980a998647492a06290a160a140a192a686a4a9649154a062605260a140515021a465a1652165869495646154))).map Grid.toRows)
private def box36647_14_gram207_run0 : Option (Grid 11) := box36647_14_gram207_run0Rows.map Grid.ofRows
private theorem box36647_14_gram207_run0_eq : (box36647_14_gram206_left.bind (run row36647Orientation.signs 8 0x7496769476547451712070838742704282a980a998647492a06290a160a140a192a686a4a9649154a062605260a140515021a465a1652165869495646154)) = box36647_14_gram207_run0 := by decide +kernel

private def box36647_14_gram207_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram207_run0.bind (run row36647Orientation.signs 8 0x7496769476547451712070838742704282a980a998647492a06290a160a140a192a686a4a9649154a062605260a1))).map Grid.toRows)
private def box36647_14_gram207_run8 : Option (Grid 11) := box36647_14_gram207_run8Rows.map Grid.ofRows
private theorem box36647_14_gram207_run8_eq : (box36647_14_gram207_run0.bind (run row36647Orientation.signs 8 0x7496769476547451712070838742704282a980a998647492a06290a160a140a192a686a4a9649154a062605260a1)) = box36647_14_gram207_run8 := by decide +kernel

private def box36647_14_gram207_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram207_run8.bind (run row36647Orientation.signs 8 0x7496769476547451712070838742704282a980a998647492a06290a160a1))).map Grid.toRows)
private def box36647_14_gram207_run16 : Option (Grid 11) := box36647_14_gram207_run16Rows.map Grid.ofRows
private theorem box36647_14_gram207_run16_eq : (box36647_14_gram207_run8.bind (run row36647Orientation.signs 8 0x7496769476547451712070838742704282a980a998647492a06290a160a1)) = box36647_14_gram207_run16 := by decide +kernel

private def box36647_14_gram207_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram207_run16.bind (run row36647Orientation.signs 7 0x7496769476547451712070838742))).map Grid.toRows)
private def box36647_14_gram207_run24 : Option (Grid 11) := box36647_14_gram207_run24Rows.map Grid.ofRows
private theorem box36647_14_gram207_run24_eq : (box36647_14_gram207_run16.bind (run row36647Orientation.signs 7 0x7496769476547451712070838742)) = box36647_14_gram207_run24 := by decide +kernel

private theorem box36647_14_gram207_run : box36647_14_gram206_left.bind (run row36647Orientation.signs 31 0x7496769476547451712070838742704282a980a998647492a06290a160a140a192a686a4a9649154a062605260a140515021a465a1652165869495646154) = box36647_14_gram207_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x7496769476547451712070838742704282a980a998647492a06290a160a140a192a686a4a9649154a062605260a140515021a465a1652165869495646154 box36647_14_gram207_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x7496769476547451712070838742704282a980a998647492a06290a160a140a192a686a4a9649154a062605260a1 box36647_14_gram207_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x7496769476547451712070838742704282a980a998647492a06290a160a1 box36647_14_gram207_run16_eq (box36647_14_gram207_run24_eq)))

def box36647_14_gram207 : Tree 11 := .close 31 0x7496769476547451712070838742704282a980a998647492a06290a160a140a192a686a4a9649154a062605260a140515021a465a1652165869495646154
private theorem box36647_14_gram207_checked : box36647_14_gram207.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram206_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram207_run (by decide +kernel)

private def box36647_14_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram206_right.bind (run row36647Orientation.signs 8 0x40a8a0988073a0628742704290a160a140a1405182a998a4a96491547492a06260a1a46592654265a16595646154))).map Grid.toRows)
private def box36647_14_gram208_run0 : Option (Grid 11) := box36647_14_gram208_run0Rows.map Grid.ofRows
private theorem box36647_14_gram208_run0_eq : (box36647_14_gram206_right.bind (run row36647Orientation.signs 8 0x40a8a0988073a0628742704290a160a140a1405182a998a4a96491547492a06260a1a46592654265a16595646154)) = box36647_14_gram208_run0 := by decide +kernel

private def box36647_14_gram208_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram208_run0.bind (run row36647Orientation.signs 8 0x40a8a0988073a0628742704290a160a140a1405182a998a4a96491547492))).map Grid.toRows)
private def box36647_14_gram208_run8 : Option (Grid 11) := box36647_14_gram208_run8Rows.map Grid.ofRows
private theorem box36647_14_gram208_run8_eq : (box36647_14_gram208_run0.bind (run row36647Orientation.signs 8 0x40a8a0988073a0628742704290a160a140a1405182a998a4a96491547492)) = box36647_14_gram208_run8 := by decide +kernel

private def box36647_14_gram208_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram208_run8.bind (run row36647Orientation.signs 7 0x40a8a0988073a0628742704290a1))).map Grid.toRows)
private def box36647_14_gram208_run16 : Option (Grid 11) := box36647_14_gram208_run16Rows.map Grid.ofRows
private theorem box36647_14_gram208_run16_eq : (box36647_14_gram208_run8.bind (run row36647Orientation.signs 7 0x40a8a0988073a0628742704290a1)) = box36647_14_gram208_run16 := by decide +kernel

private theorem box36647_14_gram208_run : box36647_14_gram206_right.bind (run row36647Orientation.signs 23 0x40a8a0988073a0628742704290a160a140a1405182a998a4a96491547492a06260a1a46592654265a16595646154) = box36647_14_gram208_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x40a8a0988073a0628742704290a160a140a1405182a998a4a96491547492a06260a1a46592654265a16595646154 box36647_14_gram208_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x40a8a0988073a0628742704290a160a140a1405182a998a4a96491547492 box36647_14_gram208_run8_eq (box36647_14_gram208_run16_eq))

def box36647_14_gram208 : Tree 11 := .close 23 0x40a8a0988073a0628742704290a160a140a1405182a998a4a96491547492a06260a1a46592654265a16595646154
private theorem box36647_14_gram208_checked : box36647_14_gram208.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram206_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram208_run (by decide +kernel)

def box36647_14_gram206 : Tree 11 := .split 26 0xa06260a1a06260a1a06260a1a06260a1a06260a1a06260a1a062605260519041502174954265a165216595646154504242514051 4 6 (-188337404563329) box36647_14_gram207 box36647_14_gram208
private theorem box36647_14_gram206_checked : box36647_14_gram206.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram202_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram206_run box36647_14_gram206_left_eq box36647_14_gram206_right_eq box36647_14_gram207_checked box36647_14_gram208_checked

def box36647_14_gram202 : Tree 11 := .split 6 0x5021216521a6a49686946154 4 5 (89710961707705) box36647_14_gram203 box36647_14_gram206
private theorem box36647_14_gram202_checked : box36647_14_gram202.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram201_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram202_run box36647_14_gram202_left_eq box36647_14_gram202_right_eq box36647_14_gram203_checked box36647_14_gram206_checked

private def box36647_14_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram201_right.bind (run row36647Orientation.signs 2 0x65416154))).map Grid.toRows)
private def box36647_14_gram209_run0 : Option (Grid 11) := box36647_14_gram209_run0Rows.map Grid.ofRows
private theorem box36647_14_gram209_run0_eq : (box36647_14_gram201_right.bind (run row36647Orientation.signs 2 0x65416154)) = box36647_14_gram209_run0 := by decide +kernel

private theorem box36647_14_gram209_run : box36647_14_gram201_right.bind (run row36647Orientation.signs 2 0x65416154) = box36647_14_gram209_run0 :=
  box36647_14_gram209_run0_eq

def box36647_14_gram209 : Tree 11 := .close 2 0x65416154
private theorem box36647_14_gram209_checked : box36647_14_gram209.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram201_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram209_run (by decide +kernel)

def box36647_14_gram201 : Tree 11 := .split 8 0x65a2a2656194915465a2a265956465a2 4 6 (-176009099206376) box36647_14_gram202 box36647_14_gram209
private theorem box36647_14_gram201_checked : box36647_14_gram201.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram189_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram201_run box36647_14_gram201_left_eq box36647_14_gram201_right_eq box36647_14_gram202_checked box36647_14_gram209_checked

def box36647_14_gram189 : Tree 11 := .split 15 0xa26565a2a26565a2a26565a2a26565a2a26565a2a26565a261a5a2659564 4 5 (77382656350752) box36647_14_gram190 box36647_14_gram201
theorem box36647_14_gram189_checked : box36647_14_gram189.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram188_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram189_run box36647_14_gram189_left_eq box36647_14_gram189_right_eq box36647_14_gram190_checked box36647_14_gram201_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
