module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.Bounds

/-! # Gram checks for row 27679 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27679_13_gram366_run : box27679_13_gram146_right.bind (run row27679Orientation.signs 0 0x0) = box27679_13_gram146_right :=
  run_from_zero row27679Orientation.signs 0 box27679_13_gram146_right

private def box27679_13_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram146_right 0 0 1 7 (-62359158420011) false).map Grid.toRows)
private def box27679_13_gram366_left : Option (Grid 12) := box27679_13_gram366_leftRows.map Grid.ofRows
private theorem box27679_13_gram366_left_eq : splitChild? row27679Orientation.signs box27679_13_gram146_right 0 0 1 7 (-62359158420011) false = box27679_13_gram366_left := by decide +kernel

private def box27679_13_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram146_right 0 0 1 7 (-62359158420011) true).map Grid.toRows)
private def box27679_13_gram366_right : Option (Grid 12) := box27679_13_gram366_rightRows.map Grid.ofRows
private theorem box27679_13_gram366_right_eq : splitChild? row27679Orientation.signs box27679_13_gram146_right 0 0 1 7 (-62359158420011) true = box27679_13_gram366_right := by decide +kernel

private theorem box27679_13_gram367_run : box27679_13_gram366_left.bind (run row27679Orientation.signs 0 0x0) = box27679_13_gram366_left :=
  run_from_zero row27679Orientation.signs 0 box27679_13_gram366_left

private def box27679_13_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram366_left 0 0 1 7 (-79697591578852) false).map Grid.toRows)
private def box27679_13_gram367_left : Option (Grid 12) := box27679_13_gram367_leftRows.map Grid.ofRows
private theorem box27679_13_gram367_left_eq : splitChild? row27679Orientation.signs box27679_13_gram366_left 0 0 1 7 (-79697591578852) false = box27679_13_gram367_left := by decide +kernel

private def box27679_13_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram366_left 0 0 1 7 (-79697591578852) true).map Grid.toRows)
private def box27679_13_gram367_right : Option (Grid 12) := box27679_13_gram367_rightRows.map Grid.ofRows
private theorem box27679_13_gram367_right_eq : splitChild? row27679Orientation.signs box27679_13_gram366_left 0 0 1 7 (-79697591578852) true = box27679_13_gram367_right := by decide +kernel

private theorem box27679_13_gram368_run : box27679_13_gram367_left.bind (run row27679Orientation.signs 0 0x0) = box27679_13_gram367_left :=
  run_from_zero row27679Orientation.signs 0 box27679_13_gram367_left

private def box27679_13_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram367_left 0 0 3 4 (174281904781613) false).map Grid.toRows)
private def box27679_13_gram368_left : Option (Grid 12) := box27679_13_gram368_leftRows.map Grid.ofRows
private theorem box27679_13_gram368_left_eq : splitChild? row27679Orientation.signs box27679_13_gram367_left 0 0 3 4 (174281904781613) false = box27679_13_gram368_left := by decide +kernel

private def box27679_13_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram367_left 0 0 3 4 (174281904781613) true).map Grid.toRows)
private def box27679_13_gram368_right : Option (Grid 12) := box27679_13_gram368_rightRows.map Grid.ofRows
private theorem box27679_13_gram368_right_eq : splitChild? row27679Orientation.signs box27679_13_gram367_left 0 0 3 4 (174281904781613) true = box27679_13_gram368_right := by decide +kernel

private def box27679_13_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram368_left.bind (run row27679Orientation.signs 7 0xb193819398439143904380434031))).map Grid.toRows)
private def box27679_13_gram369_run0 : Option (Grid 12) := box27679_13_gram369_run0Rows.map Grid.ofRows
private theorem box27679_13_gram369_run0_eq : (box27679_13_gram368_left.bind (run row27679Orientation.signs 7 0xb193819398439143904380434031)) = box27679_13_gram369_run0 := by decide +kernel

private theorem box27679_13_gram369_run : box27679_13_gram368_left.bind (run row27679Orientation.signs 7 0xb193819398439143904380434031) = box27679_13_gram369_run0 :=
  box27679_13_gram369_run0_eq

private def box27679_13_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram369_run0 0 0 1 7 (-88366808158273) false).map Grid.toRows)
private def box27679_13_gram369_left : Option (Grid 12) := box27679_13_gram369_leftRows.map Grid.ofRows
private theorem box27679_13_gram369_left_eq : splitChild? row27679Orientation.signs box27679_13_gram369_run0 0 0 1 7 (-88366808158273) false = box27679_13_gram369_left := by decide +kernel

private def box27679_13_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram369_run0 0 0 1 7 (-88366808158273) true).map Grid.toRows)
private def box27679_13_gram369_right : Option (Grid 12) := box27679_13_gram369_rightRows.map Grid.ofRows
private theorem box27679_13_gram369_right_eq : splitChild? row27679Orientation.signs box27679_13_gram369_run0 0 0 1 7 (-88366808158273) true = box27679_13_gram369_right := by decide +kernel

private def box27679_13_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram369_left.bind (run row27679Orientation.signs 24 0x75bab781b57175bab184b571b490b084b781b1847632b4903270b08475a3a9737031b490a397a387b084847397417341))).map Grid.toRows)
private def box27679_13_gram370_run0 : Option (Grid 12) := box27679_13_gram370_run0Rows.map Grid.ofRows
private theorem box27679_13_gram370_run0_eq : (box27679_13_gram369_left.bind (run row27679Orientation.signs 24 0x75bab781b57175bab184b571b490b084b781b1847632b4903270b08475a3a9737031b490a397a387b084847397417341)) = box27679_13_gram370_run0 := by decide +kernel

private theorem box27679_13_gram370_run : box27679_13_gram369_left.bind (run row27679Orientation.signs 24 0x75bab781b57175bab184b571b490b084b781b1847632b4903270b08475a3a9737031b490a397a387b084847397417341) = box27679_13_gram370_run0 :=
  box27679_13_gram370_run0_eq

private def box27679_13_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram370_run0 0 0 3 4 (169494700116141) false).map Grid.toRows)
private def box27679_13_gram370_left : Option (Grid 12) := box27679_13_gram370_leftRows.map Grid.ofRows
private theorem box27679_13_gram370_left_eq : splitChild? row27679Orientation.signs box27679_13_gram370_run0 0 0 3 4 (169494700116141) false = box27679_13_gram370_left := by decide +kernel

private def box27679_13_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram370_run0 0 0 3 4 (169494700116141) true).map Grid.toRows)
private def box27679_13_gram370_right : Option (Grid 12) := box27679_13_gram370_rightRows.map Grid.ofRows
private theorem box27679_13_gram370_right_eq : splitChild? row27679Orientation.signs box27679_13_gram370_run0 0 0 3 4 (169494700116141) true = box27679_13_gram370_right := by decide +kernel

private def box27679_13_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram370_left.bind (run row27679Orientation.signs 32 0x1093907297a1a9b092a0a0b9a175a9659265a174a67352737532a0919571a3715371a341a9b075baa4b8b5a75296b7a5a175b584a1745273a0737532a091a871957185715471a3715371a9b075baa4b8a3b8b5a785a75296a175b5845273a0737532a871957185715471a371537175baa3b8b5a785a75296a17552737532b781a871b57195715371b490b19075ba5296a895a175b08452737532b571957185715371a9b0b49075baa1b8a0875296b08452737532b781b5719571b490b19075ba75965296b0845273b781b5719571b490b19075bab084b781b571b490b190927075baa897a097b084b781b571974198319731b490b19075bab184b084819384739843914390438043b5714031))).map Grid.toRows)
private def box27679_13_gram371_run0 : Option (Grid 12) := box27679_13_gram371_run0Rows.map Grid.ofRows
private theorem box27679_13_gram371_run0_eq : (box27679_13_gram370_left.bind (run row27679Orientation.signs 32 0x1093907297a1a9b092a0a0b9a175a9659265a174a67352737532a0919571a3715371a341a9b075baa4b8b5a75296b7a5a175b584a1745273a0737532a091a871957185715471a3715371a9b075baa4b8a3b8b5a785a75296a175b5845273a0737532a871957185715471a371537175baa3b8b5a785a75296a17552737532b781a871b57195715371b490b19075ba5296a895a175b08452737532b571957185715371a9b0b49075baa1b8a0875296b08452737532b781b5719571b490b19075ba75965296b0845273b781b5719571b490b19075bab084b781b571b490b190927075baa897a097b084b781b571974198319731b490b19075bab184b084819384739843914390438043b5714031)) = box27679_13_gram371_run0 := by decide +kernel

private def box27679_13_gram371_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram371_run0.bind (run row27679Orientation.signs 32 0x1093907297a1a9b092a0a0b9a175a9659265a174a67352737532a0919571a3715371a341a9b075baa4b8b5a75296b7a5a175b584a1745273a0737532a091a871957185715471a3715371a9b075baa4b8a3b8b5a785a75296a175b5845273a0737532a871957185715471a371537175baa3b8b5a785a75296a17552737532b781a871b57195715371b490b19075ba5296a895a175b08452737532b571957185715371a9b0b49075baa1b8a0875296b08452737532b781b5719571b490b19075ba75965296b0845273b781b571))).map Grid.toRows)
private def box27679_13_gram371_run32 : Option (Grid 12) := box27679_13_gram371_run32Rows.map Grid.ofRows
private theorem box27679_13_gram371_run32_eq : (box27679_13_gram371_run0.bind (run row27679Orientation.signs 32 0x1093907297a1a9b092a0a0b9a175a9659265a174a67352737532a0919571a3715371a341a9b075baa4b8b5a75296b7a5a175b584a1745273a0737532a091a871957185715471a3715371a9b075baa4b8a3b8b5a785a75296a175b5845273a0737532a871957185715471a371537175baa3b8b5a785a75296a17552737532b781a871b57195715371b490b19075ba5296a895a175b08452737532b571957185715371a9b0b49075baa1b8a0875296b08452737532b781b5719571b490b19075ba75965296b0845273b781b571)) = box27679_13_gram371_run32 := by decide +kernel

private def box27679_13_gram371_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram371_run32.bind (run row27679Orientation.signs 32 0x1093907297a1a9b092a0a0b9a175a9659265a174a67352737532a0919571a3715371a341a9b075baa4b8b5a75296b7a5a175b584a1745273a0737532a091a871957185715471a3715371a9b075baa4b8a3b8b5a785a75296a175b5845273a0737532a871957185715471a371537175baa3b8b5a785a75296a17552737532b781a871b57195715371b490b190))).map Grid.toRows)
private def box27679_13_gram371_run64 : Option (Grid 12) := box27679_13_gram371_run64Rows.map Grid.ofRows
private theorem box27679_13_gram371_run64_eq : (box27679_13_gram371_run32.bind (run row27679Orientation.signs 32 0x1093907297a1a9b092a0a0b9a175a9659265a174a67352737532a0919571a3715371a341a9b075baa4b8b5a75296b7a5a175b584a1745273a0737532a091a871957185715471a3715371a9b075baa4b8a3b8b5a785a75296a175b5845273a0737532a871957185715471a371537175baa3b8b5a785a75296a17552737532b781a871b57195715371b490b190)) = box27679_13_gram371_run64 := by decide +kernel

private def box27679_13_gram371_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram371_run64.bind (run row27679Orientation.signs 32 0x1093907297a1a9b092a0a0b9a175a9659265a174a67352737532a0919571a3715371a341a9b075baa4b8b5a75296b7a5a175b584a1745273a0737532a091a871957185715471a3715371a9b0))).map Grid.toRows)
private def box27679_13_gram371_run96 : Option (Grid 12) := box27679_13_gram371_run96Rows.map Grid.ofRows
private theorem box27679_13_gram371_run96_eq : (box27679_13_gram371_run64.bind (run row27679Orientation.signs 32 0x1093907297a1a9b092a0a0b9a175a9659265a174a67352737532a0919571a3715371a341a9b075baa4b8b5a75296b7a5a175b584a1745273a0737532a091a871957185715471a3715371a9b0)) = box27679_13_gram371_run96 := by decide +kernel

private def box27679_13_gram371_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram371_run96.bind (run row27679Orientation.signs 6 0x1093907297a1a9b092a0a0b9))).map Grid.toRows)
private def box27679_13_gram371_run128 : Option (Grid 12) := box27679_13_gram371_run128Rows.map Grid.ofRows
private theorem box27679_13_gram371_run128_eq : (box27679_13_gram371_run96.bind (run row27679Orientation.signs 6 0x1093907297a1a9b092a0a0b9)) = box27679_13_gram371_run128 := by decide +kernel

private theorem box27679_13_gram371_run : box27679_13_gram370_left.bind (run row27679Orientation.signs 134 0x1093907297a1a9b092a0a0b9a175a9659265a174a67352737532a0919571a3715371a341a9b075baa4b8b5a75296b7a5a175b584a1745273a0737532a091a871957185715471a3715371a9b075baa4b8a3b8b5a785a75296a175b5845273a0737532a871957185715471a371537175baa3b8b5a785a75296a17552737532b781a871b57195715371b490b19075ba5296a895a175b08452737532b571957185715371a9b0b49075baa1b8a0875296b08452737532b781b5719571b490b19075ba75965296b0845273b781b5719571b490b19075bab084b781b571b490b190927075baa897a097b084b781b571974198319731b490b19075bab184b084819384739843914390438043b5714031) = box27679_13_gram371_run128 :=
  run_from_eq row27679Orientation.signs 32 102 0x1093907297a1a9b092a0a0b9a175a9659265a174a67352737532a0919571a3715371a341a9b075baa4b8b5a75296b7a5a175b584a1745273a0737532a091a871957185715471a3715371a9b075baa4b8a3b8b5a785a75296a175b5845273a0737532a871957185715471a371537175baa3b8b5a785a75296a17552737532b781a871b57195715371b490b19075ba5296a895a175b08452737532b571957185715371a9b0b49075baa1b8a0875296b08452737532b781b5719571b490b19075ba75965296b0845273b781b5719571b490b19075bab084b781b571b490b190927075baa897a097b084b781b571974198319731b490b19075bab184b084819384739843914390438043b5714031 box27679_13_gram371_run0_eq (run_from_eq row27679Orientation.signs 32 70 0x1093907297a1a9b092a0a0b9a175a9659265a174a67352737532a0919571a3715371a341a9b075baa4b8b5a75296b7a5a175b584a1745273a0737532a091a871957185715471a3715371a9b075baa4b8a3b8b5a785a75296a175b5845273a0737532a871957185715471a371537175baa3b8b5a785a75296a17552737532b781a871b57195715371b490b19075ba5296a895a175b08452737532b571957185715371a9b0b49075baa1b8a0875296b08452737532b781b5719571b490b19075ba75965296b0845273b781b571 box27679_13_gram371_run32_eq (run_from_eq row27679Orientation.signs 32 38 0x1093907297a1a9b092a0a0b9a175a9659265a174a67352737532a0919571a3715371a341a9b075baa4b8b5a75296b7a5a175b584a1745273a0737532a091a871957185715471a3715371a9b075baa4b8a3b8b5a785a75296a175b5845273a0737532a871957185715471a371537175baa3b8b5a785a75296a17552737532b781a871b57195715371b490b190 box27679_13_gram371_run64_eq (run_from_eq row27679Orientation.signs 32 6 0x1093907297a1a9b092a0a0b9a175a9659265a174a67352737532a0919571a3715371a341a9b075baa4b8b5a75296b7a5a175b584a1745273a0737532a091a871957185715471a3715371a9b0 box27679_13_gram371_run96_eq (box27679_13_gram371_run128_eq))))

def box27679_13_gram371 : Tree 12 := .close 134 0x1093907297a1a9b092a0a0b9a175a9659265a174a67352737532a0919571a3715371a341a9b075baa4b8b5a75296b7a5a175b584a1745273a0737532a091a871957185715471a3715371a9b075baa4b8a3b8b5a785a75296a175b5845273a0737532a871957185715471a371537175baa3b8b5a785a75296a17552737532b781a871b57195715371b490b19075ba5296a895a175b08452737532b571957185715371a9b0b49075baa1b8a0875296b08452737532b781b5719571b490b19075ba75965296b0845273b781b5719571b490b19075bab084b781b571b490b190927075baa897a097b084b781b571974198319731b490b19075bab184b084819384739843914390438043b5714031
private theorem box27679_13_gram371_checked : box27679_13_gram371.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram370_left = true :=
  Tree.checkToFrom_close_eq box27679_13_gram371_run (by decide +kernel)

private def box27679_13_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram370_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_13_gram372_run0 : Option (Grid 12) := box27679_13_gram372_run0Rows.map Grid.ofRows
private theorem box27679_13_gram372_run0_eq : (box27679_13_gram370_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_13_gram372_run0 := by decide +kernel

private theorem box27679_13_gram372_run : box27679_13_gram370_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_13_gram372_run0 :=
  box27679_13_gram372_run0_eq

def box27679_13_gram372 : Tree 12 := .close 1 0x7043
private theorem box27679_13_gram372_checked : box27679_13_gram372.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram370_right = true :=
  Tree.checkToFrom_close_eq box27679_13_gram372_run (by decide +kernel)

def box27679_13_gram370 : Tree 12 := .split 24 0x75bab781b57175bab184b571b490b084b781b1847632b4903270b08475a3a9737031b490a397a387b084847397417341 3 4 (169494700116141) box27679_13_gram371 box27679_13_gram372
private theorem box27679_13_gram370_checked : box27679_13_gram370.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram369_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram370_run box27679_13_gram370_left_eq box27679_13_gram370_right_eq box27679_13_gram371_checked box27679_13_gram372_checked

private def box27679_13_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram369_right.bind (run row27679Orientation.signs 32 0x75bab781b57175bab184b571b49075bab184b084b781b571b49075bab184b084b781b571b490b184b08482737632b781b4903270b08475a37031b490a397a387b184b084847397417341))).map Grid.toRows)
private def box27679_13_gram373_run0 : Option (Grid 12) := box27679_13_gram373_run0Rows.map Grid.ofRows
private theorem box27679_13_gram373_run0_eq : (box27679_13_gram369_right.bind (run row27679Orientation.signs 32 0x75bab781b57175bab184b571b49075bab184b084b781b571b49075bab184b084b781b571b490b184b08482737632b781b4903270b08475a37031b490a397a387b184b084847397417341)) = box27679_13_gram373_run0 := by decide +kernel

private def box27679_13_gram373_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram373_run0.bind (run row27679Orientation.signs 5 0x75bab781b57175bab184))).map Grid.toRows)
private def box27679_13_gram373_run32 : Option (Grid 12) := box27679_13_gram373_run32Rows.map Grid.ofRows
private theorem box27679_13_gram373_run32_eq : (box27679_13_gram373_run0.bind (run row27679Orientation.signs 5 0x75bab781b57175bab184)) = box27679_13_gram373_run32 := by decide +kernel

private theorem box27679_13_gram373_run : box27679_13_gram369_right.bind (run row27679Orientation.signs 37 0x75bab781b57175bab184b571b49075bab184b084b781b571b49075bab184b084b781b571b490b184b08482737632b781b4903270b08475a37031b490a397a387b184b084847397417341) = box27679_13_gram373_run32 :=
  run_from_eq row27679Orientation.signs 32 5 0x75bab781b57175bab184b571b49075bab184b084b781b571b49075bab184b084b781b571b490b184b08482737632b781b4903270b08475a37031b490a397a387b184b084847397417341 box27679_13_gram373_run0_eq (box27679_13_gram373_run32_eq)

private def box27679_13_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram373_run32 0 0 3 4 (169494700116141) false).map Grid.toRows)
private def box27679_13_gram373_left : Option (Grid 12) := box27679_13_gram373_leftRows.map Grid.ofRows
private theorem box27679_13_gram373_left_eq : splitChild? row27679Orientation.signs box27679_13_gram373_run32 0 0 3 4 (169494700116141) false = box27679_13_gram373_left := by decide +kernel

private def box27679_13_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram373_run32 0 0 3 4 (169494700116141) true).map Grid.toRows)
private def box27679_13_gram373_right : Option (Grid 12) := box27679_13_gram373_rightRows.map Grid.ofRows
private theorem box27679_13_gram373_right_eq : splitChild? row27679Orientation.signs box27679_13_gram373_run32 0 0 3 4 (169494700116141) true = box27679_13_gram373_right := by decide +kernel

private def box27679_13_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram373_left.bind (run row27679Orientation.signs 32 0x735275a1537132a0a190327075baa0b9b5a995a6a2965296a695a375a175a965a673527376327532a091b5719571a37153717051a9b092a0327075baa3b8b5a7a08752969576a175527376537532b7a1a091b781a871b5719571537170515041a9b0b19075bab5a75296a175b084a17452737532a091b571957154715371a9b075baa4b8b5a75296a1755273a0737532b781a871b5719571a3715371b490b19075baa3b85296a175b08452737532a871b57195715371b49075ba5296a165a67352737532b781b5719571a3715371b19075ba5296b08452737532b781b57195715371b490b19075baa3b8a28775965296a165b084a6735273b781a871b5719571a3715371b490b19075baa187a0877596a165b084a673b781b5719571b490b190927075baa8b76197b084b781b57197419731b490b190827075bab184b084819384739843914390438043b5714031))).map Grid.toRows)
private def box27679_13_gram374_run0 : Option (Grid 12) := box27679_13_gram374_run0Rows.map Grid.ofRows
private theorem box27679_13_gram374_run0_eq : (box27679_13_gram373_left.bind (run row27679Orientation.signs 32 0x735275a1537132a0a190327075baa0b9b5a995a6a2965296a695a375a175a965a673527376327532a091b5719571a37153717051a9b092a0327075baa3b8b5a7a08752969576a175527376537532b7a1a091b781a871b5719571537170515041a9b0b19075bab5a75296a175b084a17452737532a091b571957154715371a9b075baa4b8b5a75296a1755273a0737532b781a871b5719571a3715371b490b19075baa3b85296a175b08452737532a871b57195715371b49075ba5296a165a67352737532b781b5719571a3715371b19075ba5296b08452737532b781b57195715371b490b19075baa3b8a28775965296a165b084a6735273b781a871b5719571a3715371b490b19075baa187a0877596a165b084a673b781b5719571b490b190927075baa8b76197b084b781b57197419731b490b190827075bab184b084819384739843914390438043b5714031)) = box27679_13_gram374_run0 := by decide +kernel

private def box27679_13_gram374_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram374_run0.bind (run row27679Orientation.signs 32 0x735275a1537132a0a190327075baa0b9b5a995a6a2965296a695a375a175a965a673527376327532a091b5719571a37153717051a9b092a0327075baa3b8b5a7a08752969576a175527376537532b7a1a091b781a871b5719571537170515041a9b0b19075bab5a75296a175b084a17452737532a091b571957154715371a9b075baa4b8b5a75296a1755273a0737532b781a871b5719571a3715371b490b19075baa3b85296a175b08452737532a871b57195715371b49075ba5296a165a67352737532b781b5719571a3715371b19075ba5296b08452737532b781b57195715371b490b19075baa3b8a28775965296a165b084a6735273b781a871b5719571a3715371b490b19075baa187a087))).map Grid.toRows)
private def box27679_13_gram374_run32 : Option (Grid 12) := box27679_13_gram374_run32Rows.map Grid.ofRows
private theorem box27679_13_gram374_run32_eq : (box27679_13_gram374_run0.bind (run row27679Orientation.signs 32 0x735275a1537132a0a190327075baa0b9b5a995a6a2965296a695a375a175a965a673527376327532a091b5719571a37153717051a9b092a0327075baa3b8b5a7a08752969576a175527376537532b7a1a091b781a871b5719571537170515041a9b0b19075bab5a75296a175b084a17452737532a091b571957154715371a9b075baa4b8b5a75296a1755273a0737532b781a871b5719571a3715371b490b19075baa3b85296a175b08452737532a871b57195715371b49075ba5296a165a67352737532b781b5719571a3715371b19075ba5296b08452737532b781b57195715371b490b19075baa3b8a28775965296a165b084a6735273b781a871b5719571a3715371b490b19075baa187a087)) = box27679_13_gram374_run32 := by decide +kernel

private def box27679_13_gram374_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram374_run32.bind (run row27679Orientation.signs 32 0x735275a1537132a0a190327075baa0b9b5a995a6a2965296a695a375a175a965a673527376327532a091b5719571a37153717051a9b092a0327075baa3b8b5a7a08752969576a175527376537532b7a1a091b781a871b5719571537170515041a9b0b19075bab5a75296a175b084a17452737532a091b571957154715371a9b075baa4b8b5a75296a1755273a0737532b781a871b5719571a3715371b490b19075baa3b85296a175b08452737532a871b57195715371b49075ba5296a165a67352737532b781b5719571a3715371))).map Grid.toRows)
private def box27679_13_gram374_run64 : Option (Grid 12) := box27679_13_gram374_run64Rows.map Grid.ofRows
private theorem box27679_13_gram374_run64_eq : (box27679_13_gram374_run32.bind (run row27679Orientation.signs 32 0x735275a1537132a0a190327075baa0b9b5a995a6a2965296a695a375a175a965a673527376327532a091b5719571a37153717051a9b092a0327075baa3b8b5a7a08752969576a175527376537532b7a1a091b781a871b5719571537170515041a9b0b19075bab5a75296a175b084a17452737532a091b571957154715371a9b075baa4b8b5a75296a1755273a0737532b781a871b5719571a3715371b490b19075baa3b85296a175b08452737532a871b57195715371b49075ba5296a165a67352737532b781b5719571a3715371)) = box27679_13_gram374_run64 := by decide +kernel

private def box27679_13_gram374_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram374_run64.bind (run row27679Orientation.signs 32 0x735275a1537132a0a190327075baa0b9b5a995a6a2965296a695a375a175a965a673527376327532a091b5719571a37153717051a9b092a0327075baa3b8b5a7a08752969576a175527376537532b7a1a091b781a871b5719571537170515041a9b0b19075bab5a75296a175b084a17452737532a091b571957154715371a9b075baa4b8b5a75296a1755273a073))).map Grid.toRows)
private def box27679_13_gram374_run96 : Option (Grid 12) := box27679_13_gram374_run96Rows.map Grid.ofRows
private theorem box27679_13_gram374_run96_eq : (box27679_13_gram374_run64.bind (run row27679Orientation.signs 32 0x735275a1537132a0a190327075baa0b9b5a995a6a2965296a695a375a175a965a673527376327532a091b5719571a37153717051a9b092a0327075baa3b8b5a7a08752969576a175527376537532b7a1a091b781a871b5719571537170515041a9b0b19075bab5a75296a175b084a17452737532a091b571957154715371a9b075baa4b8b5a75296a1755273a073)) = box27679_13_gram374_run96 := by decide +kernel

private def box27679_13_gram374_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram374_run96.bind (run row27679Orientation.signs 32 0x735275a1537132a0a190327075baa0b9b5a995a6a2965296a695a375a175a965a673527376327532a091b5719571a37153717051a9b092a0327075baa3b8b5a7a08752969576a175527376537532))).map Grid.toRows)
private def box27679_13_gram374_run128 : Option (Grid 12) := box27679_13_gram374_run128Rows.map Grid.ofRows
private theorem box27679_13_gram374_run128_eq : (box27679_13_gram374_run96.bind (run row27679Orientation.signs 32 0x735275a1537132a0a190327075baa0b9b5a995a6a2965296a695a375a175a965a673527376327532a091b5719571a37153717051a9b092a0327075baa3b8b5a7a08752969576a175527376537532)) = box27679_13_gram374_run128 := by decide +kernel

private def box27679_13_gram374_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram374_run128.bind (run row27679Orientation.signs 7 0x735275a1537132a0a190327075ba))).map Grid.toRows)
private def box27679_13_gram374_run160 : Option (Grid 12) := box27679_13_gram374_run160Rows.map Grid.ofRows
private theorem box27679_13_gram374_run160_eq : (box27679_13_gram374_run128.bind (run row27679Orientation.signs 7 0x735275a1537132a0a190327075ba)) = box27679_13_gram374_run160 := by decide +kernel

private theorem box27679_13_gram374_run : box27679_13_gram373_left.bind (run row27679Orientation.signs 167 0x735275a1537132a0a190327075baa0b9b5a995a6a2965296a695a375a175a965a673527376327532a091b5719571a37153717051a9b092a0327075baa3b8b5a7a08752969576a175527376537532b7a1a091b781a871b5719571537170515041a9b0b19075bab5a75296a175b084a17452737532a091b571957154715371a9b075baa4b8b5a75296a1755273a0737532b781a871b5719571a3715371b490b19075baa3b85296a175b08452737532a871b57195715371b49075ba5296a165a67352737532b781b5719571a3715371b19075ba5296b08452737532b781b57195715371b490b19075baa3b8a28775965296a165b084a6735273b781a871b5719571a3715371b490b19075baa187a0877596a165b084a673b781b5719571b490b190927075baa8b76197b084b781b57197419731b490b190827075bab184b084819384739843914390438043b5714031) = box27679_13_gram374_run160 :=
  run_from_eq row27679Orientation.signs 32 135 0x735275a1537132a0a190327075baa0b9b5a995a6a2965296a695a375a175a965a673527376327532a091b5719571a37153717051a9b092a0327075baa3b8b5a7a08752969576a175527376537532b7a1a091b781a871b5719571537170515041a9b0b19075bab5a75296a175b084a17452737532a091b571957154715371a9b075baa4b8b5a75296a1755273a0737532b781a871b5719571a3715371b490b19075baa3b85296a175b08452737532a871b57195715371b49075ba5296a165a67352737532b781b5719571a3715371b19075ba5296b08452737532b781b57195715371b490b19075baa3b8a28775965296a165b084a6735273b781a871b5719571a3715371b490b19075baa187a0877596a165b084a673b781b5719571b490b190927075baa8b76197b084b781b57197419731b490b190827075bab184b084819384739843914390438043b5714031 box27679_13_gram374_run0_eq (run_from_eq row27679Orientation.signs 32 103 0x735275a1537132a0a190327075baa0b9b5a995a6a2965296a695a375a175a965a673527376327532a091b5719571a37153717051a9b092a0327075baa3b8b5a7a08752969576a175527376537532b7a1a091b781a871b5719571537170515041a9b0b19075bab5a75296a175b084a17452737532a091b571957154715371a9b075baa4b8b5a75296a1755273a0737532b781a871b5719571a3715371b490b19075baa3b85296a175b08452737532a871b57195715371b49075ba5296a165a67352737532b781b5719571a3715371b19075ba5296b08452737532b781b57195715371b490b19075baa3b8a28775965296a165b084a6735273b781a871b5719571a3715371b490b19075baa187a087 box27679_13_gram374_run32_eq (run_from_eq row27679Orientation.signs 32 71 0x735275a1537132a0a190327075baa0b9b5a995a6a2965296a695a375a175a965a673527376327532a091b5719571a37153717051a9b092a0327075baa3b8b5a7a08752969576a175527376537532b7a1a091b781a871b5719571537170515041a9b0b19075bab5a75296a175b084a17452737532a091b571957154715371a9b075baa4b8b5a75296a1755273a0737532b781a871b5719571a3715371b490b19075baa3b85296a175b08452737532a871b57195715371b49075ba5296a165a67352737532b781b5719571a3715371 box27679_13_gram374_run64_eq (run_from_eq row27679Orientation.signs 32 39 0x735275a1537132a0a190327075baa0b9b5a995a6a2965296a695a375a175a965a673527376327532a091b5719571a37153717051a9b092a0327075baa3b8b5a7a08752969576a175527376537532b7a1a091b781a871b5719571537170515041a9b0b19075bab5a75296a175b084a17452737532a091b571957154715371a9b075baa4b8b5a75296a1755273a073 box27679_13_gram374_run96_eq (run_from_eq row27679Orientation.signs 32 7 0x735275a1537132a0a190327075baa0b9b5a995a6a2965296a695a375a175a965a673527376327532a091b5719571a37153717051a9b092a0327075baa3b8b5a7a08752969576a175527376537532 box27679_13_gram374_run128_eq (box27679_13_gram374_run160_eq)))))

def box27679_13_gram374 : Tree 12 := .close 167 0x735275a1537132a0a190327075baa0b9b5a995a6a2965296a695a375a175a965a673527376327532a091b5719571a37153717051a9b092a0327075baa3b8b5a7a08752969576a175527376537532b7a1a091b781a871b5719571537170515041a9b0b19075bab5a75296a175b084a17452737532a091b571957154715371a9b075baa4b8b5a75296a1755273a0737532b781a871b5719571a3715371b490b19075baa3b85296a175b08452737532a871b57195715371b49075ba5296a165a67352737532b781b5719571a3715371b19075ba5296b08452737532b781b57195715371b490b19075baa3b8a28775965296a165b084a6735273b781a871b5719571a3715371b490b19075baa187a0877596a165b084a673b781b5719571b490b190927075baa8b76197b084b781b57197419731b490b190827075bab184b084819384739843914390438043b5714031
private theorem box27679_13_gram374_checked : box27679_13_gram374.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram373_left = true :=
  Tree.checkToFrom_close_eq box27679_13_gram374_run (by decide +kernel)

private def box27679_13_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram373_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_13_gram375_run0 : Option (Grid 12) := box27679_13_gram375_run0Rows.map Grid.ofRows
private theorem box27679_13_gram375_run0_eq : (box27679_13_gram373_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_13_gram375_run0 := by decide +kernel

private theorem box27679_13_gram375_run : box27679_13_gram373_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_13_gram375_run0 :=
  box27679_13_gram375_run0_eq

def box27679_13_gram375 : Tree 12 := .close 1 0x7043
private theorem box27679_13_gram375_checked : box27679_13_gram375.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram373_right = true :=
  Tree.checkToFrom_close_eq box27679_13_gram375_run (by decide +kernel)

def box27679_13_gram373 : Tree 12 := .split 37 0x75bab781b57175bab184b571b49075bab184b084b781b571b49075bab184b084b781b571b490b184b08482737632b781b4903270b08475a37031b490a397a387b184b084847397417341 3 4 (169494700116141) box27679_13_gram374 box27679_13_gram375
private theorem box27679_13_gram373_checked : box27679_13_gram373.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram369_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram373_run box27679_13_gram373_left_eq box27679_13_gram373_right_eq box27679_13_gram374_checked box27679_13_gram375_checked

def box27679_13_gram369 : Tree 12 := .split 7 0xb193819398439143904380434031 1 7 (-88366808158273) box27679_13_gram370 box27679_13_gram373
private theorem box27679_13_gram369_checked : box27679_13_gram369.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram368_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram369_run box27679_13_gram369_left_eq box27679_13_gram369_right_eq box27679_13_gram370_checked box27679_13_gram373_checked

private def box27679_13_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram368_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_13_gram376_run0 : Option (Grid 12) := box27679_13_gram376_run0Rows.map Grid.ofRows
private theorem box27679_13_gram376_run0_eq : (box27679_13_gram368_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_13_gram376_run0 := by decide +kernel

private theorem box27679_13_gram376_run : box27679_13_gram368_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_13_gram376_run0 :=
  box27679_13_gram376_run0_eq

def box27679_13_gram376 : Tree 12 := .close 1 0x7043
private theorem box27679_13_gram376_checked : box27679_13_gram376.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram368_right = true :=
  Tree.checkToFrom_close_eq box27679_13_gram376_run (by decide +kernel)

def box27679_13_gram368 : Tree 12 := .split 0 0x0 3 4 (174281904781613) box27679_13_gram369 box27679_13_gram376
private theorem box27679_13_gram368_checked : box27679_13_gram368.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram367_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram368_run box27679_13_gram368_left_eq box27679_13_gram368_right_eq box27679_13_gram369_checked box27679_13_gram376_checked

private def box27679_13_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram367_right.bind (run row27679Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27679_13_gram377_run0 : Option (Grid 12) := box27679_13_gram377_run0Rows.map Grid.ofRows
private theorem box27679_13_gram377_run0_eq : (box27679_13_gram367_right.bind (run row27679Orientation.signs 1 0x7341)) = box27679_13_gram377_run0 := by decide +kernel

private theorem box27679_13_gram377_run : box27679_13_gram367_right.bind (run row27679Orientation.signs 1 0x7341) = box27679_13_gram377_run0 :=
  box27679_13_gram377_run0_eq

private def box27679_13_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram377_run0 0 0 3 4 (173766254578228) false).map Grid.toRows)
private def box27679_13_gram377_left : Option (Grid 12) := box27679_13_gram377_leftRows.map Grid.ofRows
private theorem box27679_13_gram377_left_eq : splitChild? row27679Orientation.signs box27679_13_gram377_run0 0 0 3 4 (173766254578228) false = box27679_13_gram377_left := by decide +kernel

private def box27679_13_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram377_run0 0 0 3 4 (173766254578228) true).map Grid.toRows)
private def box27679_13_gram377_right : Option (Grid 12) := box27679_13_gram377_rightRows.map Grid.ofRows
private theorem box27679_13_gram377_right_eq : splitChild? row27679Orientation.signs box27679_13_gram377_run0 0 0 3 4 (173766254578228) true = box27679_13_gram377_right := by decide +kernel

private def box27679_13_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram377_left.bind (run row27679Orientation.signs 11 0xa8b7b7819140b184b193819398439143904380434031))).map Grid.toRows)
private def box27679_13_gram378_run0 : Option (Grid 12) := box27679_13_gram378_run0Rows.map Grid.ofRows
private theorem box27679_13_gram378_run0_eq : (box27679_13_gram377_left.bind (run row27679Orientation.signs 11 0xa8b7b7819140b184b193819398439143904380434031)) = box27679_13_gram378_run0 := by decide +kernel

private theorem box27679_13_gram378_run : box27679_13_gram377_left.bind (run row27679Orientation.signs 11 0xa8b7b7819140b184b193819398439143904380434031) = box27679_13_gram378_run0 :=
  box27679_13_gram378_run0_eq

private def box27679_13_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram378_run0 0 0 1 7 (-71028374999432) false).map Grid.toRows)
private def box27679_13_gram378_left : Option (Grid 12) := box27679_13_gram378_leftRows.map Grid.ofRows
private theorem box27679_13_gram378_left_eq : splitChild? row27679Orientation.signs box27679_13_gram378_run0 0 0 1 7 (-71028374999432) false = box27679_13_gram378_left := by decide +kernel

private def box27679_13_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram378_run0 0 0 1 7 (-71028374999432) true).map Grid.toRows)
private def box27679_13_gram378_right : Option (Grid 12) := box27679_13_gram378_rightRows.map Grid.ofRows
private theorem box27679_13_gram378_right_eq : splitChild? row27679Orientation.signs box27679_13_gram378_run0 0 0 1 7 (-71028374999432) true = box27679_13_gram378_right := by decide +kernel

private def box27679_13_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram378_left.bind (run row27679Orientation.signs 32 0xa3b861a5a16575a3a673a8715471a37163715371a3b861a5a16575a3a6737563a871a37163715371b490a3b861a5a165b08475a3a6737563a871a37163715371b490a3b861a5a16575a3a6737563a871a37163715371a3b861a5a165b08475a3a6737563a871a3715371a3b8a16575a3a6737563a871a3715341a3b8a165a67361737632a871b6715471327061a5a16575a3a67361737632a37170313270a397a18784739741734197317031))).map Grid.toRows)
private def box27679_13_gram379_run0 : Option (Grid 12) := box27679_13_gram379_run0Rows.map Grid.ofRows
private theorem box27679_13_gram379_run0_eq : (box27679_13_gram378_left.bind (run row27679Orientation.signs 32 0xa3b861a5a16575a3a673a8715471a37163715371a3b861a5a16575a3a6737563a871a37163715371b490a3b861a5a165b08475a3a6737563a871a37163715371b490a3b861a5a16575a3a6737563a871a37163715371a3b861a5a165b08475a3a6737563a871a3715371a3b8a16575a3a6737563a871a3715341a3b8a165a67361737632a871b6715471327061a5a16575a3a67361737632a37170313270a397a18784739741734197317031)) = box27679_13_gram379_run0 := by decide +kernel

private def box27679_13_gram379_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram379_run0.bind (run row27679Orientation.signs 32 0xa3b861a5a16575a3a673a8715471a37163715371a3b861a5a16575a3a6737563a871a37163715371b490a3b861a5a165b08475a3a6737563a871a37163715371b490a3b861a5a16575a3a6737563a871a37163715371a3b861a5a165b08475a3a6737563a871a3715371a3b8))).map Grid.toRows)
private def box27679_13_gram379_run32 : Option (Grid 12) := box27679_13_gram379_run32Rows.map Grid.ofRows
private theorem box27679_13_gram379_run32_eq : (box27679_13_gram379_run0.bind (run row27679Orientation.signs 32 0xa3b861a5a16575a3a673a8715471a37163715371a3b861a5a16575a3a6737563a871a37163715371b490a3b861a5a165b08475a3a6737563a871a37163715371b490a3b861a5a16575a3a6737563a871a37163715371a3b861a5a165b08475a3a6737563a871a3715371a3b8)) = box27679_13_gram379_run32 := by decide +kernel

private def box27679_13_gram379_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram379_run32.bind (run row27679Orientation.signs 22 0xa3b861a5a16575a3a673a8715471a37163715371a3b861a5a16575a3a6737563a871a37163715371b490a3b8))).map Grid.toRows)
private def box27679_13_gram379_run64 : Option (Grid 12) := box27679_13_gram379_run64Rows.map Grid.ofRows
private theorem box27679_13_gram379_run64_eq : (box27679_13_gram379_run32.bind (run row27679Orientation.signs 22 0xa3b861a5a16575a3a673a8715471a37163715371a3b861a5a16575a3a6737563a871a37163715371b490a3b8)) = box27679_13_gram379_run64 := by decide +kernel

private theorem box27679_13_gram379_run : box27679_13_gram378_left.bind (run row27679Orientation.signs 86 0xa3b861a5a16575a3a673a8715471a37163715371a3b861a5a16575a3a6737563a871a37163715371b490a3b861a5a165b08475a3a6737563a871a37163715371b490a3b861a5a16575a3a6737563a871a37163715371a3b861a5a165b08475a3a6737563a871a3715371a3b8a16575a3a6737563a871a3715341a3b8a165a67361737632a871b6715471327061a5a16575a3a67361737632a37170313270a397a18784739741734197317031) = box27679_13_gram379_run64 :=
  run_from_eq row27679Orientation.signs 32 54 0xa3b861a5a16575a3a673a8715471a37163715371a3b861a5a16575a3a6737563a871a37163715371b490a3b861a5a165b08475a3a6737563a871a37163715371b490a3b861a5a16575a3a6737563a871a37163715371a3b861a5a165b08475a3a6737563a871a3715371a3b8a16575a3a6737563a871a3715341a3b8a165a67361737632a871b6715471327061a5a16575a3a67361737632a37170313270a397a18784739741734197317031 box27679_13_gram379_run0_eq (run_from_eq row27679Orientation.signs 32 22 0xa3b861a5a16575a3a673a8715471a37163715371a3b861a5a16575a3a6737563a871a37163715371b490a3b861a5a165b08475a3a6737563a871a37163715371b490a3b861a5a16575a3a6737563a871a37163715371a3b861a5a165b08475a3a6737563a871a3715371a3b8 box27679_13_gram379_run32_eq (box27679_13_gram379_run64_eq))

private def box27679_13_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram379_run64 0 0 3 4 (169236875014449) false).map Grid.toRows)
private def box27679_13_gram379_left : Option (Grid 12) := box27679_13_gram379_leftRows.map Grid.ofRows
private theorem box27679_13_gram379_left_eq : splitChild? row27679Orientation.signs box27679_13_gram379_run64 0 0 3 4 (169236875014449) false = box27679_13_gram379_left := by decide +kernel

private def box27679_13_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram379_run64 0 0 3 4 (169236875014449) true).map Grid.toRows)
private def box27679_13_gram379_right : Option (Grid 12) := box27679_13_gram379_rightRows.map Grid.ofRows
private theorem box27679_13_gram379_right_eq : splitChild? row27679Orientation.signs box27679_13_gram379_run64 0 0 3 4 (169236875014449) true = box27679_13_gram379_right := by decide +kernel

private def box27679_13_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram379_left.bind (run row27679Orientation.signs 18 0x706363726072706276919741973160b961a5b084a673765391439043a371637153414031))).map Grid.toRows)
private def box27679_13_gram380_run0 : Option (Grid 12) := box27679_13_gram380_run0Rows.map Grid.ofRows
private theorem box27679_13_gram380_run0_eq : (box27679_13_gram379_left.bind (run row27679Orientation.signs 18 0x706363726072706276919741973160b961a5b084a673765391439043a371637153414031)) = box27679_13_gram380_run0 := by decide +kernel

private theorem box27679_13_gram380_run : box27679_13_gram379_left.bind (run row27679Orientation.signs 18 0x706363726072706276919741973160b961a5b084a673765391439043a371637153414031) = box27679_13_gram380_run0 :=
  box27679_13_gram380_run0_eq

def box27679_13_gram380 : Tree 12 := .close 18 0x706363726072706276919741973160b961a5b084a673765391439043a371637153414031
private theorem box27679_13_gram380_checked : box27679_13_gram380.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram379_left = true :=
  Tree.checkToFrom_close_eq box27679_13_gram380_run (by decide +kernel)

private def box27679_13_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram379_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_13_gram381_run0 : Option (Grid 12) := box27679_13_gram381_run0Rows.map Grid.ofRows
private theorem box27679_13_gram381_run0_eq : (box27679_13_gram379_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_13_gram381_run0 := by decide +kernel

private theorem box27679_13_gram381_run : box27679_13_gram379_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_13_gram381_run0 :=
  box27679_13_gram381_run0_eq

def box27679_13_gram381 : Tree 12 := .close 1 0x7043
private theorem box27679_13_gram381_checked : box27679_13_gram381.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram379_right = true :=
  Tree.checkToFrom_close_eq box27679_13_gram381_run (by decide +kernel)

def box27679_13_gram379 : Tree 12 := .split 86 0xa3b861a5a16575a3a673a8715471a37163715371a3b861a5a16575a3a6737563a871a37163715371b490a3b861a5a165b08475a3a6737563a871a37163715371b490a3b861a5a16575a3a6737563a871a37163715371a3b861a5a165b08475a3a6737563a871a3715371a3b8a16575a3a6737563a871a3715341a3b8a165a67361737632a871b6715471327061a5a16575a3a67361737632a37170313270a397a18784739741734197317031 3 4 (169236875014449) box27679_13_gram380 box27679_13_gram381
private theorem box27679_13_gram379_checked : box27679_13_gram379.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram378_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram379_run box27679_13_gram379_left_eq box27679_13_gram379_right_eq box27679_13_gram380_checked box27679_13_gram381_checked

private def box27679_13_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram378_right.bind (run row27679Orientation.signs 23 0x9761763161a5a67361737632a3716371327061a5a165a67361737632a37170313270a397a1879743974173417031))).map Grid.toRows)
private def box27679_13_gram382_run0 : Option (Grid 12) := box27679_13_gram382_run0Rows.map Grid.ofRows
private theorem box27679_13_gram382_run0_eq : (box27679_13_gram378_right.bind (run row27679Orientation.signs 23 0x9761763161a5a67361737632a3716371327061a5a165a67361737632a37170313270a397a1879743974173417031)) = box27679_13_gram382_run0 := by decide +kernel

private theorem box27679_13_gram382_run : box27679_13_gram378_right.bind (run row27679Orientation.signs 23 0x9761763161a5a67361737632a3716371327061a5a165a67361737632a37170313270a397a1879743974173417031) = box27679_13_gram382_run0 :=
  box27679_13_gram382_run0_eq

def box27679_13_gram382 : Tree 12 := .close 23 0x9761763161a5a67361737632a3716371327061a5a165a67361737632a37170313270a397a1879743974173417031
private theorem box27679_13_gram382_checked : box27679_13_gram382.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram378_right = true :=
  Tree.checkToFrom_close_eq box27679_13_gram382_run (by decide +kernel)

def box27679_13_gram378 : Tree 12 := .split 11 0xa8b7b7819140b184b193819398439143904380434031 1 7 (-71028374999432) box27679_13_gram379 box27679_13_gram382
private theorem box27679_13_gram378_checked : box27679_13_gram378.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram377_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram378_run box27679_13_gram378_left_eq box27679_13_gram378_right_eq box27679_13_gram379_checked box27679_13_gram382_checked

private def box27679_13_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram377_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_13_gram383_run0 : Option (Grid 12) := box27679_13_gram383_run0Rows.map Grid.ofRows
private theorem box27679_13_gram383_run0_eq : (box27679_13_gram377_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_13_gram383_run0 := by decide +kernel

private theorem box27679_13_gram383_run : box27679_13_gram377_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_13_gram383_run0 :=
  box27679_13_gram383_run0_eq

def box27679_13_gram383 : Tree 12 := .close 1 0x7043
private theorem box27679_13_gram383_checked : box27679_13_gram383.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram377_right = true :=
  Tree.checkToFrom_close_eq box27679_13_gram383_run (by decide +kernel)

def box27679_13_gram377 : Tree 12 := .split 1 0x7341 3 4 (173766254578228) box27679_13_gram378 box27679_13_gram383
private theorem box27679_13_gram377_checked : box27679_13_gram377.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram367_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram377_run box27679_13_gram377_left_eq box27679_13_gram377_right_eq box27679_13_gram378_checked box27679_13_gram383_checked

def box27679_13_gram367 : Tree 12 := .split 0 0x0 1 7 (-79697591578852) box27679_13_gram368 box27679_13_gram377
private theorem box27679_13_gram367_checked : box27679_13_gram367.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram366_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram367_run box27679_13_gram367_left_eq box27679_13_gram367_right_eq box27679_13_gram368_checked box27679_13_gram377_checked

private def box27679_13_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram366_right.bind (run row27679Orientation.signs 32 0x75a35493918321737341534121303210a3b8a8b7a397719454932173984397439143b7814371974173415341213032107194b1845493b193918321739843974391435471437181302130321021738043734184314031813021303210719421739743914380434371734121303210719421739743914343717341403121303210719421739743914321303210217343717341213071943270974391437032437173417031327071949743914343717341703171949743914343717341))).map Grid.toRows)
private def box27679_13_gram384_run0 : Option (Grid 12) := box27679_13_gram384_run0Rows.map Grid.ofRows
private theorem box27679_13_gram384_run0_eq : (box27679_13_gram366_right.bind (run row27679Orientation.signs 32 0x75a35493918321737341534121303210a3b8a8b7a397719454932173984397439143b7814371974173415341213032107194b1845493b193918321739843974391435471437181302130321021738043734184314031813021303210719421739743914380434371734121303210719421739743914343717341403121303210719421739743914321303210217343717341213071943270974391437032437173417031327071949743914343717341703171949743914343717341)) = box27679_13_gram384_run0 := by decide +kernel

private def box27679_13_gram384_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram384_run0.bind (run row27679Orientation.signs 32 0x75a35493918321737341534121303210a3b8a8b7a397719454932173984397439143b7814371974173415341213032107194b1845493b1939183217398439743914354714371813021303210217380437341843140318130213032107194217397439143804343717341213032107194217397439143437173414031))).map Grid.toRows)
private def box27679_13_gram384_run32 : Option (Grid 12) := box27679_13_gram384_run32Rows.map Grid.ofRows
private theorem box27679_13_gram384_run32_eq : (box27679_13_gram384_run0.bind (run row27679Orientation.signs 32 0x75a35493918321737341534121303210a3b8a8b7a397719454932173984397439143b7814371974173415341213032107194b1845493b1939183217398439743914354714371813021303210217380437341843140318130213032107194217397439143804343717341213032107194217397439143437173414031)) = box27679_13_gram384_run32 := by decide +kernel

private def box27679_13_gram384_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram384_run32.bind (run row27679Orientation.signs 30 0x75a35493918321737341534121303210a3b8a8b7a397719454932173984397439143b7814371974173415341213032107194b1845493b19391832173))).map Grid.toRows)
private def box27679_13_gram384_run64 : Option (Grid 12) := box27679_13_gram384_run64Rows.map Grid.ofRows
private theorem box27679_13_gram384_run64_eq : (box27679_13_gram384_run32.bind (run row27679Orientation.signs 30 0x75a35493918321737341534121303210a3b8a8b7a397719454932173984397439143b7814371974173415341213032107194b1845493b19391832173)) = box27679_13_gram384_run64 := by decide +kernel

private theorem box27679_13_gram384_run : box27679_13_gram366_right.bind (run row27679Orientation.signs 94 0x75a35493918321737341534121303210a3b8a8b7a397719454932173984397439143b7814371974173415341213032107194b1845493b193918321739843974391435471437181302130321021738043734184314031813021303210719421739743914380434371734121303210719421739743914343717341403121303210719421739743914321303210217343717341213071943270974391437032437173417031327071949743914343717341703171949743914343717341) = box27679_13_gram384_run64 :=
  run_from_eq row27679Orientation.signs 32 62 0x75a35493918321737341534121303210a3b8a8b7a397719454932173984397439143b7814371974173415341213032107194b1845493b193918321739843974391435471437181302130321021738043734184314031813021303210719421739743914380434371734121303210719421739743914343717341403121303210719421739743914321303210217343717341213071943270974391437032437173417031327071949743914343717341703171949743914343717341 box27679_13_gram384_run0_eq (run_from_eq row27679Orientation.signs 32 30 0x75a35493918321737341534121303210a3b8a8b7a397719454932173984397439143b7814371974173415341213032107194b1845493b1939183217398439743914354714371813021303210217380437341843140318130213032107194217397439143804343717341213032107194217397439143437173414031 box27679_13_gram384_run32_eq (box27679_13_gram384_run64_eq))

private def box27679_13_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram384_run64 0 0 1 7 (-47474089464741) false).map Grid.toRows)
private def box27679_13_gram384_left : Option (Grid 12) := box27679_13_gram384_leftRows.map Grid.ofRows
private theorem box27679_13_gram384_left_eq : splitChild? row27679Orientation.signs box27679_13_gram384_run64 0 0 1 7 (-47474089464741) false = box27679_13_gram384_left := by decide +kernel

private def box27679_13_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram384_run64 0 0 1 7 (-47474089464741) true).map Grid.toRows)
private def box27679_13_gram384_right : Option (Grid 12) := box27679_13_gram384_rightRows.map Grid.ofRows
private theorem box27679_13_gram384_right_eq : splitChild? row27679Orientation.signs box27679_13_gram384_run64 0 0 1 7 (-47474089464741) true = box27679_13_gram384_right := by decide +kernel

private def box27679_13_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram384_left.bind (run row27679Orientation.signs 32 0x7341719661a5a67361737653763275a1a37163715371a341321061a5a16575a3a6736173217375637632a4715371a34121303210a397a16575a3a6736173217375637632a471a3719741534121303210a397a187a175917475a32173974391435471437197417341534121303210))).map Grid.toRows)
private def box27679_13_gram385_run0 : Option (Grid 12) := box27679_13_gram385_run0Rows.map Grid.ofRows
private theorem box27679_13_gram385_run0_eq : (box27679_13_gram384_left.bind (run row27679Orientation.signs 32 0x7341719661a5a67361737653763275a1a37163715371a341321061a5a16575a3a6736173217375637632a4715371a34121303210a397a16575a3a6736173217375637632a471a3719741534121303210a397a187a175917475a32173974391435471437197417341534121303210)) = box27679_13_gram385_run0 := by decide +kernel

private def box27679_13_gram385_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram385_run0.bind (run row27679Orientation.signs 23 0x7341719661a5a67361737653763275a1a37163715371a341321061a5a16575a3a6736173217375637632a4715371))).map Grid.toRows)
private def box27679_13_gram385_run32 : Option (Grid 12) := box27679_13_gram385_run32Rows.map Grid.ofRows
private theorem box27679_13_gram385_run32_eq : (box27679_13_gram385_run0.bind (run row27679Orientation.signs 23 0x7341719661a5a67361737653763275a1a37163715371a341321061a5a16575a3a6736173217375637632a4715371)) = box27679_13_gram385_run32 := by decide +kernel

private theorem box27679_13_gram385_run : box27679_13_gram384_left.bind (run row27679Orientation.signs 55 0x7341719661a5a67361737653763275a1a37163715371a341321061a5a16575a3a6736173217375637632a4715371a34121303210a397a16575a3a6736173217375637632a471a3719741534121303210a397a187a175917475a32173974391435471437197417341534121303210) = box27679_13_gram385_run32 :=
  run_from_eq row27679Orientation.signs 32 23 0x7341719661a5a67361737653763275a1a37163715371a341321061a5a16575a3a6736173217375637632a4715371a34121303210a397a16575a3a6736173217375637632a471a3719741534121303210a397a187a175917475a32173974391435471437197417341534121303210 box27679_13_gram385_run0_eq (box27679_13_gram385_run32_eq)

def box27679_13_gram385 : Tree 12 := .close 55 0x7341719661a5a67361737653763275a1a37163715371a341321061a5a16575a3a6736173217375637632a4715371a34121303210a397a16575a3a6736173217375637632a471a3719741534121303210a397a187a175917475a32173974391435471437197417341534121303210
private theorem box27679_13_gram385_checked : box27679_13_gram385.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram384_left = true :=
  Tree.checkToFrom_close_eq box27679_13_gram385_run (by decide +kernel)

private def box27679_13_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram384_right.bind (run row27679Orientation.signs 2 0x80438471))).map Grid.toRows)
private def box27679_13_gram386_run0 : Option (Grid 12) := box27679_13_gram386_run0Rows.map Grid.ofRows
private theorem box27679_13_gram386_run0_eq : (box27679_13_gram384_right.bind (run row27679Orientation.signs 2 0x80438471)) = box27679_13_gram386_run0 := by decide +kernel

private theorem box27679_13_gram386_run : box27679_13_gram384_right.bind (run row27679Orientation.signs 2 0x80438471) = box27679_13_gram386_run0 :=
  box27679_13_gram386_run0_eq

def box27679_13_gram386 : Tree 12 := .close 2 0x80438471
private theorem box27679_13_gram386_checked : box27679_13_gram386.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram384_right = true :=
  Tree.checkToFrom_close_eq box27679_13_gram386_run (by decide +kernel)

def box27679_13_gram384 : Tree 12 := .split 94 0x75a35493918321737341534121303210a3b8a8b7a397719454932173984397439143b7814371974173415341213032107194b1845493b193918321739843974391435471437181302130321021738043734184314031813021303210719421739743914380434371734121303210719421739743914343717341403121303210719421739743914321303210217343717341213071943270974391437032437173417031327071949743914343717341703171949743914343717341 1 7 (-47474089464741) box27679_13_gram385 box27679_13_gram386
private theorem box27679_13_gram384_checked : box27679_13_gram384.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram366_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram384_run box27679_13_gram384_left_eq box27679_13_gram384_right_eq box27679_13_gram385_checked box27679_13_gram386_checked

def box27679_13_gram366 : Tree 12 := .split 0 0x0 1 7 (-62359158420011) box27679_13_gram367 box27679_13_gram384
theorem box27679_13_gram366_checked : box27679_13_gram366.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram146_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram366_run box27679_13_gram366_left_eq box27679_13_gram366_right_eq box27679_13_gram367_checked box27679_13_gram384_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
