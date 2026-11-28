module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box04.Bounds

/-! # Gram checks for row 22839 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22839_4_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram28_right.bind (run row22839Orientation.signs 1 0x9532))).map Grid.toRows)
private def box22839_4_gram56_run0 : Option (Grid 12) := box22839_4_gram56_run0Rows.map Grid.ofRows
private theorem box22839_4_gram56_run0_eq : (box22839_4_gram28_right.bind (run row22839Orientation.signs 1 0x9532)) = box22839_4_gram56_run0 := by decide +kernel

private theorem box22839_4_gram56_run : box22839_4_gram28_right.bind (run row22839Orientation.signs 1 0x9532) = box22839_4_gram56_run0 :=
  box22839_4_gram56_run0_eq

private def box22839_4_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_4_gram56_run0 0 0 0 5 (162551577998148) false).map Grid.toRows)
private def box22839_4_gram56_left : Option (Grid 12) := box22839_4_gram56_leftRows.map Grid.ofRows
private theorem box22839_4_gram56_left_eq : splitChild? row22839Orientation.signs box22839_4_gram56_run0 0 0 0 5 (162551577998148) false = box22839_4_gram56_left := by decide +kernel

private def box22839_4_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_4_gram56_run0 0 0 0 5 (162551577998148) true).map Grid.toRows)
private def box22839_4_gram56_right : Option (Grid 12) := box22839_4_gram56_rightRows.map Grid.ofRows
private theorem box22839_4_gram56_right_eq : splitChild? row22839Orientation.signs box22839_4_gram56_run0 0 0 0 5 (162551577998148) true = box22839_4_gram56_right := by decide +kernel

private def box22839_4_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram56_left.bind (run row22839Orientation.signs 32 0xb0a4b462b052b2a142514051542164902150a24021303210a198a098b175b7a47194a784a974b154a1549853a7539753a253905380539143953285327532827173514251a05140519231532143215021b4602150a24084302130542053203210a598a398738584759574a054a5739853a753975380539143b75260527532537173514251b0514051853143215021649043902150954065402130542053103210a095738560524051a54150212150954065408530213054205320321042518051405150212150))).map Grid.toRows)
private def box22839_4_gram57_run0 : Option (Grid 12) := box22839_4_gram57_run0Rows.map Grid.ofRows
private theorem box22839_4_gram57_run0_eq : (box22839_4_gram56_left.bind (run row22839Orientation.signs 32 0xb0a4b462b052b2a142514051542164902150a24021303210a198a098b175b7a47194a784a974b154a1549853a7539753a253905380539143953285327532827173514251a05140519231532143215021b4602150a24084302130542053203210a598a398738584759574a054a5739853a753975380539143b75260527532537173514251b0514051853143215021649043902150954065402130542053103210a095738560524051a54150212150954065408530213054205320321042518051405150212150)) = box22839_4_gram57_run0 := by decide +kernel

private def box22839_4_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram57_run0.bind (run row22839Orientation.signs 32 0xb0a4b462b052b2a142514051542164902150a24021303210a198a098b175b7a47194a784a974b154a1549853a7539753a253905380539143953285327532827173514251a05140519231532143215021b4602150a24084302130542053203210a598a398738584759574a054a5739853a753975380539143b75260527532537173514251b051))).map Grid.toRows)
private def box22839_4_gram57_run32 : Option (Grid 12) := box22839_4_gram57_run32Rows.map Grid.ofRows
private theorem box22839_4_gram57_run32_eq : (box22839_4_gram57_run0.bind (run row22839Orientation.signs 32 0xb0a4b462b052b2a142514051542164902150a24021303210a198a098b175b7a47194a784a974b154a1549853a7539753a253905380539143953285327532827173514251a05140519231532143215021b4602150a24084302130542053203210a598a398738584759574a054a5739853a753975380539143b75260527532537173514251b051)) = box22839_4_gram57_run32 := by decide +kernel

private def box22839_4_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram57_run32.bind (run row22839Orientation.signs 32 0xb0a4b462b052b2a142514051542164902150a24021303210a198a098b175b7a47194a784a974b154a1549853a7539753a253905380539143953285327532827173514251a051))).map Grid.toRows)
private def box22839_4_gram57_run64 : Option (Grid 12) := box22839_4_gram57_run64Rows.map Grid.ofRows
private theorem box22839_4_gram57_run64_eq : (box22839_4_gram57_run32.bind (run row22839Orientation.signs 32 0xb0a4b462b052b2a142514051542164902150a24021303210a198a098b175b7a47194a784a974b154a1549853a7539753a253905380539143953285327532827173514251a051)) = box22839_4_gram57_run64 := by decide +kernel

private def box22839_4_gram57_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram57_run64.bind (run row22839Orientation.signs 3 0xb0a4b462b052))).map Grid.toRows)
private def box22839_4_gram57_run96 : Option (Grid 12) := box22839_4_gram57_run96Rows.map Grid.ofRows
private theorem box22839_4_gram57_run96_eq : (box22839_4_gram57_run64.bind (run row22839Orientation.signs 3 0xb0a4b462b052)) = box22839_4_gram57_run96 := by decide +kernel

private theorem box22839_4_gram57_run : box22839_4_gram56_left.bind (run row22839Orientation.signs 99 0xb0a4b462b052b2a142514051542164902150a24021303210a198a098b175b7a47194a784a974b154a1549853a7539753a253905380539143953285327532827173514251a05140519231532143215021b4602150a24084302130542053203210a598a398738584759574a054a5739853a753975380539143b75260527532537173514251b0514051853143215021649043902150954065402130542053103210a095738560524051a54150212150954065408530213054205320321042518051405150212150) = box22839_4_gram57_run96 :=
  run_from_eq row22839Orientation.signs 32 67 0xb0a4b462b052b2a142514051542164902150a24021303210a198a098b175b7a47194a784a974b154a1549853a7539753a253905380539143953285327532827173514251a05140519231532143215021b4602150a24084302130542053203210a598a398738584759574a054a5739853a753975380539143b75260527532537173514251b0514051853143215021649043902150954065402130542053103210a095738560524051a54150212150954065408530213054205320321042518051405150212150 box22839_4_gram57_run0_eq (run_from_eq row22839Orientation.signs 32 35 0xb0a4b462b052b2a142514051542164902150a24021303210a198a098b175b7a47194a784a974b154a1549853a7539753a253905380539143953285327532827173514251a05140519231532143215021b4602150a24084302130542053203210a598a398738584759574a054a5739853a753975380539143b75260527532537173514251b051 box22839_4_gram57_run32_eq (run_from_eq row22839Orientation.signs 32 3 0xb0a4b462b052b2a142514051542164902150a24021303210a198a098b175b7a47194a784a974b154a1549853a7539753a253905380539143953285327532827173514251a051 box22839_4_gram57_run64_eq (box22839_4_gram57_run96_eq)))

def box22839_4_gram57 : Tree 12 := .close 99 0xb0a4b462b052b2a142514051542164902150a24021303210a198a098b175b7a47194a784a974b154a1549853a7539753a253905380539143953285327532827173514251a05140519231532143215021b4602150a24084302130542053203210a598a398738584759574a054a5739853a753975380539143b75260527532537173514251b0514051853143215021649043902150954065402130542053103210a095738560524051a54150212150954065408530213054205320321042518051405150212150
private theorem box22839_4_gram57_checked : box22839_4_gram57.checkToFrom row22839Orientation.signs (fun _ => false) box22839_4_gram56_left = true :=
  Tree.checkToFrom_close_eq box22839_4_gram57_run (by decide +kernel)

private def box22839_4_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram56_right.bind (run row22839Orientation.signs 1 0x4375))).map Grid.toRows)
private def box22839_4_gram58_run0 : Option (Grid 12) := box22839_4_gram58_run0Rows.map Grid.ofRows
private theorem box22839_4_gram58_run0_eq : (box22839_4_gram56_right.bind (run row22839Orientation.signs 1 0x4375)) = box22839_4_gram58_run0 := by decide +kernel

private theorem box22839_4_gram58_run : box22839_4_gram56_right.bind (run row22839Orientation.signs 1 0x4375) = box22839_4_gram58_run0 :=
  box22839_4_gram58_run0_eq

private def box22839_4_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_4_gram58_run0 0 0 4 5 (182742926806589) false).map Grid.toRows)
private def box22839_4_gram58_left : Option (Grid 12) := box22839_4_gram58_leftRows.map Grid.ofRows
private theorem box22839_4_gram58_left_eq : splitChild? row22839Orientation.signs box22839_4_gram58_run0 0 0 4 5 (182742926806589) false = box22839_4_gram58_left := by decide +kernel

private def box22839_4_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_4_gram58_run0 0 0 4 5 (182742926806589) true).map Grid.toRows)
private def box22839_4_gram58_right : Option (Grid 12) := box22839_4_gram58_rightRows.map Grid.ofRows
private theorem box22839_4_gram58_right_eq : splitChild? row22839Orientation.signs box22839_4_gram58_run0 0 0 4 5 (182742926806589) true = box22839_4_gram58_right := by decide +kernel

private def box22839_4_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram58_left.bind (run row22839Orientation.signs 7 0xb396954143906340a1549143a541))).map Grid.toRows)
private def box22839_4_gram59_run0 : Option (Grid 12) := box22839_4_gram59_run0Rows.map Grid.ofRows
private theorem box22839_4_gram59_run0_eq : (box22839_4_gram58_left.bind (run row22839Orientation.signs 7 0xb396954143906340a1549143a541)) = box22839_4_gram59_run0 := by decide +kernel

private theorem box22839_4_gram59_run : box22839_4_gram58_left.bind (run row22839Orientation.signs 7 0xb396954143906340a1549143a541) = box22839_4_gram59_run0 :=
  box22839_4_gram59_run0_eq

private def box22839_4_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_4_gram59_run0 0 0 0 5 (184093320335662) false).map Grid.toRows)
private def box22839_4_gram59_left : Option (Grid 12) := box22839_4_gram59_leftRows.map Grid.ofRows
private theorem box22839_4_gram59_left_eq : splitChild? row22839Orientation.signs box22839_4_gram59_run0 0 0 0 5 (184093320335662) false = box22839_4_gram59_left := by decide +kernel

private def box22839_4_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_4_gram59_run0 0 0 0 5 (184093320335662) true).map Grid.toRows)
private def box22839_4_gram59_right : Option (Grid 12) := box22839_4_gram59_rightRows.map Grid.ofRows
private theorem box22839_4_gram59_right_eq : splitChild? row22839Orientation.signs box22839_4_gram59_run0 0 0 0 5 (184093320335662) true = box22839_4_gram59_right := by decide +kernel

private def box22839_4_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram59_left.bind (run row22839Orientation.signs 32 0xa6406340a0836042827164902130a19871949874975480939753425360429541649032408430a398a09584759874a2749754a354425321539143604275329541439092403240a59884759853425395439143753273514351405185315310))).map Grid.toRows)
private def box22839_4_gram60_run0 : Option (Grid 12) := box22839_4_gram60_run0Rows.map Grid.ofRows
private theorem box22839_4_gram60_run0_eq : (box22839_4_gram59_left.bind (run row22839Orientation.signs 32 0xa6406340a0836042827164902130a19871949874975480939753425360429541649032408430a398a09584759874a2749754a354425321539143604275329541439092403240a59884759853425395439143753273514351405185315310)) = box22839_4_gram60_run0 := by decide +kernel

private def box22839_4_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram60_run0.bind (run row22839Orientation.signs 15 0xa6406340a0836042827164902130a1987194987497548093975342536042))).map Grid.toRows)
private def box22839_4_gram60_run32 : Option (Grid 12) := box22839_4_gram60_run32Rows.map Grid.ofRows
private theorem box22839_4_gram60_run32_eq : (box22839_4_gram60_run0.bind (run row22839Orientation.signs 15 0xa6406340a0836042827164902130a1987194987497548093975342536042)) = box22839_4_gram60_run32 := by decide +kernel

private theorem box22839_4_gram60_run : box22839_4_gram59_left.bind (run row22839Orientation.signs 47 0xa6406340a0836042827164902130a19871949874975480939753425360429541649032408430a398a09584759874a2749754a354425321539143604275329541439092403240a59884759853425395439143753273514351405185315310) = box22839_4_gram60_run32 :=
  run_from_eq row22839Orientation.signs 32 15 0xa6406340a0836042827164902130a19871949874975480939753425360429541649032408430a398a09584759874a2749754a354425321539143604275329541439092403240a59884759853425395439143753273514351405185315310 box22839_4_gram60_run0_eq (box22839_4_gram60_run32_eq)

private def box22839_4_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_4_gram60_run32 0 0 4 5 (171296858873295) false).map Grid.toRows)
private def box22839_4_gram60_left : Option (Grid 12) := box22839_4_gram60_leftRows.map Grid.ofRows
private theorem box22839_4_gram60_left_eq : splitChild? row22839Orientation.signs box22839_4_gram60_run32 0 0 4 5 (171296858873295) false = box22839_4_gram60_left := by decide +kernel

private def box22839_4_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_4_gram60_run32 0 0 4 5 (171296858873295) true).map Grid.toRows)
private def box22839_4_gram60_right : Option (Grid 12) := box22839_4_gram60_rightRows.map Grid.ofRows
private theorem box22839_4_gram60_right_eq : splitChild? row22839Orientation.signs box22839_4_gram60_run32 0 0 4 5 (171296858873295) true = box22839_4_gram60_right := by decide +kernel

private def box22839_4_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram60_left.bind (run row22839Orientation.signs 13 0xa5b6a6b5a541a64065baa198a098a6b598749754a54195416540))).map Grid.toRows)
private def box22839_4_gram61_run0 : Option (Grid 12) := box22839_4_gram61_run0Rows.map Grid.ofRows
private theorem box22839_4_gram61_run0_eq : (box22839_4_gram60_left.bind (run row22839Orientation.signs 13 0xa5b6a6b5a541a64065baa198a098a6b598749754a54195416540)) = box22839_4_gram61_run0 := by decide +kernel

private theorem box22839_4_gram61_run : box22839_4_gram60_left.bind (run row22839Orientation.signs 13 0xa5b6a6b5a541a64065baa198a098a6b598749754a54195416540) = box22839_4_gram61_run0 :=
  box22839_4_gram61_run0_eq

def box22839_4_gram61 : Tree 12 := .close 13 0xa5b6a6b5a541a64065baa198a098a6b598749754a54195416540
private theorem box22839_4_gram61_checked : box22839_4_gram61.checkToFrom row22839Orientation.signs (fun _ => false) box22839_4_gram60_left = true :=
  Tree.checkToFrom_close_eq box22839_4_gram61_run (by decide +kernel)

private def box22839_4_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram60_right.bind (run row22839Orientation.signs 32 0xba54b473b462b352b7a1b2a1a781a541534164904390a24032404310a798a298a198a098a5b6a6b5b1a5b7957395809598757194957485749754a154a0546593975392534253954375439143904343514051a5416540))).map Grid.toRows)
private def box22839_4_gram62_run0 : Option (Grid 12) := box22839_4_gram62_run0Rows.map Grid.ofRows
private theorem box22839_4_gram62_run0_eq : (box22839_4_gram60_right.bind (run row22839Orientation.signs 32 0xba54b473b462b352b7a1b2a1a781a541534164904390a24032404310a798a298a198a098a5b6a6b5b1a5b7957395809598757194957485749754a154a0546593975392534253954375439143904343514051a5416540)) = box22839_4_gram62_run0 := by decide +kernel

private def box22839_4_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram62_run0.bind (run row22839Orientation.signs 11 0xba54b473b462b352b7a1b2a1a781a541534164904390))).map Grid.toRows)
private def box22839_4_gram62_run32 : Option (Grid 12) := box22839_4_gram62_run32Rows.map Grid.ofRows
private theorem box22839_4_gram62_run32_eq : (box22839_4_gram62_run0.bind (run row22839Orientation.signs 11 0xba54b473b462b352b7a1b2a1a781a541534164904390)) = box22839_4_gram62_run32 := by decide +kernel

private theorem box22839_4_gram62_run : box22839_4_gram60_right.bind (run row22839Orientation.signs 43 0xba54b473b462b352b7a1b2a1a781a541534164904390a24032404310a798a298a198a098a5b6a6b5b1a5b7957395809598757194957485749754a154a0546593975392534253954375439143904343514051a5416540) = box22839_4_gram62_run32 :=
  run_from_eq row22839Orientation.signs 32 11 0xba54b473b462b352b7a1b2a1a781a541534164904390a24032404310a798a298a198a098a5b6a6b5b1a5b7957395809598757194957485749754a154a0546593975392534253954375439143904343514051a5416540 box22839_4_gram62_run0_eq (box22839_4_gram62_run32_eq)

def box22839_4_gram62 : Tree 12 := .close 43 0xba54b473b462b352b7a1b2a1a781a541534164904390a24032404310a798a298a198a098a5b6a6b5b1a5b7957395809598757194957485749754a154a0546593975392534253954375439143904343514051a5416540
private theorem box22839_4_gram62_checked : box22839_4_gram62.checkToFrom row22839Orientation.signs (fun _ => false) box22839_4_gram60_right = true :=
  Tree.checkToFrom_close_eq box22839_4_gram62_run (by decide +kernel)

def box22839_4_gram60 : Tree 12 := .split 47 0xa6406340a0836042827164902130a19871949874975480939753425360429541649032408430a398a09584759874a2749754a354425321539143604275329541439092403240a59884759853425395439143753273514351405185315310 4 5 (171296858873295) box22839_4_gram61 box22839_4_gram62
private theorem box22839_4_gram60_checked : box22839_4_gram60.checkToFrom row22839Orientation.signs (fun _ => false) box22839_4_gram59_left = true :=
  Tree.checkToFrom_split_eq box22839_4_gram60_run box22839_4_gram60_left_eq box22839_4_gram60_right_eq box22839_4_gram61_checked box22839_4_gram62_checked

private def box22839_4_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram59_right.bind (run row22839Orientation.signs 32 0xb0a4b0544093b4735043b462b352b0527342b7a1b2a1a781a261435153415431403164a06490439061902150a640a240324053104310a798a198a098a6b5b1a5b79571949754a154a05465936193809398539753a25342532153954391439043504363426042753273514351a051a5419541534154314031649043903240a1984093985342539543914390434351405195305310))).map Grid.toRows)
private def box22839_4_gram63_run0 : Option (Grid 12) := box22839_4_gram63_run0Rows.map Grid.ofRows
private theorem box22839_4_gram63_run0_eq : (box22839_4_gram59_right.bind (run row22839Orientation.signs 32 0xb0a4b0544093b4735043b462b352b0527342b7a1b2a1a781a261435153415431403164a06490439061902150a640a240324053104310a798a198a098a6b5b1a5b79571949754a154a05465936193809398539753a25342532153954391439043504363426042753273514351a051a5419541534154314031649043903240a1984093985342539543914390434351405195305310)) = box22839_4_gram63_run0 := by decide +kernel

private def box22839_4_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram63_run0.bind (run row22839Orientation.signs 32 0xb0a4b0544093b4735043b462b352b0527342b7a1b2a1a781a261435153415431403164a06490439061902150a640a240324053104310a798a198a098a6b5b1a5b79571949754a154a05465936193809398539753))).map Grid.toRows)
private def box22839_4_gram63_run32 : Option (Grid 12) := box22839_4_gram63_run32Rows.map Grid.ofRows
private theorem box22839_4_gram63_run32_eq : (box22839_4_gram63_run0.bind (run row22839Orientation.signs 32 0xb0a4b0544093b4735043b462b352b0527342b7a1b2a1a781a261435153415431403164a06490439061902150a640a240324053104310a798a198a098a6b5b1a5b79571949754a154a05465936193809398539753)) = box22839_4_gram63_run32 := by decide +kernel

private def box22839_4_gram63_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram63_run32.bind (run row22839Orientation.signs 10 0xb0a4b0544093b4735043b462b352b0527342b7a1))).map Grid.toRows)
private def box22839_4_gram63_run64 : Option (Grid 12) := box22839_4_gram63_run64Rows.map Grid.ofRows
private theorem box22839_4_gram63_run64_eq : (box22839_4_gram63_run32.bind (run row22839Orientation.signs 10 0xb0a4b0544093b4735043b462b352b0527342b7a1)) = box22839_4_gram63_run64 := by decide +kernel

private theorem box22839_4_gram63_run : box22839_4_gram59_right.bind (run row22839Orientation.signs 74 0xb0a4b0544093b4735043b462b352b0527342b7a1b2a1a781a261435153415431403164a06490439061902150a640a240324053104310a798a198a098a6b5b1a5b79571949754a154a05465936193809398539753a25342532153954391439043504363426042753273514351a051a5419541534154314031649043903240a1984093985342539543914390434351405195305310) = box22839_4_gram63_run64 :=
  run_from_eq row22839Orientation.signs 32 42 0xb0a4b0544093b4735043b462b352b0527342b7a1b2a1a781a261435153415431403164a06490439061902150a640a240324053104310a798a198a098a6b5b1a5b79571949754a154a05465936193809398539753a25342532153954391439043504363426042753273514351a051a5419541534154314031649043903240a1984093985342539543914390434351405195305310 box22839_4_gram63_run0_eq (run_from_eq row22839Orientation.signs 32 10 0xb0a4b0544093b4735043b462b352b0527342b7a1b2a1a781a261435153415431403164a06490439061902150a640a240324053104310a798a198a098a6b5b1a5b79571949754a154a05465936193809398539753 box22839_4_gram63_run32_eq (box22839_4_gram63_run64_eq))

def box22839_4_gram63 : Tree 12 := .close 74 0xb0a4b0544093b4735043b462b352b0527342b7a1b2a1a781a261435153415431403164a06490439061902150a640a240324053104310a798a198a098a6b5b1a5b79571949754a154a05465936193809398539753a25342532153954391439043504363426042753273514351a051a5419541534154314031649043903240a1984093985342539543914390434351405195305310
private theorem box22839_4_gram63_checked : box22839_4_gram63.checkToFrom row22839Orientation.signs (fun _ => false) box22839_4_gram59_right = true :=
  Tree.checkToFrom_close_eq box22839_4_gram63_run (by decide +kernel)

def box22839_4_gram59 : Tree 12 := .split 7 0xb396954143906340a1549143a541 0 5 (184093320335662) box22839_4_gram60 box22839_4_gram63
private theorem box22839_4_gram59_checked : box22839_4_gram59.checkToFrom row22839Orientation.signs (fun _ => false) box22839_4_gram58_left = true :=
  Tree.checkToFrom_split_eq box22839_4_gram59_run box22839_4_gram59_left_eq box22839_4_gram59_right_eq box22839_4_gram60_checked box22839_4_gram63_checked

private def box22839_4_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_4_gram58_right.bind (run row22839Orientation.signs 1 0x5042))).map Grid.toRows)
private def box22839_4_gram64_run0 : Option (Grid 12) := box22839_4_gram64_run0Rows.map Grid.ofRows
private theorem box22839_4_gram64_run0_eq : (box22839_4_gram58_right.bind (run row22839Orientation.signs 1 0x5042)) = box22839_4_gram64_run0 := by decide +kernel

private theorem box22839_4_gram64_run : box22839_4_gram58_right.bind (run row22839Orientation.signs 1 0x5042) = box22839_4_gram64_run0 :=
  box22839_4_gram64_run0_eq

def box22839_4_gram64 : Tree 12 := .close 1 0x5042
private theorem box22839_4_gram64_checked : box22839_4_gram64.checkToFrom row22839Orientation.signs (fun _ => false) box22839_4_gram58_right = true :=
  Tree.checkToFrom_close_eq box22839_4_gram64_run (by decide +kernel)

def box22839_4_gram58 : Tree 12 := .split 1 0x4375 4 5 (182742926806589) box22839_4_gram59 box22839_4_gram64
private theorem box22839_4_gram58_checked : box22839_4_gram58.checkToFrom row22839Orientation.signs (fun _ => false) box22839_4_gram56_right = true :=
  Tree.checkToFrom_split_eq box22839_4_gram58_run box22839_4_gram58_left_eq box22839_4_gram58_right_eq box22839_4_gram59_checked box22839_4_gram64_checked

def box22839_4_gram56 : Tree 12 := .split 1 0x9532 0 5 (162551577998148) box22839_4_gram57 box22839_4_gram58
theorem box22839_4_gram56_checked : box22839_4_gram56.checkToFrom row22839Orientation.signs (fun _ => false) box22839_4_gram28_right = true :=
  Tree.checkToFrom_split_eq box22839_4_gram56_run box22839_4_gram56_left_eq box22839_4_gram56_right_eq box22839_4_gram57_checked box22839_4_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
